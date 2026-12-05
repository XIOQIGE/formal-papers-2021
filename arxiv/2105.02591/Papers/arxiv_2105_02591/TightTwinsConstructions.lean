module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Tight multiple twins in permutations", arXiv:2105.02591,
   https://arxiv.org/abs/2105.02591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02591.TightTwinsAltBlock

/-!
# Symmetric Diminishing-Block Construction and Small Thresholds for Tight $r$-Twins

Formalization of the remaining threshold results in Section 4.2 (``) of Dudek,
Grytczuk, and Ruciński (*Tight multiple twins in permutations*, `arXiv:2105.02591`):

- **Proposition `4.5` (`\ref{ttr2}`, `le_tightTwinThreshold_two`)**: $f(r, 2) \ge r(r + 5) - 12$
  for all $r \ge 3$ via the symmetric diminishing-block sequence $\pi'_r$ of length
  $r(r + 5) - 13$.
- **Small threshold values (`tightTwinThreshold_two_two`,
  `twelve_le_tightTwinThreshold_three_two`)**:
  $f(2, 2) = 6$ (witnessed below $6$ by $\pi_2 = (1, 4, 3, 2, 5)$) and $f(3, 2) \ge 12$
  (witnessed on $n < 12$ by prefixes of $\pi_3 = (11, 2, 3, 8, 7, 6, 5, 4, 9, 10, 1)$).

All results are proved under standard Lean axioms without `sorry`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2105_02591

/-! ### 1. General Helper Lemmas for Tight $r$-Twins and Prefixes -/

section Helpers

private lemma not_hasTightRTwins_prefix_of_inj {N n r k : ℕ} (hnN : n ≤ N)
    {x : Fin N → ℤ} (hx : Function.Injective x) (hno : ¬ HasTightRTwins x r k) :
    ¬ HasTightRTwins (standardize (fun i : Fin n ↦ x (Fin.castLE hnN i))
      (hx.comp (Fin.castLE_injective hnN))) r k := by
  rw [hasTightRTwins_standardize_iff]
  rintro ⟨s, hs, emb, hdisj, hsim, hunion⟩
  let emb' : Fin r → (Fin k ↪o Fin N) := fun a ↦ (emb a).trans (Fin.castLEOrderEmb hnN)
  refine hno ⟨s, hs.trans hnN, emb', ?_, fun a b ↦ hsim a b, ?_⟩
  · intro a b hab; rw [Set.disjoint_left]; rintro z ⟨i, rfl⟩ ⟨j, hj⟩
    exact Set.disjoint_left.mp (hdisj a b hab) ⟨i, rfl⟩ ⟨j, Fin.castLE_injective hnN hj⟩
  · ext z; simp only [Set.mem_iUnion, Set.mem_range, emb', RelEmbedding.coe_trans,
      Function.comp_apply, Fin.coe_castLEOrderEmb, shiftEmb_apply, Fin.ext_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, i, hzi⟩
      rw [Fin.val_castLE] at hzi
      rcases (hunion ▸ Set.mem_iUnion.mpr ⟨a, i, rfl⟩ :
        emb a i ∈ Set.range (shiftEmb s hs)) with ⟨t, ht⟩
      have ht' : s + (t : ℕ) = (emb a i : ℕ) := congrArg Fin.val ht
      exact ⟨⟨(t : ℕ), t.isLt⟩, by dsimp only; omega⟩
    · rintro ⟨t, htz⟩; have ht_lt : (t : ℕ) < r * k := t.isLt
      have hmem : (⟨(z : ℕ), by omega⟩ : Fin n) ∈ Set.range (shiftEmb s hs) :=
        ⟨t, Fin.ext (by simp [htz])⟩
      rcases Set.mem_iUnion.mp (hunion ▸ hmem) with ⟨a, i, hai⟩
      exact ⟨a, i, (Fin.val_castLE hnN _).trans (congrArg Fin.val hai)⟩

private lemma exists_unique_twin_of_mem_window {n s r k : ℕ} {hs : s + r * k ≤ n}
    {emb : Fin r → (Fin k ↪o Fin n)}
    (hdisj : ∀ a b : Fin r, a ≠ b → Disjoint (Set.range (emb a)) (Set.range (emb b)))
    (hunion : (⋃ a : Fin r, Set.range (emb a)) = Set.range (shiftEmb s hs))
    {x : ℕ} (hsx : s ≤ x) (hxk : x < s + r * k) :
    ∃! p : Fin r × Fin k, (emb p.1 p.2 : ℕ) = x := by
  have hmem : (⟨x, lt_of_lt_of_le hxk hs⟩ : Fin n) ∈ Set.range (shiftEmb s hs) :=
    ⟨⟨x - s, by omega⟩, Fin.ext (by simp [hsx])⟩
  rcases Set.mem_iUnion.mp (hunion ▸ hmem) with ⟨a, i, hai⟩
  refine ⟨⟨a, i⟩, congrArg Fin.val hai, ?_⟩; rintro ⟨b, j⟩ hbj
  have hbj' : emb b j = emb a i := Fin.ext (hbj.trans (congrArg Fin.val hai).symm)
  have hab : b = a := by
    by_contra hne; exact Set.disjoint_left.mp (hdisj b a hne) ⟨j, rfl⟩ ⟨i, hbj'.symm⟩
  subst hab; exact Prod.ext rfl ((emb b).injective hbj')

end Helpers

/-! ### 2. Symmetric Diminishing-Block Construction and Proposition `\ref{ttr2}` -/

section SymBlock

/-- Length of block `A_m` (`0 ≤ m ≤ 3 * r - 7`) in the construction $\pi'_r$:
`|A_0| = |A_1| = r - 1`, `|A_m| = r - m` for `1 ≤ m ≤ r - 1`, and `|A_m| = 1` for
`r - 1 ≤ m ≤ 3 * r - 7`. -/
def dimBlockLen (r m : ℕ) : ℕ :=
  if m = 0 then r - 1 else if m ≤ r - 1 then r - m else 1

/-- Starting offset `S_m = ∑_{j < m} |A_j|` of block `A_m` in the concatenation
`A_0 A_1 ... A_{3 * r - 7}`. -/
def dimBlockStart (r m : ℕ) : ℕ :=
  (Finset.range m).sum (dimBlockLen r)

/-- Half-length $H = \binom{r}{2} + 3r - 7$ of $\pi'_r$, equal to the sum of lengths of
`A_0, ..., A_{3 * r - 7}`. -/
def halfLen (r : ℕ) : ℕ :=
  dimBlockStart r (3 * r - 6)

/-- Unique block index `m < 3 * r - 6` containing offset `d < halfLen r`. -/
def blockOfOffset (r d : ℕ) : ℕ :=
  ((Finset.range (3 * r - 6)).filter fun m ↦ dimBlockStart r m ≤ d).max.unbotD 0

/-- Value at offset `d` (`0 ≤ d < halfLen r`) to the right of `0` in $\pi'_r$. -/
def rightHalfVal (r d : ℕ) : ℤ :=
  if (blockOfOffset r d + 1) % 2 = 0 then ((d + 1 : ℕ) : ℤ) else -((d + 1 : ℕ) : ℤ)

/-- The symmetric diminishing-block sequence $\pi'_r$ of length $2 H + 1 = r(r + 5) - 13$,
indexed from `0` with center `0` at index `H = halfLen r`. -/
def symBlockSeq (r t : ℕ) : ℤ :=
  let H := halfLen r
  if t = H then 0
  else if H < t then rightHalfVal r (t - H - 1)
  else -rightHalfVal r (H - 1 - t)

private lemma dimBlockStart_zero (r : ℕ) : dimBlockStart r 0 = 0 := by simp [dimBlockStart]

private lemma dimBlockStart_succ (r m : ℕ) :
    dimBlockStart r (m + 1) = dimBlockStart r m + dimBlockLen r m := Finset.sum_range_succ _ m

private lemma dimBlockLen_pos {r : ℕ} (hr : 3 ≤ r) (m : ℕ) : 1 ≤ dimBlockLen r m := by
  unfold dimBlockLen; split_ifs <;> omega

private lemma dimBlockStart_strictMono {r : ℕ} (hr : 3 ≤ r) : StrictMono (dimBlockStart r) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [dimBlockStart_succ]; have := dimBlockLen_pos hr m; omega

private lemma two_mul_dimBlockStart_le_r {r : ℕ} (hr : 3 ≤ r) :
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
      2 * dimBlockStart r m = 2 * (r - 1) + (m - 1) * (2 * r - m) := by
  intro m hm1 hmr
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; rw [dimBlockStart_succ, dimBlockStart_zero]; unfold dimBlockLen; simp
    · have hih := ih (Nat.pos_of_ne_zero hm0) (by omega)
      rw [dimBlockStart_succ]
      have hlen : dimBlockLen r m = r - m := by
        unfold dimBlockLen
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0), ite_eq_left_iff.mpr (fun h ↦ by omega)]
      rw [hlen]
      have hstep : (m - 1) * (2 * r - m) + 2 * (r - m) = m * (2 * r - (m + 1)) := by
        zify [show 1 ≤ m by omega, show m ≤ 2 * r by omega, show m ≤ r by omega,
          show m + 1 ≤ 2 * r by omega]; ring
      simp only [Nat.add_sub_cancel]; linarith [hih, hstep]

private lemma dimBlockStart_ge_r {r : ℕ} (hr : 3 ≤ r) :
    ∀ m : ℕ, r ≤ m → dimBlockStart r m = dimBlockStart r r + (m - r) := by
  intro m hrm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hmr : m = r - 1
    · subst hmr; rw [show r - 1 + 1 = r by omega, Nat.sub_self, add_zero]
    · rw [dimBlockStart_succ, ih (by omega)]
      have hlen : dimBlockLen r m = 1 := by
        unfold dimBlockLen
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
      rw [hlen]; omega

private lemma two_mul_halfLen_add_one {r : ℕ} (hr : 3 ≤ r) :
    2 * halfLen r + 1 = r * (r + 5) - 13 := by
  unfold halfLen
  have h1 := dimBlockStart_ge_r hr (3 * r - 6) (by omega)
  have h2 := two_mul_dimBlockStart_le_r hr r (by omega) le_rfl
  rw [h1]
  have hquad : 2 * (r - 1) + (r - 1) * (2 * r - r) + 2 * (3 * r - 6 - r) + 1 =
      r * (r + 5) - 13 := by
    zify [show 1 ≤ r by omega, show r ≤ 2 * r by omega, show 6 ≤ 3 * r by omega,
      show r ≤ 3 * r - 6 by omega, show 13 ≤ r * (r + 5) by nlinarith]; ring
  omega

private lemma halfLen_pos {r : ℕ} (hr : 3 ≤ r) : 1 ≤ halfLen r := by
  have := two_mul_halfLen_add_one hr
  have : 3 * 8 ≤ r * (r + 5) := Nat.mul_le_mul hr (by omega)
  omega

private lemma blockOfOffset_spec {r d : ℕ} (hr : 3 ≤ r) (hd : d < halfLen r) :
    blockOfOffset r d < 3 * r - 6 ∧
    dimBlockStart r (blockOfOffset r d) ≤ d ∧
    d < dimBlockStart r (blockOfOffset r d + 1) := by
  let S := (Finset.range (3 * r - 6)).filter fun m ↦ dimBlockStart r m ≤ d
  have h0_mem : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range, dimBlockStart_zero]; exact ⟨by omega, Nat.zero_le d⟩
  obtain ⟨m, hm_max⟩ := Finset.max_of_nonempty ⟨0, h0_mem⟩
  have hm_eq : blockOfOffset r d = m := by
    unfold blockOfOffset; change S.max.unbotD 0 = m; rw [hm_max, WithBot.unbotD_coe]
  rw [hm_eq]
  have hm_mem := Finset.mem_filter.mp (Finset.mem_of_max hm_max)
  have hm_lt : m < 3 * r - 6 := Finset.mem_range.mp hm_mem.1
  refine ⟨hm_lt, hm_mem.2, ?_⟩
  by_contra hle; have hle' : dimBlockStart r (m + 1) ≤ d := not_lt.mp hle
  by_cases hm1_lt : m + 1 < 3 * r - 6
  · have hle_max := Finset.le_max
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt, hle'⟩ : m + 1 ∈ S)
    rw [hm_max] at hle_max; have : m + 1 ≤ m := WithBot.coe_le_coe.mp hle_max; omega
  · have hm1_eq : m + 1 = 3 * r - 6 := by omega
    rw [hm1_eq] at hle'; change halfLen r ≤ d at hle'; omega

private lemma blockOfOffset_eq_of_bounds {r m d : ℕ} (hr : 3 ≤ r) (hm : m < 3 * r - 6)
    (hlo : dimBlockStart r m ≤ d) (hhi : d < dimBlockStart r (m + 1)) :
    blockOfOffset r d = m := by
  have hd : d < halfLen r :=
    lt_of_lt_of_le hhi ((dimBlockStart_strictMono hr).monotone (by omega : m + 1 ≤ 3 * r - 6))
  obtain ⟨hm'_lt, hlo', hhi'⟩ := blockOfOffset_spec hr hd
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (dimBlockStart_strictMono hr).monotone (by omega : blockOfOffset r d + 1 ≤ m); omega
  · have := (dimBlockStart_strictMono hr).monotone (by omega : m + 1 ≤ blockOfOffset r d); omega

private lemma rightHalfVal_abs (r d : ℕ) : |rightHalfVal r d| = ((d + 1 : ℕ) : ℤ) := by
  unfold rightHalfVal; split_ifs
  · exact abs_of_pos (by positivity)
  · rw [abs_neg]; exact abs_of_pos (by positivity)

private lemma rightHalfVal_ne_zero (r d : ℕ) : rightHalfVal r d ≠ 0 := by
  have h := rightHalfVal_abs r d; intro h0; rw [h0, abs_zero] at h; omega

private lemma symBlockSeq_center (r : ℕ) : symBlockSeq r (halfLen r) = 0 := by
  unfold symBlockSeq; simp

private lemma symBlockSeq_gt_center {r t : ℕ} (ht : halfLen r < t) :
    symBlockSeq r t = rightHalfVal r (t - halfLen r - 1) := by
  unfold symBlockSeq; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

private lemma symBlockSeq_lt_center {r t : ℕ} (ht : t < halfLen r) :
    symBlockSeq r t = -rightHalfVal r (halfLen r - 1 - t) := by
  unfold symBlockSeq; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma symBlockSeq_reflect {r t : ℕ} (ht : t ≤ 2 * halfLen r) :
    symBlockSeq r (2 * halfLen r - t) = -symBlockSeq r t := by
  set H := halfLen r
  rcases lt_trichotomy t H with hlt | rfl | hgt
  · rw [symBlockSeq_gt_center (by omega : H < 2 * H - t), symBlockSeq_lt_center hlt, neg_neg]
    congr 1; omega
  · rw [show 2 * H - H = H by omega, symBlockSeq_center, neg_zero]
  · rw [symBlockSeq_lt_center (by omega : 2 * H - t < H), symBlockSeq_gt_center hgt]
    congr 2; omega

private lemma symBlockSeq_injOn (r : ℕ) :
    Set.InjOn (symBlockSeq r) {t : ℕ | t ≤ 2 * halfLen r} := by
  intro t₁ ht₁ t₂ ht₂ heq; set H := halfLen r
  rcases lt_trichotomy t₁ H with h1 | rfl | h1 <;>
    rcases lt_trichotomy t₂ H with h2 | rfl | h2
  · rw [symBlockSeq_lt_center h1, symBlockSeq_lt_center h2, neg_inj] at heq
    have habs := congrArg abs heq; rw [rightHalfVal_abs, rightHalfVal_abs] at habs; omega
  · rw [symBlockSeq_lt_center h1, symBlockSeq_center] at heq
    exact absurd (neg_eq_zero.mp heq) (rightHalfVal_ne_zero r _)
  · rw [symBlockSeq_lt_center h1, symBlockSeq_gt_center h2] at heq
    have habs := congrArg abs heq; rw [abs_neg, rightHalfVal_abs, rightHalfVal_abs] at habs
    have hsum : H - 1 - t₁ = t₂ - H - 1 := by omega
    rw [hsum] at heq; exact absurd heq (neg_ne_self.mpr (rightHalfVal_ne_zero r _))
  · rw [symBlockSeq_center, symBlockSeq_lt_center h2] at heq
    exact absurd (neg_eq_zero.mp heq.symm) (rightHalfVal_ne_zero r _)
  · rfl
  · rw [symBlockSeq_center, symBlockSeq_gt_center h2] at heq
    exact absurd heq.symm (rightHalfVal_ne_zero r _)
  · rw [symBlockSeq_gt_center h1, symBlockSeq_lt_center h2] at heq
    have habs := congrArg abs heq; rw [abs_neg, rightHalfVal_abs, rightHalfVal_abs] at habs
    have hsum : t₁ - H - 1 = H - 1 - t₂ := by omega
    rw [hsum] at heq; exact absurd heq.symm (neg_ne_self.mpr (rightHalfVal_ne_zero r _))
  · rw [symBlockSeq_gt_center h1, symBlockSeq_center] at heq
    exact absurd heq (rightHalfVal_ne_zero r _)
  · rw [symBlockSeq_gt_center h1, symBlockSeq_gt_center h2] at heq
    have habs := congrArg abs heq; rw [rightHalfVal_abs, rightHalfVal_abs] at habs; omega

private lemma symBlockSeq_abs_le {r t : ℕ} (ht : t ≤ 2 * halfLen r) :
    |symBlockSeq r t| = if t = halfLen r then 0 else
      if halfLen r < t then ((t - halfLen r : ℕ) : ℤ) else ((halfLen r - t : ℕ) : ℤ) := by
  set H := halfLen r
  rcases lt_trichotomy t H with hlt | rfl | hgt
  · rw [symBlockSeq_lt_center hlt, abs_neg, rightHalfVal_abs,
      ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]; omega
  · rw [symBlockSeq_center, abs_zero]; simp
  · rw [symBlockSeq_gt_center hgt, rightHalfVal_abs,
      ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)]; omega

private lemma symBlockSeq_right_val_of_block {r m t : ℕ} (hr : 3 ≤ r) (hm : m < 3 * r - 6)
    (hlo : halfLen r + 1 + dimBlockStart r m ≤ t)
    (hhi : t < halfLen r + 1 + dimBlockStart r (m + 1)) :
    symBlockSeq r t =
      if (m + 1) % 2 = 0 then ((t - halfLen r : ℕ) : ℤ) else -((t - halfLen r : ℕ) : ℤ) := by
  have hbo := blockOfOffset_eq_of_bounds hr hm (d := t - halfLen r - 1) (by omega) (by omega)
  rw [symBlockSeq_gt_center (by omega)]; unfold rightHalfVal; rw [hbo]
  rw [show t - halfLen r - 1 + 1 = t - halfLen r by omega]

private lemma symBlockSeq_left_val_of_block {r m t : ℕ} (hr : 3 ≤ r) (hm : m < 3 * r - 6)
    (hhi : t < halfLen r - dimBlockStart r m)
    (hlo : halfLen r ≤ t + dimBlockStart r (m + 1)) :
    symBlockSeq r t =
      if (m + 1) % 2 = 0 then -((halfLen r - t : ℕ) : ℤ) else ((halfLen r - t : ℕ) : ℤ) := by
  have hbo := blockOfOffset_eq_of_bounds hr hm (d := halfLen r - 1 - t) (by omega) (by omega)
  rw [symBlockSeq_lt_center (by omega)]; unfold rightHalfVal; rw [hbo]
  rw [show halfLen r - 1 - t + 1 = halfLen r - t by omega]; split_ifs <;> simp

private lemma dimBlockStart_one (r : ℕ) : dimBlockStart r 1 = r - 1 := by
  rw [dimBlockStart_succ, dimBlockStart_zero]; unfold dimBlockLen; simp

private lemma dimBlockStart_two {r : ℕ} (hr : 3 ≤ r) : dimBlockStart r 2 = 2 * r - 2 := by
  rw [dimBlockStart_succ, dimBlockStart_one]; unfold dimBlockLen
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; omega

/-- Bundled partition of a right-half window `[s, s + 2 * r)` (`s + 2 * r - 1 ≥ halfLen r + 1`)
into `r` disjoint pairs `(x a, y a)` (`x a < y a`) of identical direction (`dir = 1` for
increasing, `dir = -1` for decreasing). -/
private structure RightWindowPairs (r s : ℕ) where
  hs : s + 2 * r ≤ 2 * halfLen r + 1
  hw : halfLen r + 1 ≤ s + 2 * r - 1
  x : Fin r → ℕ
  y : Fin r → ℕ
  hxy : ∀ a : Fin r, x a < y a
  hx_mem : ∀ a : Fin r, s ≤ x a ∧ x a ≤ s + 2 * r - 1
  hy_mem : ∀ a : Fin r, s ≤ y a ∧ y a ≤ s + 2 * r - 1
  hdisj : ∀ a b : Fin r, a ≠ b → x a ≠ x b ∧ x a ≠ y b ∧ y a ≠ x b ∧ y a ≠ y b
  hpartner : ∀ z : ℕ, s ≤ z → z ≤ s + 2 * r - 1 → ∃ a : Fin r, x a = z ∨ y a = z
  dir : ℤ
  hdir_ne : dir = 1 ∨ dir = -1
  hmon : ∀ a : Fin r, dir * symBlockSeq r (x a) < dir * symBlockSeq r (y a)

private lemma RightWindowPairs.left_abs_bound {r s : ℕ} (W : RightWindowPairs r s)
    {t : ℕ} (hst : s ≤ t) (htH : t < halfLen r) : |symBlockSeq r t| ≤ 2 * r - 2 := by
  have hw := W.hw; have hs := W.hs
  rw [symBlockSeq_abs_le (by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega)]; omega

private lemma RightWindowPairs.prefix_bound {r s j t : ℕ} (hr : 3 ≤ r)
    (W : RightWindowPairs r s) (hj : 2 ≤ j) (hst : s ≤ t) (htw : t ≤ s + 2 * r - 1)
    (htj : t < halfLen r + 1 + dimBlockStart r j) : |symBlockSeq r t| ≤ dimBlockStart r j := by
  have hw := W.hw; have hs := W.hs
  have hSj : 2 * r - 2 ≤ dimBlockStart r j := by
    have := (dimBlockStart_strictMono hr).monotone hj; rw [dimBlockStart_two hr] at this; exact this
  rcases lt_trichotomy t (halfLen r) with htH | rfl | htH
  · have := W.left_abs_bound hst htH; omega
  · rw [symBlockSeq_center, abs_zero]; omega
  · rw [symBlockSeq_abs_le (by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd htH h)]; omega

private lemma signed_gt_neg_of_abs_le {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) {v : ℤ} {M K : ℕ}
    (hv : |v| ≤ (M : ℤ)) (hMK : M < K) : -((K : ℕ) : ℤ) < sgn * v := by
  have := abs_le.mp hv; rcases hsgn with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> omega

private lemma signed_lt_pos_of_abs_le {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) {v : ℤ} {M K : ℕ}
    (hv : |v| ≤ (M : ℤ)) (hMK : M < K) : sgn * v < ((K : ℕ) : ℤ) := by
  have := abs_le.mp hv; rcases hsgn with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> omega

private lemma RightWindowPairs.not_second_of_prefix_lt {r s u : ℕ} (W : RightWindowPairs r s)
    {sgn : ℤ} (hdir : W.dir = sgn)
    (hlt : ∀ z : ℕ, s ≤ z → z < u → sgn * symBlockSeq r u < sgn * symBlockSeq r z)
    (a : Fin r) : W.y a ≠ u := by
  intro hy; have hmon := W.hmon a; rw [hdir, hy] at hmon
  have := hlt (W.x a) (W.hx_mem a).1 (hy ▸ W.hxy a); omega

private lemma RightWindowPairs.not_first_of_seg_gt {r s u B : ℕ} (W : RightWindowPairs r s)
    {sgn : ℤ} (hdir : W.dir = sgn)
    (hgt : ∀ z : ℕ, u < z → z < B → sgn * symBlockSeq r z < sgn * symBlockSeq r u)
    (a : Fin r) (hx : W.x a = u) : B ≤ W.y a := by
  by_contra hltB; have hmon := W.hmon a; rw [hdir, hx] at hmon
  have := hgt (W.y a) (hx ▸ W.hxy a) (not_le.mp hltB); omega

private lemma RightWindowPairs.dir_of_w_extreme {r s : ℕ} (hr : 3 ≤ r) (W : RightWindowPairs r s)
    {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hw_ext : ∀ t : ℕ, s ≤ t → t < s + 2 * r - 1 →
      sgn * symBlockSeq r t < sgn * symBlockSeq r (s + 2 * r - 1)) : W.dir = sgn := by
  obtain ⟨aw, hxw | hyw⟩ := W.hpartner (s + 2 * r - 1) (by omega) le_rfl
  · have := (W.hy_mem aw).2; have := W.hxy aw; omega
  · have hext := hw_ext (W.x aw) (W.hx_mem aw).1 (hyw ▸ W.hxy aw)
    rw [← hyw] at hext; have hmon := W.hmon aw
    rcases W.hdir_ne with hd | hd <;> rcases hsgn with hs | hs <;>
      simp [hd, hs] at hmon hext ⊢ <;> omega

private lemma symBlockSeq_no_twins_m0 {r s : ℕ} (hr : 3 ≤ r) (W : RightWindowPairs r s)
    (hw_le : s + 2 * r - 1 ≤ halfLen r + r - 1) : False := by
  let w := s + 2 * r - 1; have hw_ge : halfLen r + 1 ≤ w := W.hw
  have hS0 : dimBlockStart r 0 = 0 := dimBlockStart_zero r
  have hS1 : dimBlockStart r (0 + 1) = r - 1 := dimBlockStart_one r
  have hS2 : dimBlockStart r (1 + 1) = 2 * r - 2 := dimBlockStart_two hr
  have hs_val : symBlockSeq r s = -((halfLen r - s : ℕ) : ℤ) := by
    have hv := symBlockSeq_left_val_of_block hr (m := 1) (t := s) (by omega)
      (by rw [hS1]; omega) (by rw [hS2]; omega)
    norm_num at hv; exact hv
  have hseg_val : ∀ t : ℕ, halfLen r - (r - 1) ≤ t → t ≤ w →
      symBlockSeq r t = (halfLen r : ℤ) - (t : ℤ) := fun t ht1 ht2 ↦ by
    rcases lt_trichotomy t (halfLen r) with htH | rfl | htH
    · have hv := symBlockSeq_left_val_of_block hr (m := 0) (t := t) (by omega)
        (by rw [hS0]; omega) (by rw [hS1]; omega)
      norm_num at hv; omega
    · rw [symBlockSeq_center]; omega
    · have hv := symBlockSeq_right_val_of_block hr (m := 0) (t := t) (by omega)
        (by rw [hS0]; omega) (by rw [hS1]; omega)
      norm_num at hv; omega
  have hs_min : ∀ t : ℕ, s < t → t ≤ w → symBlockSeq r s < symBlockSeq r t := fun t hst htw ↦ by
    by_cases ht_Hr : t ≤ halfLen r - r
    · have hv := symBlockSeq_left_val_of_block hr (m := 1) (t := t) (by omega)
        (by rw [hS1]; omega) (by rw [hS2]; omega)
      norm_num at hv; omega
    · have hv := hseg_val t (by omega) htw; omega
  have hdir1 : W.dir = 1 := by
    obtain ⟨as, hxs | hys⟩ := W.hpartner s le_rfl (by omega)
    · have hlt : symBlockSeq r (W.x as) < symBlockSeq r (W.y as) := by
        rw [hxs]; exact hs_min (W.y as) (by have := W.hxy as; omega) (W.hy_mem as).2
      have hmon := W.hmon as; rcases W.hdir_ne with hd | hd <;> simp [hd] at hmon hlt ⊢; omega
    · have := (W.hx_mem as).1; have := W.hxy as; omega
  let f : Fin (r + 1) → Fin r := fun k ↦
    Classical.choose (W.hpartner (halfLen r - (r - 1) + k) (by omega) (by omega))
  have hf_inj : Function.Injective f := fun k₁ k₂ hfk ↦ by
    have hk1 := Classical.choose_spec (W.hpartner (halfLen r - (r - 1) + k₁) (by omega) (by omega))
    have hk2 := Classical.choose_spec (W.hpartner (halfLen r - (r - 1) + k₂) (by omega) (by omega))
    change W.x (f k₁) = halfLen r - (r - 1) + k₁ ∨ W.y (f k₁) = halfLen r - (r - 1) + k₁ at hk1
    change W.x (f k₂) = halfLen r - (r - 1) + k₂ ∨ W.y (f k₂) = halfLen r - (r - 1) + k₂ at hk2
    rw [hfk] at hk1; have hmon := W.hmon (f k₂); rw [hdir1, one_mul, one_mul] at hmon
    have hxy := W.hxy (f k₂); by_contra hne
    have hk_ne : (k₁ : ℕ) ≠ (k₂ : ℕ) := fun h ↦ hne (Fin.ext h)
    rcases hk1 with h1 | h1 <;> rcases hk2 with h2 | h2
    · omega
    · have := hseg_val (W.x (f k₂)) (by omega) (by omega)
      have := hseg_val (W.y (f k₂)) (by omega) (by omega); omega
    · have := hseg_val (W.x (f k₂)) (by omega) (by omega)
      have := hseg_val (W.y (f k₂)) (by omega) (by omega); omega
    · omega
  have hcard := Fintype.card_le_of_injective f hf_inj; simp only [Fintype.card_fin] at hcard; omega

private lemma symBlockSeq_no_twins_m1 {r s : ℕ} (hr : 3 ≤ r) (W : RightWindowPairs r s)
    (hw_lo : halfLen r + r ≤ s + 2 * r - 1)
    (hw_hi : s + 2 * r - 1 ≤ halfLen r + 2 * r - 2) : False := by
  obtain ⟨w, hw_def⟩ : ∃ w, s + 2 * r - 1 = w := ⟨_, rfl⟩
  rw [hw_def] at hw_lo hw_hi
  have hS0 : dimBlockStart r 0 = 0 := dimBlockStart_zero r
  have hS1 : dimBlockStart r (0 + 1) = r - 1 := dimBlockStart_one r
  have hS2 : dimBlockStart r (1 + 1) = 2 * r - 2 := dimBlockStart_two hr
  have hw_val : symBlockSeq r w = ((w - halfLen r : ℕ) : ℤ) := by
    have hv := symBlockSeq_right_val_of_block hr (m := 1) (t := w) (by omega)
      (by rw [hS1]; omega) (by rw [hS2]; omega)
    norm_num at hv; exact hv
  have hdir1 : W.dir = 1 := by
    refine W.dir_of_w_extreme hr (Or.inl rfl) fun t hst htw ↦ ?_
    rw [hw_def] at htw ⊢; simp only [one_mul]
    rcases lt_trichotomy t (halfLen r) with htH | rfl | htH
    · have habs : |symBlockSeq r t| = ((halfLen r - t : ℕ) : ℤ) := by
        rw [symBlockSeq_abs_le (by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have := abs_le.mp (le_of_eq habs); rw [hw_val]; omega
    · rw [symBlockSeq_center, hw_val]; omega
    · have := rightHalfVal_abs r (t - halfLen r - 1)
      have := le_abs_self (rightHalfVal r (t - halfLen r - 1))
      rw [symBlockSeq_gt_center htH, hw_val]; omega
  have hnonpos_val : ∀ t : ℕ, halfLen r ≤ t → t ≤ halfLen r + r - 1 →
      symBlockSeq r t = (halfLen r : ℤ) - (t : ℤ) := fun t hHt htr ↦ by
    rcases eq_or_lt_of_le hHt with rfl | htH
    · rw [symBlockSeq_center]; omega
    · have hv := symBlockSeq_right_val_of_block hr (m := 0) (t := t) (by omega)
        (by rw [hS0]; omega) (by rw [hS1]; omega)
      norm_num at hv; omega
  have hleft_pos : ∀ t : ℕ, s ≤ t → t < halfLen r → 0 < symBlockSeq r t := fun t hst htH ↦ by
    have hv := symBlockSeq_left_val_of_block hr (m := 0) (t := t) (by omega)
      (by rw [hS0]; omega) (by rw [hS1]; omega)
    norm_num at hv; omega
  let g : Fin r → Fin r := fun k ↦
    Classical.choose (W.hpartner (halfLen r + k) (by omega) (by omega))
  have hg_prop : ∀ k : Fin r, W.x (g k) = halfLen r + k ∧ halfLen r + r ≤ W.y (g k) := fun k ↦ by
    have hk := Classical.choose_spec (W.hpartner (halfLen r + k) (by omega) (by omega))
    change W.x (g k) = halfLen r + k ∨ W.y (g k) = halfLen r + k at hk
    have hmon := W.hmon (g k); rw [hdir1, one_mul, one_mul] at hmon; have hxy := W.hxy (g k)
    rcases hk with hxa | hya
    · refine ⟨hxa, ?_⟩; by_contra hlt_Hr
      have := hnonpos_val (W.x (g k)) (by omega) (by omega)
      have := hnonpos_val (W.y (g k)) (by omega) (by omega); omega
    · exfalso; have := hnonpos_val (W.y (g k)) (by omega) (by omega)
      by_cases hxH : W.x (g k) < halfLen r
      · have := hleft_pos (W.x (g k)) (W.hx_mem (g k)).1 hxH; omega
      · have := hnonpos_val (W.x (g k)) (by omega) (by omega); omega
  have hg_inj : Function.Injective g := fun k₁ k₂ heq ↦ by
    have h1 := (hg_prop k₁).1; have h2 := (hg_prop k₂).1; rw [heq] at h1; exact Fin.ext (by omega)
  let f_A1 : Fin r → Fin (w + 1 - (halfLen r + r)) := fun k ↦
    ⟨W.y (g k) - (halfLen r + r), by have := (W.hy_mem (g k)).2; have := (hg_prop k).2; omega⟩
  have hf_inj : Function.Injective f_A1 := fun k₁ k₂ heq ↦ by
    have hval := congrArg Fin.val heq; dsimp only [f_A1] at hval
    have h1 := (hg_prop k₁).2; have h2 := (hg_prop k₂).2
    by_contra hne; exact (W.hdisj _ _ (fun h ↦ hne (hg_inj h))).2.2.2 (by omega)
  have hcard := Fintype.card_le_of_injective f_A1 hf_inj
  simp only [Fintype.card_fin] at hcard; omega

private lemma symBlockSeq_no_twins_mid {r s m : ℕ} (hr : 3 ≤ r) (W : RightWindowPairs r s)
    (hm2 : 2 ≤ m) (hmr : m ≤ r - 1)
    (hw_lo : halfLen r + 1 + dimBlockStart r m ≤ s + 2 * r - 1)
    (hw_hi : s + 2 * r - 1 < halfLen r + 1 + dimBlockStart r (m + 1)) : False := by
  let w := s + 2 * r - 1; have hm_lt : m < 3 * r - 6 := by omega
  have hlen_m : dimBlockLen r m = r - m := by
    unfold dimBlockLen; rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
  have hlen_m1 : dimBlockLen r (m - 1) = r - (m - 1) := by
    unfold dimBlockLen; rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
  have hm1_plus : m - 1 + 1 = m := by omega
  have hSm1_prev : dimBlockStart r (m - 1 + 1) = dimBlockStart r m := by rw [hm1_plus]
  have hSm_eq : dimBlockStart r m = dimBlockStart r (m - 1) + (r - (m - 1)) := by
    rw [← hSm1_prev, dimBlockStart_succ, hlen_m1]
  have hSm1_eq : dimBlockStart r (m + 1) = dimBlockStart r m + (r - m) := by
    rw [dimBlockStart_succ, hlen_m]
  have hSm_ge_2r : 2 * r - 2 ≤ dimBlockStart r m := by
    have := (dimBlockStart_strictMono hr).monotone hm2; rwa [dimBlockStart_two hr] at this
  have hs_ge_H : halfLen r ≤ s := by omega
  let sgn : ℤ := if (m + 1) % 2 = 0 then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
  have hval_m : ∀ t : ℕ, halfLen r + 1 + dimBlockStart r m ≤ t →
      t < halfLen r + 1 + dimBlockStart r (m + 1) →
      sgn * symBlockSeq r t = ((t - halfLen r : ℕ) : ℤ) := fun t hlo hhi ↦ by
    rw [symBlockSeq_right_val_of_block hr hm_lt hlo hhi]; dsimp only [sgn]; split_ifs <;> ring
  have hval_m1 : ∀ t : ℕ, halfLen r + 1 + dimBlockStart r (m - 1) ≤ t →
      t < halfLen r + 1 + dimBlockStart r m →
      sgn * symBlockSeq r t = -((t - halfLen r : ℕ) : ℤ) := fun t hlo hhi ↦ by
    have hhi' : t < halfLen r + 1 + dimBlockStart r (m - 1 + 1) := by rw [hSm1_prev]; exact hhi
    rw [symBlockSeq_right_val_of_block hr (m := m - 1) (by omega) hlo hhi', hm1_plus]
    dsimp only [sgn]; split_ifs <;> omega
  have hdir_eq : W.dir = sgn := by
    refine W.dir_of_w_extreme hr hsgn fun t hst htw ↦ ?_
    rw [hval_m w hw_lo hw_hi]
    by_cases ht_Sm : t < halfLen r + 1 + dimBlockStart r m
    · exact signed_lt_pos_of_abs_le hsgn (W.prefix_bound hr hm2 hst (by omega) ht_Sm) (by omega)
    · rw [hval_m t (by omega) (by omega)]; omega
  let g : Fin (r - (m - 1)) → Fin r := fun k ↦
    Classical.choose (W.hpartner (halfLen r + 1 + dimBlockStart r (m - 1) + k)
      (by omega) (by omega))
  have hg_prop : ∀ k : Fin (r - (m - 1)),
      W.x (g k) = halfLen r + 1 + dimBlockStart r (m - 1) + k ∧
      halfLen r + 1 + dimBlockStart r m ≤ W.y (g k) := fun k ↦ by
    let uk := halfLen r + 1 + dimBlockStart r (m - 1) + k
    have hk := Classical.choose_spec (W.hpartner uk (by omega) (by omega))
    change W.x (g k) = uk ∨ W.y (g k) = uk at hk
    have hv_uk := hval_m1 uk (by omega) (by omega)
    have hnot_y : W.y (g k) ≠ uk :=
      W.not_second_of_prefix_lt hdir_eq (fun z hsz hzu ↦ by
        rw [hv_uk]
        by_cases hz_Sm1 : z < halfLen r + 1 + dimBlockStart r (m - 1)
        · have hs := W.hs
          have habs : |symBlockSeq r z| ≤ dimBlockStart r (m - 1) := by
            rw [symBlockSeq_abs_le (by dsimp only [uk] at hzu; omega)]
            split_ifs <;> dsimp only [uk] at hzu <;> omega
          exact signed_gt_neg_of_abs_le hsgn habs (by dsimp only [uk]; omega)
        · rw [hval_m1 z (by omega) (by omega)]; omega) (g k)
    have hxa : W.x (g k) = uk := hk.resolve_right hnot_y
    refine ⟨hxa, W.not_first_of_seg_gt hdir_eq (fun z huz hzSm ↦ ?_) (g k) hxa⟩
    rw [hv_uk, hval_m1 z (by omega) hzSm]; omega
  have hg_inj : Function.Injective g := fun k₁ k₂ heq ↦ by
    have h1 := (hg_prop k₁).1; have h2 := (hg_prop k₂).1; rw [heq] at h1; exact Fin.ext (by omega)
  let f_Am : Fin (r - (m - 1)) → Fin (w + 1 - (halfLen r + 1 + dimBlockStart r m)) := fun k ↦
    ⟨W.y (g k) - (halfLen r + 1 + dimBlockStart r m), by
      have := (W.hy_mem (g k)).2; have := (hg_prop k).2; omega⟩
  have hf_inj : Function.Injective f_Am := fun k₁ k₂ heq ↦ by
    have hval := congrArg Fin.val heq; dsimp only [f_Am] at hval
    have h1 := (hg_prop k₁).2; have h2 := (hg_prop k₂).2
    by_contra hne; exact (W.hdisj _ _ (fun h ↦ hne (hg_inj h))).2.2.2 (by omega)
  have hcard := Fintype.card_le_of_injective f_Am hf_inj
  simp only [Fintype.card_fin] at hcard; omega

private lemma symBlockSeq_zig_tail_closed {r s m B0 : ℕ} (hr : 3 ≤ r) (W : RightWindowPairs r s)
    (hmr : r ≤ m)
    (hB0_ge : ∀ j : ℕ, r - 1 ≤ j → halfLen r + 1 + dimBlockStart r j = B0 + 5 + (j - (r - 1)))
    (hw_eq : s + 2 * r - 1 = B0 + 5 + (m - (r - 1)))
    (hs_le_B0 : s ≤ B0) {sgn_m : ℤ} (hsgn_m : sgn_m = 1 ∨ sgn_m = -1)
    (hdir_eq : W.dir = sgn_m)
    (hval_opp_par : ∀ (j t : ℕ), j ≤ m → (m - j) % 2 = 1 →
      halfLen r + 1 + dimBlockStart r j ≤ t → t < halfLen r + 1 + dimBlockStart r (j + 1) →
      sgn_m * symBlockSeq r t = -((t - halfLen r : ℕ) : ℤ)) :
    ∀ d : ℕ, d ≤ m - (r - 1) → d % 2 = 0 →
      ∀ a : Fin r, (B0 + 5 + (m - (r - 1) + 1 - d) ≤ W.x a ↔
        B0 + 5 + (m - (r - 1) + 1 - d) ≤ W.y a) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd_le hd_even a
    by_cases hd0 : d = 0
    · subst hd0; have := (W.hx_mem a).2; have := (W.hy_mem a).2; omega
    · have hih := ih (d - 2) (by omega) (by omega) (by omega)
      obtain ⟨t1, ht1_def⟩ : ∃ t1, B0 + 5 + (m - (r - 1) + 1 - d) = t1 := ⟨_, rfl⟩
      have ht2_succ : t1 + 2 = B0 + 5 + (m - (r - 1) + 1 - (d - 2)) := by omega
      have hj1_pos : halfLen r + 1 + dimBlockStart r (m + 1 - d) = t1 := by
        rw [hB0_ge (m + 1 - d) (by omega)]; omega
      have hj2_pos : halfLen r + 1 + dimBlockStart r (m + 1 - d + 1) = t1 + 1 := by
        rw [hB0_ge (m + 1 - d + 1) (by omega)]; omega
      have hvt1 : sgn_m * symBlockSeq r t1 = -((t1 - halfLen r : ℕ) : ℤ) :=
        hval_opp_par (m + 1 - d) t1 (by omega) (by omega) (by omega) (by omega)
      have hnot_y_t1 : ∀ b : Fin r, W.y b ≠ t1 :=
        W.not_second_of_prefix_lt hdir_eq fun z hsz hzt1 ↦ by
          rw [hvt1]; exact signed_gt_neg_of_abs_le hsgn_m
            (W.prefix_bound hr (j := m + 1 - d) (by omega) hsz (by omega) (by omega)) (by omega)
      obtain ⟨a1, hx1 | hy1⟩ := W.hpartner t1 (by omega) (by omega)
      · have hy1_ge : t1 + 1 ≤ W.y a1 := by have := W.hxy a1; omega
        have hy1_lt : W.y a1 < t1 + 2 := by
          by_contra hge; have := (hih a1).mpr (ht2_succ ▸ not_lt.mp hge); omega
        have hy1_eq : W.y a1 = t1 + 1 := by omega
        by_cases ha : a = a1
        · subst ha; omega
        · have hd_pairs := W.hdisj a a1 ha; have hih_a := hih a
          have hx_ne : W.x a ≠ t1 + 1 := fun hxt ↦ by
            have hy_ge' : B0 + 5 + (m - (r - 1) + 1 - (d - 2)) ≤ W.y a := by
              have := W.hxy a; omega
            have := hih_a.mpr hy_ge'; omega
          have hy_ne1 : W.y a ≠ t1 + 1 := hy1_eq ▸ hd_pairs.2.2.2
          have hy_ne0 : W.y a ≠ t1 := hnot_y_t1 a; omega
      · exact absurd hy1 (hnot_y_t1 a1)

private lemma symBlockSeq_no_twins_zig {r s m : ℕ} (hr : 3 ≤ r) (W : RightWindowPairs r s)
    (hmr : r ≤ m) (hm_lt : m < 3 * r - 6)
    (hw_lo : halfLen r + 1 + dimBlockStart r m ≤ s + 2 * r - 1)
    (hw_hi : s + 2 * r - 1 < halfLen r + 1 + dimBlockStart r (m + 1)) : False := by
  have hr4 : 4 ≤ r := by omega
  have hlen_single : ∀ j : ℕ, r - 1 ≤ j → dimBlockLen r j = 1 := fun j hj ↦ by
    unfold dimBlockLen
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hlen_r2 : dimBlockLen r (r - 2) = 2 := by
    unfold dimBlockLen; rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ by omega)]; omega
  have hlen_r3 : dimBlockLen r (r - 3) = 3 := by
    unfold dimBlockLen; rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ by omega)]; omega
  have hstart_ge_r1 : ∀ j : ℕ, r - 1 ≤ j →
      dimBlockStart r j = dimBlockStart r (r - 1) + (j - (r - 1)) := fun j hj ↦ by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj_eq : j = r - 2
      · rw [show j + 1 = r - 1 by omega]; omega
      · rw [dimBlockStart_succ, ih (by omega), hlen_single j (by omega)]; omega
  have hSr1_eq : dimBlockStart r (r - 1) = dimBlockStart r (r - 2) + 2 := by
    rw [show r - 1 = (r - 2) + 1 by omega, dimBlockStart_succ, hlen_r2]
  have hSr2_eq : dimBlockStart r (r - 2) = dimBlockStart r (r - 3) + 3 := by
    rw [show r - 2 = (r - 3) + 1 by omega, dimBlockStart_succ, hlen_r3]
  obtain ⟨B0, hB0_def⟩ : ∃ B0, halfLen r + 1 + dimBlockStart r (r - 3) = B0 := ⟨_, rfl⟩
  have hB0_r2 : halfLen r + 1 + dimBlockStart r (r - 2) = B0 + 3 := by omega
  have hB0_r1 : halfLen r + 1 + dimBlockStart r (r - 1) = B0 + 5 := by omega
  have hB0_ge : ∀ j : ℕ, r - 1 ≤ j →
      halfLen r + 1 + dimBlockStart r j = B0 + 5 + (j - (r - 1)) := fun j hj ↦ by
    have := hstart_ge_r1 j hj; omega
  have hw_eq : s + 2 * r - 1 = B0 + 5 + (m - (r - 1)) := by
    have := hB0_ge m (by omega); have := hB0_ge (m + 1) (by omega); omega
  have hs_le_B0 : s ≤ B0 := by omega
  have hB0_ge_Hr : halfLen r + r ≤ B0 := by
    have := (dimBlockStart_strictMono hr).monotone (show 1 ≤ r - 3 by omega)
    rw [dimBlockStart_one] at this; omega
  let sgn_of : ℕ → ℤ := fun j ↦ if (j + 1) % 2 = 0 then 1 else -1
  have hsgn_of_spec : ∀ j : ℕ, sgn_of j = 1 ∨ sgn_of j = -1 := fun j ↦ by
    dsimp only [sgn_of]; split_ifs <;> simp
  have hval_sgn : ∀ (j t : ℕ), j ≤ m →
      halfLen r + 1 + dimBlockStart r j ≤ t → t < halfLen r + 1 + dimBlockStart r (j + 1) →
      sgn_of j * symBlockSeq r t = ((t - halfLen r : ℕ) : ℤ) := fun j t hjm hlo hhi ↦ by
    rw [symBlockSeq_right_val_of_block hr (by omega) hlo hhi]
    dsimp only [sgn_of]; split_ifs <;> ring
  have hw_is_Sm : s + 2 * r - 1 = halfLen r + 1 + dimBlockStart r m := by
    have := hB0_ge m (by omega); omega
  have hdir_eq : W.dir = sgn_of m := by
    refine W.dir_of_w_extreme hr (hsgn_of_spec m) fun t hst htw ↦ ?_
    rw [hval_sgn m (s + 2 * r - 1) le_rfl hw_lo hw_hi]
    have hlt_K : dimBlockStart r m < s + 2 * r - 1 - halfLen r := by omega
    exact signed_lt_pos_of_abs_le (hsgn_of_spec m)
      (W.prefix_bound hr (by omega) hst (by omega) (hw_is_Sm ▸ htw)) hlt_K
  have hval_opp_par : ∀ (j t : ℕ), j ≤ m → (m - j) % 2 = 1 →
      halfLen r + 1 + dimBlockStart r j ≤ t → t < halfLen r + 1 + dimBlockStart r (j + 1) →
      sgn_of m * symBlockSeq r t = -((t - halfLen r : ℕ) : ℤ) := fun j t hjm hpar hlo hhi ↦ by
    have hs_eq : sgn_of m = -sgn_of j := by dsimp only [sgn_of]; split_ifs <;> omega
    rw [hs_eq, neg_mul, hval_sgn j t hjm hlo hhi]
  have hzig_pairs := symBlockSeq_zig_tail_closed hr W hmr hB0_ge hw_eq hs_le_B0
    (hsgn_of_spec m) hdir_eq hval_opp_par
  have hS_r3 : dimBlockStart r (r - 3 + 1) = dimBlockStart r (r - 2) := by congr 1; omega
  have hS_r2 : dimBlockStart r (r - 2 + 1) = dimBlockStart r (r - 1) := by congr 1; omega
  have hS_r1 : dimBlockStart r (r - 1 + 1) = dimBlockStart r r := by congr 1; omega
  rcases Nat.mod_two_eq_zero_or_one (m - (r - 1)) with hN_even | hN_odd
  · have hclosed := hzig_pairs (m - (r - 1)) le_rfl hN_even
    rw [show m - (r - 1) + 1 - (m - (r - 1)) = 1 by omega] at hclosed
    have hnot_y_r2 : ∀ u, B0 + 3 ≤ u → u ≤ B0 + 4 → ∀ a : Fin r, W.y a ≠ u := fun u hu1 hu2 ↦
      W.not_second_of_prefix_lt hdir_eq fun z hsz hzu ↦ by
        rw [hval_opp_par (r - 2) u (by omega) (by omega) (by omega) (by rw [hS_r2]; omega)]
        by_cases hz_lt : z < B0 + 3
        · have hb := W.prefix_bound hr (j := r - 2) (by omega) hsz (by omega)
            (by rw [hB0_r2]; omega)
          exact signed_gt_neg_of_abs_le (hsgn_of_spec m) hb (by omega)
        · rw [hval_opp_par (r - 2) z (by omega) (by omega) (by omega) (by rw [hS_r2]; omega)]; omega
    obtain ⟨a3, hx3 | hy3⟩ := W.hpartner (B0 + 3) (by omega) (by omega)
    · obtain ⟨a4, hx4 | hy4⟩ := W.hpartner (B0 + 4) (by omega) (by omega)
      · have hy3_lt : W.y a3 < B0 + 6 := by
          by_contra hge; have := (hclosed a3).mpr (by omega); omega
        have hy4_lt : W.y a4 < B0 + 6 := by
          by_contra hge; have := (hclosed a4).mpr (by omega); omega
        have := W.hxy a3; have := W.hxy a4
        have ha34 : a3 ≠ a4 := fun h ↦ by subst h; omega
        have hd := W.hdisj a3 a4 ha34; omega
      · exact absurd hy4 (hnot_y_r2 (B0 + 4) (by omega) le_rfl a4)
    · exact absurd hy3 (hnot_y_r2 (B0 + 3) le_rfl (by omega) a3)
  · have hclosed := hzig_pairs (m - (r - 1) - 1) (by omega) (by omega)
    rw [show m - (r - 1) + 1 - (m - (r - 1) - 1) = 2 by omega] at hclosed
    have hnot_y_5 : ∀ a : Fin r, W.y a ≠ B0 + 5 :=
      W.not_second_of_prefix_lt hdir_eq fun z hsz hzu ↦ by
        rw [hval_opp_par (r - 1) (B0 + 5) (by omega) (by omega)
          (by omega) (by rw [hS_r1, hB0_ge r (by omega)]; omega)]
        have hb := W.prefix_bound hr (j := r - 1) (by omega) hsz (by omega) (by rw [hB0_r1]; omega)
        exact signed_gt_neg_of_abs_le (hsgn_of_spec m) hb (by omega)
    obtain ⟨a5, hx5 | hy5⟩ := W.hpartner (B0 + 5) (by omega) (by omega)
    · have hy5_lt : W.y a5 < B0 + 7 := by
        by_contra hge; have := (hclosed a5).mpr (by omega); omega
      have hy5_eq : W.y a5 = B0 + 6 := by have := W.hxy a5; omega
      have hclosed5 : ∀ a : Fin r, B0 + 5 ≤ W.x a ↔ B0 + 5 ≤ W.y a := fun a ↦ by
        by_cases ha : a = a5
        · subst ha; omega
        · have hd := W.hdisj a a5 ha; have hc := hclosed a; have hny := hnot_y_5 a; omega
      have hnot_y_r3 : ∀ u, B0 ≤ u → u ≤ B0 + 2 → ∀ a : Fin r, W.y a ≠ u := fun u hu1 hu2 ↦
        W.not_second_of_prefix_lt hdir_eq fun z hsz hzu ↦ by
          rw [hval_opp_par (r - 3) u (by omega) (by omega) (by omega) (by rw [hS_r3]; omega)]
          by_cases hz_lt : z < B0
          · have hhalf : halfLen r < z := by
              rcases (show r = 4 ∨ r = 5 ∨ 6 ≤ r by omega) with rfl | rfl | hr6
              · have h1 : dimBlockStart 4 1 = 3 := dimBlockStart_one 4
                omega
              · have h2 : dimBlockStart 5 2 = 8 := dimBlockStart_two (by decide)
                omega
              · have hge := (dimBlockStart_strictMono hr).monotone (show 3 ≤ r - 3 by omega)
                have h3 : dimBlockStart r 3 = 3 * r - 4 := by
                  rw [show (3 : ℕ) = 2 + 1 by rfl, dimBlockStart_succ, dimBlockStart_two hr]
                  unfold dimBlockLen
                  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; omega
                rw [h3] at hge
                have hB0_3 : halfLen r + 3 * r ≤ B0 + 3 := by omega
                have hw_3 : halfLen r + 3 * r + 2 ≤ s + 2 * r - 1 := by omega
                omega
            have hw := W.hw; have hs := W.hs
            have habs : |symBlockSeq r z| ≤ dimBlockStart r (r - 3) := by
              rw [symBlockSeq_abs_le (by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
                ite_eq_left_iff.mpr (fun h ↦ absurd hhalf h)]; omega
            exact signed_gt_neg_of_abs_le (hsgn_of_spec m) habs (by omega)
          · rw [hval_opp_par (r - 3) z (by omega) (by omega) (by omega) (by rw [hS_r3]; omega)]
            omega
      have hbox : ∀ (k : ℕ), k < 3 → ∃ a : Fin r,
          W.x a = B0 + k ∧ B0 + 1 ≤ W.y a ∧ W.y a ≤ B0 + 4 := fun k hk ↦ by
        obtain ⟨a, hxa | hya⟩ := W.hpartner (B0 + k) (by omega) (by omega)
        · have hy_lt : W.y a < B0 + 5 := by
            by_contra hge; have := (hclosed5 a).mpr (by omega); omega
          have := W.hxy a; exact ⟨a, hxa, by omega, by omega⟩
        · exact absurd hya (hnot_y_r3 (B0 + k) (by omega) (by omega) a)
      obtain ⟨q0, hxq0, hyq0_lo, hyq0_hi⟩ := hbox 0 (by omega)
      obtain ⟨q1, hxq1, hyq1_lo, hyq1_hi⟩ := hbox 1 (by omega)
      obtain ⟨q2, hxq2, hyq2_lo, hyq2_hi⟩ := hbox 2 (by omega)
      have hq01 : q0 ≠ q1 := fun h ↦ by subst h; omega
      have hq02 : q0 ≠ q2 := fun h ↦ by subst h; omega
      have hq12 : q1 ≠ q2 := fun h ↦ by subst h; omega
      have := W.hxy q0; have := W.hxy q1; have := W.hxy q2
      have := W.hdisj q0 q1 hq01; have := W.hdisj q0 q2 hq02; have := W.hdisj q1 q2 hq12; omega
    · exact absurd hy5 (hnot_y_5 a5)

private lemma symBlockSeq_no_tightRTwins {r : ℕ} (hr : 3 ≤ r) :
    ¬ HasTightRTwins (fun i : Fin (2 * halfLen r + 1) ↦ symBlockSeq r i) r 2 := by
  have hH_pos := halfLen_pos hr; have hlen_eq := two_mul_halfLen_add_one hr
  have hquad : 2 * r + 13 ≤ r * (r + 5) := by nlinarith
  have h2H_ge : 2 * r ≤ 2 * halfLen r + 1 := by omega
  rintro ⟨s₀, hs₀, emb₀, hdisj₀, hsim₀, hunion₀⟩
  have hex_right : ∃ (s : ℕ) (hs : s + r * 2 ≤ 2 * halfLen r + 1)
      (emb : Fin r → (Fin 2 ↪o Fin (2 * halfLen r + 1))),
      halfLen r + 1 ≤ s + 2 * r - 1 ∧
      (∀ a b : Fin r, a ≠ b → Disjoint (Set.range (emb a)) (Set.range (emb b))) ∧
      (∀ a b : Fin r, Similar ((fun i : Fin (2 * halfLen r + 1) ↦ symBlockSeq r i) ∘ emb a)
        ((fun i : Fin (2 * halfLen r + 1) ↦ symBlockSeq r i) ∘ emb b)) ∧
      (⋃ a : Fin r, Set.range (emb a)) = Set.range (shiftEmb s hs) := by
    by_cases hw_ge : halfLen r + 1 ≤ s₀ + 2 * r - 1
    · exact ⟨s₀, hs₀, emb₀, hw_ge, hdisj₀, hsim₀, hunion₀⟩
    · obtain ⟨s₁, hs₁_def⟩ : ∃ s₁, 2 * halfLen r + 1 - (s₀ + r * 2) = s₁ := ⟨_, rfl⟩
      let emb₁ : Fin r → (Fin 2 ↪o Fin (2 * halfLen r + 1)) := fun a ↦
        OrderEmbedding.ofStrictMono
          (fun i ↦ ⟨2 * halfLen r - (emb₀ a (Fin.rev i) : ℕ), by omega⟩)
          (fun i j hij ↦ Fin.mk_lt_mk.mpr (by
            have := Nat.le_of_lt_succ (emb₀ a (Fin.rev i)).isLt
            have := Nat.le_of_lt_succ (emb₀ a (Fin.rev j)).isLt
            have := (emb₀ a).lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hij); omega))
      have hemb₁_val : ∀ (a : Fin r) (i : Fin 2),
          (emb₁ a i : ℕ) = 2 * halfLen r - (emb₀ a (Fin.rev i) : ℕ) := fun _ _ ↦ rfl
      refine ⟨s₁, by omega, emb₁, by omega, ?_, ?_, ?_⟩
      · intro a b hab; rw [Set.disjoint_left]; rintro z ⟨i, rfl⟩ ⟨j, hj⟩
        have := Nat.le_of_lt_succ (emb₀ a (Fin.rev i)).isLt
        have := Nat.le_of_lt_succ (emb₀ b (Fin.rev j)).isLt
        have hval : emb₀ b (Fin.rev j) = emb₀ a (Fin.rev i) := by
          have := congrArg Fin.val hj; rw [hemb₁_val, hemb₁_val] at this; exact Fin.ext (by omega)
        exact Set.disjoint_left.mp (hdisj₀ a b hab) ⟨Fin.rev i, rfl⟩ ⟨Fin.rev j, hval⟩
      · intro a b i j; dsimp only [Function.comp_apply]
        rw [hemb₁_val, hemb₁_val, hemb₁_val, hemb₁_val,
          symBlockSeq_reflect (Nat.le_of_lt_succ (emb₀ a (Fin.rev i)).isLt),
          symBlockSeq_reflect (Nat.le_of_lt_succ (emb₀ a (Fin.rev j)).isLt),
          symBlockSeq_reflect (Nat.le_of_lt_succ (emb₀ b (Fin.rev i)).isLt),
          symBlockSeq_reflect (Nat.le_of_lt_succ (emb₀ b (Fin.rev j)).isLt),
          neg_lt_neg_iff, neg_lt_neg_iff]
        exact hsim₀ a b (Fin.rev j) (Fin.rev i)
      · ext z; simp only [Set.mem_iUnion, Set.mem_range, shiftEmb_apply, Fin.ext_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨a, i, hzi⟩; rw [hemb₁_val] at hzi
          rcases (hunion₀ ▸ Set.mem_iUnion.mpr ⟨a, Fin.rev i, rfl⟩ :
            emb₀ a (Fin.rev i) ∈ Set.range (shiftEmb s₀ hs₀)) with ⟨t, ht⟩
          have ht' : s₀ + (t : ℕ) = (emb₀ a (Fin.rev i) : ℕ) := congrArg Fin.val ht
          have ht_lt : (t : ℕ) < r * 2 := t.isLt
          refine ⟨⟨r * 2 - 1 - (t : ℕ), by omega⟩, ?_⟩; dsimp only; omega
        · rintro ⟨t, htz⟩; have ht_lt : (t : ℕ) < r * 2 := t.isLt
          have hmem : (⟨2 * halfLen r - (z : ℕ), by omega⟩ : Fin (2 * halfLen r + 1)) ∈
              Set.range (shiftEmb s₀ hs₀) :=
            ⟨⟨r * 2 - 1 - (t : ℕ), by omega⟩,
              Fin.ext (by simp only [shiftEmb_apply]; omega)⟩
          rcases Set.mem_iUnion.mp (hunion₀ ▸ hmem) with ⟨a, i, hai⟩
          refine ⟨a, Fin.rev i, ?_⟩; rw [hemb₁_val, Fin.rev_rev]
          have hai' : (emb₀ a i : ℕ) = 2 * halfLen r - (z : ℕ) := congrArg Fin.val hai
          have hz_lt := Nat.le_of_lt_succ z.isLt; omega
  rcases hex_right with ⟨s, hs, emb, hw_ge, hdisj, hsim, hunion⟩
  let x : Fin r → ℕ := fun a ↦ (emb a ⟨0, by decide⟩ : ℕ)
  let y : Fin r → ℕ := fun a ↦ (emb a ⟨1, by decide⟩ : ℕ)
  have hxy_lt : ∀ a : Fin r, x a < y a := fun a ↦ (emb a).lt_iff_lt.mpr (by decide)
  have hmem_pair : ∀ (a : Fin r) (i : Fin 2),
      s ≤ (emb a i : ℕ) ∧ (emb a i : ℕ) ≤ s + 2 * r - 1 := fun a i ↦ by
    rcases (hunion ▸ Set.mem_iUnion.mpr ⟨a, i, rfl⟩ :
      emb a i ∈ Set.range (shiftEmb s hs)) with ⟨t, ht⟩
    have ht' : s + (t : ℕ) = (emb a i : ℕ) := congrArg Fin.val ht
    have ht_lt : (t : ℕ) < r * 2 := t.isLt; omega
  let a0 : Fin r := ⟨0, by omega⟩
  have hne0 : symBlockSeq r (x a0) ≠ symBlockSeq r (y a0) := fun heq ↦ by
    have := symBlockSeq_injOn r (Nat.le_of_lt_succ (emb a0 ⟨0, by decide⟩).isLt)
      (Nat.le_of_lt_succ (emb a0 ⟨1, by decide⟩).isLt) heq
    have hlt0 := hxy_lt a0; dsimp only [x, y] at hlt0; omega
  let dir : ℤ := if symBlockSeq r (x a0) < symBlockSeq r (y a0) then 1 else -1
  have hmon : ∀ a : Fin r, dir * symBlockSeq r (x a) < dir * symBlockSeq r (y a) := fun a ↦ by
    dsimp only [dir, x, y]; split_ifs with hinc
    · have := (hsim a a0 ⟨0, by decide⟩ ⟨1, by decide⟩).mpr hinc
      dsimp only [Function.comp_apply] at this; omega
    · have := (hsim a a0 ⟨1, by decide⟩ ⟨0, by decide⟩).mpr
        (lt_of_le_of_ne (not_lt.mp hinc) hne0.symm)
      dsimp only [Function.comp_apply] at this; omega
  let W : RightWindowPairs r s :=
    { hs := by omega, hw := hw_ge, x := x, y := y, hxy := hxy_lt
      hx_mem := fun a ↦ hmem_pair a ⟨0, by decide⟩, hy_mem := fun a ↦ hmem_pair a ⟨1, by decide⟩
      hdisj := fun a b hab ↦
        have h : ∀ i j, (emb a i : ℕ) ≠ (emb b j : ℕ) := fun i j eq ↦
          Set.disjoint_left.mp (hdisj a b hab) ⟨i, rfl⟩ ⟨j, Fin.ext eq.symm⟩
        ⟨h _ _, h _ _, h _ _, h _ _⟩
      hpartner := fun z hsz hzw ↦ by
        obtain ⟨⟨a, i⟩, hai, _⟩ := exists_unique_twin_of_mem_window hdisj hunion hsz (by omega)
        refine ⟨a, ?_⟩; fin_cases i
        · left; exact hai
        · right; exact hai
      dir := dir, hdir_ne := by dsimp only [dir]; split_ifs <;> simp, hmon := hmon }
  let w := s + 2 * r - 1
  obtain ⟨hm_lt, hm_lo, hm_hi⟩ := blockOfOffset_spec hr (d := w - (halfLen r + 1)) (by omega)
  set m := blockOfOffset r (w - (halfLen r + 1))
  by_cases hm0 : m = 0
  · rw [hm0, dimBlockStart_one] at hm_hi; exact symBlockSeq_no_twins_m0 hr W (by omega)
  · by_cases hm1 : m = 1
    · rw [hm1, dimBlockStart_one] at hm_lo; rw [hm1, dimBlockStart_two hr] at hm_hi
      exact symBlockSeq_no_twins_m1 hr W (by omega) (by omega)
    · by_cases hmr : m ≤ r - 1
      · exact symBlockSeq_no_twins_mid hr W (by omega) hmr (by omega) (by omega)
      · exact symBlockSeq_no_twins_zig hr W (by omega) hm_lt (by omega) (by omega)

/-- **Proposition `4.5` (`\ref{ttr2}`)**: for every $r \ge 3$, $f(r, 2) \ge r(r + 5) - 12$. -/
theorem le_tightTwinThreshold_two {r : ℕ} (hr : 3 ≤ r) :
    ((r * (r + 5) - 12 : ℕ) : ℕ∞) ≤ tightTwinThreshold r 2 := by
  refine le_tightTwinThreshold_of_lt fun n _ hn_lt ↦ ?_
  have hlen := two_mul_halfLen_add_one hr; have hquad : 24 ≤ r * (r + 5) := by nlinarith
  have hnN : n ≤ 2 * halfLen r + 1 := by omega
  let x : Fin (2 * halfLen r + 1) → ℤ := fun i ↦ symBlockSeq r i
  have hx : Function.Injective x := fun i j hij ↦
    Fin.ext (symBlockSeq_injOn r (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij)
  exact ⟨standardize (fun i : Fin n ↦ x (Fin.castLE hnN i))
    (hx.comp (Fin.castLE_injective hnN)),
    not_hasTightRTwins_prefix_of_inj hnN hx (symBlockSeq_no_tightRTwins hr)⟩

end SymBlock

/-! ### 3. Explicit Small Threshold Values (`f(2, 2) = 6` and `f(3, 2) ≥ 12`) -/

section SmallThresholds

private lemma pi2_no_tightRTwins :
    ¬ HasTightRTwins (![1, 4, 3, 2, 5] : Fin 5 → ℤ) 2 2 := by
  let x2 : Fin 5 → ℤ := ![1, 4, 3, 2, 5]
  rintro ⟨s, hs, emb, hdisj, hsim, hunion⟩
  have h_order : ∀ (a : Fin 2) (i j : Fin 2), i < j → (emb a i : ℕ) < (emb a j : ℕ) :=
    fun a i j hij ↦ (emb a).lt_iff_lt.mpr hij
  have h_mem : ∀ (a : Fin 2) (i : Fin 2), s ≤ (emb a i : ℕ) ∧ (emb a i : ℕ) < s + 4 := by
    intro a i
    rcases (hunion ▸ Set.mem_iUnion.mpr ⟨a, i, rfl⟩ :
      emb a i ∈ Set.range (shiftEmb s hs)) with ⟨t, ht⟩
    have ht' : s + (t : ℕ) = (emb a i : ℕ) := congrArg Fin.val ht
    have ht_lt : (t : ℕ) < 4 := t.isLt; omega
  have hs01 : s = 0 ∨ s = 1 := by omega
  rcases hs01 with rfl | rfl
  · obtain ⟨⟨a0, i0⟩, ha0, _⟩ := exists_unique_twin_of_mem_window hdisj hunion
      (x := 0) le_rfl (by omega)
    have hi0_zero : i0 = 0 := by
      fin_cases i0
      · rfl
      · have := h_order a0 0 1 (by decide); have ha0' : (emb a0 1 : ℕ) = 0 := ha0; omega
    subst hi0_zero; change (emb a0 0 : ℕ) = 0 at ha0
    let a1 : Fin 2 := ⟨1 - (a0 : ℕ), by omega⟩
    have ha1_ne : a1 ≠ a0 := fun h ↦ by have := congrArg Fin.val h; dsimp only [a1] at this; omega
    have hdisj01 := hdisj a0 a1 ha1_ne.symm
    have hne_0 : ∀ j : Fin 2, (emb a1 j : ℕ) ≠ 0 := fun j hj ↦
      Set.disjoint_left.mp hdisj01 ⟨0, rfl⟩ ⟨j, Fin.ext (hj.trans ha0.symm)⟩
    have hlt_a0 : x2 (emb a0 0) < x2 (emb a0 1) := by
      have hm1 := h_mem a0 1; have ho1 := h_order a0 0 1 (by decide)
      have he0 : emb a0 0 = 0 := Fin.ext ha0
      rw [he0]
      have h1_cases : emb a0 1 = 1 ∨ emb a0 1 = 2 ∨ emb a0 1 = 3 := by
        rcases (show (emb a0 1 : ℕ) = 1 ∨ (emb a0 1 : ℕ) = 2 ∨ (emb a0 1 : ℕ) = 3 by omega) with
          h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases h1_cases with h | h | h <;> rw [h] <;> decide
    have hlt_a1 : x2 (emb a1 0) < x2 (emb a1 1) := (hsim a0 a1 0 1).mp hlt_a0
    have hm_b0 := h_mem a1 0; have hm_b1 := h_mem a1 1
    have ho_b := h_order a1 0 1 (by decide); have hn0 := hne_0 0; have hn1 := hne_0 1
    have hb_cases : (emb a1 0 = 1 ∧ emb a1 1 = 2) ∨ (emb a1 0 = 1 ∧ emb a1 1 = 3) ∨
        (emb a1 0 = 2 ∧ emb a1 1 = 3) := by
      rcases (show ((emb a1 0 : ℕ) = 1 ∧ (emb a1 1 : ℕ) = 2) ∨
          ((emb a1 0 : ℕ) = 1 ∧ (emb a1 1 : ℕ) = 3) ∨
          ((emb a1 0 : ℕ) = 2 ∧ (emb a1 1 : ℕ) = 3) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
      · exact Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
    rcases hb_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hlt_a1 <;>
      exact absurd hlt_a1 (by decide)
  · obtain ⟨⟨a4, i4⟩, ha4, _⟩ := exists_unique_twin_of_mem_window hdisj hunion
      (x := 4) (by omega) (by omega)
    have hi4_one : i4 = 1 := by
      fin_cases i4
      · have := h_order a4 0 1 (by decide); have := (h_mem a4 1).2
        have ha4' : (emb a4 0 : ℕ) = 4 := ha4; omega
      · rfl
    subst hi4_one; change (emb a4 1 : ℕ) = 4 at ha4
    let a1 : Fin 2 := ⟨1 - (a4 : ℕ), by omega⟩
    have ha1_ne : a1 ≠ a4 := fun h ↦ by have := congrArg Fin.val h; dsimp only [a1] at this; omega
    have hdisj41 := hdisj a4 a1 ha1_ne.symm
    have hne_4 : ∀ j : Fin 2, (emb a1 j : ℕ) ≠ 4 := fun j hj ↦
      Set.disjoint_left.mp hdisj41 ⟨1, rfl⟩ ⟨j, Fin.ext (hj.trans ha4.symm)⟩
    have hlt_a4 : x2 (emb a4 0) < x2 (emb a4 1) := by
      have hm0 := h_mem a4 0; have ho0 := h_order a4 0 1 (by decide)
      have he4 : emb a4 1 = 4 := Fin.ext ha4
      rw [he4]
      have h0_cases : emb a4 0 = 1 ∨ emb a4 0 = 2 ∨ emb a4 0 = 3 := by
        rcases (show (emb a4 0 : ℕ) = 1 ∨ (emb a4 0 : ℕ) = 2 ∨ (emb a4 0 : ℕ) = 3 by omega) with
          h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases h0_cases with h | h | h <;> rw [h] <;> decide
    have hlt_a1 : x2 (emb a1 0) < x2 (emb a1 1) := (hsim a4 a1 0 1).mp hlt_a4
    have hm_b0 := h_mem a1 0; have hm_b1 := h_mem a1 1
    have ho_b := h_order a1 0 1 (by decide); have hn0 := hne_4 0; have hn1 := hne_4 1
    have hb_cases : (emb a1 0 = 1 ∧ emb a1 1 = 2) ∨ (emb a1 0 = 1 ∧ emb a1 1 = 3) ∨
        (emb a1 0 = 2 ∧ emb a1 1 = 3) := by
      rcases (show ((emb a1 0 : ℕ) = 1 ∧ (emb a1 1 : ℕ) = 2) ∨
          ((emb a1 0 : ℕ) = 1 ∧ (emb a1 1 : ℕ) = 3) ∨
          ((emb a1 0 : ℕ) = 2 ∧ (emb a1 1 : ℕ) = 3) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
      · exact Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
    rcases hb_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hlt_a1 <;>
      exact absurd hlt_a1 (by decide)

private def twoVec {α : Type*} (x y : α) : Fin 2 → α
  | 0 => x
  | 1 => y

private lemma hasTightRTwins_two_two_of_window (π : Equiv.Perm (Fin 6)) (s : ℕ) (hs : s + 4 ≤ 6)
    (i0 i1 j0 j1 : Fin 6)
    (hi : (i0 : ℕ) < (i1 : ℕ)) (hj : (j0 : ℕ) < (j1 : ℕ))
    (hi0_mem : s ≤ (i0 : ℕ) ∧ (i0 : ℕ) < s + 4)
    (hi1_mem : s ≤ (i1 : ℕ) ∧ (i1 : ℕ) < s + 4)
    (hj0_mem : s ≤ (j0 : ℕ) ∧ (j0 : ℕ) < s + 4)
    (hj1_mem : s ≤ (j1 : ℕ) ∧ (j1 : ℕ) < s + 4)
    (hd1 : (i0 : ℕ) ≠ (j0 : ℕ)) (hd2 : (i0 : ℕ) ≠ (j1 : ℕ))
    (hd3 : (i1 : ℕ) ≠ (j0 : ℕ)) (hd4 : (i1 : ℕ) ≠ (j1 : ℕ))
    (hdir : π i0 < π i1 ↔ π j0 < π j1) :
    HasTightRTwins π 2 2 := by
  let e0 : Fin 2 ↪o Fin 6 :=
    ⟨⟨twoVec i0 i1, fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> dsimp only [twoVec] at hab <;>
          simp only [Fin.ext_iff] at hab ⊢ <;> omega⟩,
     fun {a b} ↦ by
       change twoVec i0 i1 a ≤ twoVec i0 i1 b ↔ a ≤ b
       fin_cases a <;> fin_cases b <;> dsimp only [twoVec] <;>
         simp only [Fin.le_iff_val_le_val] <;> omega⟩
  let e1 : Fin 2 ↪o Fin 6 :=
    ⟨⟨twoVec j0 j1, fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> dsimp only [twoVec] at hab <;>
          simp only [Fin.ext_iff] at hab ⊢ <;> omega⟩,
     fun {a b} ↦ by
       change twoVec j0 j1 a ≤ twoVec j0 j1 b ↔ a ≤ b
       fin_cases a <;> fin_cases b <;> dsimp only [twoVec] <;>
         simp only [Fin.le_iff_val_le_val] <;> omega⟩
  let emb : Fin 2 → (Fin 2 ↪o Fin 6) := twoVec e0 e1
  have he0_0 : e0 0 = i0 := rfl
  have he0_1 : e0 1 = i1 := rfl
  have he1_0 : e1 0 = j0 := rfl
  have he1_1 : e1 1 = j1 := rfl
  have hemb_0 : emb 0 = e0 := rfl
  have hemb_1 : emb 1 = e1 := rfl
  refine ⟨s, hs, emb, ?_, ?_, ?_⟩
  · intro a b hab; rw [Set.disjoint_left]; rintro z ⟨p, rfl⟩ ⟨q, hq⟩
    fin_cases a <;> fin_cases b <;> fin_cases p <;> fin_cases q <;>
      simp only [Fin.zero_eta, Fin.mk_one, hemb_0, hemb_1, he0_0, he0_1, he1_0, he1_1,
        Fin.ext_iff] at hab hq ⊢ <;>
      omega
  · intro a b
    rw [similar_finTwo_iff
      (π.injective.comp (emb a).injective) (π.injective.comp (emb b).injective)]
    fin_cases a <;> fin_cases b <;>
      simp only [Function.comp_apply, Fin.zero_eta, Fin.mk_one,
        hemb_0, hemb_1, he0_0, he0_1, he1_0, he1_1]
    · exact hdir
    · exact hdir.symm
  · ext z
    simp only [Set.mem_iUnion, Set.mem_range, shiftEmb_apply, Fin.ext_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, p, hzp⟩
      fin_cases a <;> fin_cases p <;>
        simp only [Fin.zero_eta, Fin.mk_one, hemb_0, hemb_1, he0_0, he0_1, he1_0, he1_1] at hzp
      · exact ⟨⟨(i0 : ℕ) - s, by omega⟩, by dsimp only; omega⟩
      · exact ⟨⟨(i1 : ℕ) - s, by omega⟩, by dsimp only; omega⟩
      · exact ⟨⟨(j0 : ℕ) - s, by omega⟩, by dsimp only; omega⟩
      · exact ⟨⟨(j1 : ℕ) - s, by omega⟩, by dsimp only; omega⟩
    · rintro ⟨t, htz⟩; have ht_lt : (t : ℕ) < 4 := t.isLt
      have hz_cases : (z : ℕ) = (i0 : ℕ) ∨ (z : ℕ) = (i1 : ℕ) ∨
          (z : ℕ) = (j0 : ℕ) ∨ (z : ℕ) = (j1 : ℕ) := by omega
      rcases hz_cases with h | h | h | h
      · exact ⟨0, 0, h.symm⟩
      · exact ⟨0, 1, h.symm⟩
      · exact ⟨1, 0, h.symm⟩
      · exact ⟨1, 1, h.symm⟩

private lemma perm_six_hasTightRTwins (π : Equiv.Perm (Fin 6)) :
    HasTightRTwins π 2 2 := by
  by_cases h01 : π 0 < π 1 ↔ π 2 < π 3
  · exact hasTightRTwins_two_two_of_window π 0 (by omega) 0 1 2 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h01
  by_cases h02 : π 0 < π 2 ↔ π 1 < π 3
  · exact hasTightRTwins_two_two_of_window π 0 (by omega) 0 2 1 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h02
  by_cases h03 : π 0 < π 3 ↔ π 1 < π 2
  · exact hasTightRTwins_two_two_of_window π 0 (by omega) 0 3 1 2 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h03
  by_cases h11 : π 1 < π 2 ↔ π 3 < π 4
  · exact hasTightRTwins_two_two_of_window π 1 (by omega) 1 2 3 4 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h11
  by_cases h12 : π 1 < π 3 ↔ π 2 < π 4
  · exact hasTightRTwins_two_two_of_window π 1 (by omega) 1 3 2 4 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h12
  by_cases h13 : π 1 < π 4 ↔ π 2 < π 3
  · exact hasTightRTwins_two_two_of_window π 1 (by omega) 1 4 2 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h13
  by_cases h21 : π 2 < π 3 ↔ π 4 < π 5
  · exact hasTightRTwins_two_two_of_window π 2 (by omega) 2 3 4 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h21
  by_cases h22 : π 2 < π 4 ↔ π 3 < π 5
  · exact hasTightRTwins_two_two_of_window π 2 (by omega) 2 4 3 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h22
  by_cases h23 : π 2 < π 5 ↔ π 3 < π 4
  · exact hasTightRTwins_two_two_of_window π 2 (by omega) 2 5 3 4 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h23
  exfalso
  have hne : ∀ i j : Fin 6, i ≠ j → (π i : ℕ) ≠ (π j : ℕ) :=
    fun i j hij heq ↦ hij (π.injective (Fin.ext heq))
  have n01 := hne 0 1 (by decide); have n02 := hne 0 2 (by decide); have n03 := hne 0 3 (by decide)
  have n04 := hne 0 4 (by decide); have n05 := hne 0 5 (by decide); have n12 := hne 1 2 (by decide)
  have n13 := hne 1 3 (by decide); have n14 := hne 1 4 (by decide); have n15 := hne 1 5 (by decide)
  have n23 := hne 2 3 (by decide); have n24 := hne 2 4 (by decide); have n25 := hne 2 5 (by decide)
  have n34 := hne 3 4 (by decide); have n35 := hne 3 5 (by decide); have n45 := hne 4 5 (by decide)
  simp only [Fin.lt_def] at h01 h02 h03 h11 h12 h13 h21 h22 h23
  omega

/-- Exact threshold $f(2, 2) = 6$ (Section 4.2, line 732): $\pi_2 = (1, 4, 3, 2, 5)$ witnesses
$f(2, 2) \ge 6$ while every $\pi \in S_6$ contains tight $2$-twins of length $2$. -/
theorem tightTwinThreshold_two_two : tightTwinThreshold 2 2 = 6 := by
  refine le_antisymm (sInf_le ⟨6, by omega, rfl, perm_six_hasTightRTwins⟩) ?_
  refine le_tightTwinThreshold_of_lt fun n _ hn_lt ↦ ?_
  have hn5 : n ≤ 5 := Nat.le_of_lt_succ hn_lt
  let x2 : Fin 5 → ℤ := ![1, 4, 3, 2, 5]
  have hx2 : Function.Injective x2 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [x2]
  exact ⟨standardize (fun i : Fin n ↦ x2 (Fin.castLE hn5 i))
    (hx2.comp (Fin.castLE_injective hn5)),
    not_hasTightRTwins_prefix_of_inj hn5 hx2 pi2_no_tightRTwins⟩

private def pi3Seq (i : Fin 11) : ℤ :=
  match i.1 with
  | 0 => 11 | 1 => 2 | 2 => 3 | 3 => 8 | 4 => 7 | 5 => 6
  | 6 => 5 | 7 => 4 | 8 => 9 | 9 => 10 | _ => 1

private lemma pi3Seq_injective : Function.Injective pi3Seq := by decide

private lemma pi3_no_tightRTwins : ¬ HasTightRTwins pi3Seq 3 2 := by
  rintro ⟨s, hs, emb, hdisj, hsim, hunion⟩
  have hs_lt : s < 6 := by omega
  have h_order : ∀ (a : Fin 3) (i j : Fin 2), i < j → (emb a i : ℕ) < (emb a j : ℕ) :=
    fun a i j hij ↦ (emb a).lt_iff_lt.mpr hij
  have h_mem : ∀ (a : Fin 3) (i : Fin 2), s ≤ (emb a i : ℕ) ∧ (emb a i : ℕ) < s + 6 := by
    intro a i
    rcases (hunion ▸ Set.mem_iUnion.mpr ⟨a, i, rfl⟩ :
      emb a i ∈ Set.range (shiftEmb s hs)) with ⟨t, ht⟩
    have ht' : s + (t : ℕ) = (emb a i : ℕ) := congrArg Fin.val ht
    have ht_lt : (t : ℕ) < 6 := t.isLt; omega
  let a0 : Fin 3 := 0
  by_cases hinc : pi3Seq (emb a0 0) < pi3Seq (emb a0 1)
  · have hall_inc : ∀ a : Fin 3, pi3Seq (emb a 0) < pi3Seq (emb a 1) :=
      fun a ↦ (hsim a0 a 0 1).mp hinc
    have hex_dec4 : ∃ z : Fin 4 → Fin 11,
        (∀ u : Fin 4, s ≤ (z u : ℕ) ∧ (z u : ℕ) < s + 6) ∧
        (∀ u v : Fin 4, u < v → z u < z v ∧ pi3Seq (z v) < pi3Seq (z u)) := by
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨![0, 3, 4, 5], by decide, by decide⟩
      · exact ⟨![3, 4, 5, 6], by decide, by decide⟩
      · exact ⟨![3, 4, 5, 6], by decide, by decide⟩
      · exact ⟨![3, 4, 5, 6], by decide, by decide⟩
      · exact ⟨![4, 5, 6, 7], by decide, by decide⟩
      · exact ⟨![5, 6, 7, 10], by decide, by decide⟩
    rcases hex_dec4 with ⟨z, hz_mem, hz_dec⟩
    let p_of : Fin 4 → Fin 3 × Fin 2 := fun u ↦
      Classical.choose (exists_unique_twin_of_mem_window hdisj hunion
        (hz_mem u).1 (hz_mem u).2).exists
    have hp_spec : ∀ u : Fin 4, emb (p_of u).1 (p_of u).2 = z u := fun u ↦
      Fin.ext (Classical.choose_spec (exists_unique_twin_of_mem_window hdisj hunion
        (hz_mem u).1 (hz_mem u).2).exists)
    obtain ⟨u, v, huv_ne, huv_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun u : Fin 4 ↦ (p_of u).1) (by decide : Fintype.card (Fin 3) < Fintype.card (Fin 4))
    have h_contra : ∀ u v : Fin 4, u < v → (p_of u).1 = (p_of v).1 → False := by
      intro u v huv ha_eq
      have hzu := hp_spec u; have hzv := hp_spec v
      have hzu_lt_zv := (hz_dec u v huv).1
      rw [← hzu, ← hzv, ha_eq] at hzu_lt_zv
      have hi_lt : (p_of u).2 < (p_of v).2 := (emb (p_of v).1).lt_iff_lt.mp hzu_lt_zv
      rcases hpu : p_of u with ⟨au, iu⟩
      rcases hpv : p_of v with ⟨av, iv⟩
      rw [hpu] at ha_eq hzu hi_lt
      rw [hpv] at ha_eq hzv hi_lt
      dsimp only at ha_eq hi_lt
      have hiu0 : iu = 0 := by fin_cases iu <;> fin_cases iv <;> simp_all
      have hiv1 : iv = 1 := by fin_cases iu <;> fin_cases iv <;> simp_all
      have hval_lt := hall_inc av
      have hzu' : emb av 0 = z u := by rw [← ha_eq, ← hiu0]; exact hzu
      have hzv' : emb av 1 = z v := by rw [← hiv1]; exact hzv
      rw [hzu', hzv'] at hval_lt
      exact absurd hval_lt (not_lt_of_gt (hz_dec u v huv).2)
    rcases huv_ne.lt_or_gt with hlt | hgt
    · exact h_contra u v hlt huv_eq
    · exact h_contra v u hgt huv_eq.symm
  · have hne0 : pi3Seq (emb a0 0) ≠ pi3Seq (emb a0 1) := by
      have ho := h_order a0 0 1 (by decide)
      intro heq
      have := pi3Seq_injective heq; omega
    have hall_dec : ∀ a : Fin 3, pi3Seq (emb a 1) < pi3Seq (emb a 0) :=
      fun a ↦ (hsim a0 a 1 0).mp (lt_of_le_of_ne (not_lt.mp hinc) hne0.symm)
    have hpair : ∀ (z : ℕ) (_ : s ≤ z) (hzs : z < s + 6),
        ∃ (a : Fin 3) (w : ℕ) (_ : s ≤ w) (hws : w < s + 6),
          ((emb a 0 = ⟨z, by omega⟩ ∧ emb a 1 = ⟨w, by omega⟩ ∧ z < w ∧
            pi3Seq ⟨w, by omega⟩ < pi3Seq ⟨z, by omega⟩) ∨
           (emb a 0 = ⟨w, by omega⟩ ∧ emb a 1 = ⟨z, by omega⟩ ∧ w < z ∧
            pi3Seq ⟨z, by omega⟩ < pi3Seq ⟨w, by omega⟩)) := by
      intro z hsz hzs
      obtain ⟨⟨a, i⟩, hai, _⟩ := exists_unique_twin_of_mem_window hdisj hunion hsz hzs
      fin_cases i
      · refine ⟨a, (emb a 1 : ℕ), (h_mem a 1).1, (h_mem a 1).2, Or.inl ?_⟩
        refine ⟨Fin.ext hai, rfl, hai ▸ h_order a 0 1 (by decide), ?_⟩
        have hdec := hall_dec a; have he0 : emb a 0 = ⟨z, by omega⟩ := Fin.ext hai
        rw [he0] at hdec; exact hdec
      · refine ⟨a, (emb a 0 : ℕ), (h_mem a 0).1, (h_mem a 0).2, Or.inr ?_⟩
        refine ⟨rfl, Fin.ext hai, hai ▸ h_order a 0 1 (by decide), ?_⟩
        have hdec := hall_dec a; have he1 : emb a 1 = ⟨z, by omega⟩ := Fin.ext hai
        rw [he1] at hdec; exact hdec
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨a1, w1, _, hw1_lt, ⟨he0, he1, _, hlt1⟩ | ⟨he0, he1, hw1_lt1, _⟩⟩ :=
        hpair 1 (by omega) (by omega)
      · have hw1_cases : (⟨w1, by omega⟩ : Fin 11) = 2 ∨ (⟨w1, by omega⟩ : Fin 11) = 3 ∨
            (⟨w1, by omega⟩ : Fin 11) = 4 ∨ (⟨w1, by omega⟩ : Fin 11) = 5 := by
          rcases (show w1 = 2 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 by omega) with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
        rcases hw1_cases with h | h | h | h <;> rw [h] at hlt1 <;>
          norm_num [pi3Seq] at hlt1
      · have hw1_zero : (⟨w1, by omega⟩ : Fin 11) = 0 := Fin.ext (by dsimp only; omega)
        rw [hw1_zero] at he0
        obtain ⟨a2, w2, _, hw2_lt, ⟨hf0, hf1, _, hlt2⟩ | ⟨hf0, hf1, hw2_lt2, _⟩⟩ :=
          hpair 2 (by omega) (by omega)
        · have hw2_cases : (⟨w2, by omega⟩ : Fin 11) = 3 ∨ (⟨w2, by omega⟩ : Fin 11) = 4 ∨
              (⟨w2, by omega⟩ : Fin 11) = 5 := by
            rcases (show w2 = 3 ∨ w2 = 4 ∨ w2 = 5 by omega) with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          rcases hw2_cases with h | h | h <;> rw [h] at hlt2 <;>
            norm_num [pi3Seq] at hlt2
        · have ha2_ne : a2 ≠ a1 := fun h ↦ by
            rw [h, he1] at hf1; have := congrArg Fin.val hf1; dsimp only at this; omega
          have hw2_cases : (⟨w2, by omega⟩ : Fin 11) = 0 ∨ (⟨w2, by omega⟩ : Fin 11) = 1 := by
            rcases (show w2 = 0 ∨ w2 = 1 by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases hw2_cases with h | h
          · rw [h] at hf0
            exact Set.disjoint_left.mp (hdisj a2 a1 ha2_ne) ⟨0, hf0⟩ ⟨0, he0⟩
          · rw [h] at hf0
            exact Set.disjoint_left.mp (hdisj a2 a1 ha2_ne) ⟨0, hf0⟩ ⟨1, he1⟩
    · obtain ⟨_, w1, hw1_ge, hw1_lt, ⟨_, _, _, hlt1⟩ | ⟨_, _, hw1_lt1, _⟩⟩ :=
        hpair 1 (by omega) (by omega)
      · have hw1_cases : (⟨w1, by omega⟩ : Fin 11) = 2 ∨ (⟨w1, by omega⟩ : Fin 11) = 3 ∨
            (⟨w1, by omega⟩ : Fin 11) = 4 ∨ (⟨w1, by omega⟩ : Fin 11) = 5 ∨
            (⟨w1, by omega⟩ : Fin 11) = 6 := by
          rcases (show w1 = 2 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 by omega) with
            h | h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
        rcases hw1_cases with h | h | h | h | h <;> rw [h] at hlt1 <;>
          norm_num [pi3Seq] at hlt1
      · omega
    · obtain ⟨_, w2, hw2_ge, hw2_lt, ⟨_, _, _, hlt2⟩ | ⟨_, _, hw2_lt2, _⟩⟩ :=
        hpair 2 (by omega) (by omega)
      · have hw2_cases : (⟨w2, by omega⟩ : Fin 11) = 3 ∨ (⟨w2, by omega⟩ : Fin 11) = 4 ∨
            (⟨w2, by omega⟩ : Fin 11) = 5 ∨ (⟨w2, by omega⟩ : Fin 11) = 6 ∨
            (⟨w2, by omega⟩ : Fin 11) = 7 := by
          rcases (show w2 = 3 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 by omega) with
            h | h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
        rcases hw2_cases with h | h | h | h | h <;> rw [h] at hlt2 <;>
          norm_num [pi3Seq] at hlt2
      · omega
    · obtain ⟨_, w8, hw8_ge, hw8_lt, ⟨_, _, hw8_gt8, _⟩ | ⟨_, _, _, hlt8⟩⟩ :=
        hpair 8 (by omega) (by omega)
      · omega
      · have hw8_cases : (⟨w8, by omega⟩ : Fin 11) = 3 ∨ (⟨w8, by omega⟩ : Fin 11) = 4 ∨
            (⟨w8, by omega⟩ : Fin 11) = 5 ∨ (⟨w8, by omega⟩ : Fin 11) = 6 ∨
            (⟨w8, by omega⟩ : Fin 11) = 7 := by
          rcases (show w8 = 3 ∨ w8 = 4 ∨ w8 = 5 ∨ w8 = 6 ∨ w8 = 7 by omega) with
            h | h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
        rcases hw8_cases with h | h | h | h | h <;> rw [h] at hlt8 <;>
          norm_num [pi3Seq] at hlt8
    · obtain ⟨_, w9, hw9_ge, hw9_lt, ⟨_, _, hw9_gt9, _⟩ | ⟨_, _, _, hlt9⟩⟩ :=
        hpair 9 (by omega) (by omega)
      · omega
      · have hw9_cases : (⟨w9, by omega⟩ : Fin 11) = 4 ∨ (⟨w9, by omega⟩ : Fin 11) = 5 ∨
            (⟨w9, by omega⟩ : Fin 11) = 6 ∨ (⟨w9, by omega⟩ : Fin 11) = 7 ∨
            (⟨w9, by omega⟩ : Fin 11) = 8 := by
          rcases (show w9 = 4 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 by omega) with
            h | h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
        rcases hw9_cases with h | h | h | h | h <;> rw [h] at hlt9 <;>
          norm_num [pi3Seq] at hlt9
    · obtain ⟨a9, w9, _, hw9_lt, ⟨he0, he1, hw9_gt9, _⟩ | ⟨he0, he1, _, hlt9⟩⟩ :=
        hpair 9 (by omega) (by omega)
      · have hw9_ten : (⟨w9, by omega⟩ : Fin 11) = 10 := Fin.ext (by dsimp only; omega)
        rw [hw9_ten] at he1
        obtain ⟨a8, w8, hw8_ge, _, ⟨hf0, hf1, hw8_gt8, _⟩ | ⟨hf0, hf1, _, hlt8⟩⟩ :=
          hpair 8 (by omega) (by omega)
        · have ha8_ne : a8 ≠ a9 := fun h ↦ by
            rw [h, he0] at hf0; have := congrArg Fin.val hf0; dsimp only at this; omega
          have hw8_cases : (⟨w8, by omega⟩ : Fin 11) = 9 ∨ (⟨w8, by omega⟩ : Fin 11) = 10 := by
            rcases (show w8 = 9 ∨ w8 = 10 by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases hw8_cases with h | h
          · rw [h] at hf1
            exact Set.disjoint_left.mp (hdisj a8 a9 ha8_ne) ⟨1, hf1⟩ ⟨0, he0⟩
          · rw [h] at hf1
            exact Set.disjoint_left.mp (hdisj a8 a9 ha8_ne) ⟨1, hf1⟩ ⟨1, he1⟩
        · have hw8_cases : (⟨w8, by omega⟩ : Fin 11) = 5 ∨ (⟨w8, by omega⟩ : Fin 11) = 6 ∨
              (⟨w8, by omega⟩ : Fin 11) = 7 := by
            rcases (show w8 = 5 ∨ w8 = 6 ∨ w8 = 7 by omega) with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          rcases hw8_cases with h | h | h <;> rw [h] at hlt8 <;>
            norm_num [pi3Seq] at hlt8
      · have hw9_cases : (⟨w9, by omega⟩ : Fin 11) = 5 ∨ (⟨w9, by omega⟩ : Fin 11) = 6 ∨
            (⟨w9, by omega⟩ : Fin 11) = 7 ∨ (⟨w9, by omega⟩ : Fin 11) = 8 := by
          rcases (show w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 by omega) with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
        rcases hw9_cases with h | h | h | h <;> rw [h] at hlt9 <;>
          norm_num [pi3Seq] at hlt9

/-- Lower bound $f(3, 2) \ge 12$ (Section 4.2, line 735): witnessed on all $1 \le n < 12$ by
prefixes of $\pi_3 = (11, 2, 3, 8, 7, 6, 5, 4, 9, 10, 1)$. -/
theorem twelve_le_tightTwinThreshold_three_two :
    (12 : ℕ∞) ≤ tightTwinThreshold 3 2 := by
  refine le_tightTwinThreshold_of_lt fun n _ hn_lt ↦ ?_
  have hn11 : n ≤ 11 := Nat.le_of_lt_succ hn_lt
  exact ⟨standardize (fun i : Fin n ↦ pi3Seq (Fin.castLE hn11 i))
    (pi3Seq_injective.comp (Fin.castLE_injective hn11)),
    not_hasTightRTwins_prefix_of_inj hn11 pi3Seq_injective pi3_no_tightRTwins⟩

end SmallThresholds

end Papers.arxiv_2105_02591

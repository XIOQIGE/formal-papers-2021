module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "A multiplicative measure on
   the positive real axis", arXiv:2106.02784, https://arxiv.org/abs/2106.02784. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Multiplicative Interval Length and Open-Set Interval Decomposition on $(0, \infty)$

This module develops the foundational interval-length calculus on the positive real axis
`Set.Ioi (0 : ℝ)` and the one-dimensional open-set decomposition into countably many
nonoverlapping closed intervals, supporting the Carathéodory construction of the multiplicative
measure $\mu$ in Pablo Rocha, *A multiplicative measure on the positive real axis*
(`arXiv:2106.02784`, `main.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2106_02784`:

- `intervalLength`: multiplicative interval length $\ell([a, b]) = b \cdot a^{-1}$ for
  $a, b \in (0, \infty)$, with `intervalLength_def`, `intervalLength_pos`,
  `one_le_intervalLength_iff`, `one_le_intervalLength`, `intervalLength_self`,
  `intervalLength_mul_intervalLength`, and `intervalLength_le_intervalLength`.
- `intervalLength_le_mul_of_Icc_subset_union`, `intervalLength_le_prod_of_Icc_subset_biUnion`:
  submultiplicativity of `intervalLength` under two-interval and finite closed-interval covers.
- `exists_Icc_subset_Ioo_intervalLength_le`: open enlargement of a closed interval
  $[a, b] \subset (0, \infty)$ increasing `intervalLength` by a factor at most $r > 1$.
- `exists_subdivision_intervalLength_eq`: uniform fine subdivision of $[a, b] \subset (0, \infty)$
  of mesh $< \delta$ preserving the exact product of `intervalLength`.
- `exists_countable_Icc_eq_of_isOpen`: decomposition of any open set $G \subseteq (0, \infty)$
  into a countable union of closed intervals with pairwise disjoint open interiors.
- `iUnion_Icc_sdiff_iUnion_Ioo_countable`: countability of the residual boundary points of a
  countable family of closed intervals.

## Source correspondence

Formalizes the interval-length calculus and open-set covering infrastructure from
`main.tex`:

- Section 3 (lines 307–325, Properties 1–2): `intervalLength`, `one_le_intervalLength`,
  `intervalLength_le_mul_of_Icc_subset_union`.
- Section 3 (lines 344–352, `` Heine–Borel step, and lines 389–390):
  `exists_Icc_subset_Ioo_intervalLength_le`, `intervalLength_le_prod_of_Icc_subset_biUnion`.
- Section 3 (lines 457–490, Properties 5–7) and Section 4 (line 622):
  `exists_subdivision_intervalLength_eq`, `exists_countable_Icc_eq_of_isOpen`,
  `iUnion_Icc_sdiff_iUnion_Ioo_countable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_02784

open Function Set

/-! ### Multiplicative interval length on `(0, ∞)` -/

/-- Multiplicative length $\ell([a, b]) = b \cdot a^{-1}$ of a closed interval $[a, b]$ in
`Set.Ioi (0 : ℝ)`. -/
noncomputable def intervalLength (a b : Set.Ioi (0 : ℝ)) : ℝ := (b : ℝ) * (a : ℝ)⁻¹

/-- Definitional unfolding of `intervalLength`. -/
lemma intervalLength_def (a b : Set.Ioi (0 : ℝ)) :
    intervalLength a b = (b : ℝ) * (a : ℝ)⁻¹ := rfl

/-- The multiplicative interval length `intervalLength a b` is strictly positive. -/
lemma intervalLength_pos (a b : Set.Ioi (0 : ℝ)) : 0 < intervalLength a b :=
  mul_pos b.2 (inv_pos.mpr a.2)

/-- `1 ≤ intervalLength a b` holds if and only if `a ≤ b`. -/
@[simp, grind =]
lemma one_le_intervalLength_iff {a b : Set.Ioi (0 : ℝ)} :
    1 ≤ intervalLength a b ↔ a ≤ b := by
  rw [intervalLength_def, ← div_eq_mul_inv, one_le_div a.2, Subtype.coe_le_coe]

/-- For `a ≤ b` in `Set.Ioi (0 : ℝ)`, the multiplicative interval length is at least `1`. -/
lemma one_le_intervalLength {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    1 ≤ intervalLength a b :=
  one_le_intervalLength_iff.mpr hab

/-- The multiplicative length of a degenerate interval `[a, a]` is `1`. -/
@[simp, grind =]
lemma intervalLength_self (a : Set.Ioi (0 : ℝ)) : intervalLength a a = 1 := by
  rw [intervalLength_def, mul_inv_cancel₀ a.2.ne']

/-- Multiplicative telescoping identity:
`intervalLength a b * intervalLength b c = intervalLength a c`. -/
@[simp, grind =]
lemma intervalLength_mul_intervalLength (a b c : Set.Ioi (0 : ℝ)) :
    intervalLength a b * intervalLength b c = intervalLength a c := by
  rw [intervalLength_def, intervalLength_def, intervalLength_def]
  calc ((b : ℝ) * (a : ℝ)⁻¹) * ((c : ℝ) * (b : ℝ)⁻¹)
      = ((c : ℝ) * (a : ℝ)⁻¹) * ((b : ℝ) * (b : ℝ)⁻¹) := by ring
    _ = (c : ℝ) * (a : ℝ)⁻¹ := by rw [mul_inv_cancel₀ b.2.ne', mul_one]

/-- Monotonicity of `intervalLength` with respect to interval inclusion: if `c ≤ a` and `b ≤ d`,
then `intervalLength a b ≤ intervalLength c d`. -/
lemma intervalLength_le_intervalLength {a b c d : Set.Ioi (0 : ℝ)}
    (hca : c ≤ a) (hbd : b ≤ d) :
    intervalLength a b ≤ intervalLength c d := by
  rw [intervalLength_def, intervalLength_def]
  exact mul_le_mul hbd (inv_anti₀ c.2 hca) (inv_nonneg.mpr a.2.le) d.2.le

/-! ### Submultiplicativity under closed-interval coverings -/

/-- If a nonempty closed interval `[a, b]` in `Set.Ioi (0 : ℝ)` is covered by the union of two
nonempty closed intervals `[c₁, d₁]` and `[c₂, d₂]`, then its multiplicative length is at most
the product of their multiplicative lengths. -/
theorem intervalLength_le_mul_of_Icc_subset_union
    {a b c₁ d₁ c₂ d₂ : Set.Ioi (0 : ℝ)}
    (hab : a ≤ b) (hc₁d₁ : c₁ ≤ d₁) (hc₂d₂ : c₂ ≤ d₂)
    (hsub : Set.Icc a b ⊆ Set.Icc c₁ d₁ ∪ Set.Icc c₂ d₂) :
    intervalLength a b ≤ intervalLength c₁ d₁ * intervalLength c₂ d₂ := by
  wlog ha : a ∈ Set.Icc c₁ d₁ generalizing c₁ d₁ c₂ d₂
  · have ha_mem : a ∈ Set.Icc c₁ d₁ ∪ Set.Icc c₂ d₂ := hsub (Set.left_mem_Icc.mpr hab)
    have ha₂ : a ∈ Set.Icc c₂ d₂ := ha_mem.resolve_left ha
    have hsub' : Set.Icc a b ⊆ Set.Icc c₂ d₂ ∪ Set.Icc c₁ d₁ := by
      simpa only [Set.union_comm] using hsub
    simpa only [mul_comm] using this hc₂d₂ hc₁d₁ hsub' ha₂
  by_cases hbd₁ : b ≤ d₁
  · calc intervalLength a b
        ≤ intervalLength c₁ d₁ := intervalLength_le_intervalLength ha.1 hbd₁
      _ = intervalLength c₁ d₁ * 1 := (mul_one _).symm
      _ ≤ intervalLength c₁ d₁ * intervalLength c₂ d₂ :=
          mul_le_mul_of_nonneg_left (one_le_intervalLength hc₂d₂) (intervalLength_pos c₁ d₁).le
  · push Not at hbd₁
    have hb_mem : b ∈ Set.Icc c₁ d₁ ∪ Set.Icc c₂ d₂ := hsub (Set.right_mem_Icc.mpr hab)
    have hb₂ : b ∈ Set.Icc c₂ d₂ :=
      hb_mem.resolve_left fun h ↦ not_le_of_gt hbd₁ h.2
    have hc₂d₁ : c₂ ≤ d₁ := by
      by_contra hlt
      push Not at hlt
      let m : ℝ := ((d₁ : ℝ) + min (b : ℝ) (c₂ : ℝ)) / 2
      have hm_lt_min : (d₁ : ℝ) < min (b : ℝ) (c₂ : ℝ) := lt_min hbd₁ hlt
      have hm_pos : 0 < m := by
        have hd₁_pos : 0 < (d₁ : ℝ) := d₁.2
        dsimp only [m]
        linarith
      let x : Set.Ioi (0 : ℝ) := ⟨m, hm_pos⟩
      have hx_ab : x ∈ Set.Icc a b := by
        refine ⟨le_trans ha.2 (le_of_lt ?_), ?_⟩
        · change (d₁ : ℝ) < m
          dsimp only [m]
          linarith
        · change m ≤ (b : ℝ)
          have hmin : min (b : ℝ) (c₂ : ℝ) ≤ (b : ℝ) := min_le_left _ _
          dsimp only [m]
          linarith
      have hx_union := hsub hx_ab
      rcases hx_union with hx₁ | hx₂
      · have : m ≤ (d₁ : ℝ) := hx₁.2
        dsimp only [m] at this
        linarith
      · have : (c₂ : ℝ) ≤ m := hx₂.1
        have hmin : min (b : ℝ) (c₂ : ℝ) ≤ (c₂ : ℝ) := min_le_right _ _
        dsimp only [m] at this
        linarith
    calc intervalLength a b
        ≤ intervalLength c₁ d₂ := intervalLength_le_intervalLength ha.1 hb₂.2
      _ = intervalLength c₁ d₁ * intervalLength d₁ d₂ :=
          (intervalLength_mul_intervalLength c₁ d₁ d₂).symm
      _ ≤ intervalLength c₁ d₁ * intervalLength c₂ d₂ :=
          mul_le_mul_of_nonneg_left (intervalLength_le_intervalLength hc₂d₁ le_rfl)
            (intervalLength_pos c₁ d₁).le

/-- Finite-union generalization of submultiplicativity: if a nonempty closed interval `[a, b]`
in `Set.Ioi (0 : ℝ)` is covered by a finite union `⋃ j ∈ s, Set.Icc (c j) (d j)` of nonempty
closed intervals, then `intervalLength a b ≤ ∏ j ∈ s, intervalLength (c j) (d j)`. -/
theorem intervalLength_le_prod_of_Icc_subset_biUnion
    {ι : Type*} {s : Finset ι} {a b : Set.Ioi (0 : ℝ)} {c d : ι → Set.Ioi (0 : ℝ)}
    (hab : a ≤ b) (hcd : ∀ j ∈ s, c j ≤ d j)
    (hsub : Set.Icc a b ⊆ ⋃ j ∈ s, Set.Icc (c j) (d j)) :
    intervalLength a b ≤ ∏ j ∈ s, intervalLength (c j) (d j) := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s a with
  | ind n ih =>
    have ha_mem : a ∈ ⋃ j ∈ s, Set.Icc (c j) (d j) := hsub (Set.left_mem_Icc.mpr hab)
    simp only [Set.mem_iUnion, exists_prop] at ha_mem
    obtain ⟨j, hj, hja⟩ := ha_mem
    by_cases hbdj : b ≤ d j
    · have hprod_ge : 1 ≤ ∏ k ∈ s.erase j, intervalLength (c k) (d k) :=
        Finset.one_le_prod₀ fun k hk ↦
          one_le_intervalLength (hcd k (Finset.erase_subset j s hk))
      calc intervalLength a b
          ≤ intervalLength (c j) (d j) := intervalLength_le_intervalLength hja.1 hbdj
        _ = intervalLength (c j) (d j) * 1 := (mul_one _).symm
        _ ≤ intervalLength (c j) (d j) * ∏ k ∈ s.erase j, intervalLength (c k) (d k) :=
            mul_le_mul_of_nonneg_left hprod_ge (intervalLength_pos (c j) (d j)).le
        _ = ∏ k ∈ s, intervalLength (c k) (d k) :=
            Finset.mul_prod_erase s (fun k ↦ intervalLength (c k) (d k)) hj
    · push Not at hbdj
      have hsub' : Set.Icc (d j) b ⊆ ⋃ k ∈ s.erase j, Set.Icc (c k) (d k) := by
        intro x hx
        by_cases hdx : d j < x
        · have hx_ab : x ∈ Set.Icc a b := ⟨hja.2.trans hx.1, hx.2⟩
          have hx_u := hsub hx_ab
          simp only [Set.mem_iUnion, exists_prop] at hx_u ⊢
          obtain ⟨k, hk, hxk⟩ := hx_u
          have hkj : k ≠ j := by
            rintro rfl
            exact not_le_of_gt hdx hxk.2
          exact ⟨k, Finset.mem_erase.mpr ⟨hkj, hk⟩, hxk⟩
        · have hxd : x = d j := le_antisymm (not_lt.mp hdx) hx.1
          subst hxd
          by_contra hnot
          let t : Finset ι := (s.erase j).filter (fun k ↦ d j < c k)
          have ht_ne : t.Nonempty := by
            let ym : ℝ := ((d j : ℝ) + (b : ℝ)) / 2
            have hym_pos : 0 < ym := by
              have hdj_pos : 0 < ((d j : Set.Ioi (0 : ℝ)) : ℝ) := (d j).2
              have hb_pos : 0 < (b : ℝ) := b.2
              dsimp only [ym]
              linarith
            let y : Set.Ioi (0 : ℝ) := ⟨ym, hym_pos⟩
            have hy_gt : d j < y := by
              change (d j : ℝ) < ym
              dsimp only [ym]
              linarith [show (d j : ℝ) < (b : ℝ) from hbdj]
            have hy_lt : y < b := by
              change ym < (b : ℝ)
              dsimp only [ym]
              linarith [show (d j : ℝ) < (b : ℝ) from hbdj]
            have hy_ab : y ∈ Set.Icc a b := ⟨hja.2.trans hy_gt.le, hy_lt.le⟩
            have hy_u := hsub hy_ab
            simp only [Set.mem_iUnion, exists_prop] at hy_u
            obtain ⟨k, hk, hyk⟩ := hy_u
            have hkj : k ≠ j := by
              rintro rfl
              exact not_le_of_gt hy_gt hyk.2
            have hk_er : k ∈ s.erase j := Finset.mem_erase.mpr ⟨hkj, hk⟩
            have hdk : d j < c k := by
              by_contra hck_le
              push Not at hck_le
              exact hnot (Set.mem_biUnion hk_er ⟨hck_le, hy_gt.le.trans hyk.2⟩)
            exact ⟨k, Finset.mem_filter.mpr ⟨hk_er, hdk⟩⟩
          let m : Set.Ioi (0 : ℝ) := t.inf' ht_ne c
          have hm_gt : d j < m := (Finset.lt_inf'_iff ht_ne).mpr fun k hk ↦
            (Finset.mem_filter.mp hk).2
          let zm : ℝ := ((d j : ℝ) + min (b : ℝ) (m : ℝ)) / 2
          have hzm_pos : 0 < zm := by
            have hdj_pos : 0 < ((d j : Set.Ioi (0 : ℝ)) : ℝ) := (d j).2
            have hb_pos : 0 < (b : ℝ) := b.2
            have hm_pos : 0 < (m : ℝ) := m.2
            dsimp only [zm]
            linarith [lt_min hb_pos hm_pos]
          let z : Set.Ioi (0 : ℝ) := ⟨zm, hzm_pos⟩
          have hz_gt : d j < z := by
            change (d j : ℝ) < zm
            dsimp only [zm]
            linarith [lt_min (show (d j : ℝ) < (b : ℝ) from hbdj)
              (show (d j : ℝ) < (m : ℝ) from hm_gt)]
          have hz_lt_b : z < b := by
            change zm < (b : ℝ)
            have hmin : min (b : ℝ) (m : ℝ) ≤ (b : ℝ) := min_le_left _ _
            dsimp only [zm]
            linarith [show (d j : ℝ) < (b : ℝ) from hbdj]
          have hz_lt_m : z < m := by
            change zm < (m : ℝ)
            have hmin : min (b : ℝ) (m : ℝ) ≤ (m : ℝ) := min_le_right _ _
            dsimp only [zm]
            linarith [show (d j : ℝ) < (m : ℝ) from hm_gt]
          have hz_ab : z ∈ Set.Icc a b := ⟨hja.2.trans hz_gt.le, hz_lt_b.le⟩
          have hz_u := hsub hz_ab
          simp only [Set.mem_iUnion, exists_prop] at hz_u
          obtain ⟨k, hk, hzk⟩ := hz_u
          have hkj : k ≠ j := by
            rintro rfl
            exact not_le_of_gt hz_gt hzk.2
          have hk_er : k ∈ s.erase j := Finset.mem_erase.mpr ⟨hkj, hk⟩
          have hdk : d j < c k := by
            by_contra hck_le
            push Not at hck_le
            exact hnot (Set.mem_biUnion hk_er ⟨hck_le, hz_gt.le.trans hzk.2⟩)
          have hk_t : k ∈ t := Finset.mem_filter.mpr ⟨hk_er, hdk⟩
          have hm_le : m ≤ c k := Finset.inf'_le c hk_t
          exact not_le_of_gt (hz_lt_m.trans_le hm_le) hzk.1
      have hcard : (s.erase j).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hj
      have hcd' : ∀ k ∈ s.erase j, c k ≤ d k :=
        fun k hk ↦ hcd k (Finset.erase_subset j s hk)
      have hih := ih (s.erase j).card hcard hbdj.le hcd' hsub' rfl
      calc intervalLength a b
          ≤ intervalLength (c j) b := intervalLength_le_intervalLength hja.1 le_rfl
        _ = intervalLength (c j) (d j) * intervalLength (d j) b :=
            (intervalLength_mul_intervalLength (c j) (d j) b).symm
        _ ≤ intervalLength (c j) (d j) * ∏ k ∈ s.erase j, intervalLength (c k) (d k) :=
            mul_le_mul_of_nonneg_left hih (intervalLength_pos (c j) (d j)).le
        _ = ∏ k ∈ s, intervalLength (c k) (d k) :=
            Finset.mul_prod_erase s (fun k ↦ intervalLength (c k) (d k)) hj

/-! ### Enlargement and fine subdivisions -/

/-- Any nonempty closed interval `[a, b]` in `Set.Ioi (0 : ℝ)` can be enlarged to `[a', b']`
whose open interior `(a', b')` contains `[a, b]` and whose multiplicative length exceeds
`intervalLength a b` by at most a prescribed factor `r > 1`. -/
theorem exists_Icc_subset_Ioo_intervalLength_le
    {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) {r : ℝ} (hr : 1 < r) :
    ∃ a' b' : Set.Ioi (0 : ℝ),
      a' < a ∧ b < b' ∧ a' < b' ∧ intervalLength a' b' ≤ r * intervalLength a b := by
  let δ : ℝ := min 1 ((r - 1) / 3)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_r : δ ≤ (r - 1) / 3 := min_le_right _ _
  have h1δ_gt : 1 < 1 + δ := by linarith
  have h1δ_pos : 0 < 1 + δ := by linarith
  let a' : Set.Ioi (0 : ℝ) := ⟨(a : ℝ) / (1 + δ), div_pos a.2 h1δ_pos⟩
  let b' : Set.Ioi (0 : ℝ) := ⟨(b : ℝ) * (1 + δ), mul_pos b.2 h1δ_pos⟩
  have ha' : a' < a := by
    change (a : ℝ) / (1 + δ) < (a : ℝ)
    exact div_lt_self a.2 h1δ_gt
  have hb' : b < b' := by
    change (b : ℝ) < (b : ℝ) * (1 + δ)
    exact lt_mul_of_one_lt_right b.2 h1δ_gt
  refine ⟨a', b', ha', hb', ha'.trans (hab.trans_lt hb'), ?_⟩
  have hsq : (1 + δ) * (1 + δ) ≤ r := by nlinarith
  rw [intervalLength_def, intervalLength_def]
  have hcalc : (b' : ℝ) * (a' : ℝ)⁻¹ = ((1 + δ) * (1 + δ)) * ((b : ℝ) * (a : ℝ)⁻¹) := by
    dsimp only [a', b']
    field_simp
  rw [hcalc]
  exact mul_le_mul_of_nonneg_right hsq (mul_nonneg b.2.le (inv_nonneg.mpr a.2.le))

private lemma Icc_eq_iUnion_subdivision {α : Type*} [LinearOrder α] {n : ℕ}
    (hn : 0 < n) {p : Fin (n + 1) → α} (hp : Monotone p) :
    Set.Icc (p 0) (p ⟨n, Nat.lt_succ_self n⟩) =
      ⋃ i : Fin n, Set.Icc (p i.castSucc) (p i.succ) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion_subset fun i _ hy ↦ ?_)
  · classical
    have hex : ∃ m : ℕ, ∃ hm : m < n, x ≤ p ⟨m + 1, Nat.succ_lt_succ hm⟩ := by
      refine ⟨n - 1, Nat.sub_lt hn zero_lt_one, ?_⟩
      convert hx.2 using 2
      exact Fin.ext (by dsimp only; exact Nat.sub_add_cancel hn)
    let k : ℕ := Nat.find hex
    obtain ⟨hk_lt, hxk⟩ := Nat.find_spec hex
    refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_, hxk⟩
    by_cases hk0 : k = 0
    · convert hx.1 using 2
      exact Fin.ext (by simp [hk0])
    · have hk_pred_lt : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one
      have hnot := Nat.find_min hex hk_pred_lt
      push Not at hnot
      have hlt := hnot (hk_pred_lt.trans hk_lt)
      have hidx : (⟨k - 1 + 1, Nat.succ_lt_succ (hk_pred_lt.trans hk_lt)⟩ : Fin (n + 1)) =
          (⟨k, hk_lt⟩ : Fin n).castSucc := by
        ext
        simp only [Fin.val_castSucc]
        omega
      rw [hidx] at hlt
      exact hlt.le
  · refine ⟨(hp ?_).trans hy.1, hy.2.trans (hp ?_)⟩
    · exact Fin.zero_le _
    · exact Nat.le_of_lt_succ i.succ.isLt

private lemma prod_intervalLength_subdivision :
    ∀ (n : ℕ) (p : Fin (n + 1) → Set.Ioi (0 : ℝ)),
      ∏ i : Fin n, intervalLength (p i.castSucc) (p i.succ) =
        intervalLength (p 0) (p ⟨n, Nat.lt_succ_self n⟩)
  | 0, p => by simp [intervalLength_self]
  | n + 1, p => by
    rw [Fin.prod_univ_castSucc]
    have ih := prod_intervalLength_subdivision n (fun k ↦ p k.castSucc)
    have hrewrite : (∏ i : Fin n, intervalLength (p i.castSucc.castSucc) (p i.succ.castSucc)) =
        ∏ i : Fin n, intervalLength (p i.castSucc.castSucc) (p i.castSucc.succ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rfl
    rw [← hrewrite, ih]
    exact intervalLength_mul_intervalLength (p 0) (p (Fin.last n).castSucc)
      (p ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)

/-- Any nonempty closed interval `[a, b]` in `Set.Ioi (0 : ℝ)` admits a finite monotone
subdivision of mesh strictly less than `δ > 0` whose closed subintervals cover `[a, b]` and
whose `intervalLength` product equals `intervalLength a b`. -/
theorem exists_subdivision_intervalLength_eq
    {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (p : Fin (n + 1) → Set.Ioi (0 : ℝ)),
      Monotone p ∧
      p 0 = a ∧
      p ⟨n, Nat.lt_succ_self n⟩ = b ∧
      (∀ i : Fin n, (p i.succ : ℝ) - (p i.castSucc : ℝ) < δ) ∧
      Set.Icc a b = (⋃ i : Fin n, Set.Icc (p i.castSucc) (p i.succ)) ∧
      ∏ i : Fin n, intervalLength (p i.castSucc) (p i.succ) = intervalLength a b := by
  let n : ℕ := Nat.floor (((b : ℝ) - (a : ℝ)) / δ) + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hba_nonneg : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
  let p : Fin (n + 1) → Set.Ioi (0 : ℝ) := fun k ↦
    ⟨(a : ℝ) + ((k : ℝ) / (n : ℝ)) * ((b : ℝ) - (a : ℝ)), by
      have hk_nonneg : 0 ≤ (k : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hn_real_pos.le
      exact add_pos_of_pos_of_nonneg a.2 (mul_nonneg hk_nonneg hba_nonneg)⟩
  have hp_mono : Monotone p := by
    intro j k hjk
    change (a : ℝ) + ((j : ℝ) / (n : ℝ)) * ((b : ℝ) - (a : ℝ)) ≤
      (a : ℝ) + ((k : ℝ) / (n : ℝ)) * ((b : ℝ) - (a : ℝ))
    have hjk_real : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
    have hdiv_le : (j : ℝ) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hjk_real hn_real_pos.le
    linarith [mul_le_mul_of_nonneg_right hdiv_le hba_nonneg]
  have hp0 : p 0 = a := by
    ext
    simp [p]
  have hpn : p ⟨n, Nat.lt_succ_self n⟩ = b := by
    ext
    simp only [p]
    rw [div_self hn_real_pos.ne', one_mul]
    ring
  have hmesh : ∀ i : Fin n, (p i.succ : ℝ) - (p i.castSucc : ℝ) < δ := by
    intro i
    have hdiff : (p i.succ : ℝ) - (p i.castSucc : ℝ) = ((b : ℝ) - (a : ℝ)) / (n : ℝ) := by
      simp only [p, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff, div_lt_iff₀ hn_real_pos]
    have hlt_n : ((b : ℝ) - (a : ℝ)) / δ < (n : ℝ) := by
      dsimp only [n]
      push_cast
      exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hδ).mp hlt_n |>.trans_eq (mul_comm _ _)
  have hcov : Set.Icc a b = ⋃ i : Fin n, Set.Icc (p i.castSucc) (p i.succ) := by
    rw [← hp0, ← hpn]
    exact Icc_eq_iUnion_subdivision hn_pos hp_mono
  have hprod : ∏ i : Fin n, intervalLength (p i.castSucc) (p i.succ) = intervalLength a b := by
    rw [prod_intervalLength_subdivision n p, hp0, hpn]
  exact ⟨n, p, hp_mono, hp0, hpn, hmesh, hcov, hprod⟩

/-! ### Dyadic open-set decomposition into nonoverlapping closed intervals -/

private noncomputable def dyadicLeft (n k : ℕ) : Set.Ioi (0 : ℝ) :=
  ⟨((k : ℝ) + 1) / (2 : ℝ) ^ n, div_pos (by positivity) (by positivity)⟩

private noncomputable def dyadicRight (n k : ℕ) : Set.Ioi (0 : ℝ) :=
  ⟨((k : ℝ) + 2) / (2 : ℝ) ^ n, div_pos (by positivity) (by positivity)⟩

private lemma dyadicLeft_lt_dyadicRight (n k : ℕ) : dyadicLeft n k < dyadicRight n k := by
  change ((k : ℝ) + 1) / (2 : ℝ) ^ n < ((k : ℝ) + 2) / (2 : ℝ) ^ n
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

private lemma dyadic_subset_of_inter_Ioo_nonempty {m n j k : ℕ} (hmn : m ≤ n)
    (hne : (Set.Ioo (dyadicLeft m j) (dyadicRight m j) ∩
      Set.Ioo (dyadicLeft n k) (dyadicRight n k)).Nonempty) :
    Set.Icc (dyadicLeft n k) (dyadicRight n k) ⊆
      Set.Icc (dyadicLeft m j) (dyadicRight m j) := by
  obtain ⟨x, hx_m, hx_n⟩ := hne
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  have hx_m_l : ((j : ℝ) + 1) / (2 : ℝ) ^ m < (x : ℝ) := hx_m.1
  have hx_m_r : (x : ℝ) < ((j : ℝ) + 2) / (2 : ℝ) ^ m := hx_m.2
  have hx_n_l : ((k : ℝ) + 1) / (2 : ℝ) ^ n < (x : ℝ) := hx_n.1
  have hx_n_r : (x : ℝ) < ((k : ℝ) + 2) / (2 : ℝ) ^ n := hx_n.2
  have h1 : ((j : ℝ) + 1) * (2 : ℝ) ^ (n - m) < (x : ℝ) * (2 : ℝ) ^ n := by
    rw [hpow, ← mul_assoc]
    have hlt := mul_lt_mul_of_pos_right hx_m_l h2m_pos
    rw [div_mul_cancel₀ _ h2m_pos.ne'] at hlt
    exact mul_lt_mul_of_pos_right hlt (by positivity) |>.trans_eq (by ring)
  have h2 : (x : ℝ) * (2 : ℝ) ^ n < ((j : ℝ) + 2) * (2 : ℝ) ^ (n - m) := by
    rw [hpow, ← mul_assoc]
    have hlt := mul_lt_mul_of_pos_right hx_m_r h2m_pos
    rw [div_mul_cancel₀ _ h2m_pos.ne'] at hlt
    exact (by ring : (x : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) =
      (x : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m)) ▸ mul_lt_mul_of_pos_right hlt (by positivity)
  have h3 : (k : ℝ) + 1 < (x : ℝ) * (2 : ℝ) ^ n := by
    have hlt := mul_lt_mul_of_pos_right hx_n_l h2n_pos
    rwa [div_mul_cancel₀ _ h2n_pos.ne'] at hlt
  have h4 : (x : ℝ) * (2 : ℝ) ^ n < (k : ℝ) + 2 := by
    have hlt := mul_lt_mul_of_pos_right hx_n_r h2n_pos
    rwa [div_mul_cancel₀ _ h2n_pos.ne'] at hlt
  have hnat_l : (j + 1) * 2 ^ (n - m) < k + 2 := by
    exact_mod_cast h1.trans h4
  have hnat_r : k + 1 < (j + 2) * 2 ^ (n - m) := by
    exact_mod_cast h3.trans h2
  have hle_l_nat : (j + 1) * 2 ^ (n - m) ≤ k + 1 := Nat.lt_succ_iff.mp hnat_l
  have hle_r_nat : k + 2 ≤ (j + 2) * 2 ^ (n - m) := hnat_r
  have hle_l : dyadicLeft m j ≤ dyadicLeft n k := by
    change ((j : ℝ) + 1) / (2 : ℝ) ^ m ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n
    have hcast : ((j : ℝ) + 1) * (2 : ℝ) ^ (n - m) ≤ (k : ℝ) + 1 := by exact_mod_cast hle_l_nat
    rw [le_div_iff₀ h2n_pos]
    calc (((j : ℝ) + 1) / (2 : ℝ) ^ m) * (2 : ℝ) ^ n
        = ((j : ℝ) + 1) * (2 : ℝ) ^ (n - m) := by
            rw [hpow, ← mul_assoc, div_mul_cancel₀ _ h2m_pos.ne']
      _ ≤ (k : ℝ) + 1 := hcast
  have hle_r : dyadicRight n k ≤ dyadicRight m j := by
    change ((k : ℝ) + 2) / (2 : ℝ) ^ n ≤ ((j : ℝ) + 2) / (2 : ℝ) ^ m
    have hcast : (k : ℝ) + 2 ≤ ((j : ℝ) + 2) * (2 : ℝ) ^ (n - m) := by exact_mod_cast hle_r_nat
    rw [div_le_iff₀ h2n_pos]
    calc (k : ℝ) + 2
        ≤ ((j : ℝ) + 2) * (2 : ℝ) ^ (n - m) := hcast
      _ = (((j : ℝ) + 2) / (2 : ℝ) ^ m) * (2 : ℝ) ^ n := by
            rw [hpow, ← mul_assoc, div_mul_cancel₀ _ h2m_pos.ne']
  exact Set.Icc_subset_Icc hle_l hle_r

private lemma dyadic_eq_of_inter_Ioo_nonempty {n j k : ℕ}
    (hne : (Set.Ioo (dyadicLeft n j) (dyadicRight n j) ∩
      Set.Ioo (dyadicLeft n k) (dyadicRight n k)).Nonempty) : j = k := by
  have hsub₁ := dyadic_subset_of_inter_Ioo_nonempty (m := n) (n := n) le_rfl hne
  have hsub₂ := dyadic_subset_of_inter_Ioo_nonempty (m := n) (n := n) le_rfl (by
    rwa [Set.inter_comm])
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmem₁ := hsub₁ (Set.left_mem_Icc.mpr (dyadicLeft_lt_dyadicRight n k).le)
  have hmem₂ := hsub₂ (Set.left_mem_Icc.mpr (dyadicLeft_lt_dyadicRight n j).le)
  have hjk : dyadicLeft n j ≤ dyadicLeft n k := hmem₁.1
  have hkj : dyadicLeft n k ≤ dyadicLeft n j := hmem₂.1
  change ((j : ℝ) + 1) / (2 : ℝ) ^ n ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n at hjk
  change ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ n at hkj
  have hle₁ : j + 1 ≤ k + 1 := by
    exact_mod_cast (div_le_div_iff_of_pos_right h2n_pos).mp hjk
  have hle₂ : k + 1 ≤ j + 1 := by
    exact_mod_cast (div_le_div_iff_of_pos_right h2n_pos).mp hkj
  omega

private lemma exists_dyadic_mem_subset_of_isOpen {G : Set (Set.Ioi (0 : ℝ))} (hG : IsOpen G)
    {x : Set.Ioi (0 : ℝ)} (hx : x ∈ G) :
    ∃ n k : ℕ, x ∈ Set.Icc (dyadicLeft n k) (dyadicRight n k) ∧
      Set.Icc (dyadicLeft n k) (dyadicRight n k) ⊆ G := by
  rw [isOpen_induced_iff] at hG
  rcases hG with ⟨U, hU, rfl⟩
  have hxU : (x : ℝ) ∈ U := hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (x : ℝ) hxU
  let δ : ℝ := min ε (x : ℝ)
  have hδ_pos : 0 < δ := lt_min hε x.2
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  have hn_inv : 1 / (2 : ℝ) ^ n < δ := by
    simpa only [one_div, inv_pow] using hn
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1_lt : 1 < (x : ℝ) * (2 : ℝ) ^ n := by
    have hlt : 1 / (2 : ℝ) ^ n < (x : ℝ) := hn_inv.trans_le (min_le_right _ _)
    exact (div_lt_iff₀ h2n_pos).mp hlt
  let m : ℕ := Nat.floor ((x : ℝ) * (2 : ℝ) ^ n)
  have hm_ge : 1 ≤ m := (Nat.one_le_floor_iff _).mpr h1_lt.le
  let k : ℕ := m - 1
  have hk_succ : k + 1 = m := Nat.sub_add_cancel hm_ge
  have hx_l : dyadicLeft n k ≤ x := by
    change ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ (x : ℝ)
    rw [div_le_iff₀ h2n_pos]
    have hcast : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hk_succ
    rw [hcast]
    exact Nat.floor_le (mul_nonneg x.2.le h2n_pos.le)
  have hx_r : x < dyadicRight n k := by
    change (x : ℝ) < ((k : ℝ) + 2) / (2 : ℝ) ^ n
    rw [lt_div_iff₀ h2n_pos]
    have hcast : (k : ℝ) + 2 = (m : ℝ) + 1 := by exact_mod_cast (by omega : k + 2 = m + 1)
    rw [hcast]
    exact Nat.lt_floor_add_one _
  refine ⟨n, k, ⟨hx_l, hx_r.le⟩, fun z hz ↦ ?_⟩
  have hz_l : ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ (z : ℝ) := hz.1
  have hz_r : (z : ℝ) ≤ ((k : ℝ) + 2) / (2 : ℝ) ^ n := hz.2
  have hx_l' : ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ (x : ℝ) := hx_l
  have hx_r' : (x : ℝ) < ((k : ℝ) + 2) / (2 : ℝ) ^ n := hx_r
  have hwidth : ((k : ℝ) + 2) / (2 : ℝ) ^ n - ((k : ℝ) + 1) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
    ring
  have hdist : dist (z : ℝ) (x : ℝ) < ε := by
    rw [Real.dist_eq, abs_lt]
    have h1 : -(1 / (2 : ℝ) ^ n) < (z : ℝ) - (x : ℝ) := by linarith [hwidth]
    have h2 : (z : ℝ) - (x : ℝ) ≤ 1 / (2 : ℝ) ^ n := by linarith [hwidth]
    have hε' : 1 / (2 : ℝ) ^ n < ε := hn_inv.trans_le (min_le_left _ _)
    exact ⟨by linarith, by linarith⟩
  exact hball hdist

/-- Every open subset `G` of `Set.Ioi (0 : ℝ)` is a countable union of nondegenerate closed
intervals `[a i, b i]` (`a i < b i`) whose open interiors `(a i, b i)` are pairwise disjoint. -/
theorem exists_countable_Icc_eq_of_isOpen {G : Set (Set.Ioi (0 : ℝ))} (hG : IsOpen G) :
    ∃ (ι : Type) (_ : Countable ι) (a b : ι → Set.Ioi (0 : ℝ)),
      (∀ i, a i < b i) ∧
      G = (⋃ i, Set.Icc (a i) (b i)) ∧
      Pairwise (Disjoint on fun i ↦ Set.Ioo (a i) (b i)) := by
  let P : ℕ × ℕ → Prop := fun p ↦
    Set.Icc (dyadicLeft p.1 p.2) (dyadicRight p.1 p.2) ⊆ G ∧
      ∀ m < p.1, ∀ j : ℕ,
        Set.Icc (dyadicLeft m j) (dyadicRight m j) ⊆ G →
        ¬ (Set.Icc (dyadicLeft p.1 p.2) (dyadicRight p.1 p.2) ⊆
          Set.Icc (dyadicLeft m j) (dyadicRight m j))
  let ι : Type := {p : ℕ × ℕ // P p}
  let a : ι → Set.Ioi (0 : ℝ) := fun i ↦ dyadicLeft i.1.1 i.1.2
  let b : ι → Set.Ioi (0 : ℝ) := fun i ↦ dyadicRight i.1.1 i.1.2
  refine ⟨ι, inferInstance, a, b, fun i ↦ dyadicLeft_lt_dyadicRight i.1.1 i.1.2, ?_, ?_⟩
  · refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion_subset fun i ↦ i.2.1)
    classical
    obtain ⟨n₀, k₀, hx₀, hsub₀⟩ := exists_dyadic_mem_subset_of_isOpen hG hx
    have hex : ∃ m : ℕ, ∃ j : ℕ,
        Set.Icc (dyadicLeft m j) (dyadicRight m j) ⊆ G ∧
        Set.Icc (dyadicLeft n₀ k₀) (dyadicRight n₀ k₀) ⊆
          Set.Icc (dyadicLeft m j) (dyadicRight m j) :=
      ⟨n₀, k₀, hsub₀, Set.Subset.rfl⟩
    let m : ℕ := Nat.find hex
    obtain ⟨j, hjG, hsub_mj⟩ := Nat.find_spec hex
    have hm_max : ∀ m' < m, ∀ j' : ℕ,
        Set.Icc (dyadicLeft m' j') (dyadicRight m' j') ⊆ G →
        ¬ (Set.Icc (dyadicLeft m j) (dyadicRight m j) ⊆
          Set.Icc (dyadicLeft m' j') (dyadicRight m' j')) := by
      intro m' hm' j' hj'G hsub'
      exact Nat.find_min hex hm' ⟨j', hj'G, hsub_mj.trans hsub'⟩
    exact Set.mem_iUnion.mpr ⟨⟨(m, j), hjG, hm_max⟩, hsub_mj hx₀⟩
  · intro i₁ i₂ hne
    dsimp only [onFun]
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hinter
    rcases lt_trichotomy i₁.1.1 i₂.1.1 with hlt | heq | hgt
    · exact i₂.2.2 i₁.1.1 hlt i₁.1.2 i₁.2.1
        (dyadic_subset_of_inter_Ioo_nonempty hlt.le hinter)
    · dsimp only [a, b] at hinter
      rw [heq] at hinter
      have hk : i₁.1.2 = i₂.1.2 := dyadic_eq_of_inter_Ioo_nonempty hinter
      exact hne (Subtype.ext (Prod.ext heq hk))
    · have hinter' : (Set.Ioo (dyadicLeft i₂.1.1 i₂.1.2) (dyadicRight i₂.1.1 i₂.1.2) ∩
          Set.Ioo (dyadicLeft i₁.1.1 i₁.1.2) (dyadicRight i₁.1.1 i₁.1.2)).Nonempty := by
        simpa only [Set.inter_comm] using hinter
      exact i₁.2.2 i₂.1.1 hgt i₂.1.2 i₂.2.1
        (dyadic_subset_of_inter_Ioo_nonempty hgt.le hinter')

/-- Given a countable family of intervals `Set.Icc (a i) (b i)` with `a i < b i` in
`Set.Ioi (0 : ℝ)`, the points in the union of closed intervals that do not lie in any open
interior `Set.Ioo (a i) (b i)` form a countable set. -/
theorem iUnion_Icc_sdiff_iUnion_Ioo_countable {ι : Type*} [Countable ι]
    {a b : ι → Set.Ioi (0 : ℝ)} (hab : ∀ i, a i < b i) :
    ((⋃ i, Set.Icc (a i) (b i)) \ (⋃ i, Set.Ioo (a i) (b i))).Countable := by
  have hsub : (⋃ i, Set.Icc (a i) (b i)) \ (⋃ i, Set.Ioo (a i) (b i)) ⊆
      ⋃ i, ({a i, b i} : Set (Set.Ioi (0 : ℝ))) := by
    intro x ⟨hx_Icc, hx_not_Ioo⟩
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_Icc
    have hx_not_i : x ∉ Set.Ioo (a i) (b i) :=
      fun h ↦ hx_not_Ioo (Set.mem_iUnion.mpr ⟨i, h⟩)
    have hx_sdiff : x ∈ Set.Icc (a i) (b i) \ Set.Ioo (a i) (b i) := ⟨hxi, hx_not_i⟩
    rw [Set.Icc_sdiff_Ioo_same (hab i).le] at hx_sdiff
    exact Set.mem_iUnion.mpr ⟨i, hx_sdiff⟩
  exact (Set.countable_iUnion fun i ↦
    ((Set.finite_singleton (b i)).insert (a i)).countable).mono hsub

end Papers.arxiv_2106_02784

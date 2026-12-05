module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thong Le, Dan Gusfield, "Matrix Chain
   Multiplication and Polygon Triangulation Revisited and Generalized", arXiv:2104.01777,
   https://arxiv.org/abs/2104.01777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01777.MonotoneTriangulation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridges, Cones, and Sub-Polygon Geometry (Section 2.1)

Formalization of bridges, cones, their non-crossing property and sharp cardinality bounds,
and cyclic arc algebra on induced sub-polygons for `arXiv:2104.01777` (Section 2 and
Section 2.1, `main.tex:356-418`).

## Main definitions

- `IsBridge`: an ordered pair `(u, v)` with `2 ≤ cwDist u v` such that `w u < w x` and
  `w v < w x` for every `x` strictly clockwise between `u` and `v` (`main.tex:391-394`).
- `bridges`: the finite set of all bridges of `P(n, w)`.
- `Cone`: either a degenerate cone `(u, v, none)` representing `P'(u, v)` or an apex cone
  `(u, v, some z)` with `z ∈ strictArc v u` and `w z < w u, w v` (`main.tex:405-417`).
- `Cone.subpolygon`: the vertex subset of `Fin n` defining the cone's sub-polygon.
- `subEmb`, `subWeight`, `subOptWeight`: canonical order embedding, induced weights, and
  optimal triangulation weight of a sub-polygon `S ⊆ Fin n` (`main.tex:356-358`).

## Main results

- `isBridge_nonCrossing`: no two bridges can cross (`main.tex:398-401`).
- `card_bridges_le`: an `n`-gon (`n ≥ 3`) with distinct weights has at most `n - 2` bridges
  (and hence at most `n - 1` bridges, `main.tex:401-402`).
- `card_cones_le`: an `n`-gon (`n ≥ 3`) with distinct weights has at most `(n - 2) ^ 2` cones
  (`main.tex:411-412`).
- `subOptWeight_split_bounds`: exact sub-polygon optimal weight splitting along any internal
  chord `(a, b)` of `S`.
-/

public section

namespace Papers.arxiv_2104_01777

/-! ### Section 1: Cyclic Arc Algebra and Order Embeddings -/

/-- Order characterization of `InStrictArc a b c`: it depends only on the linear order `<`. -/
theorem inStrictArc_iff_lt {n : ℕ} (a b c : Fin n) :
    InStrictArc a b c ↔ (a < b ∧ a < c ∧ c < b) ∨ (b < a ∧ (a < c ∨ c < b)) := by
  rw [inStrictArc_iff]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [cwDist_of_le hab.le]
    have hlt_false : ¬ (b < a) := not_lt.mpr hab.le
    simp only [hab, true_and, hlt_false, false_and, or_false]
    rcases lt_trichotomy a c with hac | rfl | hca
    · rw [cwDist_of_le hac.le]
      have : a.val < c.val := hac; have : a.val < b.val := hab
      constructor
      · intro h; refine ⟨hac, ?_⟩; change c.val < b.val; omega
      · intro h; have : c.val < b.val := h.2; omega
    · rw [cwDist_self]; simp
    · rw [cwDist_of_lt_symm hca]
      have : c.val < a.val := hca; have : b.val < n := b.isLt; have : a.val < b.val := hab
      constructor
      · intro h; omega
      · intro h; exact absurd h.1 (not_lt.mpr hca.le)
  · rw [cwDist_self]; simp
  · rw [cwDist_of_lt_symm hba]
    have hlt_false : ¬ (a < b) := not_lt.mpr hba.le
    simp only [hlt_false, false_and, hba, true_and, false_or]
    rcases lt_trichotomy a c with hac | rfl | hca
    · rw [cwDist_of_le hac.le]
      have : a.val < c.val := hac; have : c.val < n := c.isLt
      constructor
      · intro _; exact Or.inl hac
      · intro _; omega
    · rw [cwDist_self]; simp [hba.le]
    · rw [cwDist_of_lt_symm hca]
      have : c.val < a.val := hca; have : b.val < a.val := hba
      constructor
      · intro h; right; change c.val < b.val; omega
      · rintro (hac | hcb)
        · exact absurd hac (not_lt.mpr hca.le)
        · change c.val < b.val at hcb; omega

/-- Every order embedding `Fin m ↪o Fin n` preserves and reflects `InStrictArc`. -/
theorem inStrictArc_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n) (a b c : Fin m) :
    InStrictArc (e a) (e b) (e c) ↔ InStrictArc a b c := by
  rw [inStrictArc_iff_lt, inStrictArc_iff_lt]
  simp only [e.lt_iff_lt]

theorem mem_cwArc_of_inStrictArc {n : ℕ} {u v x : Fin n} (h : InStrictArc u v x) :
    x ∈ cwArc u v := by
  rw [mem_cwArc]; exact (inStrictArc_iff.mp h).2.le

theorem inStrictArc_of_mem_cwArc_ne {n : ℕ} {u v x : Fin n} (hmem : x ∈ cwArc u v)
    (hxu : x ≠ u) (hxv : x ≠ v) : InStrictArc u v x := by
  rw [mem_cwArc] at hmem
  rw [inStrictArc_iff]
  have hpos : 0 < cwDist u x := Nat.pos_of_ne_zero fun h ↦ hxu (cwDist_eq_zero_iff.mp h).symm
  have hne : cwDist u x ≠ cwDist u v := fun h ↦ hxv (by
    rw [← cwShift_cwDist u x, h, cwShift_cwDist u v])
  exact ⟨hpos, lt_of_le_of_ne hmem hne⟩

theorem not_mem_cwArc_of_inStrictArc {n : ℕ} {u v x : Fin n} (huv : u ≠ v)
    (hx : InStrictArc v u x) : x ∉ cwArc u v :=
  fun h ↦ not_inStrictArc_of_mem_cwArc huv h hx

theorem inStrictArc_ne_endpoints {n : ℕ} {u v x : Fin n} (h : InStrictArc u v x) : u ≠ v := by
  intro heq; subst heq; have := inStrictArc_iff.mp h; rw [cwDist_self] at this; omega

/-- If `cwDist a b + cwDist b c < n`, then `cwDist a c = cwDist a b + cwDist b c`. -/
theorem cwDist_add_of_sum_lt {n : ℕ} {a b c : Fin n} (h : cwDist a b + cwDist b c < n) :
    cwDist a c = cwDist a b + cwDist b c := by
  have hsh : cwShift (cwDist a b + cwDist b c) a = c := by
    calc cwShift (cwDist a b + cwDist b c) a
        = cwShift (cwDist b c) (cwShift (cwDist a b) a) := (cwShift_add _ _ _).symm
      _ = cwShift (cwDist b c) b := by rw [cwShift_cwDist]
      _ = c := cwShift_cwDist b c
  have h0 := cwDist_cwShift_self a (k := cwDist a b + cwDist b c) h
  rwa [hsh] at h0

/-- If `0 < cwDist a b`, `0 < cwDist b c`, and `cwDist a b + cwDist b c < n`, then
`InStrictArc a c b`. -/
theorem inStrictArc_of_sum_lt {n : ℕ} {a b c : Fin n}
    (h1 : 0 < cwDist a b) (h2 : 0 < cwDist b c) (hsum : cwDist a b + cwDist b c < n) :
    InStrictArc a c b := by
  rw [inStrictArc_iff, cwDist_add_of_sum_lt hsum]; omega

theorem inStrictArc_trans_left {n : ℕ} {u v x y : Fin n}
    (hx : InStrictArc u v x) (hy : InStrictArc u x y) : InStrictArc u v y := by
  rw [inStrictArc_iff] at hx hy ⊢
  exact ⟨hy.1, lt_trans hy.2 hx.2⟩

theorem inStrictArc_trans_right {n : ℕ} {u v x y : Fin n}
    (hx : InStrictArc u v x) (hy : InStrictArc x v y) : InStrictArc u v y := by
  have h1 := cwDist_add_of_inStrictArc hx
  have h2 := cwDist_add_of_inStrictArc hy
  have hxh := inStrictArc_iff.mp hx
  have hyh := inStrictArc_iff.mp hy
  have hsh : cwShift (cwDist u x + cwDist x y) u = y := by
    calc cwShift (cwDist u x + cwDist x y) u
        = cwShift (cwDist x y) (cwShift (cwDist u x) u) := (cwShift_add _ _ _).symm
      _ = cwShift (cwDist x y) x := by rw [cwShift_cwDist]
      _ = y := cwShift_cwDist x y
  have hd_uy : cwDist u y = cwDist u x + cwDist x y := by
    have hlt_n : cwDist u v < n := cwDist_lt u v
    have h0 := cwDist_cwShift_self u (k := cwDist u x + cwDist x y) (by omega)
    rwa [hsh] at h0
  rw [inStrictArc_iff]
  omega

theorem inStrictArc_trichotomy {n : ℕ} {u v x y : Fin n}
    (hx : InStrictArc u v x) (hy : InStrictArc u v y) :
    x = y ∨ InStrictArc u y x ∨ InStrictArc u x y := by
  have hx' := inStrictArc_iff.mp hx
  have hy' := inStrictArc_iff.mp hy
  rcases lt_trichotomy (cwDist u x) (cwDist u y) with hlt | heq | hgt
  · right; left; exact inStrictArc_iff.mpr ⟨hx'.1, hlt⟩
  · left; rw [← cwShift_cwDist u x, heq, cwShift_cwDist u y]
  · right; right; exact inStrictArc_iff.mpr ⟨hy'.1, hgt⟩

theorem inStrictArc_right_of_lt_cwDist {n : ℕ} {u v x y : Fin n}
    (hx : InStrictArc u v x) (hy : InStrictArc u v y) (hxy : cwDist u x < cwDist u y) :
    InStrictArc x v y := by
  have hx' := inStrictArc_iff.mp hx
  have hy' := inStrictArc_iff.mp hy
  have h1 := cwDist_add_of_inStrictArc hx
  have hsh : cwShift (cwDist u y - cwDist u x) x = y := by
    calc cwShift (cwDist u y - cwDist u x) x
        = cwShift (cwDist u y - cwDist u x) (cwShift (cwDist u x) u) := by rw [cwShift_cwDist]
      _ = cwShift (cwDist u x + (cwDist u y - cwDist u x)) u := cwShift_add _ _ _
      _ = cwShift (cwDist u y) u := by congr 1; omega
      _ = y := cwShift_cwDist u y
  have hxy_d : cwDist x y = cwDist u y - cwDist u x := by
    have hlt_n : cwDist u y < n := cwDist_lt u y
    have h0 := cwDist_cwShift_self x (k := cwDist u y - cwDist u x) (by omega)
    rwa [hsh] at h0
  rw [inStrictArc_iff]
  omega

theorem inStrictArc_left_or_right {n : ℕ} {u v x y : Fin n}
    (hx : InStrictArc u v x) (hy : InStrictArc u v y) (hne : y ≠ x) :
    InStrictArc u x y ∨ InStrictArc x v y := by
  rcases inStrictArc_trichotomy hx hy with h | h | h
  · exact absurd h.symm hne
  · right; exact inStrictArc_right_of_lt_cwDist hx hy (inStrictArc_iff.mp h).2
  · left; exact h

theorem mem_cwArc_or_mem_cwArc_of_inStrictArc {n : ℕ} {u v x y : Fin n}
    (hx : InStrictArc u v x) (hy : y ∈ cwArc u v) :
    y ∈ cwArc u x ∨ y ∈ cwArc x v := by
  by_cases hyu : y = u
  · left; rw [hyu, mem_cwArc, cwDist_self]; exact Nat.zero_le _
  · by_cases hyv : y = v
    · right; rw [hyv, mem_cwArc]
    · by_cases hyx : y = x
      · left; rw [hyx, mem_cwArc]
      · rcases inStrictArc_left_or_right hx (inStrictArc_of_mem_cwArc_ne hy hyu hyv) hyx with h | h
        · left; exact mem_cwArc_of_inStrictArc h
        · right; exact mem_cwArc_of_inStrictArc h

theorem cwArc_inter_cwArc_left {n : ℕ} {u v x : Fin n} (hx : InStrictArc u v x) :
    cwArc u v ∩ cwArc u x = cwArc u x := by
  ext y
  simp only [Finset.mem_inter, mem_cwArc, and_iff_right_iff_imp]
  intro hy
  exact le_trans hy (inStrictArc_iff.mp hx).2.le

theorem cwArc_inter_cwArc_right {n : ℕ} {u v x : Fin n} (hx : InStrictArc u v x) :
    cwArc u v ∩ cwArc x v = cwArc x v := by
  ext y
  simp only [Finset.mem_inter, and_iff_right_iff_imp]
  intro hy
  by_cases hyx : y = x
  · rw [hyx]; exact mem_cwArc_of_inStrictArc hx
  · by_cases hyv : y = v
    · rw [hyv, mem_cwArc]
    · exact mem_cwArc_of_inStrictArc
        (inStrictArc_trans_right hx (inStrictArc_of_mem_cwArc_ne hy hyx hyv))

theorem cwArc_inter_cwArc_wrap {n : ℕ} {u v x : Fin n} (hx : InStrictArc u v x) :
    cwArc u v ∩ cwArc x u = insert u (cwArc x v) := by
  have huv : u ≠ v := inStrictArc_ne_endpoints hx
  have hxu : x ≠ u := inStrictArc_ne_left hx
  have hxv : x ≠ v := inStrictArc_ne_right hx
  ext y
  simp only [Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hyu : y = u
    · exact Or.inl hyu
    · right
      rcases mem_cwArc_or_mem_cwArc_of_inStrictArc hx h1 with hux | hxv'
      · by_cases hyx : y = x
        · rw [hyx, mem_cwArc, cwDist_self]; exact Nat.zero_le _
        · exfalso
          exact not_inStrictArc_of_mem_cwArc hxu h2 (inStrictArc_of_mem_cwArc_ne hux hyu hyx)
      · exact hxv'
  · rintro (rfl | hxv')
    · exact ⟨by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _, by rw [mem_cwArc]⟩
    · refine ⟨(Finset.mem_inter.mp ((cwArc_inter_cwArc_right hx).symm ▸ hxv')).1, ?_⟩
      by_cases hyx : y = x
      · rw [hyx, mem_cwArc, cwDist_self]; exact Nat.zero_le _
      · by_cases hyv : y = v
        · rw [hyv, mem_cwArc]
          have h1 := cwDist_add_of_inStrictArc hx
          have h2 := cwDist_add_symm hxu
          have h3 := cwDist_lt u v
          omega
        · have hy_xv : InStrictArc x v y := inStrictArc_of_mem_cwArc_ne hxv' hyx hyv
          have hxv_lt : cwDist x v < cwDist x u := by
            have h1 := cwDist_add_of_inStrictArc hx
            have h2 := cwDist_add_symm hxu
            have h3 := cwDist_lt u v
            have h4 := (inStrictArc_iff.mp hx).1
            omega
          rw [mem_cwArc]
          exact le_trans (inStrictArc_iff.mp hy_xv).2.le hxv_lt.le

theorem cwArc_inter_cwArc_wrap_left {n : ℕ} {u v x : Fin n} (hx : InStrictArc u v x) :
    cwArc u v ∩ cwArc v x = insert v (cwArc u x) := by
  have huv : u ≠ v := inStrictArc_ne_endpoints hx
  have hxu : x ≠ u := inStrictArc_ne_left hx
  have hxv : x ≠ v := inStrictArc_ne_right hx
  ext y
  simp only [Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hyv : y = v
    · exact Or.inl hyv
    · right
      rcases mem_cwArc_or_mem_cwArc_of_inStrictArc hx h1 with hux | hxv'
      · exact hux
      · by_cases hyx : y = x
        · rw [hyx, mem_cwArc]
        · exfalso
          exact not_inStrictArc_of_mem_cwArc hxv.symm h2 (inStrictArc_of_mem_cwArc_ne hxv' hyx hyv)
  · rintro (rfl | hux)
    · exact ⟨by rw [mem_cwArc], by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _⟩
    · refine ⟨(Finset.mem_inter.mp ((cwArc_inter_cwArc_left hx).symm ▸ hux)).1, ?_⟩
      by_cases hyx : y = x
      · rw [hyx, mem_cwArc]
      · have hvu_lt : cwDist v u < cwDist v x := by
          have h1 := cwDist_add_of_inStrictArc hx
          have h2 := cwDist_add_symm huv
          have h3 := cwDist_add_symm hxv
          have h4 := (inStrictArc_iff.mp hx).1
          omega
        by_cases hyu : y = u
        · rw [hyu, mem_cwArc]; exact hvu_lt.le
        · have hy_ux : InStrictArc u x y := inStrictArc_of_mem_cwArc_ne hux hyu hyx
          have hvu_in : InStrictArc v x u := inStrictArc_iff.mpr
            ⟨Nat.pos_of_ne_zero fun h ↦ huv (cwDist_eq_zero_iff.mp h).symm, hvu_lt⟩
          exact mem_cwArc_of_inStrictArc (inStrictArc_trans_right hvu_in hy_ux)

/-! ### Section 2: Extending Non-Crossing Diagonals to Triangulations -/

/-- Any pairwise non-crossing set of internal edges of `P(n)` (`n ≥ 3`) extends to a full
triangulation `T : Triangulation n`. -/
theorem exists_triangulation_superset {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hInt : ∀ e ∈ E, IsInternalEdge e)
    (hNC : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ Crosses e₁ e₂) :
    ∃ T : Triangulation n, E ⊆ T.diags := by
  let allInt : Finset (Sym2 (Fin n)) := Finset.univ.filter IsInternalEdge
  have hsub : ∀ k, ∀ E : Finset (Sym2 (Fin n)), (allInt \ E).card = k →
      (∀ e ∈ E, IsInternalEdge e) → (∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ Crosses e₁ e₂) →
      ∃ T : Triangulation n, E ⊆ T.diags := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro E hk hI hN
      by_cases hex : ∃ e : Sym2 (Fin n), IsInternalEdge e ∧ e ∉ E ∧ ∀ d ∈ E, ¬ Crosses e d
      · obtain ⟨e, heI, henot, heNC⟩ := hex
        have he_all : e ∈ allInt := by simp [allInt, heI]
        have hlt : (allInt \ insert e E).card < k := by
          rw [← hk, Finset.sdiff_insert]
          exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨he_all, henot⟩)
        have hI' : ∀ d ∈ insert e E, IsInternalEdge d := by
          intro d hd; rcases Finset.mem_insert.mp hd with rfl | hd'
          · exact heI
          · exact hI d hd'
        have hN' : ∀ d₁ ∈ insert e E, ∀ d₂ ∈ insert e E, ¬ Crosses d₁ d₂ := by
          intro d₁ hd₁ d₂ hd₂
          rcases Finset.mem_insert.mp hd₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hd₂ with rfl | h2
          · exact crosses_irrefl _
          · exact heNC d₂ h2
          · exact fun hc ↦ heNC d₁ h1 (crosses_symm.mp hc)
          · exact hN d₁ h1 d₂ h2
        obtain ⟨T, hT⟩ := ih (allInt \ insert e E).card hlt (insert e E) rfl hI' hN'
        exact ⟨T, fun d hd ↦ hT (Finset.mem_insert_of_mem hd)⟩
      · push Not at hex
        refine ⟨⟨E, hI, hN, ?_⟩, Finset.Subset.refl E⟩
        intro e heI hnc
        by_contra hnot
        obtain ⟨d, hd, hc⟩ := hex e heI hnot
        exact hnc d hd hc
  exact hsub (allInt \ E).card E rfl hInt hNC

/-- Any pairwise non-crossing set of internal diagonals of `P(n)` (`n ≥ 3`) has cardinality at
most `n - 3`. -/
theorem card_nonCrossing_internal_le {n : ℕ} (hn : 3 ≤ n) (E : Finset (Sym2 (Fin n)))
    (hInt : ∀ e ∈ E, IsInternalEdge e)
    (hNC : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ Crosses e₁ e₂) :
    E.card ≤ n - 3 := by
  obtain ⟨T, hT⟩ := exists_triangulation_superset E hInt hNC
  calc E.card ≤ T.diags.card := Finset.card_le_card hT
    _ = n - 3 := Triangulation.card_diags hn T

/-! ### Section 3: Bridges and Cones (`main.tex:391-418`) -/

/-- A bridge `(u, v)` of `P(n, w)` (`main.tex:391-394`): an ordered pair of vertices with at
least one vertex strictly clockwise between `u` and `v` (`2 ≤ cwDist u v`), such that every
vertex `x` strictly clockwise from `u` to `v` satisfies `w u < w x` and `w v < w x`. -/
def IsBridge {n : ℕ} (w : Fin n → ℝ) (u v : Fin n) : Prop :=
  2 ≤ cwDist u v ∧ ∀ x : Fin n, InStrictArc u v x → w u < w x ∧ w v < w x

theorem isBridge_iff {n : ℕ} {w : Fin n → ℝ} {u v : Fin n} :
    IsBridge w u v ↔
      2 ≤ cwDist u v ∧ ∀ x : Fin n, InStrictArc u v x → w u < w x ∧ w v < w x :=
  Iff.rfl

theorem IsBridge.ne {n : ℕ} {w : Fin n → ℝ} {u v : Fin n} (h : IsBridge w u v) : u ≠ v := by
  intro heq; subst heq; have := h.1; rw [cwDist_self] at this; omega

/-- No two bridges can cross (`main.tex:398-401`). -/
theorem isBridge_nonCrossing {n : ℕ} {w : Fin n → ℝ} {u v p q : Fin n}
    (h1 : IsBridge w u v) (h2 : IsBridge w p q) :
    ¬ Crosses s(u, v) s(p, q) := by
  intro hc
  have huv : u ≠ v := h1.ne
  have hpq : p ≠ q := h2.ne
  have hc2 : Crosses s(p, q) s(u, v) := crosses_symm.mp hc
  rw [crosses_mk, crossesPair_iff_strictArc huv] at hc
  rw [crosses_mk, crossesPair_iff_strictArc hpq] at hc2
  rcases hc with ⟨hp1, _⟩ | ⟨hq1, _⟩
  · have hup := (h1.2 p hp1).1
    have hvp := (h1.2 p hp1).2
    rcases hc2 with ⟨hu2, _⟩ | ⟨hv2, _⟩
    · linarith [(h2.2 u hu2).1]
    · linarith [(h2.2 v hv2).1]
  · have huq := (h1.2 q hq1).1
    have hvq := (h1.2 q hq1).2
    rcases hc2 with ⟨hu2, _⟩ | ⟨hv2, _⟩
    · linarith [(h2.2 u hu2).2]
    · linarith [(h2.2 v hv2).2]

/-- If both `(u, v)` and `(v, u)` are bridges, or if `(u, v)` is a boundary bridge
(`cwDist u v = n - 1`), then `{u, v}` consists of the two smallest-weight vertices
(`main.tex:399-401`). -/
theorem isBridge_both_or_boundary_eq_minTwo {n : ℕ} {w : Fin n → ℝ}
    {u v : Fin n} (huv : u ≠ v) (hmin : ∀ x : Fin n, x ≠ u → x ≠ v → w u < w x ∧ w v < w x)
    {v₁ v₂ : Fin n} (hv₁ : IsMinVert w v₁) (hv₂ : IsSecondMinVert w v₁ v₂) :
    (u = v₁ ∧ v = v₂) ∨ (u = v₂ ∧ v = v₁) := by
  have hv₁' := isMinVert_iff.mp hv₁
  have hv₂' := isSecondMinVert_iff.mp hv₂
  have hv1_in : v₁ = u ∨ v₁ = v := by
    by_contra h; push Not at h
    linarith [(hmin v₁ h.1 h.2).1, hv₁' u h.1.symm]
  rcases hv1_in with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    by_contra hne
    have h2 : w v < w v₂ := (hmin v₂ hv₂'.1 (Ne.symm hne)).2
    have h1 : w v₂ < w v := hv₂'.2 v huv.symm hne
    linarith
  · right
    refine ⟨?_, rfl⟩
    by_contra hne
    have h2 : w u < w v₂ := (hmin v₂ (Ne.symm hne) hv₂'.1).1
    have h1 : w v₂ < w u := hv₂'.2 u huv hne
    linarith

/-- The finite set of all bridges of `P(n, w)`. -/
noncomputable def bridges {n : ℕ} (w : Fin n → ℝ) : Finset (Fin n × Fin n) :=
  let _ := Classical.decPred (fun p : Fin n × Fin n ↦ IsBridge w p.1 p.2)
  Finset.univ.filter (fun p ↦ IsBridge w p.1 p.2)

theorem mem_bridges_iff {n : ℕ} {w : Fin n → ℝ} {p : Fin n × Fin n} :
    p ∈ bridges w ↔ IsBridge w p.1 p.2 := by
  classical
  simp [bridges]

/-- Sharp bridge count (`main.tex:401-402`): every convex `n`-gon (`n ≥ 3`) with distinct
vertex weights has at most `n - 2` bridges. -/
theorem card_bridges_le {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ} (hw : Function.Injective w) :
    (bridges w).card ≤ n - 2 := by
  let v₁ := rankVert w ⟨0, by omega⟩
  let v₂ := rankVert w ⟨1, by omega⟩
  have hv₁ : IsMinVert w v₁ := rankVert_isMinVert (by omega) hw
  have hv₂ : IsSecondMinVert w v₁ v₂ := rankVert_isSecondMinVert (by omega) hw
  have hv₂_ne : v₂ ≠ v₁ := (isSecondMinVert_iff.mp hv₂).1
  let intB : Finset (Fin n × Fin n) :=
    (bridges w).filter (fun p ↦ IsInternalEdge s(p.1, p.2))
  let bdB : Finset (Fin n × Fin n) :=
    (bridges w).filter (fun p ↦ ¬ IsInternalEdge s(p.1, p.2))
  have hdisj : Disjoint intB bdB :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hpart : (bridges w).card = intB.card + bdB.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext p; simp only [Finset.mem_union, intB, bdB, Finset.mem_filter]; tauto
  let E : Finset (Sym2 (Fin n)) := intB.image (fun p ↦ s(p.1, p.2))
  have hE_card : E.card ≤ n - 3 := by
    apply card_nonCrossing_internal_le hn E
    · intro e he
      rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2
    · intro e₁ he₁ e₂ he₂
      rcases Finset.mem_image.mp he₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨p₂, hp₂, rfl⟩
      exact isBridge_nonCrossing (mem_bridges_iff.mp (Finset.mem_filter.mp hp₁).1)
        (mem_bridges_iff.mp (Finset.mem_filter.mp hp₂).1)
  have hbd_char : ∀ p ∈ bdB, (p = (v₁, v₂) ∨ p = (v₂, v₁)) ∧ cwDist p.1 p.2 = n - 1 := by
    intro ⟨u, v⟩ hp
    simp only [bdB, Finset.mem_filter, mem_bridges_iff] at hp
    have huv : u ≠ v := hp.1.ne
    have hsum := cwDist_add_symm huv
    have hdist_vu : cwDist v u = 1 := by
      by_contra hne1
      apply hp.2
      rw [isInternalEdge_mk_iff]
      have hpos : 0 < cwDist v u := Nat.pos_of_ne_zero fun h ↦ huv.symm (cwDist_eq_zero_iff.mp h)
      exact ⟨huv, hp.1.1, by omega⟩
    have hdist_uv : cwDist u v = n - 1 := by omega
    have hmin : ∀ x : Fin n, x ≠ u → x ≠ v → w u < w x ∧ w v < w x := by
      intro x hxu hxv
      apply hp.1.2 x
      rw [inStrictArc_iff]
      have hpos : 0 < cwDist u x := Nat.pos_of_ne_zero fun h ↦ hxu (cwDist_eq_zero_iff.mp h).symm
      have hne : cwDist u x ≠ n - 1 := fun h ↦ hxv (by
        rw [← cwShift_cwDist u x, h, ← hdist_uv, cwShift_cwDist])
      have hlt : cwDist u x < n := cwDist_lt u x
      omega
    rcases isBridge_both_or_boundary_eq_minTwo huv hmin hv₁ hv₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl rfl, hdist_uv⟩
    · exact ⟨Or.inr rfl, hdist_uv⟩
  have hdup_char : ∀ p q : Fin n × Fin n, p ∈ intB → q ∈ intB → p ≠ q →
      s(p.1, p.2) = s(q.1, q.2) →
      (p = (v₁, v₂) ∧ q = (v₂, v₁)) ∨ (p = (v₂, v₁) ∧ q = (v₁, v₂)) := by
    intro ⟨u, v⟩ ⟨a, b⟩ hp hq hne hsym
    simp only [intB, Finset.mem_filter, mem_bridges_iff] at hp hq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · have huv : u ≠ v := hp.1.ne
      have hmin : ∀ x : Fin n, x ≠ u → x ≠ v → w u < w x ∧ w v < w x := by
        intro x hxu hxv
        rcases mem_cwArc_or_inStrictArc huv x with hx1 | hx2
        · exact hp.1.2 x (inStrictArc_of_mem_cwArc_ne hx1 hxu hxv)
        · have h := hq.1.2 x hx2; exact ⟨h.2, h.1⟩
      rcases isBridge_both_or_boundary_eq_minTwo huv hmin hv₁ hv₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  by_cases hbd_empty : bdB = ∅
  · have hint_le : intB.card ≤ E.card + 1 := by
      by_cases hboth : (v₁, v₂) ∈ intB ∧ (v₂, v₁) ∈ intB
      · have hcard_er : (intB.erase (v₂, v₁)).card ≤ E.card := by
          have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2))
              (intB.erase (v₂, v₁) : Set (Fin n × Fin n)) := by
            intro p hp q hq heq
            by_contra hne
            rw [Finset.mem_coe, Finset.mem_erase] at hp hq
            rcases hdup_char p q hp.2 hq.2 hne heq with ⟨_, hq'⟩ | ⟨hp', _⟩
            · exact hq.1 hq'
            · exact hp.1 hp'
          calc (intB.erase (v₂, v₁)).card
              = ((intB.erase (v₂, v₁)).image (fun p ↦ s(p.1, p.2))).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ E.card := Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
        have h1 := Finset.card_erase_add_one hboth.2
        omega
      · have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2))
            (intB : Set (Fin n × Fin n)) := by
          intro p hp q hq heq
          by_contra hne
          rcases hdup_char p q hp hq hne heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hboth ⟨hp, hq⟩
          · exact hboth ⟨hq, hp⟩
        have hEq : intB.card = E.card := (Finset.card_image_of_injOn hinj).symm
        omega
    rw [hpart, hbd_empty, Finset.card_empty]
    omega
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hbd_empty
    have hbd_le : bdB.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rcases hbd_char a ha with ⟨ha1 | ha1, had⟩ <;> rcases hbd_char b hb with ⟨hb1 | hb1, hbd⟩
      · rw [ha1, hb1]
      · exfalso; rw [ha1] at had; rw [hb1] at hbd; dsimp only at had hbd
        have hsum := cwDist_add_symm hv₂_ne.symm; omega
      · exfalso; rw [ha1] at had; rw [hb1] at hbd; dsimp only at had hbd
        have hsum := cwDist_add_symm hv₂_ne.symm; omega
      · rw [ha1, hb1]
    have hnot_int12 : ¬ IsInternalEdge s(v₁, v₂) := by
      rcases hbd_char p₀ hp₀ with ⟨rfl | rfl, _⟩
      · exact (Finset.mem_filter.mp hp₀).2
      · rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp hp₀).2
    have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2)) (intB : Set (Fin n × Fin n)) := by
      intro p hp q hq heq
      by_contra hne
      rcases hdup_char p q hp hq hne heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hnot_int12 (Finset.mem_filter.mp hp).2
      · exact hnot_int12 (Finset.mem_filter.mp hq).2
    have hint_eq : intB.card = E.card := (Finset.card_image_of_injOn hinj).symm
    omega

/-- Corollary (`main.tex:401-402`): an `n`-gon (`n ≥ 3`) with distinct weights has at most
`n - 1` bridges. -/
theorem card_bridges_le_sub_one {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) : (bridges w).card ≤ n - 1 :=
  le_trans (card_bridges_le hn hw) (by omega)

/-- A cone `(u, v, k)` of `P(n, w)` (`main.tex:405-417`):
- `apex = none` (`k = 0`) represents the sub-polygon `P'(u, v) = cwArc u v`.
- `apex = some z` (`k = z`) represents `P'(u, v) ∪ {z}` with `z ∈ strictArc v u` and
  `w z < w u`, `w z < w v`. -/
@[ext] structure Cone {n : ℕ} (w : Fin n → ℝ) where
  /-- Clockwise start vertex of the defining bridge. -/
  u : Fin n
  /-- Clockwise end vertex of the defining bridge. -/
  v : Fin n
  /-- Optional apex vertex `z ∈ strictArc v u` (`none` encodes `k = 0`). -/
  apex : Option (Fin n)
  /-- `(u, v)` is a bridge of `P(n, w)`. -/
  isBridge : IsBridge w u v
  /-- If present, the apex `z` lies strictly on the complement arc and has strictly smaller
  weight than both `u` and `v`. -/
  apex_valid : ∀ z, apex = some z → InStrictArc v u z ∧ w z < w u ∧ w z < w v

/-- The vertex subset of `Fin n` defining the sub-polygon of a cone `c` (`main.tex:407-410`). -/
def Cone.subpolygon {n : ℕ} {w : Fin n → ℝ} (c : Cone w) : Finset (Fin n) :=
  match c.apex with
  | none => cwArc c.u c.v
  | some z => insert z (cwArc c.u c.v)

theorem Cone.subpolygon_none {n : ℕ} {w : Fin n → ℝ} (c : Cone w) (h : c.apex = none) :
    c.subpolygon = cwArc c.u c.v := by
  unfold Cone.subpolygon; rw [h]

theorem Cone.subpolygon_some {n : ℕ} {w : Fin n → ℝ} (c : Cone w) {z : Fin n}
    (h : c.apex = some z) :
    c.subpolygon = insert z (cwArc c.u c.v) := by
  unfold Cone.subpolygon; rw [h]

/-- Every cone sub-polygon has at least 3 vertices (and at least 4 if it has an apex). -/
theorem Cone.three_le_card_subpolygon {n : ℕ} {w : Fin n → ℝ} (c : Cone w) :
    3 ≤ c.subpolygon.card := by
  have hcw : 3 ≤ (cwArc c.u c.v).card := by
    rw [card_cwArc]; have := c.isBridge.1; omega
  cases h : c.apex with
  | none => rw [c.subpolygon_none h]; exact hcw
  | some z =>
    rw [c.subpolygon_some h]
    exact le_trans hcw (Finset.card_le_card (Finset.subset_insert z _))

theorem Cone.four_le_card_subpolygon_of_some {n : ℕ} {w : Fin n → ℝ} (c : Cone w) {z : Fin n}
    (h : c.apex = some z) :
    4 ≤ c.subpolygon.card := by
  have huv : c.u ≠ c.v := c.isBridge.ne
  have hz_in : InStrictArc c.v c.u z := (c.apex_valid z h).1
  have hz_not : z ∉ cwArc c.u c.v := not_mem_cwArc_of_inStrictArc huv hz_in
  rw [c.subpolygon_some h, Finset.card_insert_of_notMem hz_not, card_cwArc]
  have := c.isBridge.1; omega

/-- The finite set of all cone descriptors `(u, v, apex)` of `P(n, w)`. -/
noncomputable def coneDescriptors {n : ℕ} (w : Fin n → ℝ) :
    Finset (Fin n × Fin n × Option (Fin n)) :=
  let _ := Classical.decPred (fun t : Fin n × Fin n × Option (Fin n) ↦
    IsBridge w t.1 t.2.1 ∧
      ∀ z, t.2.2 = some z → InStrictArc t.2.1 t.1 z ∧ w z < w t.1 ∧ w z < w t.2.1)
  Finset.univ.filter (fun t ↦
    IsBridge w t.1 t.2.1 ∧
      ∀ z, t.2.2 = some z → InStrictArc t.2.1 t.1 z ∧ w z < w t.1 ∧ w z < w t.2.1)

theorem mem_coneDescriptors_iff {n : ℕ} {w : Fin n → ℝ} {t : Fin n × Fin n × Option (Fin n)} :
    t ∈ coneDescriptors w ↔
      IsBridge w t.1 t.2.1 ∧
        ∀ z, t.2.2 = some z → InStrictArc t.2.1 t.1 z ∧ w z < w t.1 ∧ w z < w t.2.1 := by
  classical
  unfold coneDescriptors
  simp

noncomputable instance Cone.fintype {n : ℕ} (w : Fin n → ℝ) : Fintype (Cone w) :=
  Fintype.ofEquiv (coneDescriptors w)
    { toFun := fun ⟨⟨u, v, a⟩, h⟩ ↦
        have h' := mem_coneDescriptors_iff.mp h
        ⟨u, v, a, h'.1, h'.2⟩
      invFun := fun c ↦ ⟨(c.u, c.v, c.apex), mem_coneDescriptors_iff.mpr ⟨c.isBridge, c.apex_valid⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }

/-- Quadratic upper bound on the total number of cones (`main.tex:411-412`): every convex
`n`-gon (`n ≥ 3`) with distinct weights has at most `(n - 2) ^ 2` cones. -/
theorem card_cones_le {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ} (hw : Function.Injective w) :
    Fintype.card (Cone w) ≤ (n - 2) ^ 2 := by
  classical
  have hcard_eq : Fintype.card (Cone w) = (coneDescriptors w).card := by
    rw [Fintype.card_of_bijective (f := fun c : Cone w ↦
      (⟨(c.u, c.v, c.apex), mem_coneDescriptors_iff.mpr ⟨c.isBridge, c.apex_valid⟩⟩ :
        coneDescriptors w))]
    · exact Fintype.card_coe _
    · refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨⟨u, v, a⟩, h⟩ ↦ ?_⟩
      · have h' := congrArg Subtype.val h
        simp only [Prod.mk.injEq] at h'
        exact Cone.ext h'.1 h'.2.1 h'.2.2
      · have h' := mem_coneDescriptors_iff.mp h
        exact ⟨⟨u, v, a, h'.1, h'.2⟩, rfl⟩
  rw [hcard_eq]
  have hsub : coneDescriptors w ⊆
      (bridges w).biUnion (fun p ↦
        (insert (none : Option (Fin n)) ((strictArc p.2 p.1).image some)).image
          (fun a ↦ (p.1, p.2, a))) := by
    intro ⟨u, v, a⟩ ht
    rw [mem_coneDescriptors_iff] at ht
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert, mem_bridges_iff]
    refine ⟨(u, v), ht.1, a, ?_, rfl⟩
    cases a with
    | none => exact Or.inl rfl
    | some z =>
      right
      exact ⟨z, mem_strictArc.mpr (ht.2 z rfl).1, rfl⟩
  have hfiber : ∀ p ∈ bridges w,
      ((insert (none : Option (Fin n)) ((strictArc p.2 p.1).image some)).image
        (fun a ↦ (p.1, p.2, a))).card ≤ n - 2 := by
    intro ⟨u, v⟩ hp
    have hb : IsBridge w u v := mem_bridges_iff.mp hp
    have huv : u ≠ v := hb.ne
    have hsum := cwDist_add_symm huv
    have hsa : (strictArc v u).card ≤ n - 3 := by
      rw [card_strictArc huv.symm]; have := hb.1; omega
    calc ((insert (none : Option (Fin n)) ((strictArc v u).image some)).image
            (fun a ↦ (u, v, a))).card
        ≤ (insert (none : Option (Fin n)) ((strictArc v u).image some)).card :=
          Finset.card_image_le
      _ ≤ ((strictArc v u).image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ (strictArc v u).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ n - 2 := by omega
  calc (coneDescriptors w).card
      ≤ ((bridges w).biUnion (fun p ↦
          (insert (none : Option (Fin n)) ((strictArc p.2 p.1).image some)).image
            (fun a ↦ (p.1, p.2, a)))).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ bridges w,
          ((insert (none : Option (Fin n)) ((strictArc p.2 p.1).image some)).image
            (fun a ↦ (p.1, p.2, a))).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ bridges w, (n - 2) := Finset.sum_le_sum hfiber
    _ = (bridges w).card * (n - 2) := by simp
    _ ≤ (n - 2) * (n - 2) := Nat.mul_le_mul_right (n - 2) (card_bridges_le hn hw)
    _ = (n - 2) ^ 2 := by ring

/-! ### Section 4: Induced Sub-Polygons and Optimal Weight Splitting (`main.tex:356-380`) -/

/-- Canonical order embedding of a sub-polygon `S : Finset (Fin n)` into `Fin n`
(`main.tex:356-357`). -/
noncomputable def subEmb {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪o Fin n :=
  S.orderEmbOfFin rfl

theorem subEmb_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) : subEmb S i ∈ S :=
  S.orderEmbOfFin_mem rfl i

theorem subEmb_range {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ : Finset (Fin S.card)).image (subEmb S) = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact subEmb_mem S i
  · intro hx
    have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    exact hmem

/-- Induced vertex weights on sub-polygon `S`. -/
noncomputable def subWeight {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) : Fin S.card → ℝ :=
  w ∘ subEmb S

@[simp]
theorem subWeight_apply {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin S.card) :
    subWeight w S i = w (subEmb S i) := by
  unfold subWeight; rfl

/-- Optimal triangulation weight of a sub-polygon `S` (`3 ≤ S.card`). -/
noncomputable def subOptWeight {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (S : Finset (Fin n)) (hS : 3 ≤ S.card) : ℝ :=
  optWeight f (subWeight w S) hS

theorem subOptWeight_eq {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (S : Finset (Fin n)) (hS : 3 ≤ S.card) :
    subOptWeight f w S hS = optWeight f (subWeight w S) hS := by
  unfold subOptWeight; rfl

theorem subWeight_injective {n : ℕ} {w : Fin n → ℝ} (hw : Function.Injective w)
    (S : Finset (Fin n)) : Function.Injective (subWeight w S) :=
  hw.comp (subEmb S).injective

theorem subWeight_monotonicOn {n : ℕ} {f : TriangleWeightFn} {w : Fin n → ℝ}
    (hf : f.IsMonotonicOn (Set.range w)) (S : Finset (Fin n)) :
    f.IsMonotonicOn (Set.range (subWeight w S)) :=
  hf.mono (by rintro _ ⟨i, rfl⟩; exact ⟨subEmb S i, rfl⟩)

/-- Two order embeddings of `Fin m` into `Fin n` with the same image Finset are equal. -/
theorem orderEmb_eq_of_image_eq {m n : ℕ} (e₁ e₂ : Fin m ↪o Fin n)
    (h : (Finset.univ : Finset (Fin m)).image e₁ = (Finset.univ : Finset (Fin m)).image e₂) :
    e₁ = e₂ := by
  let S := (Finset.univ : Finset (Fin m)).image e₁
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ e₁.injective, Finset.card_fin]
  have h1 : (e₁ : Fin m → Fin n) = S.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      e₁.strictMono
  have h2 : (e₂ : Fin m → Fin n) = S.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun i ↦ by dsimp only [S]; rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
      e₂.strictMono
  exact DFunLike.ext e₁ e₂ (congrFun (h1.trans h2.symm))

/-- Cyclic reindexing preserves `optWeight`: if `w' = w ∘ cwShift k`, then `optWeight f w' hn =
optWeight f w hn`. -/
theorem optWeight_cwShift {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ) (hn : 3 ≤ n) (k : ℕ) :
    optWeight f (w ∘ cwShift k) hn = optWeight f w hn := by
  obtain ⟨T, hT⟩ := exists_isOptimal f w hn
  have hTr : IsOptimal f (w ∘ cwShift k) (T.rotate (n - k % n)) :=
    Triangulation.IsOptimal.rotate hT k
  rw [← (isOptimal_iff_weight_eq f (w ∘ cwShift k) hn _).mp hTr,
    ← (isOptimal_iff_weight_eq f w hn T).mp hT]
  have hinv : (T.rotate (n - k % n)).rotate k = T := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      have hk_inv : ∀ x : Fin n, cwShift k (cwShift (n - k % n) x) = x := by
        intro x; rw [cwShift_add]
        have hklt : k % n < n := Nat.mod_lt k (by omega)
        have h1 : n - k % n + k = (k / n + 1) * n := by
          have hdm := Nat.div_add_mod k n
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / n) n]; omega
        ext; rw [cwShift_val, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
      have h1 := Triangulation.mem_diags_rotate k (T.rotate (n - k % n))
        (cwShift (n - k % n) u) (cwShift (n - k % n) v)
      rw [hk_inv, hk_inv, Triangulation.mem_diags_rotate] at h1
      exact h1
  rw [← Triangulation.triangulationWeight_rotate f w k (T.rotate (n - k % n)), hinv]

/-- Any strict-order-preserving map `e : Fin m ↪o Fin n` with image `S` gives the same
`optWeight` as `subOptWeight f w S`. -/
theorem optWeight_comp_orderEmb_eq_subOptWeight {m n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (S : Finset (Fin n)) (e : Fin m ↪o Fin n)
    (he : (Finset.univ : Finset (Fin m)).image e = S) (hm : 3 ≤ m) :
    optWeight f (w ∘ e) hm = subOptWeight f w S (by
      have hcard : m = S.card := by
        rw [← he, Finset.card_image_of_injective _ e.injective, Finset.card_fin]
      omega) := by
  have hcard : m = S.card := by
    rw [← he, Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  subst hcard
  have heq : e = subEmb S := orderEmb_eq_of_image_eq e (subEmb S) (he.trans (subEmb_range S).symm)
  subst heq; rfl

/-- Cyclic-order-preserving bijection between `Fin m` and `S` (via a cyclic shift followed by an
order embedding): if `g = e ∘ cwShift r` where `e` is an order embedding with image `S`, then
`optWeight f (w ∘ g) hm = subOptWeight f w S`. -/
private theorem optWeight_comp_orderEmb_cwShift {m n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (S : Finset (Fin n)) (e : Fin m ↪o Fin n) (r : ℕ)
    (he : (Finset.univ : Finset (Fin m)).image e = S) (hm : 3 ≤ m) :
    optWeight f (w ∘ e ∘ cwShift r) hm = subOptWeight f w S (by
      have hcard : m = S.card := by
        rw [← he, Finset.card_image_of_injective _ e.injective, Finset.card_fin]
      omega) := by
  rw [show w ∘ e ∘ cwShift r = (w ∘ e) ∘ cwShift r from rfl, optWeight_cwShift,
    optWeight_comp_orderEmb_eq_subOptWeight f w S e he hm]

/-- Image of `cwArc a b` under `subEmb S` is `S ∩ cwArc (subEmb S a) (subEmb S b)`. -/
theorem image_cwArc_subEmb {n : ℕ} (S : Finset (Fin n)) (a b : Fin S.card) :
    (cwArc a b).image (subEmb S) = S ∩ cwArc (subEmb S a) (subEmb S b) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨subEmb_mem S i, ?_⟩
    by_cases hia : i = a
    · rw [hia, mem_cwArc, cwDist_self]; exact Nat.zero_le _
    · by_cases hib : i = b
      · rw [hib, mem_cwArc]
      · exact mem_cwArc_of_inStrictArc
          ((inStrictArc_orderEmb (subEmb S) a b i).mpr (inStrictArc_of_mem_cwArc_ne hi hia hib))
  · rintro ⟨hxS, hxcw⟩
    have hx_img : x ∈ (Finset.univ : Finset (Fin S.card)).image (subEmb S) := by
      rwa [subEmb_range]
    rcases Finset.mem_image.mp hx_img with ⟨i, _, rfl⟩
    refine ⟨i, ?_, rfl⟩
    by_cases hia : i = a
    · rw [hia, mem_cwArc, cwDist_self]; exact Nat.zero_le _
    · by_cases hib : i = b
      · rw [hib, mem_cwArc]
      · exact mem_cwArc_of_inStrictArc
          ((inStrictArc_orderEmb (subEmb S) a b i).mp
            (inStrictArc_of_mem_cwArc_ne hxcw ((subEmb S).injective.ne hia)
              ((subEmb S).injective.ne hib)))

/-- Every injective map `g : Fin k → Fin m` preserving `InStrictArc` factors as `e ∘ cwShift r`
for an order embedding `e : Fin k ↪o Fin m` with the same image. -/
private theorem exists_cwShift_orderEmb_of_cyclic_subset {m k : ℕ} (hk : 1 ≤ k)
    (g : Fin k → Fin m) (hg_inj : Function.Injective g)
    (hcyc : ∀ a b c : Fin k, InStrictArc a b c → InStrictArc (g a) (g b) (g c)) :
    ∃ (e : Fin k ↪o Fin m) (r : ℕ),
      (Finset.univ : Finset (Fin k)).image e = Finset.univ.image g ∧
      g = e ∘ cwShift r := by
  let S : Finset (Fin m) := Finset.univ.image g
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  let e : Fin k ↪o Fin m := S.orderEmbOfFin hcard
  have he_img : (Finset.univ : Finset (Fin k)).image e = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem hcard i
    · intro hx
      have : x ∈ Set.range (S.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact this
  have he0_mem : e ⟨0, by omega⟩ ∈ S := S.orderEmbOfFin_mem hcard ⟨0, by omega⟩
  rcases Finset.mem_image.mp he0_mem with ⟨j₀, _, hj₀⟩
  let r : ℕ := k - j₀.val % k
  have h0_eq : cwShift j₀.val (⟨0, by omega⟩ : Fin k) = j₀ := by
    ext; simp [cwShift_val, Nat.mod_eq_of_lt j₀.isLt]
  have hshift_eq : ∀ i : Fin k, g (cwShift j₀.val i) = e i := by
    have hsm : StrictMono (fun i : Fin k ↦ g (cwShift j₀.val i)) := by
      intro a b hab
      have hmin_b : e ⟨0, by omega⟩ < g (cwShift j₀.val b) := by
        have hmem : g (cwShift j₀.val b) ∈ S := Finset.mem_image_of_mem g (Finset.mem_univ _)
        rw [← he_img] at hmem
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        rw [← hi]
        have hi_ne : i ≠ ⟨0, by omega⟩ := fun h ↦ by
          rw [h, ← hj₀] at hi
          have hcb : cwShift j₀.val b = j₀ := (hg_inj hi).symm
          have hbe0 : b = ⟨0, by omega⟩ := cwShift_injective j₀.val (hcb.trans h0_eq.symm)
          rw [hbe0] at hab
          exact absurd hab (not_lt.mpr (Nat.zero_le _))
        exact e.lt_iff_lt.mpr (lt_of_le_of_ne (Nat.zero_le _) hi_ne.symm)
      by_cases ha0 : a = ⟨0, by omega⟩
      · dsimp only; rw [ha0, h0_eq, hj₀]; exact hmin_b
      · have h0_lt_a : (⟨0, by omega⟩ : Fin k) < a := lt_of_le_of_ne (Nat.zero_le _) (Ne.symm ha0)
        have h_in : InStrictArc (cwShift j₀.val ⟨0, by omega⟩) (cwShift j₀.val b)
            (cwShift j₀.val a) := by
          rw [inStrictArc_cwShift, inStrictArc_iff_lt]
          left; exact ⟨lt_trans h0_lt_a hab, h0_lt_a, hab⟩
        have h_img := hcyc _ _ _ h_in
        rw [h0_eq, hj₀, inStrictArc_iff_lt] at h_img
        rcases h_img with ⟨_, _, hlt⟩ | ⟨hbad, _⟩
        · exact hlt
        · exact absurd hbad (not_lt.mpr hmin_b.le)
    let e' : Fin k ↪o Fin m := OrderEmbedding.ofStrictMono (fun i ↦ g (cwShift j₀.val i)) hsm
    have he'_img : (Finset.univ : Finset (Fin k)).image e' = S := by
      ext x
      simp only [e', S, Finset.mem_image, Finset.mem_univ, true_and,
        OrderEmbedding.coe_ofStrictMono]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨cwShift j₀.val i, rfl⟩
      · rintro ⟨i, rfl⟩
        refine ⟨cwShift r i, ?_⟩
        rw [cwShift_add]
        have hklt : j₀.val % k < k := Nat.mod_lt j₀.val (by omega)
        have h1 : r + j₀.val = (j₀.val / k + 1) * k := by
          have hdm := Nat.div_add_mod j₀.val k
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (j₀.val / k) k]; dsimp [r]; omega
        congr 1; ext; rw [cwShift_val, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    have heq := orderEmb_eq_of_image_eq e' e (he'_img.trans he_img.symm)
    intro i; exact congrFun (congrArg DFunLike.coe heq) i
  refine ⟨e, r, he_img, ?_⟩
  funext i
  simp only [Function.comp_apply, ← hshift_eq]
  congr 1
  rw [cwShift_add]
  have hklt : j₀.val % k < k := Nat.mod_lt j₀.val (by omega)
  have h1 : r + j₀.val = (j₀.val / k + 1) * k := by
    have hdm := Nat.div_add_mod j₀.val k
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (j₀.val / k) k]; dsimp [r]; omega
  ext; rw [cwShift_val, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- Splitting a sub-polygon `S` along any internal chord `s(a, b)` gives two smaller sub-polygons
`S₁ = S ∩ cwArc (subEmb S a) (subEmb S b)` and `S₂ = S ∩ cwArc (subEmb S b) (subEmb S a)`
whose optimal weights satisfy:
1. `subOptWeight f w S hS ≤ subOptWeight f w S₁ h₁ + subOptWeight f w S₂ h₂`;
2. for every triangulation `T` of `S` containing `s(a, b) ∈ T.diags`,
   `subOptWeight f w S₁ h₁ + subOptWeight f w S₂ h₂ ≤ triangulationWeight f (subWeight w S) T`. -/
theorem subOptWeight_split_bounds {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (S : Finset (Fin n)) (hS : 4 ≤ S.card) (a b : Fin S.card)
    (hint : IsInternalEdge s(a, b)) :
    let S₁ := S ∩ cwArc (subEmb S a) (subEmb S b)
    let S₂ := S ∩ cwArc (subEmb S b) (subEmb S a)
    ∃ (h₁ : 3 ≤ S₁.card) (h₂ : 3 ≤ S₂.card),
      S₁.card < S.card ∧ S₂.card < S.card ∧
      subOptWeight f w S (by omega) ≤ subOptWeight f w S₁ h₁ + subOptWeight f w S₂ h₂ ∧
      ∀ T : Triangulation S.card, s(a, b) ∈ T.diags →
        subOptWeight f w S₁ h₁ + subOptWeight f w S₂ h₂ ≤
          triangulationWeight f (subWeight w S) T := by
  intro S₁ S₂
  have hi := isInternalEdge_mk_iff.mp hint
  have hab : a ≠ b := hi.1
  have hsum := cwDist_add_symm hab
  have hS1_eq : S₁ = (cwArc a b).image (subEmb S) := (image_cwArc_subEmb S a b).symm
  have hS2_eq : S₂ = (cwArc b a).image (subEmb S) := (image_cwArc_subEmb S b a).symm
  have hcard1 : S₁.card = cwDist a b + 1 := by
    rw [hS1_eq, Finset.card_image_of_injective _ (subEmb S).injective, card_cwArc]
  have hcard2 : S₂.card = cwDist b a + 1 := by
    rw [hS2_eq, Finset.card_image_of_injective _ (subEmb S).injective, card_cwArc]
  have h₁ : 3 ≤ S₁.card := by omega
  have h₂ : 3 ≤ S₂.card := by omega
  let k := cwDist a b
  have hk1 : 2 ≤ k := hi.2.1
  have hk2 : k + 2 ≤ S.card := by omega
  have hsh0 : cwShift a.val (⟨0, by omega⟩ : Fin S.card) = a := by
    ext; simp [cwShift_val, Nat.mod_eq_of_lt a.isLt]
  have hsh_comm : ∀ x : Fin S.card, cwShift a.val x = cwShift x.val a := fun x ↦ by
    ext; rw [cwShift_val, cwShift_val, add_comm]
  have hshk : cwShift a.val (⟨k, by omega⟩ : Fin S.card) = b := by
    rw [hsh_comm]; exact cwShift_cwDist a b
  let g₁ : Fin (k + 1) → Fin n :=
    fun i ↦ subEmb S (cwShift a.val (leftEmb (n := S.card) k (by omega) i))
  let g₂ : Fin (S.card - k + 1) → Fin n :=
    fun i ↦ subEmb S (cwShift a.val (rightEmb (n := S.card) k (by omega) (by omega) i))
  have hg₁_inj : Function.Injective g₁ :=
    (subEmb S).injective.comp
      ((cwShift_injective a.val).comp (leftEmb (n := S.card) k (by omega)).injective)
  have hg₂_inj : Function.Injective g₂ :=
    (subEmb S).injective.comp
      ((cwShift_injective a.val).comp (rightEmb (n := S.card) k (by omega) (by omega)).injective)
  have hg₁_cyc : ∀ x y z : Fin (k + 1), InStrictArc x y z → InStrictArc (g₁ x) (g₁ y) (g₁ z) := by
    intro x y z h
    rw [inStrictArc_orderEmb (subEmb S), inStrictArc_cwShift,
      inStrictArc_orderEmb (leftEmb (n := S.card) k (by omega))]
    exact h
  have hg₂_cyc : ∀ x y z : Fin (S.card - k + 1), InStrictArc x y z →
      InStrictArc (g₂ x) (g₂ y) (g₂ z) := by
    intro x y z h
    rw [inStrictArc_orderEmb (subEmb S), inStrictArc_cwShift,
      inStrictArc_orderEmb (rightEmb (n := S.card) k (by omega) (by omega))]
    exact h
  have hg₁_img : (Finset.univ : Finset (Fin (k + 1))).image g₁ = S₁ := by
    rw [hS1_eq]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, g₁, mem_cwArc]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨cwShift a.val (leftEmb (n := S.card) k (by omega) i), ?_, rfl⟩
      rw [hsh_comm, cwDist_cwShift_self a ((leftEmb (n := S.card) k (by omega) i).isLt),
        leftEmb_val]
      exact Nat.le_of_lt_succ i.isLt
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨cwDist a y, by omega⟩, ?_⟩
      congr 1
      rw [hsh_comm, leftEmb_val]; exact cwShift_cwDist a y
  have hg₂_img : (Finset.univ : Finset (Fin (S.card - k + 1))).image g₂ = S₂ := by
    rw [hS2_eq]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, g₂, mem_cwArc]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨cwShift a.val (rightEmb (n := S.card) k (by omega) (by omega) i), ?_, rfl⟩
      have hd_eq :
          cwDist b (cwShift a.val (rightEmb (n := S.card) k (by omega) (by omega) i)) =
          cwDist (⟨k, by omega⟩ : Fin S.card)
            (rightEmb (n := S.card) k (by omega) (by omega) i) := by
        have h0 := cwDist_cwShift a.val (⟨k, by omega⟩ : Fin S.card)
          (rightEmb (n := S.card) k (by omega) (by omega) i)
        rwa [hshk] at h0
      rw [hd_eq]
      by_cases hi0 : i.val = 0
      · have hre : rightEmb (n := S.card) k (by omega) (by omega) i = ⟨0, by omega⟩ := by
          ext; simp [rightEmb_val, hi0]
        rw [hre, cwDist_of_lt_symm (show (⟨0, by omega⟩ : Fin S.card) < ⟨k, by omega⟩ by
          change 0 < k; omega)]
        dsimp only; omega
      · have hre_ge : (⟨k, by omega⟩ : Fin S.card) ≤
            rightEmb (n := S.card) k (by omega) (by omega) i := by
          change k ≤ (rightEmb (n := S.card) k (by omega) (by omega) i).val
          rw [rightEmb_val]; simp only [hi0, ↓reduceIte]; omega
        rw [cwDist_of_le hre_ge, rightEmb_val]
        simp only [hi0, ↓reduceIte]; have := i.isLt; omega
    · rintro ⟨y, hy, rfl⟩
      by_cases hya : y = a
      · subst hya
        refine ⟨⟨0, by omega⟩, ?_⟩
        rw [show rightEmb (n := S.card) k (by omega) (by omega) ⟨0, by omega⟩ = ⟨0, by omega⟩ from
          by ext; simp [rightEmb_val], hsh0]
      · have hlt : cwDist b y < cwDist b a := lt_of_le_of_ne hy (fun h ↦ hya (by
          rw [← cwShift_cwDist b y, h, cwShift_cwDist]))
        refine ⟨⟨cwDist b y + 1, by omega⟩, ?_⟩
        congr 1
        have hre_val : (rightEmb (n := S.card) k (by omega) (by omega)
            ⟨cwDist b y + 1, by omega⟩).val = k + cwDist b y := by
          rw [rightEmb_val]; simp only [Nat.add_one_ne_zero, ↓reduceIte]; omega
        have heq : cwShift a.val
            (rightEmb (n := S.card) k (by omega) (by omega) ⟨cwDist b y + 1, by omega⟩) =
            cwShift (cwDist b y) b := by
          calc cwShift a.val
                (rightEmb (n := S.card) k (by omega) (by omega) ⟨cwDist b y + 1, by omega⟩)
              = cwShift (k + cwDist b y) a := by
                rw [hsh_comm, hre_val]
            _ = cwShift (cwDist b y) (cwShift k a) := (cwShift_add _ _ _).symm
            _ = cwShift (cwDist b y) b := by rw [cwShift_cwDist]
        rw [heq, cwShift_cwDist]
  obtain ⟨e₁, r₁, he₁_img, hg₁_eq⟩ :=
    exists_cwShift_orderEmb_of_cyclic_subset (by omega) g₁ hg₁_inj hg₁_cyc
  obtain ⟨e₂, r₂, he₂_img, hg₂_eq⟩ :=
    exists_cwShift_orderEmb_of_cyclic_subset (by omega) g₂ hg₂_inj hg₂_cyc
  have hopt1 : optWeight f (w ∘ g₁) (by omega) = subOptWeight f w S₁ h₁ := by
    rw [hg₁_eq]
    exact optWeight_comp_orderEmb_cwShift f w S₁ e₁ r₁ (he₁_img.trans hg₁_img) (by omega)
  have hopt2 : optWeight f (w ∘ g₂) (by omega) = subOptWeight f w S₂ h₂ := by
    rw [hg₂_eq]
    exact optWeight_comp_orderEmb_cwShift f w S₂ e₂ r₂ (he₂_img.trans hg₂_img) (by omega)
  refine ⟨h₁, h₂, by omega, by omega, ?_, ?_⟩
  · -- Part 1: glue optimal `T₁` and `T₂` along `s(0, k)`, then rotate back.
    obtain ⟨T₁, hT₁⟩ := exists_isOptimal f (w ∘ g₁) (by omega)
    obtain ⟨T₂, hT₂⟩ := exists_isOptimal f (w ∘ g₂) (by omega)
    let G := Triangulation.glueAtZero k hk1 hk2 T₁ T₂
    have hle : optWeight f (subWeight w S ∘ cwShift a.val) (by omega) ≤
        triangulationWeight f (subWeight w S ∘ cwShift a.val) G := optWeight_le _ _ _ G
    rw [Triangulation.triangulationWeight_glueAtZero] at hle
    rw [show (subWeight w S ∘ cwShift a.val) ∘ leftEmb (n := S.card) k (by omega) = w ∘ g₁ from rfl,
      show (subWeight w S ∘ cwShift a.val) ∘ rightEmb (n := S.card) k (by omega) (by omega) =
        w ∘ g₂ from rfl,
      (isOptimal_iff_weight_eq f (w ∘ g₁) (by omega) T₁).mp hT₁,
      (isOptimal_iff_weight_eq f (w ∘ g₂) (by omega) T₂).mp hT₂,
      hopt1, hopt2, optWeight_cwShift] at hle
    exact hle
  · -- Part 2: rotate `T` so `s(a, b)` becomes `s(0, k)` and split.
    intro T hab_diag
    let r_rot := S.card - a.val % S.card
    let T_r := T.rotate r_rot
    have hk_inv : ∀ x : Fin S.card, cwShift a.val (cwShift r_rot x) = x := by
      intro x; rw [cwShift_add]
      have hklt : a.val % S.card < S.card := Nat.mod_lt a.val (by omega)
      have h1 : r_rot + a.val = (a.val / S.card + 1) * S.card := by
        have hdm := Nat.div_add_mod a.val S.card
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a.val / S.card) S.card]; dsimp [r_rot]; omega
      ext; rw [cwShift_val, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
    have h0k_diag : s(⟨0, by omega⟩, ⟨k, by omega⟩) ∈ T_r.diags := by
      have hm := Triangulation.mem_diags_rotate r_rot T a b
      have ha' : cwShift r_rot a = ⟨0, by omega⟩ :=
        cwShift_injective a.val ((hk_inv a).trans hsh0.symm)
      have hb' : cwShift r_rot b = ⟨k, by omega⟩ :=
        cwShift_injective a.val ((hk_inv b).trans hshk.symm)
      rw [ha', hb'] at hm
      exact hm.mpr hab_diag
    have hrot_inv : T_r.rotate a.val = T := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        have h1 := Triangulation.mem_diags_rotate a.val T_r (cwShift r_rot u) (cwShift r_rot v)
        rw [hk_inv, hk_inv, Triangulation.mem_diags_rotate] at h1
        exact h1
    have hwt : triangulationWeight f (subWeight w S) T =
        triangulationWeight f (subWeight w S ∘ cwShift a.val) T_r := by
      rw [← Triangulation.triangulationWeight_rotate f (subWeight w S) a.val T_r, hrot_inv]
    rw [hwt, Triangulation.triangulationWeight_splitAtZero f (subWeight w S ∘ cwShift a.val)
        T_r k hk1 hk2 h0k_diag,
      show (subWeight w S ∘ cwShift a.val) ∘ leftEmb (n := S.card) k (by omega) = w ∘ g₁ from rfl,
      show (subWeight w S ∘ cwShift a.val) ∘ rightEmb (n := S.card) k (by omega) (by omega) =
        w ∘ g₂ from rfl]
    rw [← hopt1, ← hopt2]
    exact add_le_add (optWeight_le _ _ _ _) (optWeight_le _ _ _ _)

end Papers.arxiv_2104_01777

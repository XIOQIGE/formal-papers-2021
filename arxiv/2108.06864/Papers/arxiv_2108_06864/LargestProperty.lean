module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864v4,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/S021919972350013X. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06864.ShiftCriteria

/-!
# Sub-Minor Minimality and Pivot Shift Bounds for Fiber-Maximal Lifts

Consequences of the fiber-maximality condition characterizing adjacent factors in standard
monomials on arc spaces of determinantal varieties:

1. **Sub-minor sets $\mathcal{W}_s(E, J')$ and prefix minimality**: `MemSubMinorSet` and the
   minimality of $\|E'(s)\|$ in $\mathcal{W}_s(E, J')$ whenever $E'$ is the greatest element of
   $\mathcal{E}(J')$ satisfying $E \le E'$ and $1 \le s < \mathrm{sz}(E')$
   (`norm_trunc_le_of_memSubMinorSet`).
2. **Truncation shift additivity and shift minimality**: exact equality
   $L(E, \|E'(s)\|) + R(E, \|E'(s)\|) + \mathrm{wt}(E(s)) = \mathrm{wt}(E'(s))$
   (`leftShift_add_rightShift_norm_trunc`) and shift minimality across $\mathcal{W}_s(E, \|E'\|)$
   (`leftShift_norm_trunc_le`, `rightShift_norm_trunc_le`).
3. **Pivot shift bounds**: upper bounds $L(E_b, \|E_a(h)\|) \le i_1$ and
   $R(E_b, \|E_a(h)\|) \le j_1$ (`leftShift_le_pivot`, `rightShift_le_pivot`) and strict shift
   lower bounds across row and column pivots (`leftShift_gt_of_lt_pivot`,
   `rightShift_gt_of_lt_pivot`).

## Main declarations

- `Papers.arxiv_2108_06864.MemSubMinorSet`,
  `Papers.arxiv_2108_06864.memSubMinorSet_norm_trunc`,
  `Papers.arxiv_2108_06864.norm_trunc_le_of_memSubMinorSet`
- `Papers.arxiv_2108_06864.leftShift_add_rightShift_norm_trunc`,
  `Papers.arxiv_2108_06864.leftShift_norm_trunc_le`,
  `Papers.arxiv_2108_06864.rightShift_norm_trunc_le`
- `Papers.arxiv_2108_06864.leftShift_le_pivot`,
  `Papers.arxiv_2108_06864.leftShift_gt_of_lt_pivot`,
  `Papers.arxiv_2108_06864.rightShift_le_pivot`,
  `Papers.arxiv_2108_06864.rightShift_gt_of_lt_pivot`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (*Commun. Contemp. Math.* **26** (2024), Paper
  No. 2350013, Section 5, "The property 'largest'"):
  - Lemma 5.4: `MemSubMinorSet`, `norm_trunc_le_of_memSubMinorSet`.
  - Corollaries 5.5–5.6: `leftShift_add_rightShift_norm_trunc`,
    `leftShift_add_rightShift_norm_trunc_int`, `leftShift_norm_trunc_le`,
    `rightShift_norm_trunc_le`.
  - Lemma 5.7: `leftShift_le_pivot`, `leftShift_gt_of_lt_pivot`,
    `leftShift_gt_of_lt_pivot_int`, `rightShift_le_pivot`, `rightShift_gt_of_lt_pivot`,
    `rightShift_gt_of_lt_pivot_int`.
-/

@[expose] public section

namespace Papers.arxiv_2108_06864

/-! ### 1. Sub-minor sets $\mathcal{W}_s(E, J')$ and minimality of $\|E'(s)\|$ -/

section SubMinorMinimality

/-- Membership in $\mathcal{W}_s(E, J')$: minor sequences $J \in \mathcal{J}$ of size $s$ whose
row and column index sets are subsets of those of $J'$ and which are greater than $E$. -/
def MemSubMinorSet {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q)
    (s : ℕ) (J : ArcMinorSeq p q) : Prop :=
  J.sz = s ∧ Finset.univ.image J.u ⊆ Finset.univ.image J'.u ∧
    Finset.univ.image J.v ⊆ Finset.univ.image J'.v ∧ IsGreaterThan E J

@[simp, grind =]
theorem memSubMinorSet_iff {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q)
    (s : ℕ) (J : ArcMinorSeq p q) : MemSubMinorSet E J' s J ↔
      J.sz = s ∧ Finset.univ.image J.u ⊆ Finset.univ.image J'.u ∧
        Finset.univ.image J.v ⊆ Finset.univ.image J'.v ∧ IsGreaterThan E J := Iff.rfl

private lemma image_norm_u {p q : ℕ} (E : ArcElemSeq p q) :
    Finset.univ.image E.norm.u = Finset.univ.image E.u := image_univ_sortFinEmbedding E.u

private lemma image_norm_v {p q : ℕ} (E : ArcElemSeq p q) :
    Finset.univ.image E.norm.v = Finset.univ.image E.v := image_univ_sortFinEmbedding E.v

/-- Any prefix truncation norm $\|E'(s)\|$ ($1 \le s \le \mathrm{sz}(E')$) of $E' \in
\mathcal{E}(J')$ with $E \le E'$ belongs to $\mathcal{W}_s(E, J')$. -/
theorem memSubMinorSet_norm_trunc {p q : ℕ} {E E' : ArcElemSeq p q} {J' : ArcMinorSeq p q}
    (hnorm : E'.norm = J') (hdom : E.DomLE E') {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ E'.sz) :
    MemSubMinorSet E J' s (E'.trunc s hs1 hs).norm := by
  refine ⟨rfl, ?_, ?_, ⟨E'.trunc s hs1 hs, rfl,
    ArcElemSeq.domLE_trans hdom (E'.domLE_trunc s hs1 hs)⟩⟩
  · rw [← hnorm, image_norm_u, image_norm_u]; intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_image.mpr ⟨Fin.castLE hs i, Finset.mem_univ _, rfl⟩
  · rw [← hnorm, image_norm_v, image_norm_v]; intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_image.mpr ⟨Fin.castLE hs i, Finset.mem_univ _, rfl⟩

private def swapElem {p q : ℕ} (E : ArcElemSeq p q) : ArcElemSeq q p :=
  ⟨E.sz, E.sz_pos, E.v, E.l, E.u, E.k⟩

private def swapMinor {p q : ℕ} (J : ArcMinorSeq p q) : ArcMinorSeq q p :=
  ⟨J.sz, J.sz_pos, J.wt, J.v, J.u⟩

private lemma swapElem_wt {p q : ℕ} (E : ArcElemSeq p q) : (swapElem E).wt = E.wt := by
  rw [ArcElemSeq.wt_def, ArcElemSeq.wt_def]; exact add_comm _ _

private lemma swapElem_norm {p q : ℕ} (E : ArcElemSeq p q) :
    (swapElem E).norm = swapMinor E.norm := by ext <;> first | rfl | exact swapElem_wt E

private lemma swapElem_domLE_iff {p q : ℕ} (E E' : ArcElemSeq p q) :
    (swapElem E).DomLE (swapElem E') ↔ E.DomLE E' :=
  ⟨fun ⟨hsz, hall⟩ ↦ ⟨hsz, fun i ↦ ⟨(hall i).2, (hall i).1⟩⟩,
   fun ⟨hsz, hall⟩ ↦ ⟨hsz, fun i ↦ ⟨(hall i).2, (hall i).1⟩⟩⟩

private lemma list_lex_append_right_iff {α : Type*} [LinearOrder α] :
    ∀ {x y : List α} (z : List α), x.length = y.length →
      (List.Lex (· < ·) (x ++ z) (y ++ z) ↔ List.Lex (· < ·) x y)
  | [], [], _, _ => by simp
  | _ :: xs, _ :: ys, z, hlen =>
    ⟨fun h ↦ by cases h with
      | rel hab => exact List.Lex.rel hab
      | cons htail =>
        exact List.Lex.cons ((list_lex_append_right_iff z (by simpa using hlen)).mp htail),
     fun h ↦ by cases h with
      | rel hab => exact List.Lex.rel hab
      | cons htail =>
        exact List.Lex.cons ((list_lex_append_right_iff z (by simpa using hlen)).mpr htail)⟩

private lemma list_lex_append_left_iff {α : Type*} [LinearOrder α] :
    ∀ (z : List α) {x y : List α}, List.Lex (· < ·) (z ++ x) (z ++ y) ↔ List.Lex (· < ·) x y
  | [], _, _ => Iff.rfl
  | _ :: zs, _, _ =>
    ⟨fun h ↦ by cases h with
      | rel hab => exact absurd hab (lt_irrefl _)
      | cons htail => exact (list_lex_append_left_iff zs).mp htail,
     fun h ↦ List.Lex.cons ((list_lex_append_left_iff zs).mpr h)⟩

private lemma swapElem_lt_iff_of_left_eq {p q : ℕ} {F₁ F₂ : ArcElemSeq p q}
    (hsz : F₁.sz = F₂.sz) (hu : HEq F₁.u F₂.u) (hk : HEq F₁.k F₂.k) :
    swapElem F₁ < swapElem F₂ ↔ F₁ < F₂ := by
  rcases F₁ with ⟨sz₁, pos₁, u₁, k₁, v₁, l₁⟩; rcases F₂ with ⟨sz₂, pos₂, u₂, k₂, v₂, l₂⟩
  dsimp only at hsz; subst hsz; cases eq_of_heq hu; cases eq_of_heq hk
  have hpos : pos₁ = pos₂ := Subsingleton.elim _ _; subst hpos
  rw [ArcElemSeq.lt_iff, ArcElemSeq.lt_iff, swapElem_wt, swapElem_wt]
  have hword : (swapElem ⟨sz₁, pos₁, u₁, k₁, v₁, l₁⟩).word <
      (swapElem ⟨sz₁, pos₁, u₁, k₁, v₂, l₂⟩).word ↔
      (⟨sz₁, pos₁, u₁, k₁, v₁, l₁⟩ : ArcElemSeq p q).word <
        (⟨sz₁, pos₁, u₁, k₁, v₂, l₂⟩ : ArcElemSeq p q).word := by
    simp only [ArcElemSeq.word_def, swapElem]; change List.Lex (· < ·) _ _ ↔ List.Lex (· < ·) _ _
    rw [list_lex_append_right_iff _ (by simp), list_lex_append_left_iff]
  rw [hword]; rfl

private lemma list_lex_lt_of_first_diff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α} (i : ℕ) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length),
      (∀ j (hj : j < i), l₁[j]'(lt_trans hj hi₁) = l₂[j]'(lt_trans hj hi₂)) →
      l₁[i]'hi₁ < l₂[i]'hi₂ → l₁ < l₂
  | _ :: _, _ :: _, 0, _, _, _, hlt => List.Lex.rel hlt
  | x :: xs, y :: ys, i + 1, hi₁, hi₂, hpref, hlt => by
    obtain rfl : x = y := hpref 0 (Nat.succ_pos _)
    exact List.Lex.cons (list_lex_lt_of_first_diff i (Nat.lt_of_succ_lt_succ hi₁)
      (Nat.lt_of_succ_lt_succ hi₂) (fun j hj ↦ hpref (j + 1) (Nat.succ_lt_succ hj)) hlt)

private lemma sum_two_modify {n : ℕ} (f g : Fin n → ℕ) {a b : Fin n} (hne : a ≠ b)
    (hrest : ∀ r, r ≠ a → r ≠ b → g r = f r) (hab : g a + g b = f a + f b) :
    ∑ r : Fin n, g r = ∑ r : Fin n, f r := by
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) g (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase a) g
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)
  have h3 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) f (Finset.mem_univ a)
  have h4 := Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase a) f
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)
  have hr : ∑ r ∈ (Finset.univ.erase a).erase b, g r = ∑ r ∈ (Finset.univ.erase a).erase b, f r :=
    Finset.sum_congr rfl fun r hm ↦
      hrest r (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Finset.mem_erase.mp hm).1
  rw [← h1, ← h2, ← h3, ← h4, hr]; omega

private lemma exists_gt_of_swap_pairLT {p q : ℕ} {E F : ArcElemSeq p q}
    (hdom : E.DomLE F) {a b : Fin F.sz} (hab : a < b) {k₀ : ℕ}
    (hpair : pairLE (E.u (Fin.castLE hdom.1 a), E.k (Fin.castLE hdom.1 a)) (F.u b, k₀))
    (hlt : toLex (k₀, (F.u b : ℕ)) < toLex (F.k a, (F.u a : ℕ))) :
    ∃ F' : ArcElemSeq p q, F'.sz = F.sz ∧ HEq F'.v F.v ∧ HEq F'.l F.l ∧
      F'.norm = F.norm ∧ E.DomLE F' ∧ F < F' := by
  have hk₀_le : k₀ ≤ F.k a := by rcases Prod.Lex.toLex_lt_toLex.mp hlt with hk | ⟨hk, _⟩ <;> omega
  have hne_ab : a ≠ b := hab.ne
  let σ : Equiv.Perm (Fin F.sz) := Equiv.swap a b
  let k' : Fin F.sz → ℕ := fun r ↦
    if r = a then k₀ else if r = b then F.k a + F.k b - k₀ else F.k r
  let F' : ArcElemSeq p q := ⟨F.sz, F.sz_pos, σ.toEmbedding.trans F.u, k', F.v, F.l⟩
  have hk'_sum : ∑ r : Fin F.sz, k' r = ∑ r : Fin F.sz, F.k r :=
    sum_two_modify F.k k' hne_ab (fun r hra hrb ↦ by simp [k', hra, hrb])
      (by simp only [k', ↓reduceIte, hne_ab.symm]; omega)
  have hwt : F'.wt = F.wt := by
    rw [ArcElemSeq.wt_def, ArcElemSeq.wt_def]; dsimp [F']; rw [hk'_sum]
  have hlt_b : toLex (F.k b, (F.u b : ℕ)) < toLex (F'.k b, (F'.u b : ℕ)) := by
    have huF' : F'.u b = F.u a := by change F.u (Equiv.swap a b b) = F.u a; simp
    have hkF' : F'.k b = F.k a + F.k b - k₀ := by simp [F', k', hne_ab.symm]
    rw [huF', hkF', Prod.Lex.toLex_lt_toLex]
    exact (Prod.Lex.toLex_lt_toLex.mp hlt).imp (fun _ ↦ by omega) fun ⟨_, hu⟩ ↦ ⟨by omega, hu⟩
  refine ⟨F', rfl, HEq.rfl, HEq.rfl, by
    ext <;> first | rfl | exact hwt | exact heq_of_eq (sortFinEmbedding_comp_perm F.u σ), ?_, ?_⟩
  · refine ⟨hdom.1, fun r ↦ ⟨?_, (hdom.2 r).2⟩⟩
    change pairLE (E.u (Fin.castLE hdom.1 r), E.k (Fin.castLE hdom.1 r))
      (F.u (Equiv.swap a b r), k' r)
    by_cases hra : r = a
    · rw [hra, Equiv.swap_apply_left]; simp only [k', ↓reduceIte]; exact hpair
    · by_cases hrb : r = b
      · rw [hrb]; refine pairLE_trans (hdom.2 b).1 ?_; rw [pairLE_iff]
        exact (Prod.Lex.toLex_lt_toLex.mp hlt_b).imp id fun ⟨hk, hu⟩ ↦ ⟨hk, Fin.le_def.mpr hu.le⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hra hrb]; simp only [k', hra, hrb, ↓reduceIte]
        exact (hdom.2 r).1
  · rw [ArcElemSeq.lt_iff]; refine Or.inr (Or.inr ⟨rfl, hwt.symm, ?_⟩)
    have hb_lt : b.1 < F.sz := b.2; have hidx : F.sz - 1 - b.1 < F.sz := by omega
    refine list_lex_lt_of_first_diff (F.sz - 1 - b.1) (by simp; omega) (by simp [F']; omega) ?_ ?_
    · intro j hj
      rw [F.word_get_left (lt_trans hj hidx), F'.word_get_left (by change j < F.sz; omega)]
      let r : Fin F.sz := ⟨F.sz - 1 - j, by omega⟩
      have hra : r ≠ a := Fin.ne_of_val_ne (by dsimp [r]; have : a.1 < b.1 := hab; omega)
      have hrb : r ≠ b := Fin.ne_of_val_ne (by dsimp [r]; omega)
      have hu_r : F'.u r = F.u r := by
        change F.u (Equiv.swap a b r) = F.u r; rw [Equiv.swap_apply_of_ne_of_ne hra hrb]
      have hk_r : F'.k r = F.k r := by simp [F', k', hra, hrb]
      change toLex (F.k r, (F.u r : ℕ)) = toLex (F'.k r, (F'.u r : ℕ)); rw [hu_r, hk_r]
    · rw [F.word_get_left hidx, F'.word_get_left hidx]
      have hb_eq : (⟨F.sz - 1 - (F.sz - 1 - b.1), by omega⟩ : Fin F.sz) = b :=
        Fin.ext (by dsimp; omega)
      change toLex (F.k ⟨F.sz - 1 - (F.sz - 1 - b.1), _⟩,
        (F.u ⟨F.sz - 1 - (F.sz - 1 - b.1), _⟩ : ℕ)) <
        toLex (F'.k ⟨F.sz - 1 - (F.sz - 1 - b.1), _⟩,
          (F'.u ⟨F.sz - 1 - (F.sz - 1 - b.1), _⟩ : ℕ))
      rw [hb_eq]; exact hlt_b

private lemma exists_gt_of_shift_top {p q : ℕ} {E F : ArcElemSeq p q}
    (hdom : E.DomLE F) {a : Fin F.sz} (ha : a.1 < F.sz - 1) {k₀ : ℕ} (hk₀_lt : k₀ < F.k a)
    (hpair : pairLE (E.u (Fin.castLE hdom.1 a), E.k (Fin.castLE hdom.1 a)) (F.u a, k₀)) :
    ∃ F' : ArcElemSeq p q, F'.sz = F.sz ∧ HEq F'.v F.v ∧ HEq F'.l F.l ∧
      F'.norm = F.norm ∧ E.DomLE F' ∧ F < F' := by
  let top : Fin F.sz := ⟨F.sz - 1, Nat.sub_lt F.sz_pos Nat.one_pos⟩
  have hne : a ≠ top := Fin.ne_of_val_ne (by dsimp [top]; omega)
  let k' : Fin F.sz → ℕ := fun r ↦
    if r = a then k₀ else if r = top then F.k top + (F.k a - k₀) else F.k r
  let F' : ArcElemSeq p q := ⟨F.sz, F.sz_pos, F.u, k', F.v, F.l⟩
  have hk'_sum : ∑ r : Fin F.sz, k' r = ∑ r : Fin F.sz, F.k r :=
    sum_two_modify F.k k' hne (fun r hra hrt ↦ by simp [k', hra, hrt])
      (by simp only [k', ↓reduceIte, hne.symm]; omega)
  have hwt : F'.wt = F.wt := by
    rw [ArcElemSeq.wt_def, ArcElemSeq.wt_def]; dsimp [F']; rw [hk'_sum]
  refine ⟨F', rfl, HEq.rfl, HEq.rfl, by ext <;> first | rfl | exact hwt, ?_, ?_⟩
  · refine ⟨hdom.1, fun r ↦ ⟨?_, (hdom.2 r).2⟩⟩
    change pairLE (E.u (Fin.castLE hdom.1 r), E.k (Fin.castLE hdom.1 r)) (F.u r, k' r)
    by_cases hra : r = a
    · rw [hra]; simpa [k'] using hpair
    · by_cases hrt : r = top
      · rw [hrt]; exact pairLE_trans (hdom.2 top).1 (Or.inl (by simp [k', hne.symm]; omega))
      · simpa [k', hra, hrt] using (hdom.2 r).1
  · rw [ArcElemSeq.lt_iff]; refine Or.inr (Or.inr ⟨rfl, hwt.symm, ?_⟩)
    have hpos_F : 0 < F.sz := F.sz_pos
    refine list_lex_lt_of_first_diff 0 (by simp; omega) (by simp [F']; omega)
      (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) ?_
    rw [F.word_get_left F.sz_pos, F'.word_get_left F.sz_pos]
    change toLex (F.k top, (F.u top : ℕ)) < toLex (k' top, (F.u top : ℕ))
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by simp [k', hne.symm]; omega))

private lemma eq_trunc_left_of_max_and_min {p q : ℕ} {E E' E_s : ArcElemSeq p q}
    {J' J_s : ArcMinorSeq p q} (hnorm' : E'.norm = J') (hdom' : E.DomLE E')
    (hmax' : ∀ E'' : ArcElemSeq p q, E''.sz = E'.sz → HEq E''.v E'.v → HEq E''.l E'.l →
      E''.norm = J' → E.DomLE E'' → E'' ≤ E')
    (hs : E_s.sz < E'.sz) (hnorm_s : E_s.norm = J_s) (hdom_s : E.DomLE E_s)
    (hmax_s : ∀ E'' : ArcElemSeq p q, E''.sz = E_s.sz → HEq E''.v E_s.v → HEq E''.l E_s.l →
      E''.norm = J_s → E.DomLE E'' → E'' ≤ E_s)
    (hsub_u : Finset.univ.image J_s.u ⊆ Finset.univ.image J'.u)
    (hmin_u : ∀ E'' : ArcElemSeq p q, E''.sz = E_s.sz →
      Finset.univ.image E''.u ⊆ Finset.univ.image E'.u → HEq E''.v E_s.v → HEq E''.l E_s.l →
      E.DomLE E'' → E''.DomLE E_s → E'' ≠ E_s → False) :
    ∀ j : Fin E_s.sz,
      E_s.u j = E'.u ⟨j.1, j.2.trans hs⟩ ∧ E_s.k j = E'.k ⟨j.1, j.2.trans hs⟩ := by
  have himg_u : Finset.univ.image E_s.u ⊆ Finset.univ.image E'.u := by
    rw [← image_norm_u E_s, ← image_norm_u E', hnorm_s, hnorm']; exact hsub_u
  have hex_idx : ∀ j : Fin E_s.sz, ∃ m : Fin E'.sz, E'.u m = E_s.u j := fun j ↦ by
    rcases Finset.mem_image.mp (himg_u (Finset.mem_image_of_mem _ (Finset.mem_univ j))) with
      ⟨m, _, hm⟩
    exact ⟨m, hm⟩
  let idx : Fin E_s.sz ↪ Fin E'.sz :=
    ⟨fun j ↦ Classical.choose (hex_idx j), fun a b hab ↦
      E_s.u.injective <| (Classical.choose_spec (hex_idx a)).symm.trans <|
        (congr_arg E'.u hab).trans (Classical.choose_spec (hex_idx b))⟩
  have hidx_spec : ∀ j : Fin E_s.sz, E'.u (idx j) = E_s.u j := fun j ↦
    Classical.choose_spec (hex_idx j)
  suffices hrec : ∀ n : ℕ, n ≤ E_s.sz → ∀ j : Fin E_s.sz, j.1 < n →
      E_s.u j = E'.u ⟨j.1, j.2.trans hs⟩ ∧ E_s.k j = E'.k ⟨j.1, j.2.trans hs⟩ by
    exact fun j ↦ hrec E_s.sz le_rfl j j.2
  intro n hn; induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ l ih =>
    intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact ih (Nat.le_of_succ_le hn) j hlt
    · have hl_lt_s : l < E_s.sz := hn
      let lFin : Fin E_s.sz := ⟨l, hl_lt_s⟩
      obtain rfl : j = lFin := Fin.ext heq
      let lFin' : Fin E'.sz := ⟨l, hl_lt_s.trans hs⟩
      have hprev_idx : ∀ r : Fin E_s.sz, r.1 < l → idx r = ⟨r.1, r.2.trans hs⟩ := fun r hr ↦
        E'.u.injective ((hidx_spec r).trans (ih (Nat.le_of_succ_le hn) r hr).1)
      have hge_l : l ≤ (idx lFin).1 := by
        by_contra hlt_l; have hlt_l' : (idx lFin).1 < l := not_le.mp hlt_l
        let r : Fin E_s.sz := ⟨(idx lFin).1, hlt_l'.trans hl_lt_s⟩
        exact absurd (congr_arg Fin.val (idx.injective
          ((hprev_idx r hlt_l').trans (Fin.ext rfl)))) (ne_of_lt hlt_l')
      by_contra hdiff; push Not at hdiff
      rcases Nat.eq_or_lt_of_le hge_l with heq_idx | hgt_idx
      · have hu_eq : E_s.u lFin = E'.u lFin' :=
          (hidx_spec lFin).symm.trans (congr_arg E'.u (Fin.ext heq_idx.symm))
        rcases lt_or_gt_of_ne (hdiff hu_eq) with hk_lt | hk_gt
        · rcases exists_gt_of_shift_top hdom' (by dsimp [lFin']; omega) hk_lt
              (hu_eq ▸ (hdom_s.2 lFin).1) with ⟨E'', hsz'', hv'', hl'', hnorm'', hdom'', hlt''⟩
          exact not_le_of_gt hlt'' (hmax' E'' hsz'' hv'' hl'' (hnorm''.trans hnorm') hdom'')
        · let k_low : Fin E_s.sz → ℕ := fun r ↦ if r = lFin then E'.k lFin' else E_s.k r
          let E'_s : ArcElemSeq p q := ⟨E_s.sz, E_s.sz_pos, E_s.u, k_low, E_s.v, E_s.l⟩
          have hdom_low : E.DomLE E'_s := ⟨hdom_s.1, fun r ↦ ⟨by
            by_cases hr : r = lFin
            · rw [hr]; simp only [E'_s, k_low, ↓reduceIte, hu_eq]; exact (hdom'.2 lFin').1
            · simpa [E'_s, k_low, hr] using (hdom_s.2 r).1, (hdom_s.2 r).2⟩⟩
          have hdom_le_Es : E'_s.DomLE E_s := ⟨le_rfl, fun r ↦ ⟨by
            by_cases hr : r = lFin
            · rw [hr]; left; simpa [E'_s, k_low] using hk_gt
            · change pairLE (E_s.u r, if r = lFin then E'.k lFin' else E_s.k r) (E_s.u r, E_s.k r)
              simp only [hr, ↓reduceIte]; exact pairLE_refl _, pairLE_refl _⟩⟩
          have hne_Es : E'_s ≠ E_s := fun h ↦ by
            rcases E_s with ⟨sz_s, pos_s, u_s, k_s, v_s, l_s⟩
            have hk_l := congr_fun (eq_of_heq (ArcElemSeq.mk.inj h).2.2.1) lFin
            simp only [k_low, ↓reduceIte] at hk_l; exact hk_gt.ne hk_l
          exact hmin_u E'_s rfl himg_u HEq.rfl HEq.rfl hdom_low hdom_le_Es hne_Es
      · have hlt_idx : lFin' < idx lFin := Fin.mk_lt_mk.mpr hgt_idx
        have hlex_ne : toLex (E_s.k lFin, (E_s.u lFin : ℕ)) ≠
            toLex (E'.k lFin', (E'.u lFin' : ℕ)) := fun h ↦
          hdiff (Fin.ext (congr_arg Prod.snd (congr_arg ofLex h)))
            (congr_arg Prod.fst (congr_arg ofLex h))
        rcases lt_or_gt_of_ne hlex_ne with hlex_lt | hlex_gt
        · rcases exists_gt_of_swap_pairLT hdom' hlt_idx
              ((hidx_spec lFin).symm ▸ (hdom_s.2 lFin).1) (by rwa [hidx_spec lFin]) with
            ⟨E'', hsz'', hv'', hl'', hnorm'', hdom'', hlt''⟩
          exact not_le_of_gt hlt'' (hmax' E'' hsz'' hv'' hl'' (hnorm''.trans hnorm') hdom'')
        · by_cases hin : ∃ qIdx : Fin E_s.sz, idx qIdx = lFin'
          · rcases hin with ⟨qIdx, hqIdx⟩
            have hl_lt_q : lFin < qIdx := by
              by_contra hle_q; rcases eq_or_lt_of_le (not_lt.mp hle_q) with rfl | hq_lt_l
              · exact hlt_idx.ne hqIdx.symm
              · have hp := hprev_idx qIdx hq_lt_l; rw [hqIdx] at hp
                have hv : l = qIdx.1 := congr_arg Fin.val hp; dsimp [lFin] at hq_lt_l; omega
            have hq_u : E_s.u qIdx = E'.u lFin' := by rw [← hidx_spec qIdx, hqIdx]
            rcases exists_gt_of_swap_pairLT hdom_s hl_lt_q (hq_u.symm ▸ (hdom'.2 lFin').1)
                (by rwa [hq_u]) with ⟨E'_s, hsz'_s, hv'_s, hl'_s, hnorm'_s, hdom'_s, hlt'_s⟩
            exact not_le_of_gt hlt'_s
              (hmax_s E'_s hsz'_s hv'_s hl'_s (hnorm'_s.trans hnorm_s) hdom'_s)
          · push Not at hin
            let u_rep : Fin E_s.sz ↪ Fin p :=
              ⟨fun r ↦ if r = lFin then E'.u lFin' else E_s.u r, fun a b hab ↦ by
                by_cases ha : a = lFin <;> by_cases hb : b = lFin
                · rw [ha, hb]
                · subst ha; simp only [↓reduceIte, hb] at hab
                  exact absurd (E'.u.injective ((hidx_spec b).trans hab.symm)) (hin b)
                · subst hb; simp only [ha, ↓reduceIte] at hab
                  exact absurd (E'.u.injective ((hidx_spec a).trans hab)) (hin a)
                · simp only [ha, hb, ↓reduceIte] at hab; exact E_s.u.injective hab⟩
            let E'_s : ArcElemSeq p q :=
              ⟨E_s.sz, E_s.sz_pos, u_rep, fun r ↦ if r = lFin then E'.k lFin' else E_s.k r,
                E_s.v, E_s.l⟩
            have himg_rep : Finset.univ.image E'_s.u ⊆ Finset.univ.image E'.u := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
              change (if r = lFin then E'.u lFin' else E_s.u r) ∈ _
              by_cases hr : r = lFin
              · simp [hr]
              · simp only [hr, ↓reduceIte]
                exact himg_u (Finset.mem_image_of_mem _ (Finset.mem_univ r))
            have hdom_rep : E.DomLE E'_s := ⟨hdom_s.1, fun r ↦ ⟨by
              change pairLE _ (if r = lFin then _ else _, if r = lFin then _ else _)
              by_cases hr : r = lFin
              · rw [hr]; simp only [↓reduceIte]; exact (hdom'.2 lFin').1
              · simp only [hr, ↓reduceIte]; exact (hdom_s.2 r).1, (hdom_s.2 r).2⟩⟩
            have hdom_le_Es : E'_s.DomLE E_s := ⟨le_rfl, fun r ↦ ⟨by
              change pairLE (if r = lFin then _ else _, if r = lFin then _ else _) _
              by_cases hr : r = lFin
              · rw [hr]; simp only [↓reduceIte, pairLE_iff]
                exact (Prod.Lex.toLex_lt_toLex.mp hlex_gt).imp id fun ⟨hk, hu⟩ ↦
                  ⟨hk, Fin.le_def.mpr hu.le⟩
              · simp only [hr, ↓reduceIte]; exact pairLE_refl _, pairLE_refl _⟩⟩
            have hne_Es : E'_s ≠ E_s := fun h ↦ by
              rcases E_s with ⟨sz_s, pos_s, u_s, k_s, v_s, l_s⟩
              have hu_l : E'.u lFin' = u_s lFin := by
                simpa [u_rep] using congr_arg (fun f : Fin sz_s ↪ Fin p ↦ f lFin)
                  (eq_of_heq (ArcElemSeq.mk.inj h).2.1)
              exact hin lFin (E'.u.injective ((hidx_spec lFin).trans hu_l.symm))
            exact hmin_u E'_s rfl himg_rep HEq.rfl HEq.rfl hdom_rep hdom_le_Es hne_Es

private lemma swapElem_le_of_max {p q : ℕ} {E G : ArcElemSeq p q} {K : ArcMinorSeq p q}
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = K → E.DomLE E'' → E'' ≤ G)
    {F : ArcElemSeq q p} (hFsz : F.sz = (swapElem G).sz)
    (hFv : HEq F.v (swapElem G).v) (hFl : HEq F.l (swapElem G).l)
    (hFnorm : F.norm = swapMinor K) (hFdom : (swapElem E).DomLE F) : F ≤ swapElem G := by
  let E'' : ArcElemSeq p q := swapElem F
  have hE''_norm : E''.norm = K := by
    have h1 := swapElem_norm F; change (swapElem F).norm = K
    rw [h1, hFnorm]; rcases K with ⟨_, _, _, _, _⟩; rfl
  rcases eq_or_lt_of_le (hmax E'' hE''_norm ((swapElem_domLE_iff E E'').mp hFdom)) with h_eq | hlt
  · rw [← h_eq]; rcases F with ⟨_, _, _, _, _, _⟩; rfl
  · exact le_of_lt ((swapElem_lt_iff_of_left_eq (F₁ := E'') (F₂ := G) hFsz hFv hFl).mpr hlt)

/-- If $E'$ is the greatest element in $\{E'' \in \mathcal{E}(J') \mid E \le E''\}$ and
$1 \le s < \mathrm{sz}(E')$, then $\|E'(s)\|$ belongs to $\mathcal{W}_s(E, J')$ and is its
smallest element under $\prec$. -/
theorem norm_trunc_le_of_memSubMinorSet {p q : ℕ} {E E' : ArcElemSeq p q}
    {J' : ArcMinorSeq p q} (hnorm : E'.norm = J') (hdom : E.DomLE E')
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = J' → E.DomLE E'' → E'' ≤ E')
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s < E'.sz) :
    MemSubMinorSet E J' s (E'.trunc s hs1 hs.le).norm ∧
      ∀ J : ArcMinorSeq p q, MemSubMinorSet E J' s J → (E'.trunc s hs1 hs.le).norm ≤ J := by
  classical
  have hmem₀ := memSubMinorSet_norm_trunc hnorm hdom hs1 hs.le
  refine ⟨hmem₀, ?_⟩
  let J₀ := (E'.trunc s hs1 hs.le).norm
  let S := (minorSeqFinsetLe p q J₀.wt).filter (MemSubMinorSet E J' s)
  have hJ₀_mem : J₀ ∈ S := Finset.mem_filter.mpr ⟨mem_minorSeqFinsetLe.mpr le_rfl, hmem₀⟩
  let J_s := S.min' ⟨J₀, hJ₀_mem⟩
  have hJ_s_mem : MemSubMinorSet E J' s J_s :=
    (Finset.mem_filter.mp (Finset.min'_mem S ⟨J₀, hJ₀_mem⟩)).2
  have hJ_s_min : ∀ J : ArcMinorSeq p q, MemSubMinorSet E J' s J → J_s ≤ J := fun J hJ ↦ by
    by_cases hwt : J.wt ≤ J₀.wt
    · exact Finset.min'_le S J (Finset.mem_filter.mpr ⟨mem_minorSeqFinsetLe.mpr hwt, hJ⟩)
    · have hJs_wt : J_s.wt ≤ J₀.wt := by
        rcases (ArcMinorSeq.le_iff J_s J₀).mp (Finset.min'_le S J₀ hJ₀_mem) with
          hsz_lt | ⟨_, hlt⟩ | ⟨_, heq, _⟩
        · exfalso; have h1 := hJ_s_mem.1; have h2 : J₀.sz = s := rfl; omega
        · exact hlt.le
        · exact heq.le
      exact le_of_lt ((ArcMinorSeq.lt_iff J_s J).mpr
        (Or.inr (Or.inl ⟨hJ.1.trans hJ_s_mem.1.symm, by omega⟩)))
  rcases exists_greatest_of_isGreaterThan.mp hJ_s_mem.2.2.2 with ⟨E_s, hnorm_s, hdom_s, hmax_s⟩
  have hsz_s : E_s.sz = s :=
    (by simpa using congr_arg ArcMinorSeq.sz hnorm_s : E_s.sz = J_s.sz).trans hJ_s_mem.1
  have hs_Es : E_s.sz < E'.sz := hsz_s.trans_lt hs
  have hleft_eq := eq_trunc_left_of_max_and_min hnorm hdom (fun E'' _ _ _ ↦ hmax E'') hs_Es
    hnorm_s hdom_s (fun E'' _ _ _ ↦ hmax_s E'') hJ_s_mem.2.1
    fun E'' hsz'' himg_u hv'' _ hdom'' hle'' hne'' ↦ by
      have hv_eq : Finset.univ.image E''.v = Finset.univ.image E_s.v := by
        rcases E'' with ⟨sz1, _, _, _, v1, _⟩; rcases E_s with ⟨sz2, _, _, _, v2, _⟩
        dsimp only at hsz''; subst hsz''; cases eq_of_heq hv''; rfl
      refine not_le_of_gt (hnorm_s ▸ ArcElemSeq.norm_lt_of_domLT hle'' hne'')
        (hJ_s_min E''.norm ⟨hsz''.trans hsz_s, by rwa [image_norm_u, ← hnorm, image_norm_u],
          by rw [image_norm_v, hv_eq, ← image_norm_v E_s, hnorm_s]; exact hJ_s_mem.2.2.1,
          ⟨E'', rfl, hdom''⟩⟩)
  have hright_eq := eq_trunc_left_of_max_and_min (E := swapElem E) (E' := swapElem E')
    (E_s := swapElem E_s) (J' := swapMinor J') (J_s := swapMinor J_s)
    (by rw [swapElem_norm, hnorm]) ((swapElem_domLE_iff E E').mpr hdom)
    (fun _ ↦ swapElem_le_of_max hmax) hs_Es (by rw [swapElem_norm, hnorm_s])
    ((swapElem_domLE_iff E E_s).mpr hdom_s) (fun _ ↦ swapElem_le_of_max hmax_s) hJ_s_mem.2.2.1
    fun F hFsz himg_v hFu _ hFdom hFle hFne ↦ by
      let E'' : ArcElemSeq p q := swapElem F
      have hE''_ne : E'' ≠ E_s := fun h ↦
        hFne (by rw [← h]; rcases F with ⟨_, _, _, _, _, _⟩; rfl)
      have hu_eq : Finset.univ.image E''.u = Finset.univ.image E_s.u := by
        rcases F with ⟨sz1, _, _, _, u1, _⟩; rcases E_s with ⟨sz2, _, u2, _, _, _⟩
        dsimp only [E'', swapElem] at hFsz hFu ⊢; subst hFsz; cases eq_of_heq hFu; rfl
      refine not_le_of_gt
        (hnorm_s ▸ ArcElemSeq.norm_lt_of_domLT ((swapElem_domLE_iff E'' E_s).mp hFle) hE''_ne)
        (hJ_s_min E''.norm ⟨hFsz.trans hsz_s,
          by rw [image_norm_u, hu_eq, ← image_norm_u E_s, hnorm_s]; exact hJ_s_mem.2.1,
          by rwa [image_norm_v, ← hnorm, image_norm_v],
          ⟨E'', rfl, (swapElem_domLE_iff E E'').mp hFdom⟩⟩)
  have hEs_eq : E_s = E'.trunc s hs1 hs.le := by
    rcases E_s with ⟨sz1, pos1, u1, k1, v1, l1⟩; dsimp only at hsz_s; subst hsz_s
    exact ArcElemSeq.ext rfl (heq_of_eq (Function.Embedding.ext fun j ↦ (hleft_eq j).1))
      (heq_of_eq (funext fun j ↦ (hleft_eq j).2))
      (heq_of_eq (Function.Embedding.ext fun j ↦ (hright_eq j).1))
      (heq_of_eq (funext fun j ↦ (hright_eq j).2))
  have hJ₀_eq : (E'.trunc s hs1 hs.le).norm = J_s := by rw [← hnorm_s, hEs_eq]
  exact fun J hJ ↦ hJ₀_eq ▸ hJ_s_min J hJ

end SubMinorMinimality

/-! ### 2. Truncation shift additivity, shift minimality, and pivot shift bounds -/

section PivotShiftBounds

/-- Exact shift-weight additivity on truncations: if $E'$ is greatest in
$\{E'' \in \mathcal{E}(\|E'\|) \mid E \le E''\}$ and $1 \le s < \mathrm{sz}(E')$, then
$L(E, \|E'(s)\|) + R(E, \|E'(s)\|) + \mathrm{wt}(E(s)) = \mathrm{wt}(E'(s))$. -/
theorem leftShift_add_rightShift_norm_trunc {p q : ℕ} {E E' : ArcElemSeq p q} (hdom : E.DomLE E')
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E'.norm → E.DomLE E'' → E'' ≤ E')
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s < E'.sz) :
    leftShift E (E'.trunc s hs1 hs.le).norm (hs.le.trans hdom.1) +
      rightShift E (E'.trunc s hs1 hs.le).norm (hs.le.trans hdom.1) +
      (E.trunc s hs1 (hs.le.trans hdom.1)).wt = (E'.trunc s hs1 hs.le).wt := by
  have hsE : s ≤ E.sz := hs.le.trans hdom.1
  let J₀ := (E'.trunc s hs1 hs.le).norm
  have hmin := norm_trunc_le_of_memSubMinorSet rfl hdom hmax hs1 hs
  have hle : (E.trunc s hs1 hsE).wt + leftShift E J₀ hsE + rightShift E J₀ hsE ≤ J₀.wt :=
    (isGreaterThan_iff_shift_le hsE).mp hmin.1.2.2.2
  have hwt₀ : J₀.wt = (E'.trunc s hs1 hs.le).wt := ArcElemSeq.norm_wt _
  by_contra hne
  change leftShift E J₀ hsE + rightShift E J₀ hsE + (E.trunc s hs1 hsE).wt ≠
    (E'.trunc s hs1 hs.le).wt at hne
  have hlt : (E.trunc s hs1 hsE).wt + leftShift E J₀ hsE + rightShift E J₀ hsE <
      (E'.trunc s hs1 hs.le).wt := by rw [hwt₀] at hle; omega
  let J_low : ArcMinorSeq p q :=
    ⟨s, hs1, (E.trunc s hs1 hsE).wt + leftShift E J₀ hsE + rightShift E J₀ hsE, J₀.u, J₀.v⟩
  have hL : leftShift E J_low hsE = leftShift E J₀ hsE :=
    (leftShift_eq_orderEmbShift E J_low hsE).trans (leftShift_eq_orderEmbShift E J₀ hsE).symm
  have hR : rightShift E J_low hsE = rightShift E J₀ hsE :=
    (rightShift_eq_orderEmbShift E J_low hsE).trans (rightShift_eq_orderEmbShift E J₀ hsE).symm
  have hgt_low : IsGreaterThan E J_low := (isGreaterThan_iff_shift_le hsE).mpr (by rw [hL, hR])
  exact not_le_of_gt ((ArcMinorSeq.lt_iff J_low J₀).mpr (Or.inr (Or.inl ⟨rfl, hwt₀ ▸ hlt⟩)))
    (hmin.2 J_low ⟨rfl, hmin.1.2.1, hmin.1.2.2.1, hgt_low⟩)

/-- Integer-difference form: $L(E, \|E'(s)\|) + R(E, \|E'(s)\|) = \mathrm{wt}(E'(s)) -
\mathrm{wt}(E(s))$. -/
theorem leftShift_add_rightShift_norm_trunc_int {p q : ℕ} {E E' : ArcElemSeq p q}
    (hdom : E.DomLE E')
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E'.norm → E.DomLE E'' → E'' ≤ E')
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s < E'.sz) :
    (leftShift E (E'.trunc s hs1 hs.le).norm (hs.le.trans hdom.1) : ℤ) +
      rightShift E (E'.trunc s hs1 hs.le).norm (hs.le.trans hdom.1) =
      ((E'.trunc s hs1 hs.le).wt : ℤ) - (E.trunc s hs1 (hs.le.trans hdom.1)).wt := by
  have h := leftShift_add_rightShift_norm_trunc hdom hmax hs1 hs; omega

/-- Left-shift minimality across $\mathcal{W}_s(E, \|E'\|)$ ($1 \le s < \mathrm{sz}(E')$). -/
theorem leftShift_norm_trunc_le {p q : ℕ} {E E' : ArcElemSeq p q} (hdom : E.DomLE E')
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E'.norm → E.DomLE E'' → E'' ≤ E')
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s < E'.sz) {J : ArcMinorSeq p q}
    (hJ : MemSubMinorSet E E'.norm s J) :
    leftShift E (E'.trunc s hs1 hs.le).norm (hs.le.trans hdom.1) ≤
      leftShift E J (isGreaterThan_implies_sz_le hJ.2.2.2) := by
  have hsE : s ≤ E.sz := hs.le.trans hdom.1
  let J₀ := (E'.trunc s hs1 hs.le).norm
  have hmin := norm_trunc_le_of_memSubMinorSet rfl hdom hmax hs1 hs
  have hadd := leftShift_add_rightShift_norm_trunc hdom hmax hs1 hs
  rcases hJ with ⟨hJsz, hJu, _, _⟩; rcases J with ⟨szJ, posJ, wtJ, uJ, vJ⟩
  dsimp only at hJsz hJu ⊢; subst szJ; by_contra hnot
  let J₁ : ArcMinorSeq p q := ⟨s, posJ, wtJ, uJ, vJ⟩
  let J'' : ArcMinorSeq p q :=
    ⟨s, hs1, (E.trunc s hs1 hsE).wt + leftShift E J₁ hsE + rightShift E J₀ hsE, uJ, J₀.v⟩
  have hL : leftShift E J'' hsE = leftShift E J₁ hsE :=
    (leftShift_eq_orderEmbShift E J'' hsE).trans (leftShift_eq_orderEmbShift E J₁ hsE).symm
  have hR : rightShift E J'' hsE = rightShift E J₀ hsE :=
    (rightShift_eq_orderEmbShift E J'' hsE).trans (rightShift_eq_orderEmbShift E J₀ hsE).symm
  have hgt'' : IsGreaterThan E J'' := (isGreaterThan_iff_shift_le hsE).mpr (by rw [hL, hR])
  have hlt_wt : J''.wt < J₀.wt := by
    change (E.trunc s hs1 hsE).wt + leftShift E J₁ hsE + rightShift E J₀ hsE < J₀.wt
    rw [ArcElemSeq.norm_wt]; have : leftShift E J₁ hsE < leftShift E J₀ hsE := not_le.mp hnot
    have : leftShift E J₀ hsE + rightShift E J₀ hsE + (E.trunc s hs1 hsE).wt =
      (E'.trunc s hs1 hs.le).wt := hadd
    omega
  exact not_le_of_gt ((ArcMinorSeq.lt_iff J'' J₀).mpr (Or.inr (Or.inl ⟨rfl, hlt_wt⟩)))
    (hmin.2 J'' ⟨rfl, hJu, hmin.1.2.2.1, hgt''⟩)

/-- Right-shift minimality across $\mathcal{W}_s(E, \|E'\|)$ ($1 \le s < \mathrm{sz}(E')$). -/
theorem rightShift_norm_trunc_le {p q : ℕ} {E E' : ArcElemSeq p q} (hdom : E.DomLE E')
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E'.norm → E.DomLE E'' → E'' ≤ E')
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s < E'.sz) {J : ArcMinorSeq p q}
    (hJ : MemSubMinorSet E E'.norm s J) :
    rightShift E (E'.trunc s hs1 hs.le).norm (hs.le.trans hdom.1) ≤
      rightShift E J (isGreaterThan_implies_sz_le hJ.2.2.2) := by
  have hsE : s ≤ E.sz := hs.le.trans hdom.1
  let J₀ := (E'.trunc s hs1 hs.le).norm
  have hmin := norm_trunc_le_of_memSubMinorSet rfl hdom hmax hs1 hs
  have hadd := leftShift_add_rightShift_norm_trunc hdom hmax hs1 hs
  rcases hJ with ⟨hJsz, _, hJv, _⟩; rcases J with ⟨szJ, posJ, wtJ, uJ, vJ⟩
  dsimp only at hJsz hJv ⊢; subst szJ; by_contra hnot
  let J₁ : ArcMinorSeq p q := ⟨s, posJ, wtJ, uJ, vJ⟩
  let J'' : ArcMinorSeq p q :=
    ⟨s, hs1, (E.trunc s hs1 hsE).wt + leftShift E J₀ hsE + rightShift E J₁ hsE, J₀.u, vJ⟩
  have hL : leftShift E J'' hsE = leftShift E J₀ hsE :=
    (leftShift_eq_orderEmbShift E J'' hsE).trans (leftShift_eq_orderEmbShift E J₀ hsE).symm
  have hR : rightShift E J'' hsE = rightShift E J₁ hsE :=
    (rightShift_eq_orderEmbShift E J'' hsE).trans (rightShift_eq_orderEmbShift E J₁ hsE).symm
  have hgt'' : IsGreaterThan E J'' := (isGreaterThan_iff_shift_le hsE).mpr (by rw [hL, hR])
  have hlt_wt : J''.wt < J₀.wt := by
    change (E.trunc s hs1 hsE).wt + leftShift E J₀ hsE + rightShift E J₁ hsE < J₀.wt
    rw [ArcElemSeq.norm_wt]; have : rightShift E J₁ hsE < rightShift E J₀ hsE := not_le.mp hnot
    have : leftShift E J₀ hsE + rightShift E J₀ hsE + (E.trunc s hs1 hsE).wt =
      (E'.trunc s hs1 hs.le).wt := hadd
    omega
  exact not_le_of_gt ((ArcMinorSeq.lt_iff J'' J₀).mpr (Or.inr (Or.inl ⟨rfl, hlt_wt⟩)))
    (hmin.2 J'' ⟨rfl, hmin.1.2.1, hJv, hgt''⟩)

private lemma list_ofFn_reverse_lt_of_suffix_eq {h n : ℕ} {f g : Fin h ↪o Fin n} {m : Fin h}
    (hsuf : ∀ r : Fin h, m.1 < r.1 → f r = g r) (hlt : f m < g m) :
    (List.ofFn fun i : Fin h ↦ (f i : ℕ)).reverse <
      (List.ofFn fun i : Fin h ↦ (g i : ℕ)).reverse := by
  have hm_lt : m.1 < h := m.2
  refine list_lex_lt_of_first_diff (h - 1 - m.1) (by simp; omega) (by simp; omega) ?_ ?_
  · intro j hj; rw [List.getElem_reverse, List.getElem_reverse]
    simp only [List.length_ofFn, List.getElem_ofFn]
    exact congr_arg Fin.val (hsuf ⟨h - 1 - j, by omega⟩ (by dsimp; omega))
  · rw [List.getElem_reverse, List.getElem_reverse]
    simp only [List.length_ofFn, List.getElem_ofFn]
    have hm_eq : (⟨h - 1 - (h - 1 - m.1), by omega⟩ : Fin h) = m := Fin.ext (by dsimp; omega)
    rw [hm_eq]; exact hlt

private lemma left_min_word_prop {p q : ℕ} {E_b E_a : ArcElemSeq p q} (hdom : E_b.DomLE E_a)
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E_a.norm → E_b.DomLE E'' → E'' ≤ E_a)
    {h : ℕ} (hh1 : 1 ≤ h) (hh : h < E_a.sz) :
    let hhb : h ≤ E_b.sz := hh.le.trans hdom.1
    let J_ah := (E_a.trunc h hh1 hh.le).norm
    ∀ f_J : Fin h ↪o Fin p, Finset.univ.image f_J ⊆ Finset.univ.image E_a.norm.u →
      orderEmbShift (E_b.trunc h hh1 hhb).norm.u f_J ≤
        orderEmbShift (E_b.trunc h hh1 hhb).norm.u J_ah.u →
      ∀ m : Fin h, (∀ r : Fin h, m.1 < r.1 → f_J r = J_ah.u r) → ¬ f_J m < J_ah.u m := by
  intro hhb J_ah f_J hsub hsh m hsuf hlt
  have hmin := norm_trunc_le_of_memSubMinorSet rfl hdom hmax hh1 hh
  have hadd : orderEmbShift (E_b.trunc h hh1 hhb).norm.u J_ah.u +
      orderEmbShift (E_b.trunc h hh1 hhb).norm.v J_ah.v + (E_b.trunc h hh1 hhb).wt =
      (E_a.trunc h hh1 hh.le).wt := leftShift_add_rightShift_norm_trunc hdom hmax hh1 hh
  let J : ArcMinorSeq p q := ⟨h, hh1, J_ah.wt, f_J, J_ah.v⟩
  have hgt : IsGreaterThan E_b J := (isGreaterThan_iff_shift_le hhb).mpr (by
    change (E_b.trunc h hh1 hhb).wt + orderEmbShift (E_b.trunc h hh1 hhb).norm.u f_J +
      orderEmbShift (E_b.trunc h hh1 hhb).norm.v J_ah.v ≤ (E_a.trunc h hh1 hh.le).norm.wt
    rw [ArcElemSeq.norm_wt]; omega)
  have hlt_J : J < J_ah := (ArcMinorSeq.lt_iff J J_ah).mpr <| Or.inr <| Or.inr
    ⟨(rfl : J_ah.sz = J.sz), (rfl : J.wt = J_ah.wt), by
      rw [ArcMinorSeq.word_def, ArcMinorSeq.word_def]; change List.Lex (· < ·) _ _
      exact (list_lex_append_right_iff _
        (by simp only [List.length_reverse, List.length_ofFn]; rfl)).mpr
        (list_ofFn_reverse_lt_of_suffix_eq hsuf hlt)⟩
  exact not_le_of_gt hlt_J (hmin.2 J ⟨rfl, hsub, hmin.1.2.2.1, hgt⟩)

private lemma right_min_word_prop {p q : ℕ} {E_b E_a : ArcElemSeq p q} (hdom : E_b.DomLE E_a)
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E_a.norm → E_b.DomLE E'' → E'' ≤ E_a)
    {h : ℕ} (hh1 : 1 ≤ h) (hh : h < E_a.sz) :
    let hhb : h ≤ E_b.sz := hh.le.trans hdom.1
    let J_ah := (E_a.trunc h hh1 hh.le).norm
    ∀ f_J : Fin h ↪o Fin q, Finset.univ.image f_J ⊆ Finset.univ.image E_a.norm.v →
      orderEmbShift (E_b.trunc h hh1 hhb).norm.v f_J ≤
        orderEmbShift (E_b.trunc h hh1 hhb).norm.v J_ah.v →
      ∀ m : Fin h, (∀ r : Fin h, m.1 < r.1 → f_J r = J_ah.v r) → ¬ f_J m < J_ah.v m := by
  intro hhb J_ah f_J hsub hsh m hsuf hlt
  have hmin := norm_trunc_le_of_memSubMinorSet rfl hdom hmax hh1 hh
  have hadd : orderEmbShift (E_b.trunc h hh1 hhb).norm.u J_ah.u +
      orderEmbShift (E_b.trunc h hh1 hhb).norm.v J_ah.v + (E_b.trunc h hh1 hhb).wt =
      (E_a.trunc h hh1 hh.le).wt := leftShift_add_rightShift_norm_trunc hdom hmax hh1 hh
  let J : ArcMinorSeq p q := ⟨h, hh1, J_ah.wt, J_ah.u, f_J⟩
  have hgt : IsGreaterThan E_b J := (isGreaterThan_iff_shift_le hhb).mpr (by
    change (E_b.trunc h hh1 hhb).wt + orderEmbShift (E_b.trunc h hh1 hhb).norm.u J_ah.u +
      orderEmbShift (E_b.trunc h hh1 hhb).norm.v f_J ≤ (E_a.trunc h hh1 hh.le).norm.wt
    rw [ArcElemSeq.norm_wt]; omega)
  have hlt_J : J < J_ah := (ArcMinorSeq.lt_iff J J_ah).mpr <| Or.inr <| Or.inr
    ⟨(rfl : J_ah.sz = J.sz), (rfl : J.wt = J_ah.wt), by
      rw [ArcMinorSeq.word_def, ArcMinorSeq.word_def]; change List.Lex (· < ·) _ _
      exact List.Lex.append_left _ (list_ofFn_reverse_lt_of_suffix_eq hsuf hlt) _⟩
  exact not_le_of_gt hlt_J (hmin.2 J ⟨rfl, hmin.1.2.1, hsub, hgt⟩)

/-- Row-pivot upper bound $L(E_b, \|E_a(h)\|) \le i_1$ when $\|E_a\|.u(i_2) = \|E_a(h)\|.u(i_1)$
with $i_1 < i_2$. -/
theorem leftShift_le_pivot {p q : ℕ} {E_b E_a : ArcElemSeq p q} (hdom : E_b.DomLE E_a)
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E_a.norm → E_b.DomLE E'' → E'' ≤ E_a)
    {h : ℕ} (hh1 : 1 ≤ h) (hh : h < E_a.sz) {i₁ : Fin h} {i₂ : Fin E_a.sz}
    (hpiv : E_a.norm.u i₂ = (E_a.trunc h hh1 hh.le).norm.u i₁) (hlt : i₁.1 < i₂.1) :
    leftShift E_b (E_a.trunc h hh1 hh.le).norm (hh.le.trans hdom.1) ≤ i₁.1 := by
  have hL := leftShift_eq_orderEmbShift E_b (E_a.trunc h hh1 hh.le).norm (hh.le.trans hdom.1)
  rw [hL]
  exact orderEmbShift_le_pivot (memSubMinorSet_norm_trunc rfl hdom hh1 hh.le).2.1
    (left_min_word_prop hdom hmax hh1 hh) hpiv hlt

/-- Strict row-shift lower bound across a pivot: if $E_a$ is greatest in
$\{E'' \in \mathcal{E}(\|E_a\|) \mid E_b \le E''\}$, $1 \le h < \mathrm{sz}(E_a)$,
$\|E_a\|.u(i_2) = \|E_a(h)\|.u(i_1)$ with $i_1 < i_2$, and $K$ of size $h$ contains at least $s$
row indices from $\{\|E_a\|.u(r) \mid r < i_2\}$, then
$L(E_b, \|E_a(h)\|) + s \le L(E_b, K) + i_1$. -/
theorem leftShift_gt_of_lt_pivot {p q : ℕ} {E_b E_a : ArcElemSeq p q} (hdom : E_b.DomLE E_a)
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E_a.norm → E_b.DomLE E'' → E'' ≤ E_a)
    {h : ℕ} (hh1 : 1 ≤ h) (hh : h < E_a.sz) {i₁ : Fin h} {i₂ : Fin E_a.sz}
    (hpiv : E_a.norm.u i₂ = (E_a.trunc h hh1 hh.le).norm.u i₁) (hlt : i₁.1 < i₂.1)
    {K : ArcMinorSeq p q} (hKsz : K.sz = h) {s : ℕ}
    (hs : s ≤ (Finset.univ.image K.u ∩
      (Finset.univ.filter fun r : Fin E_a.sz ↦ r.1 < i₂.1).image E_a.norm.u).card) :
    leftShift E_b (E_a.trunc h hh1 hh.le).norm (hh.le.trans hdom.1) + s ≤
      leftShift E_b K (hKsz.trans_le (hh.le.trans hdom.1)) + i₁.1 := by
  rcases K with ⟨szK, posK, wtK, uK, vK⟩; dsimp only at hKsz hs ⊢; subst szK
  have hL₁ := leftShift_eq_orderEmbShift E_b (E_a.trunc h hh1 hh.le).norm (hh.le.trans hdom.1)
  have hL₂ := leftShift_eq_orderEmbShift E_b ⟨h, posK, wtK, uK, vK⟩ (hh.le.trans hdom.1)
  rw [hL₁, hL₂]
  exact orderEmbShift_gt_of_lt_pivot (memSubMinorSet_norm_trunc rfl hdom hh1 hh.le).2.1
    (left_min_word_prop hdom hmax hh1 hh) hpiv hlt hs

/-- Integer form: $L(E_b, \|E_a(h)\|) + s - (i_1 + 1) < L(E_b, K)$ (1-indexed $i_1 + 1$). -/
theorem leftShift_gt_of_lt_pivot_int {p q : ℕ} {E_b E_a : ArcElemSeq p q} (hdom : E_b.DomLE E_a)
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E_a.norm → E_b.DomLE E'' → E'' ≤ E_a)
    {h : ℕ} (hh1 : 1 ≤ h) (hh : h < E_a.sz) {i₁ : Fin h} {i₂ : Fin E_a.sz}
    (hpiv : E_a.norm.u i₂ = (E_a.trunc h hh1 hh.le).norm.u i₁) (hlt : i₁.1 < i₂.1)
    {K : ArcMinorSeq p q} (hKsz : K.sz = h) {s : ℕ}
    (hs : s ≤ (Finset.univ.image K.u ∩
      (Finset.univ.filter fun r : Fin E_a.sz ↦ r.1 < i₂.1).image E_a.norm.u).card) :
    (leftShift E_b (E_a.trunc h hh1 hh.le).norm (hh.le.trans hdom.1) : ℤ) + s -
      (i₁.1 + 1 : ℤ) < (leftShift E_b K (hKsz.trans_le (hh.le.trans hdom.1)) : ℤ) := by
  have h1 := leftShift_gt_of_lt_pivot hdom hmax hh1 hh hpiv hlt hKsz hs; omega

/-- Column-pivot upper bound $R(E_b, \|E_a(h)\|) \le j_1$ when
$\|E_a\|.v(j_2) = \|E_a(h)\|.v(j_1)$ with $j_1 < j_2$. -/
theorem rightShift_le_pivot {p q : ℕ} {E_b E_a : ArcElemSeq p q} (hdom : E_b.DomLE E_a)
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E_a.norm → E_b.DomLE E'' → E'' ≤ E_a)
    {h : ℕ} (hh1 : 1 ≤ h) (hh : h < E_a.sz) {j₁ : Fin h} {j₂ : Fin E_a.sz}
    (hpiv : E_a.norm.v j₂ = (E_a.trunc h hh1 hh.le).norm.v j₁) (hlt : j₁.1 < j₂.1) :
    rightShift E_b (E_a.trunc h hh1 hh.le).norm (hh.le.trans hdom.1) ≤ j₁.1 := by
  have hR := rightShift_eq_orderEmbShift E_b (E_a.trunc h hh1 hh.le).norm (hh.le.trans hdom.1)
  rw [hR]
  exact orderEmbShift_le_pivot (memSubMinorSet_norm_trunc rfl hdom hh1 hh.le).2.2.1
    (right_min_word_prop hdom hmax hh1 hh) hpiv hlt

/-- Strict column-shift lower bound across a pivot: if $E_a$ is greatest in
$\{E'' \in \mathcal{E}(\|E_a\|) \mid E_b \le E''\}$, $1 \le h < \mathrm{sz}(E_a)$,
$\|E_a\|.v(j_2) = \|E_a(h)\|.v(j_1)$ with $j_1 < j_2$, and $K$ of size $h$ contains at least $s$
column indices from $\{\|E_a\|.v(r) \mid r < j_2\}$, then
$R(E_b, \|E_a(h)\|) + s \le R(E_b, K) + j_1$. -/
theorem rightShift_gt_of_lt_pivot {p q : ℕ} {E_b E_a : ArcElemSeq p q} (hdom : E_b.DomLE E_a)
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E_a.norm → E_b.DomLE E'' → E'' ≤ E_a)
    {h : ℕ} (hh1 : 1 ≤ h) (hh : h < E_a.sz) {j₁ : Fin h} {j₂ : Fin E_a.sz}
    (hpiv : E_a.norm.v j₂ = (E_a.trunc h hh1 hh.le).norm.v j₁) (hlt : j₁.1 < j₂.1)
    {K : ArcMinorSeq p q} (hKsz : K.sz = h) {s : ℕ}
    (hs : s ≤ (Finset.univ.image K.v ∩
      (Finset.univ.filter fun r : Fin E_a.sz ↦ r.1 < j₂.1).image E_a.norm.v).card) :
    rightShift E_b (E_a.trunc h hh1 hh.le).norm (hh.le.trans hdom.1) + s ≤
      rightShift E_b K (hKsz.trans_le (hh.le.trans hdom.1)) + j₁.1 := by
  rcases K with ⟨szK, posK, wtK, uK, vK⟩; dsimp only at hKsz hs ⊢; subst szK
  have hR₁ := rightShift_eq_orderEmbShift E_b (E_a.trunc h hh1 hh.le).norm (hh.le.trans hdom.1)
  have hR₂ := rightShift_eq_orderEmbShift E_b ⟨h, posK, wtK, uK, vK⟩ (hh.le.trans hdom.1)
  rw [hR₁, hR₂]
  exact orderEmbShift_gt_of_lt_pivot (memSubMinorSet_norm_trunc rfl hdom hh1 hh.le).2.2.1
    (right_min_word_prop hdom hmax hh1 hh) hpiv hlt hs

/-- Integer form: $R(E_b, \|E_a(h)\|) + s - (j_1 + 1) < R(E_b, K)$ (1-indexed $j_1 + 1$). -/
theorem rightShift_gt_of_lt_pivot_int {p q : ℕ} {E_b E_a : ArcElemSeq p q} (hdom : E_b.DomLE E_a)
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E_a.norm → E_b.DomLE E'' → E'' ≤ E_a)
    {h : ℕ} (hh1 : 1 ≤ h) (hh : h < E_a.sz) {j₁ : Fin h} {j₂ : Fin E_a.sz}
    (hpiv : E_a.norm.v j₂ = (E_a.trunc h hh1 hh.le).norm.v j₁) (hlt : j₁.1 < j₂.1)
    {K : ArcMinorSeq p q} (hKsz : K.sz = h) {s : ℕ}
    (hs : s ≤ (Finset.univ.image K.v ∩
      (Finset.univ.filter fun r : Fin E_a.sz ↦ r.1 < j₂.1).image E_a.norm.v).card) :
    (rightShift E_b (E_a.trunc h hh1 hh.le).norm (hh.le.trans hdom.1) : ℤ) + s -
      (j₁.1 + 1 : ℤ) < (rightShift E_b K (hKsz.trans_le (hh.le.trans hdom.1)) : ℤ) := by
  have h1 := rightShift_gt_of_lt_pivot hdom hmax hh1 hh hpiv hlt hKsz hs; omega

end PivotShiftBounds

end Papers.arxiv_2108_06864

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margaret-Ellen Messinger, Spencer Yarnell,
   "The Pyro game: a slow intelligent fire", arXiv:2108.00101, https://arxiv.org/abs/2108.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00101.Defs

import Mathlib.Tactic.FinCases

/-!
# The Pyro Game on the Infinite Strong Grid

Formalizes Algorithm `alg:strong`, the two-firefighter containment theorem, and the
one-firefighter impossibility conjecture for the Pyro game on the infinite 2D strong grid
`intStarGraph 2` (`arXiv:2108.00101`, Section 4.1).

## Main declarations

- `Papers.arxiv_2108_00101.strongSphere29`, `Papers.arxiv_2108_00101.strongCornersT`,
  `Papers.arxiv_2108_00101.strongBoundaryD`: the radius-29 $\ell_\infty$ sphere in
  $\mathbb{Z}^2$, its 52-vertex corner shield $T$, and its 180-vertex boundary remainder
  $D = S_{29} \setminus T$.
- `Papers.arxiv_2108_00101.strongPyroStrategy`: two-firefighter strategy on `intStarGraph 2`
  protecting $T$ during the first 26 rounds and defending $D$ along four symmetric wall windows.
- `Papers.arxiv_2108_00101.strongPyroStrategy_avoids_sphere29`,
  `Papers.arxiv_2108_00101.pyroContained_intStar2_two`: proof that `strongPyroStrategy` keeps
  all burned vertices strictly inside $\ell_\infty$ norm $29$, whence two firefighters can contain
  the Pyro on `intStarGraph 2`.
- `Papers.arxiv_2108_00101.strongGridPyroOneConjecture`: conjecture that one firefighter cannot
  contain the Pyro on `intStarGraph 2`.
- `Papers.arxiv_2108_00101.strongCornersTLiteral`,
  `Papers.arxiv_2108_00101.card_strongCornersTLiteral`,
  `Papers.arxiv_2108_00101.strongBoundaryD_corner_strip_counterexample`,
  `Papers.arxiv_2108_00101.literalStrongPyroStrategy`,
  `Papers.arxiv_2108_00101.cornerEscapeAdvStrategy`,
  `Papers.arxiv_2108_00101.literalStrongPyroStrategy_burns_sphere29`: counterexamples for the
  typographical bound `-29 < x ≤ 23` on line 196 (`142 ≠ 52`) and the literal axis-membership test
  on lines 215–219 and 227 of `NewFFandPyro.tex`.

## Source correspondence

- `NewFFandPyro.tex` (`arXiv:2108.00101`):
  - Lines 194-198: `strongCornersT`, `strongBoundaryD`, `card_strongCornersT`
  - Algorithm `\label{alg:strong}` (lines 207-219): `strongPyroStrategy`
  - Theorem (lines 223-239): `strongPyroStrategy_avoids_sphere29`, `pyroContained_intStar2_two`
  - Conjecture (line 243): `strongGridPyroOneConjecture`

## Formalization Notes

- Line 196 of `NewFFandPyro.tex` writes `-29 < x \le 23` in the second clause defining $T$;
  this is a typo for `-29 < x \le -23`, matching Figure `fig:strongT` and $|T| = 52$ on line 198.
- Line 215 of `NewFFandPyro.tex` writes `|x| \ge 25` and `|y| \ge 25` where `|x| \ge 25` or
  `|y| \ge 25` holds for $\|(x, y)\|_\infty \in \{25, 26, 27, 28\}$.
- Lines 215-219 and 227 assert that either $(x, y + i) \in D$ or $(x + i, y) \in D$; however, in
  the corner strip $23 \le |x| \le 24$ with $25 \le |y| \le 28$ (and symmetrically
  $23 \le |y| \le 24$ with $25 \le |x| \le 28$), both points fall in $T$ while $A_t$ (resp.
  $B_t$) still intersects $D$ at $(\pm 22, \pm 29), (\pm 21, \pm 29)$ (resp.
  $(\pm 29, \pm 22), (\pm 29, \pm 21)$), as seen along
  $(24, 24) \to (24, 25) \to (24, 26) \to (24, 27) \to (23, 28) \to (22, 29)$. Applying $A_t$
  whenever $|x| \le 24$ and $B_t$ whenever $|y| \le 24$ (falling back to $D$ only when
  $25 \le |x|, |y|$) ensures containment against every Pyro strategy.
-/

public section

namespace Papers.arxiv_2108_00101

open Combinatorics.Grid

section SphereSets

/-- The radius-29 $\ell_\infty$ sphere around the origin in $\mathbb{Z}^2$. -/
def strongSphere29 : Finset (Fin 2 → ℤ) :=
  intLInfSphere (0 : Fin 2 → ℤ) 29

lemma strongSphere29_def :
    strongSphere29 = intLInfSphere (0 : Fin 2 → ℤ) 29 := by rfl

attribute [local irreducible] strongSphere29

@[simp] lemma mem_strongSphere29 {v : Fin 2 → ℤ} :
    v ∈ strongSphere29 ↔ intLInfNorm v = 29 := by
  simp [strongSphere29_def]

/-- The 52-vertex corner shield $T$ on the radius-29 $\ell_\infty$ sphere in $\mathbb{Z}^2$,
consisting of all vertices $(x, y)$ of $\ell_\infty$ norm $29$ with $|x| \ge 23$ and
$|y| \ge 23$. -/
def strongCornersT : Finset (Fin 2 → ℤ) :=
  strongSphere29.filter fun v ↦ 23 ≤ (v 0).natAbs ∧ 23 ≤ (v 1).natAbs

lemma strongCornersT_def :
    strongCornersT =
      strongSphere29.filter fun v ↦ 23 ≤ (v 0).natAbs ∧ 23 ≤ (v 1).natAbs := by rfl

attribute [local irreducible] strongCornersT

@[simp] lemma mem_strongCornersT {v : Fin 2 → ℤ} :
    v ∈ strongCornersT ↔ intLInfNorm v = 29 ∧ 23 ≤ (v 0).natAbs ∧ 23 ≤ (v 1).natAbs := by
  simp [strongCornersT_def]

private lemma strongCornersT_subset_sphere29 : strongCornersT ⊆ strongSphere29 := by
  rw [strongCornersT_def]
  exact Finset.filter_subset _ _

private lemma intLInfNorm_two_iff {v : Fin 2 → ℤ} {r : ℕ} :
    intLInfNorm v = r ↔ max (v 0).natAbs (v 1).natAbs = r := by
  have h1 : ∀ k : ℕ, intLInfNorm v ≤ k ↔ max (v 0).natAbs (v 1).natAbs ≤ k := fun k ↦ by
    rw [intLInfNorm_le_iff, Fin.forall_fin_two, max_le_iff]
  exact ⟨fun h ↦ le_antisymm ((h1 r).mp h.le) (by
      by_contra hlt
      have hle : max (v 0).natAbs (v 1).natAbs ≤ r - 1 := by omega
      have := (h1 (r - 1)).mpr hle
      omega),
    fun h ↦ le_antisymm ((h1 r).mpr h.le) (by
      by_contra hlt
      have hle : intLInfNorm v ≤ r - 1 := by omega
      have := (h1 (r - 1)).mp hle
      omega)⟩

/-- The corner shield $T$ has cardinality $52$. -/
theorem card_strongCornersT : strongCornersT.card = 52 := by
  let S29 : Finset ℤ := Finset.Icc (-29) (-23) ∪ Finset.Icc 23 29
  let S28 : Finset ℤ := Finset.Icc (-28) (-23) ∪ Finset.Icc 23 28
  let P29 : Finset ℤ := {-29, 29}
  let emb : ℤ × ℤ ↪ (Fin 2 → ℤ) :=
    ⟨fun p ↦ pt2 p.1 p.2, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
      Prod.ext (pt2_inj.mp h).1 (pt2_inj.mp h).2⟩
  have hemb : ∀ p : ℤ × ℤ, emb p = pt2 p.1 p.2 := fun _ ↦ rfl
  let Tv : Finset (Fin 2 → ℤ) := (P29 ×ˢ S29).map emb
  let Th : Finset (Fin 2 → ℤ) := (S28 ×ˢ P29).map emb
  have hS29_disj : Disjoint (Finset.Icc (-29 : ℤ) (-23)) (Finset.Icc 23 29) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega
  have hS28_disj : Disjoint (Finset.Icc (-28 : ℤ) (-23)) (Finset.Icc 23 28) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega
  have hS29_card : S29.card = 14 := by
    rw [Finset.card_union_of_disjoint hS29_disj, Int.card_Icc, Int.card_Icc]
    omega
  have hS28_card : S28.card = 12 := by
    rw [Finset.card_union_of_disjoint hS28_disj, Int.card_Icc, Int.card_Icc]
    omega
  have hP29_card : P29.card = 2 := by
    rw [Finset.card_pair (by omega : (-29 : ℤ) ≠ 29)]
  have hdisj : Disjoint Tv Th := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
    simp only [Tv, Th, Finset.mem_map, Finset.mem_product, hemb] at hv1 hv2
    rcases hv1 with ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩
    rcases hv2 with ⟨⟨c, d⟩, ⟨hc, _⟩, heq⟩
    have hac : c = a := (pt2_inj.mp heq).1
    subst hac
    simp only [P29, S28, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_Icc] at ha hc
    omega
  have heq : strongCornersT = Tv ∪ Th := by
    ext v
    rw [mem_strongCornersT, intLInfNorm_two_iff, Finset.mem_union]
    simp only [Tv, Th, Finset.mem_map, Finset.mem_product, hemb,
      P29, S29, S28, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro ⟨hmax, h0, h1⟩
      have hv : pt2 (v 0) (v 1) = v := pt2_eta v
      rcases le_or_gt 29 (v 0).natAbs with h0_29 | h0_lt
      · left
        refine ⟨(v 0, v 1), ⟨?_, ?_⟩, hv⟩ <;> omega
      · right
        refine ⟨(v 0, v 1), ⟨?_, ?_⟩, hv⟩ <;> omega
    · rintro (⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩)
      · simp only [pt2_zero, pt2_one]
        omega
      · simp only [pt2_zero, pt2_one]
        omega
  rw [heq, Finset.card_union_of_disjoint hdisj]
  simp only [Tv, Th, Finset.card_map, Finset.card_product, hP29_card, hS29_card, hS28_card]

/-- The 180-vertex boundary remainder $D = S_{29} \setminus T$ on the radius-29 $\ell_\infty$
sphere in $\mathbb{Z}^2$. -/
def strongBoundaryD : Finset (Fin 2 → ℤ) :=
  strongSphere29 \ strongCornersT

lemma strongBoundaryD_def :
    strongBoundaryD = strongSphere29 \ strongCornersT := by rfl

attribute [local irreducible] strongBoundaryD

@[simp] lemma mem_strongBoundaryD {v : Fin 2 → ℤ} :
    v ∈ strongBoundaryD ↔
      intLInfNorm v = 29 ∧ ((v 0).natAbs ≤ 22 ∨ (v 1).natAbs ≤ 22) := by
  rw [strongBoundaryD_def, Finset.mem_sdiff, mem_strongSphere29, mem_strongCornersT]
  omega

private lemma strongBoundaryD_subset_sphere29 : strongBoundaryD ⊆ strongSphere29 := by
  rw [strongBoundaryD_def]
  exact Finset.sdiff_subset

lemma disjoint_strongCornersT_strongBoundaryD : Disjoint strongCornersT strongBoundaryD := by
  rw [strongBoundaryD_def]
  exact disjoint_sdiff_self_right

end SphereSets

attribute [local irreducible] strongSphere29 strongCornersT strongBoundaryD

section WallSymmetry

private def wallSgn (pos : Bool) : ℤ :=
  if pos then 1 else -1

private def wallPt (a : Fin 2) (pos : Bool) (perp long : ℤ) : Fin 2 → ℤ :=
  fun i ↦ if i = a then wallSgn pos * long else perp

private lemma wallSgn_mul_wallSgn (pos : Bool) : wallSgn pos * wallSgn pos = 1 := by
  cases pos <;> rfl

private lemma wallSgn_natAbs (pos : Bool) : (wallSgn pos).natAbs = 1 := by
  cases pos <;> rfl

@[simp] private lemma wallPt_self (a : Fin 2) (pos : Bool) (perp long : ℤ) :
    wallPt a pos perp long a = wallSgn pos * long := by
  simp [wallPt]

@[simp] private lemma wallPt_other (a : Fin 2) (pos : Bool) (perp long : ℤ) :
    wallPt a pos perp long (1 - a) = perp := by
  have hne : (1 - a : Fin 2) ≠ a := by fin_cases a <;> decide
  simp [wallPt, hne]

private lemma wallPt_eta (a : Fin 2) (pos : Bool) (u : Fin 2 → ℤ) :
    wallPt a pos (u (1 - a)) (wallSgn pos * u a) = u := by
  ext i
  fin_cases a <;> fin_cases i <;> simp [wallPt, ← mul_assoc, wallSgn_mul_wallSgn]

private lemma intLInfNorm_wallPt (a : Fin 2) (pos : Bool) (perp long : ℤ) :
    intLInfNorm (wallPt a pos perp long) = max perp.natAbs long.natAbs := by
  rw [intLInfNorm_two_iff]
  fin_cases a <;> simp [wallPt, Int.natAbs_mul, wallSgn_natAbs, max_comm]

private lemma wallPt_mem_strongCornersT {a : Fin 2} {pos : Bool} {perp : ℤ}
    (h1 : 23 ≤ perp.natAbs) (h2 : perp.natAbs ≤ 29) :
    wallPt a pos perp 29 ∈ strongCornersT := by
  rw [mem_strongCornersT, intLInfNorm_wallPt]
  fin_cases a <;> simp [wallPt, Int.natAbs_mul, wallSgn_natAbs] <;> omega

private lemma intStarGraph_adj_wallPt_iff {a : Fin 2} {pos : Bool} {u : Fin 2 → ℤ} {p l : ℤ} :
    (intStarGraph 2).Adj u (wallPt a pos p l) ↔
      (u (1 - a) - p).natAbs ≤ 1 ∧ (wallSgn pos * u a - l).natAbs ≤ 1 ∧
        (u (1 - a) ≠ p ∨ wallSgn pos * u a ≠ l) := by
  rw [intStarGraph_adj_iff, intLInfDist_def]
  have hsub : u - wallPt a pos p l =
      wallPt a pos (u (1 - a) - p) (wallSgn pos * u a - l) := by
    conv_lhs => rw [← wallPt_eta a pos u]
    ext i
    fin_cases a <;> fin_cases i <;> simp [wallPt, mul_sub]
  rw [hsub, intLInfNorm_wallPt]
  omega

private lemma mem_strongBoundaryD_exists_wallPt {v : Fin 2 → ℤ} (hv : v ∈ strongBoundaryD) :
    ∃ (a : Fin 2) (pos : Bool) (perp : ℤ), perp.natAbs ≤ 22 ∧ v = wallPt a pos perp 29 := by
  rw [mem_strongBoundaryD, intLInfNorm_two_iff] at hv
  rcases hv with ⟨hmax, hle⟩
  rcases hle with h0 | h1
  · have hv1 : (v 1).natAbs = 29 := by omega
    refine ⟨1, decide (0 ≤ v 1), v 0, h0, ?_⟩
    have hmul : wallSgn (decide (0 ≤ v 1)) * 29 = v 1 := by
      cases h : decide (0 ≤ v 1) <;> simp_all [wallSgn] <;> omega
    ext i
    fin_cases i
    · simp [wallPt]
    · simp [wallPt, hmul]
  · have hv0 : (v 0).natAbs = 29 := by omega
    refine ⟨0, decide (0 ≤ v 0), v 1, h1, ?_⟩
    have hmul : wallSgn (decide (0 ≤ v 0)) * 29 = v 0 := by
      cases h : decide (0 ≤ v 0) <;> simp_all [wallSgn] <;> omega
    ext i
    fin_cases i
    · simp [wallPt, hmul]
    · simp [wallPt]

end WallSymmetry

section SelectionAndStrategy

private noncomputable def pickUpToTwo (S : Finset (Fin 2 → ℤ)) : Finset (Fin 2 → ℤ) :=
  if h₁ : S.Nonempty then
    let v₁ := Classical.choose h₁
    if h₂ : (S.erase v₁).Nonempty then
      {v₁, Classical.choose h₂}
    else
      {v₁}
  else
    ∅

private lemma pickUpToTwo_subset (S : Finset (Fin 2 → ℤ)) : pickUpToTwo S ⊆ S := by
  unfold pickUpToTwo
  split_ifs with h₁
  · dsimp only
    split_ifs with h₂
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Classical.choose_spec h₁
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_of_mem_erase (Classical.choose_spec h₂)
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Classical.choose_spec h₁
  · exact Finset.empty_subset _

private lemma card_pickUpToTwo_eq (S : Finset (Fin 2 → ℤ)) :
    (pickUpToTwo S).card = min 2 S.card := by
  unfold pickUpToTwo
  split_ifs with h₁
  · dsimp only
    split_ifs with h₂
    · have hv₁ : Classical.choose h₁ ∈ S := Classical.choose_spec h₁
      have hv₂ : Classical.choose h₂ ∈ S.erase (Classical.choose h₁) := Classical.choose_spec h₂
      have hne : Classical.choose h₁ ≠ Classical.choose h₂ :=
        (Finset.ne_of_mem_erase hv₂).symm
      have hcard_pos : 0 < (S.erase (Classical.choose h₁)).card := Finset.card_pos.mpr h₂
      have hcard_S : 2 ≤ S.card := by
        rw [Finset.card_erase_of_mem hv₁] at hcard_pos
        omega
      rw [Finset.card_pair hne]
      omega
    · have hv₁ : Classical.choose h₁ ∈ S := Classical.choose_spec h₁
      rw [Finset.not_nonempty_iff_eq_empty] at h₂
      have hcard_er : (S.erase (Classical.choose h₁)).card = 0 := by rw [h₂, Finset.card_empty]
      rw [Finset.card_erase_of_mem hv₁] at hcard_er
      have hpos : 0 < S.card := Finset.card_pos.mpr h₁
      rw [Finset.card_singleton]
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h₁
    subst h₁
    simp

private lemma card_pickUpToTwo_le (S : Finset (Fin 2 → ℤ)) : (pickUpToTwo S).card ≤ 2 := by
  rw [card_pickUpToTwo_eq]
  exact min_le_left 2 S.card

private noncomputable def pickTwoFromList (L : List (Fin 2 → ℤ))
    (fallback : Finset (Fin 2 → ℤ)) (p : (Fin 2 → ℤ) → Bool) : Finset (Fin 2 → ℤ) :=
  let S := fallback.filter (fun v ↦ p v = true)
  match (L.filter p).take 2 with
  | [] => pickUpToTwo S
  | [v₀] =>
    if h : (S.erase v₀).Nonempty then {v₀, Classical.choose h} else {v₀}
  | v₀ :: v₁ :: _ => {v₀, v₁}

private lemma card_pickTwoFromList_le (L : List (Fin 2 → ℤ))
    (fallback : Finset (Fin 2 → ℤ)) (p : (Fin 2 → ℤ) → Bool) :
    (pickTwoFromList L fallback p).card ≤ 2 := by
  dsimp only [pickTwoFromList]
  cases h : (L.filter p).take 2 with
  | nil => exact card_pickUpToTwo_le _
  | cons v₀ tl =>
    cases tl with
    | nil =>
      dsimp only
      split_ifs
      · exact Finset.card_le_two
      · simp
    | cons v₁ tl' => exact Finset.card_le_two

private lemma mem_pickTwoFromList_sat {L : List (Fin 2 → ℤ)}
    {fallback : Finset (Fin 2 → ℤ)} {p : (Fin 2 → ℤ) → Bool} {v : Fin 2 → ℤ}
    (hv : v ∈ pickTwoFromList L fallback p) : p v = true := by
  have htake : ∀ w ∈ (L.filter p).take 2, p w = true := fun w hw ↦
    (List.mem_filter.mp (List.mem_of_mem_take hw)).2
  dsimp only [pickTwoFromList] at hv
  cases h : (L.filter p).take 2 with
  | nil =>
    rw [h] at hv
    exact (Finset.mem_filter.mp (pickUpToTwo_subset _ hv)).2
  | cons v₀ tl =>
    rw [h] at hv
    cases tl with
    | nil =>
      dsimp only at hv
      split_ifs at hv with hne
      · rcases Finset.mem_insert.mp hv with rfl | hv1
        · exact htake _ (h ▸ List.mem_cons_self)
        · rw [Finset.mem_singleton] at hv1
          subst hv1
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Classical.choose_spec hne))).2
      · rw [Finset.mem_singleton] at hv
        subst hv
        exact htake _ (h ▸ List.mem_cons_self)
    | cons v₁ tl' =>
      dsimp only at hv
      rcases Finset.mem_insert.mp hv with rfl | hv1
      · exact htake _ (h ▸ List.mem_cons_self)
      · rw [Finset.mem_singleton] at hv1
        subst hv1
        exact htake _ (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)

private lemma mem_pickTwoFromList_of_mem_take {L : List (Fin 2 → ℤ)}
    {fallback : Finset (Fin 2 → ℤ)} {p : (Fin 2 → ℤ) → Bool} {v : Fin 2 → ℤ}
    (hv : v ∈ (L.filter p).take 2) : v ∈ pickTwoFromList L fallback p := by
  have hlen : ((L.filter p).take 2).length ≤ 2 := List.length_take_le 2 (L.filter p)
  dsimp only [pickTwoFromList]
  cases h : (L.filter p).take 2 with
  | nil => rw [h] at hv; simp at hv
  | cons v₀ tl =>
    rw [h] at hv hlen
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hv
      subst hv
      dsimp only
      split_ifs <;> simp
    | cons v₁ tl' =>
      cases tl' with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        dsimp only
        rcases hv with rfl | rfl <;> simp
      | cons v₂ tl'' =>
        simp only [List.length_cons] at hlen
        omega

private def wallTargetList (a : Fin 2) (pos : Bool) (c : ℤ) : List (Fin 2 → ℤ) :=
  [wallPt a pos c 29, wallPt a pos (c - 1) 29, wallPt a pos (c + 1) 29,
   wallPt a pos (c - 2) 29, wallPt a pos (c + 2) 29]

private noncomputable def strongFilter (s : PyroState (Fin 2 → ℤ)) (v : Fin 2 → ℤ) : Bool :=
  @decide (v ∉ s.prot ∧ v ∉ s.burned) (Classical.propDecidable _)

private lemma strongFilter_eq_true_iff (s : PyroState (Fin 2 → ℤ)) (v : Fin 2 → ℤ) :
    strongFilter s v = true ↔ v ∉ s.prot ∧ v ∉ s.burned := by
  simp [strongFilter]

private noncomputable def strongPyroProtect (s : PyroState (Fin 2 → ℤ)) : Finset (Fin 2 → ℤ) :=
  let p := strongFilter s
  if s.step < 26 then
    pickUpToTwo (strongCornersT.filter fun v ↦ p v = true)
  else
    match s.lastPyro with
    | none => pickUpToTwo (strongBoundaryD.filter fun v ↦ p v = true)
    | some u =>
      if (u 0).natAbs ≤ 24 ∧ 25 ≤ (u 1).natAbs ∧ (u 1).natAbs ≤ 28 then
        pickTwoFromList (wallTargetList 1 (decide (0 ≤ u 1)) (u 0)) strongBoundaryD p
      else if (u 1).natAbs ≤ 24 ∧ 25 ≤ (u 0).natAbs ∧ (u 0).natAbs ≤ 28 then
        pickTwoFromList (wallTargetList 0 (decide (0 ≤ u 0)) (u 1)) strongBoundaryD p
      else
        pickUpToTwo (strongBoundaryD.filter fun v ↦ p v = true)

private lemma card_strongPyroProtect_le (s : PyroState (Fin 2 → ℤ)) :
    (strongPyroProtect s).card ≤ 2 := by
  unfold strongPyroProtect
  split_ifs
  · exact card_pickUpToTwo_le _
  · cases s.lastPyro with
    | none => exact card_pickUpToTwo_le _
    | some u =>
      dsimp only
      split_ifs
      · exact card_pickTwoFromList_le _ _ _
      · exact card_pickTwoFromList_le _ _ _
      · exact card_pickUpToTwo_le _

private lemma unburned_strongPyroProtect (s : PyroState (Fin 2 → ℤ)) :
    ∀ v ∈ strongPyroProtect s, v ∉ s.burned := by
  intro v hv
  have hsat : strongFilter s v = true := by
    unfold strongPyroProtect at hv
    split_ifs at hv
    · exact (Finset.mem_filter.mp (pickUpToTwo_subset _ hv)).2
    · cases hlast : s.lastPyro with
      | none =>
        rw [hlast] at hv
        exact (Finset.mem_filter.mp (pickUpToTwo_subset _ hv)).2
      | some u =>
        rw [hlast] at hv
        dsimp only at hv
        split_ifs at hv
        · exact mem_pickTwoFromList_sat hv
        · exact mem_pickTwoFromList_sat hv
        · exact (Finset.mem_filter.mp (pickUpToTwo_subset _ hv)).2
  exact ((strongFilter_eq_true_iff s v).mp hsat).2

/-- Two-firefighter strategy on `intStarGraph 2`: protects the 52-vertex corner shield
`strongCornersT` two vertices per step during rounds `0..25`, and from round `26` onward
protects up to two unprotected vertices in the 5-vertex wall threat window closest to the last
burning vertex (or falls back to unprotected vertices of `strongBoundaryD`). -/
noncomputable def strongPyroStrategy : PyroFFStrategy (intStarGraph 2) 2 where
  protect := strongPyroProtect
  card_le := card_strongPyroProtect_le
  unburned := unburned_strongPyroProtect

private lemma strongPyroProtect_eq_wall {s : PyroState (Fin 2 → ℤ)}
    (hs : 26 ≤ s.step) {u : Fin 2 → ℤ} (hlast : s.lastPyro = some u)
    {a : Fin 2} {pos : Bool} {c l : ℤ}
    (hu : u = wallPt a pos c l) (hc : c.natAbs ≤ 24) (hl1 : 25 ≤ l) (hl2 : l ≤ 28) :
    strongPyroProtect s =
      pickTwoFromList (wallTargetList a pos c) strongBoundaryD (strongFilter s) := by
  have hnot : ¬ s.step < 26 := by omega
  unfold strongPyroProtect
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), hlast]
  dsimp only
  have hpos : decide (0 ≤ wallSgn pos * l) = pos := by
    cases pos <;> simp [wallSgn] <;> omega
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases ha with rfl | rfl
  · have h0 : u 0 = wallSgn pos * l := by rw [hu]; simp [wallPt]
    have h1 : u 1 = c := by rw [hu]; simp [wallPt]
    have hn0 : ¬ (u 0).natAbs ≤ 24 := by
      rw [h0, Int.natAbs_mul, wallSgn_natAbs, one_mul]
      omega
    have hcond : (u 1).natAbs ≤ 24 ∧ 25 ≤ (u 0).natAbs ∧ (u 0).natAbs ≤ 28 := by
      rw [h0, h1, Int.natAbs_mul, wallSgn_natAbs, one_mul]
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn0 h.1)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), h0, h1, hpos]
  · have h0 : u 0 = c := by rw [hu]; simp [wallPt]
    have h1 : u 1 = wallSgn pos * l := by rw [hu]; simp [wallPt]
    have hcond : (u 0).natAbs ≤ 24 ∧ 25 ≤ (u 1).natAbs ∧ (u 1).natAbs ≤ 28 := by
      rw [h0, h1, Int.natAbs_mul, wallSgn_natAbs, one_mul]
      omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), h0, h1, hpos]

end SelectionAndStrategy

section WalkNormAndCorners

private lemma intLInfNorm_le_add_one_of_intStarGraph_adj {d : ℕ} {u v : Fin d → ℤ}
    (hadj : (intStarGraph d).Adj u v) : intLInfNorm v ≤ intLInfNorm u + 1 := by
  rw [← intLInfDist_zero_left v, ← intLInfDist_zero_left u, ← intStarGraph_adj_iff.mp hadj]
  exact intLInfDist_triangle 0 u v

private lemma intLInfNorm_le_add_walk_length {d : ℕ} {a b : Fin d → ℤ}
    (w : (intStarGraph d).Walk a b) : intLInfNorm b ≤ intLInfNorm a + w.length := by
  induction w with
  | nil => simp
  | @cons x y z hadj p ih =>
    have hstep : intLInfNorm y ≤ intLInfNorm x + 1 :=
      intLInfNorm_le_add_one_of_intStarGraph_adj hadj
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma playPyro_intStar_norm_le_step (τ : PyroAdvStrategy (intStarGraph 2)) (t : ℕ)
    {v : Fin 2 → ℤ} (hv : v ∈ (playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ t).burned) :
    intLInfNorm v ≤ t := by
  obtain ⟨w, hw⟩ := exists_walk_le_of_mem_playPyro_burned (intStarGraph 2) 2 0
    strongPyroStrategy τ hv
  have hnorm := intLInfNorm_le_add_walk_length w
  simp only [intLInfNorm_zero, zero_add] at hnorm
  exact hnorm.trans hw

private noncomputable def remCorners (P : Set (Fin 2 → ℤ)) : Finset (Fin 2 → ℤ) :=
  strongCornersT.filter fun v ↦ @decide (v ∉ P) (Classical.propDecidable _)

private lemma mem_remCorners {P : Set (Fin 2 → ℤ)} {v : Fin 2 → ℤ} :
    v ∈ remCorners P ↔ v ∈ strongCornersT ∧ v ∉ P := by
  simp [remCorners]

private lemma card_remCorners_eq (τ : PyroAdvStrategy (intStarGraph 2)) :
    ∀ t ≤ 26, (remCorners (playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ t).prot).card =
      52 - 2 * t := by
  intro t ht
  induction t with
  | zero =>
    have h0 : remCorners (playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ 0).prot =
        strongCornersT := by
      ext v
      simp [mem_remCorners]
    rw [h0, card_strongCornersT]
  | succ t ih =>
    have ht_le : t ≤ 26 := Nat.le_of_succ_le ht
    have ht_lt : t < 26 := Nat.lt_of_succ_le ht
    set s := playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ t
    have hstep_lt : s.step < 26 := by simpa [s] using ht_lt
    have hfilt : strongCornersT.filter (fun v ↦ strongFilter s v = true) =
        remCorners s.prot := by
      ext v
      simp only [Finset.mem_filter, strongFilter_eq_true_iff, mem_remCorners]
      refine and_congr_right fun hvT ↦ ⟨fun h ↦ h.1, fun hvP ↦ ⟨hvP, fun hvB ↦ ?_⟩⟩
      have hnorm : intLInfNorm v ≤ t := playPyro_intStar_norm_le_step τ t hvB
      rw [mem_strongCornersT] at hvT
      omega
    have hprot : strongPyroStrategy.protect s = pickUpToTwo (remCorners s.prot) := by
      change strongPyroProtect s = pickUpToTwo (remCorners s.prot)
      unfold strongPyroProtect
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hstep_lt)), hfilt]
    have hrem_next : remCorners (playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ (t + 1)).prot =
        remCorners s.prot \ pickUpToTwo (remCorners s.prot) := by
      ext v
      rw [playPyro_succ, stepPyro_prot, hprot, Finset.mem_sdiff]
      simp only [mem_remCorners, Set.mem_union, Finset.mem_coe]
      tauto
    rw [hrem_next, Finset.card_sdiff_of_subset (pickUpToTwo_subset _),
      card_pickUpToTwo_eq, ih ht_le]
    omega

private lemma strongCornersT_subset_playPyro_prot (τ : PyroAdvStrategy (intStarGraph 2))
    {t : ℕ} (ht : 26 ≤ t) :
    (strongCornersT : Set (Fin 2 → ℤ)) ⊆
      (playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ t).prot := by
  have h26 : remCorners (playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ 26).prot = ∅ := by
    rw [← Finset.card_eq_zero, card_remCorners_eq τ 26 le_rfl]
  intro v hv
  have hv_prot26 : v ∈ (playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ 26).prot := by
    by_contra hv_not
    have hmem : v ∈ remCorners (playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ 26).prot :=
      mem_remCorners.mpr ⟨hv, hv_not⟩
    rw [h26] at hmem
    exact Finset.notMem_empty v hmem
  exact playPyro_prot_mono (intStarGraph 2) 2 0 strongPyroStrategy τ ht hv_prot26

end WalkNormAndCorners

section WindowInvariants

private noncomputable def window3 (a : Fin 2) (pos : Bool) (P : Set (Fin 2 → ℤ)) (x : ℤ) : ℕ :=
  (({-1, 0, 1} : Finset ℤ).filter fun d ↦
    @decide (wallPt a pos (x + d) 29 ∈ P) (Classical.propDecidable _)).card

private noncomputable def window5 (a : Fin 2) (pos : Bool) (P : Set (Fin 2 → ℤ)) (x : ℤ) : ℕ :=
  (({-2, -1, 0, 1, 2} : Finset ℤ).filter fun d ↦
    @decide (wallPt a pos (x + d) 29 ∈ P) (Classical.propDecidable _)).card

private lemma window3_mono {a : Fin 2} {pos : Bool} {P Q : Set (Fin 2 → ℤ)} (hPQ : P ⊆ Q)
    (x : ℤ) : window3 a pos P x ≤ window3 a pos Q x := by
  refine Finset.card_le_card fun d hd ↦ ?_
  simp only [Finset.mem_filter, decide_eq_true_eq] at hd ⊢
  exact ⟨hd.1, hPQ hd.2⟩

private lemma window5_mono {a : Fin 2} {pos : Bool} {P Q : Set (Fin 2 → ℤ)} (hPQ : P ⊆ Q)
    (x : ℤ) : window5 a pos P x ≤ window5 a pos Q x := by
  refine Finset.card_le_card fun d hd ↦ ?_
  simp only [Finset.mem_filter, decide_eq_true_eq] at hd ⊢
  exact ⟨hd.1, hPQ hd.2⟩

private lemma window3_le_window5 (a : Fin 2) (pos : Bool) (P : Set (Fin 2 → ℤ)) (x : ℤ) :
    window3 a pos P x ≤ window5 a pos P x := by
  refine Finset.card_le_card fun d hd ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
    at hd ⊢
  exact ⟨by omega, hd.2⟩

private lemma mem_of_window3_ge_three {a : Fin 2} {pos : Bool} {P : Set (Fin 2 → ℤ)} {x : ℤ}
    (hw : 3 ≤ window3 a pos P x) {d : ℤ} (hd : d.natAbs ≤ 1) :
    wallPt a pos (x + d) 29 ∈ P := by
  have hd_mem : d ∈ ({-1, 0, 1} : Finset ℤ) := by simp; omega
  have hcard3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
  have hsub : (({-1, 0, 1} : Finset ℤ).filter fun k ↦
      @decide (wallPt a pos (x + k) 29 ∈ P) (Classical.propDecidable _)) = {-1, 0, 1} :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hcard3.symm ▸ hw)
  rw [← hsub, Finset.mem_filter] at hd_mem
  simpa using hd_mem.2

private lemma window3_ge_one_of_mem {a : Fin 2} {pos : Bool} {P : Set (Fin 2 → ℤ)} {x x₀ : ℤ}
    (hadj : (x₀ - x).natAbs ≤ 1) (hmem : wallPt a pos x₀ 29 ∈ P) :
    1 ≤ window3 a pos P x := by
  have hd : x₀ - x ∈ ({-1, 0, 1} : Finset ℤ).filter fun d ↦
      @decide (wallPt a pos (x + d) 29 ∈ P) (Classical.propDecidable _) := by
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
    exact ⟨by omega, by simpa [add_sub_cancel] using hmem⟩
  exact Finset.card_pos.mpr ⟨x₀ - x, hd⟩

private lemma window3_shift_ge_two {a : Fin 2} {pos : Bool} {P : Set (Fin 2 → ℤ)} {x x₀ : ℤ}
    (hadj : (x₀ - x).natAbs ≤ 1) (hw : 3 ≤ window3 a pos P x₀) :
    2 ≤ window3 a pos P x := by
  let S : Finset ℤ := if x₀ = x then {-1, 0, 1} else if x₀ = x + 1 then {0, 1} else {-1, 0}
  have hScard : 2 ≤ S.card := by
    dsimp only [S]
    split_ifs <;> decide
  have hSsub : S ⊆ ({-1, 0, 1} : Finset ℤ).filter fun d ↦
      @decide (wallPt a pos (x + d) 29 ∈ P) (Classical.propDecidable _) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
    have hmem : wallPt a pos (x₀ + (x + d - x₀)) 29 ∈ P :=
      mem_of_window3_ge_three hw (by
        dsimp only [S] at hd
        split_ifs at hd <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hd <;> omega)
    have hsum : x₀ + (x + d - x₀) = x + d := by omega
    rw [hsum] at hmem
    refine ⟨?_, hmem⟩
    dsimp only [S] at hd
    split_ifs at hd <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hd <;> omega
  exact hScard.trans (Finset.card_le_card hSsub)

private lemma window5_shift_le_add_one {a : Fin 2} {pos : Bool} {P : Set (Fin 2 → ℤ)}
    {x x₀ : ℤ} (hadj : (x₀ - x).natAbs ≤ 1) :
    window5 a pos P x₀ - 1 ≤ window5 a pos P x := by
  let F₀ := ({-2, -1, 0, 1, 2} : Finset ℤ).filter fun d ↦
    @decide (wallPt a pos (x₀ + d) 29 ∈ P) (Classical.propDecidable _)
  let F := ({-2, -1, 0, 1, 2} : Finset ℤ).filter fun d ↦
    @decide (wallPt a pos (x + d) 29 ∈ P) (Classical.propDecidable _)
  let drop : ℤ := if x₀ = x + 1 then 2 else -2
  have hsub : (F₀.erase drop).image (fun d ↦ d + (x₀ - x)) ⊆ F := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
    obtain ⟨hd_ne, hdF₀⟩ := Finset.mem_erase.mp hd
    simp only [F₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      decide_eq_true_eq] at hdF₀
    simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · dsimp only [drop] at hd_ne
      split_ifs at hd_ne <;> omega
    · rw [show x + (d + (x₀ - x)) = x₀ + d by omega]
      exact hdF₀.2
  have hinj : Function.Injective (fun d : ℤ ↦ d + (x₀ - x)) := add_left_injective (x₀ - x)
  have hcard : (F₀.erase drop).card ≤ F.card := by
    rw [← Finset.card_image_of_injective (F₀.erase drop) hinj]
    exact Finset.card_le_card hsub
  exact (Finset.pred_card_le_card_erase).trans hcard

private lemma window3_of_window5_shift {a : Fin 2} {pos : Bool} {P : Set (Fin 2 → ℤ)}
    {x x₀ : ℤ} (hadj : (x₀ - x).natAbs ≤ 1) (hw : 5 ≤ window5 a pos P x₀) :
    3 ≤ window3 a pos P x := by
  have hcard5 : ({-2, -1, 0, 1, 2} : Finset ℤ).card = 5 := by decide
  have hfull : (({-2, -1, 0, 1, 2} : Finset ℤ).filter fun k ↦
      @decide (wallPt a pos (x₀ + k) 29 ∈ P) (Classical.propDecidable _)) =
      {-2, -1, 0, 1, 2} :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hcard5.symm ▸ hw)
  have hsub : ({-1, 0, 1} : Finset ℤ) ⊆ ({-1, 0, 1} : Finset ℤ).filter fun d ↦
      @decide (wallPt a pos (x + d) 29 ∈ P) (Classical.propDecidable _) := by
    intro d hd
    have hdk : x + d - x₀ ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      omega
    rw [← hfull, Finset.mem_filter] at hdk
    have hmem : wallPt a pos (x + d) 29 ∈ P := by
      have hm : wallPt a pos (x₀ + (x + d - x₀)) 29 ∈ P := by simpa using hdk.2
      rwa [show x₀ + (x + d - x₀) = x + d by omega] at hm
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨hd, hmem⟩
  exact (by decide : 3 ≤ ({-1, 0, 1} : Finset ℤ).card).trans (Finset.card_le_card hsub)

private lemma window3_shift_le_window5 {a : Fin 2} {pos : Bool} {P : Set (Fin 2 → ℤ)}
    {x x₀ : ℤ} (hadj : (x₀ - x).natAbs ≤ 1) :
    window3 a pos P x₀ ≤ window5 a pos P x := by
  let F₀ := ({-1, 0, 1} : Finset ℤ).filter fun d ↦
    @decide (wallPt a pos (x₀ + d) 29 ∈ P) (Classical.propDecidable _)
  let F := ({-2, -1, 0, 1, 2} : Finset ℤ).filter fun d ↦
    @decide (wallPt a pos (x + d) 29 ∈ P) (Classical.propDecidable _)
  have hsub : F₀.image (fun d ↦ d + (x₀ - x)) ⊆ F := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
    simp only [F₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      decide_eq_true_eq] at hd
    simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show x + (d + (x₀ - x)) = x₀ + d by omega]
    exact hd.2
  have hinj : Function.Injective (fun d : ℤ ↦ d + (x₀ - x)) := add_left_injective (x₀ - x)
  change F₀.card ≤ F.card
  rw [← Finset.card_image_of_injective F₀ hinj]
  exact Finset.card_le_card hsub

private lemma window_of_corners_24 {a : Fin 2} {pos : Bool} {P : Set (Fin 2 → ℤ)}
    (hT : (strongCornersT : Set (Fin 2 → ℤ)) ⊆ P) {x : ℤ} (hx : x.natAbs = 24) :
    3 ≤ window3 a pos P x ∧ 4 ≤ window5 a pos P x := by
  have hmem : ∀ d ∈ ({-1, 0, 1} : Finset ℤ), wallPt a pos (x + d) 29 ∈ P := fun d hd ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    exact hT (wallPt_mem_strongCornersT (by omega) (by omega))
  have h3 : 3 ≤ window3 a pos P x := by
    have hsub : ({-1, 0, 1} : Finset ℤ) ⊆ ({-1, 0, 1} : Finset ℤ).filter fun d ↦
        @decide (wallPt a pos (x + d) 29 ∈ P) (Classical.propDecidable _) := fun d hd ↦ by
      simp only [Finset.mem_filter, decide_eq_true_eq]
      exact ⟨hd, hmem d hd⟩
    exact (by decide : 3 ≤ ({-1, 0, 1} : Finset ℤ).card).trans (Finset.card_le_card hsub)
  let S4 : Finset ℤ := if 0 ≤ x then {-1, 0, 1, 2} else {-2, -1, 0, 1}
  have hS4card : 4 ≤ S4.card := by
    dsimp only [S4]
    split_ifs <;> decide
  have hS4sub : S4 ⊆ ({-2, -1, 0, 1, 2} : Finset ℤ).filter fun d ↦
      @decide (wallPt a pos (x + d) 29 ∈ P) (Classical.propDecidable _) := by
    intro d hd
    have h1 : 23 ≤ (x + d).natAbs ∧ (x + d).natAbs ≤ 29 := by
      dsimp only [S4] at hd
      split_ifs at hd with hpos <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hd <;>
        omega
    have h2 : d ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
      dsimp only [S4] at hd
      split_ifs at hd <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢ <;> omega
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨h2, hT (wallPt_mem_strongCornersT h1.1 h1.2)⟩
  exact ⟨h3, hS4card.trans (Finset.card_le_card hS4sub)⟩

end WindowInvariants

section PriorityEffects

private lemma list_length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x ↦ !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

private noncomputable def wallFilter (s : PyroState (Fin 2 → ℤ)) (a : Fin 2) (pos : Bool)
    (x₀ d : ℤ) : Bool :=
  strongFilter s (wallPt a pos (x₀ + d) 29)

private lemma mem_stepPyro_prot_of_mem_take_L5 (τ : PyroAdvStrategy (intStarGraph 2))
    {s : PyroState (Fin 2 → ℤ)} (hs : 26 ≤ s.step) {a : Fin 2} {pos : Bool} {x₀ l₀ : ℤ}
    (hlast : s.lastPyro = some (wallPt a pos x₀ l₀))
    (hx₀ : x₀.natAbs ≤ 24) (hl1 : 25 ≤ l₀) (hl2 : l₀ ≤ 28)
    {d : ℤ} (hd : d ∈ (([0, -1, 1, -2, 2] : List ℤ).filter (wallFilter s a pos x₀)).take 2) :
    wallPt a pos (x₀ + d) 29 ∈ (stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s).prot := by
  have hprot : strongPyroStrategy.protect s =
      pickTwoFromList (wallTargetList a pos x₀) strongBoundaryD (strongFilter s) := by
    change strongPyroProtect s = _
    exact strongPyroProtect_eq_wall hs hlast rfl hx₀ hl1 hl2
  have hlist : wallTargetList a pos x₀ =
      ([0, -1, 1, -2, 2] : List ℤ).map (fun k ↦ wallPt a pos (x₀ + k) 29) := by
    simp [wallTargetList, sub_eq_add_neg]
  have hw_take : wallPt a pos (x₀ + d) 29 ∈
      ((wallTargetList a pos x₀).filter (strongFilter s)).take 2 := by
    rw [hlist, List.filter_map, ← List.map_take]
    exact List.mem_map.mpr ⟨d, hd, rfl⟩
  rw [stepPyro_prot, hprot]
  exact Set.mem_union_right _ (Finset.mem_coe.mpr (mem_pickTwoFromList_of_mem_take hw_take))

private lemma mem_stepPyro_prot_of_mem_take_L3 (τ : PyroAdvStrategy (intStarGraph 2))
    {s : PyroState (Fin 2 → ℤ)} (hs : 26 ≤ s.step) {a : Fin 2} {pos : Bool} {x₀ l₀ : ℤ}
    (hlast : s.lastPyro = some (wallPt a pos x₀ l₀))
    (hx₀ : x₀.natAbs ≤ 24) (hl1 : 25 ≤ l₀) (hl2 : l₀ ≤ 28)
    {d : ℤ} (hd : d ∈ (([0, -1, 1] : List ℤ).filter (wallFilter s a pos x₀)).take 2) :
    wallPt a pos (x₀ + d) 29 ∈ (stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s).prot := by
  have hsub : (([0, -1, 1] : List ℤ).filter (wallFilter s a pos x₀)).take 2 ⊆
      (([0, -1, 1, -2, 2] : List ℤ).filter (wallFilter s a pos x₀)).take 2 := by
    have hsplit : ([0, -1, 1, -2, 2] : List ℤ) = [0, -1, 1] ++ [-2, 2] := rfl
    rw [hsplit, List.filter_append, List.take_append]
    exact List.subset_append_left _ _
  exact mem_stepPyro_prot_of_mem_take_L5 τ hs hlast hx₀ hl1 hl2 (hsub hd)

private lemma priority_window_add_two (τ : PyroAdvStrategy (intStarGraph 2))
    {s : PyroState (Fin 2 → ℤ)} {a : Fin 2} {pos : Bool} {x₀ : ℤ}
    {L : List ℤ} {S : Finset ℤ} (hnodup : L.Nodup) (hLS : ∀ d, d ∈ L ↔ d ∈ S)
    (hnb : ∀ d ∈ L, wallPt a pos (x₀ + d) 29 ∉ s.burned)
    (htake : ∀ d ∈ (L.filter (wallFilter s a pos x₀)).take 2,
      wallPt a pos (x₀ + d) 29 ∈ (stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s).prot) :
    min L.length ((S.filter fun d ↦
        @decide (wallPt a pos (x₀ + d) 29 ∈ s.prot) (Classical.propDecidable _)).card + 2) ≤
      (S.filter fun d ↦ @decide (wallPt a pos (x₀ + d) 29 ∈
        (stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s).prot)
        (Classical.propDecidable _)).card := by
  let P' := (stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s).prot
  let q := wallFilter s a pos x₀
  let F_old := S.filter fun d ↦
    @decide (wallPt a pos (x₀ + d) 29 ∈ s.prot) (Classical.propDecidable _)
  let F_new := ((L.filter q).take 2).toFinset
  let F_out := S.filter fun d ↦
    @decide (wallPt a pos (x₀ + d) 29 ∈ P') (Classical.propDecidable _)
  have hsum : (L.filter q).length + (L.filter fun d ↦ !q d).length = L.length :=
    list_length_filter_add_not L q
  have hnotq_eq : (L.filter fun d ↦ !q d).toFinset = F_old := by
    ext d
    simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      F_old, Finset.mem_filter, decide_eq_true_eq, hLS]
    refine and_congr_right fun hdS ↦ ?_
    have hdL : d ∈ L := (hLS d).mpr hdS
    have hq_iff : q d = true ↔ wallPt a pos (x₀ + d) 29 ∉ s.prot := by
      simp [q, wallFilter, strongFilter_eq_true_iff, hnb d hdL]
    cases hqd : q d
    · simp only [true_iff]
      by_contra hnot
      have := hq_iff.mpr hnot
      rw [hqd] at this
      exact Bool.false_ne_true this
    · simp only [Bool.true_eq_false, false_iff]
      exact hq_iff.mp hqd
  have hFold_len : (L.filter fun d ↦ !q d).length = F_old.card := by
    rw [← hnotq_eq, List.toFinset_card_of_nodup (hnodup.filter _)]
  have hdisj : Disjoint F_old F_new := Finset.disjoint_left.mpr fun d hd1 hd2 ↦ by
    rw [List.mem_toFinset] at hd2
    have hqd := (List.mem_filter.mp (List.mem_of_mem_take hd2)).2
    simp only [F_old, Finset.mem_filter, decide_eq_true_eq] at hd1
    exact ((strongFilter_eq_true_iff s _).mp hqd).1 hd1.2
  have hsub1 : F_old ⊆ F_out := by
    intro d hd
    simp only [F_old, F_out, Finset.mem_filter, decide_eq_true_eq] at hd ⊢
    exact ⟨hd.1, by dsimp only [P']; rw [stepPyro_prot]; exact Set.mem_union_left _ hd.2⟩
  have hsub2 : F_new ⊆ F_out := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have hdL : d ∈ L := List.mem_of_mem_filter (List.mem_of_mem_take hd)
    simp only [F_out, Finset.mem_filter, decide_eq_true_eq]
    exact ⟨(hLS d).mp hdL, htake d hd⟩
  have hcard_union : (F_old ∪ F_new).card ≤ F_out.card :=
    Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  have hFnew_card : F_new.card = min 2 (L.filter q).length := by
    dsimp only [F_new]
    rw [List.toFinset_card_of_nodup (hnodup.filter q).take, List.length_take]
  rw [Finset.card_union_of_disjoint hdisj, hFnew_card] at hcard_union
  change min L.length (F_old.card + 2) ≤ F_out.card
  omega

private lemma priority_center_mem (τ : PyroAdvStrategy (intStarGraph 2))
    {s : PyroState (Fin 2 → ℤ)} (hs : 26 ≤ s.step) {a : Fin 2} {pos : Bool} {x₀ l₀ : ℤ}
    (hlast : s.lastPyro = some (wallPt a pos x₀ l₀))
    (hx₀ : x₀.natAbs ≤ 24) (hl1 : 25 ≤ l₀) (hl2 : l₀ ≤ 28)
    (hnb : wallPt a pos x₀ 29 ∉ s.burned) :
    wallPt a pos x₀ 29 ∈ (stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s).prot := by
  rw [stepPyro_prot, Set.mem_union, Finset.mem_coe]
  by_cases hmem : wallPt a pos x₀ 29 ∈ s.prot
  · exact Or.inl hmem
  · right
    change wallPt a pos x₀ 29 ∈ strongPyroProtect s
    rw [strongPyroProtect_eq_wall hs hlast rfl hx₀ hl1 hl2]
    refine mem_pickTwoFromList_of_mem_take ?_
    have hp : strongFilter s (wallPt a pos x₀ 29) = true :=
      (strongFilter_eq_true_iff s _).mpr ⟨hmem, hnb⟩
    simp [wallTargetList, hp]

private lemma priority_window3_ge_two (τ : PyroAdvStrategy (intStarGraph 2))
    {s : PyroState (Fin 2 → ℤ)} (hs : 26 ≤ s.step) {a : Fin 2} {pos : Bool} {x₀ l₀ : ℤ}
    (hlast : s.lastPyro = some (wallPt a pos x₀ l₀))
    (hx₀ : x₀.natAbs ≤ 24) (hl1 : 25 ≤ l₀) (hl2 : l₀ ≤ 28)
    (hnb : ∀ d : ℤ, d.natAbs ≤ 1 → wallPt a pos (x₀ + d) 29 ∉ s.burned) :
    2 ≤ window3 a pos (stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s).prot x₀ := by
  have h := priority_window_add_two τ (s := s) (a := a) (pos := pos) (x₀ := x₀)
    (L := [0, -1, 1]) (S := {-1, 0, 1}) (by decide) (fun d ↦ by simp; omega)
    (fun d hd ↦ hnb d (by simp at hd; omega))
    (fun d hd ↦ mem_stepPyro_prot_of_mem_take_L3 τ hs hlast hx₀ hl1 hl2 hd)
  dsimp only [window3]
  simp only [List.length_cons, List.length_nil] at h
  omega

private lemma priority_window3_ge_three (τ : PyroAdvStrategy (intStarGraph 2))
    {s : PyroState (Fin 2 → ℤ)} (hs : 26 ≤ s.step) {a : Fin 2} {pos : Bool} {x₀ l₀ : ℤ}
    (hlast : s.lastPyro = some (wallPt a pos x₀ l₀))
    (hx₀ : x₀.natAbs ≤ 24) (hl1 : 25 ≤ l₀) (hl2 : l₀ ≤ 28)
    (hnb : ∀ d : ℤ, d.natAbs ≤ 1 → wallPt a pos (x₀ + d) 29 ∉ s.burned)
    (hw1 : 1 ≤ window3 a pos s.prot x₀) :
    3 ≤ window3 a pos (stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s).prot x₀ := by
  have h := priority_window_add_two τ (s := s) (a := a) (pos := pos) (x₀ := x₀)
    (L := [0, -1, 1]) (S := {-1, 0, 1}) (by decide) (fun d ↦ by simp; omega)
    (fun d hd ↦ hnb d (by simp at hd; omega))
    (fun d hd ↦ mem_stepPyro_prot_of_mem_take_L3 τ hs hlast hx₀ hl1 hl2 hd)
  dsimp only [window3] at hw1 ⊢
  simp only [List.length_cons, List.length_nil] at h
  omega

private lemma priority_window5_ge_five (τ : PyroAdvStrategy (intStarGraph 2))
    {s : PyroState (Fin 2 → ℤ)} (hs : 26 ≤ s.step) {a : Fin 2} {pos : Bool} {x₀ l₀ : ℤ}
    (hlast : s.lastPyro = some (wallPt a pos x₀ l₀))
    (hx₀ : x₀.natAbs ≤ 24) (hl1 : 25 ≤ l₀) (hl2 : l₀ ≤ 28)
    (hnb : ∀ d : ℤ, d.natAbs ≤ 2 → wallPt a pos (x₀ + d) 29 ∉ s.burned)
    (hw3 : 3 ≤ window5 a pos s.prot x₀) :
    5 ≤ window5 a pos (stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s).prot x₀ := by
  have h := priority_window_add_two τ (s := s) (a := a) (pos := pos) (x₀ := x₀)
    (L := [0, -1, 1, -2, 2]) (S := {-2, -1, 0, 1, 2}) (by decide) (fun d ↦ by simp; omega)
    (fun d hd ↦ hnb d (by simp at hd; omega))
    (fun d hd ↦ mem_stepPyro_prot_of_mem_take_L5 τ hs hlast hx₀ hl1 hl2 hd)
  dsimp only [window5] at hw3 ⊢
  simp only [List.length_cons, List.length_nil] at h
  omega

private lemma priority_window5_ge_four (τ : PyroAdvStrategy (intStarGraph 2))
    {s : PyroState (Fin 2 → ℤ)} (hs : 26 ≤ s.step) {a : Fin 2} {pos : Bool} {x₀ l₀ : ℤ}
    (hlast : s.lastPyro = some (wallPt a pos x₀ l₀))
    (hx₀ : x₀.natAbs ≤ 24) (hl1 : 25 ≤ l₀) (hl2 : l₀ ≤ 28)
    (hnb : ∀ d : ℤ, d.natAbs ≤ 2 → wallPt a pos (x₀ + d) 29 ∉ s.burned)
    (hw2 : 2 ≤ window5 a pos s.prot x₀) :
    4 ≤ window5 a pos (stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s).prot x₀ := by
  have h := priority_window_add_two τ (s := s) (a := a) (pos := pos) (x₀ := x₀)
    (L := [0, -1, 1, -2, 2]) (S := {-2, -1, 0, 1, 2}) (by decide) (fun d ↦ by simp; omega)
    (fun d hd ↦ hnb d (by simp at hd; omega))
    (fun d hd ↦ mem_stepPyro_prot_of_mem_take_L5 τ hs hlast hx₀ hl1 hl2 hd)
  dsimp only [window5] at hw2 ⊢
  simp only [List.length_cons, List.length_nil] at h
  omega

end PriorityEffects

section MainContainmentProof

private def WallInvariant (τ : PyroAdvStrategy (intStarGraph 2)) (t : ℕ)
    (a : Fin 2) (pos : Bool) : Prop :=
  let s := playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ
  ∀ x : ℤ, x.natAbs ≤ 23 →
    (wallPt a pos x 26 ∈ (s t).burned →
      1 ≤ window3 a pos (s (t + 1)).prot x ∧ 2 ≤ window5 a pos (s (t + 1)).prot x) ∧
    (wallPt a pos x 27 ∈ (s t).burned →
      2 ≤ window3 a pos (s (t + 1)).prot x ∧ 3 ≤ window5 a pos (s (t + 1)).prot x) ∧
    (wallPt a pos x 28 ∈ (s t).burned →
      3 ≤ window3 a pos (s (t + 1)).prot x)

private def StrongInvariant (τ : PyroAdvStrategy (intStarGraph 2)) (t : ℕ) : Prop :=
  let s := playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ
  (∀ v ∈ (s t).burned, intLInfNorm v < 29) ∧
  ((strongCornersT : Set (Fin 2 → ℤ)) ⊆ (s (t + 1)).prot) ∧
  (∀ a : Fin 2, ∀ pos : Bool, WallInvariant τ t a pos)

private lemma strongInvariant_base (τ : PyroAdvStrategy (intStarGraph 2)) :
    StrongInvariant τ 25 := by
  refine ⟨fun v hv ↦ ?_, strongCornersT_subset_playPyro_prot τ (by omega), fun a pos x _ ↦ ?_⟩
  · exact (playPyro_intStar_norm_le_step τ 25 hv).trans_lt (by omega)
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · have hn := playPyro_intStar_norm_le_step τ 25 h
      rw [intLInfNorm_wallPt] at hn
      omega

private lemma avoids_sphere29_step (τ : PyroAdvStrategy (intStarGraph 2)) {t : ℕ}
    (ht : StrongInvariant τ t) :
    ∀ v ∈ (playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ (t + 1)).burned,
      intLInfNorm v < 29 := by
  rcases ht with ⟨hnorm_t, hT, hwall⟩
  set s := playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ t
  set s' := playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ (t + 1)
  have hs'_eq : s' = stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s :=
    playPyro_succ (intStarGraph 2) 2 0 strongPyroStrategy τ t
  have hs'_prot : s'.prot = s.prot ∪ (strongPyroStrategy.protect s : Set (Fin 2 → ℤ)) := by
    rw [hs'_eq, stepPyro_prot]
  intro v hv
  by_cases hvt : v ∈ s.burned
  · exact hnorm_t v hvt
  · have hcs : CanSpread (intStarGraph 2) s.burned s'.prot := by
      by_contra hnc
      have hburn := stepPyro_burned_eq_of_not_canSpread (intStarGraph 2) 2 strongPyroStrategy τ s
        (by simpa [hs'_prot] using hnc)
      rw [hs'_eq, hburn] at hv
      exact hvt hv
    have hburn := stepPyro_burned_eq_of_canSpread (intStarGraph 2) 2 strongPyroStrategy τ s
      (by simpa [hs'_prot] using hcs)
    rw [hs'_eq, hburn] at hv
    rcases hv with hvt' | ⟨hadj, hvP'⟩
    · exact False.elim (hvt hvt')
    · set u := τ.igniteFrom s (s.prot ∪ (strongPyroStrategy.protect s : Set (Fin 2 → ℤ)))
        (by simpa [hs'_prot] using hcs)
      have huB : u ∈ s.burned := τ.mem_burned s _ _
      have hu_lt : intLInfNorm u < 29 := hnorm_t u huB
      have hv_le : intLInfNorm v ≤ 29 :=
        (intLInfNorm_le_add_one_of_intStarGraph_adj hadj).trans (by omega)
      by_contra hv_not
      have hv29 : intLInfNorm v = 29 := by omega
      have hvS : v ∈ strongSphere29 := mem_strongSphere29.mpr hv29
      have hv_notT : v ∉ strongCornersT := fun hvT ↦ hvP' (by simpa [hs'_prot] using hT hvT)
      have hvD : v ∈ strongBoundaryD := by
        rw [strongBoundaryD_def, Finset.mem_sdiff]
        exact ⟨hvS, hv_notT⟩
      obtain ⟨a, pos, x, hx22, rfl⟩ := mem_strongBoundaryD_exists_wallPt hvD
      have hadj' : (intStarGraph 2).Adj u (wallPt a pos x 29) := hadj
      rw [intStarGraph_adj_wallPt_iff] at hadj'
      have hx₀_le : (u (1 - a)).natAbs ≤ 23 := by omega
      have hl₀_bound : (wallSgn pos * u a).natAbs ≤ 28 := by
        have h1 : (u a).natAbs ≤ intLInfNorm u := natAbs_le_intLInfNorm u a
        rw [Int.natAbs_mul, wallSgn_natAbs, one_mul]
        omega
      have hl₀ : wallSgn pos * u a = 28 := by omega
      have hu_eq : u = wallPt a pos (u (1 - a)) 28 := by
        calc u = wallPt a pos (u (1 - a)) (wallSgn pos * u a) := (wallPt_eta a pos u).symm
          _ = wallPt a pos (u (1 - a)) 28 := by rw [hl₀]
      have hu_wall : wallPt a pos (u (1 - a)) 28 ∈ s.burned := hu_eq ▸ huB
      have hw3 : 3 ≤ window3 a pos s'.prot (u (1 - a)) :=
        (hwall a pos (u (1 - a)) hx₀_le).2.2 hu_wall
      have hv_in : wallPt a pos (u (1 - a) + (x - u (1 - a))) 29 ∈ s'.prot :=
        mem_of_window3_ge_three hw3 (by have := hadj'.1; omega)
      rw [add_sub_cancel] at hv_in
      exact hvP' (by simpa [hs'_prot] using hv_in)

private lemma strongInvariant_step (τ : PyroAdvStrategy (intStarGraph 2)) {t : ℕ}
    (ht25 : 25 ≤ t) (ht : StrongInvariant τ t) : StrongInvariant τ (t + 1) := by
  have hnorm_next : ∀ v ∈ (playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ (t + 1)).burned,
      intLInfNorm v < 29 := avoids_sphere29_step τ ht
  rcases ht with ⟨hnorm_t, hT, hwall⟩
  have hT_next : (strongCornersT : Set (Fin 2 → ℤ)) ⊆
      (playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ (t + 2)).prot :=
    hT.trans (playPyro_prot_mono (intStarGraph 2) 2 0 strongPyroStrategy τ (Nat.le_succ _))
  refine ⟨hnorm_next, hT_next, fun a pos x hx23 ↦ ?_⟩
  set s := playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ t
  set s' := playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ (t + 1)
  set s'' := playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ (t + 2)
  have hs'_eq : s' = stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s :=
    playPyro_succ (intStarGraph 2) 2 0 strongPyroStrategy τ t
  have hs''_eq : s'' = stepPyro (intStarGraph 2) 2 strongPyroStrategy τ s' :=
    playPyro_succ (intStarGraph 2) 2 0 strongPyroStrategy τ (t + 1)
  have hs'_step : 26 ≤ s'.step := by simp [s']; omega
  have hmono_prot : s'.prot ⊆ s''.prot :=
    playPyro_prot_mono (intStarGraph 2) 2 0 strongPyroStrategy τ (Nat.le_succ _)
  have hs'_prot : s'.prot = s.prot ∪ (strongPyroStrategy.protect s : Set (Fin 2 → ℤ)) := by
    rw [hs'_eq, stepPyro_prot]
  have hnb_wall : ∀ c d : ℤ, wallPt a pos (c + d) 29 ∉ s'.burned := fun c d hm ↦ by
    have hlt := hnorm_next _ hm
    rw [intLInfNorm_wallPt] at hlt
    omega
  have hstep_from_new : ∀ {y : ℤ}, y ∈ ({26, 27, 28} : Set ℤ) →
      wallPt a pos x y ∈ s'.burned → wallPt a pos x y ∉ s.burned →
      ∃ (x₀ l₀ : ℤ), x₀.natAbs ≤ 24 ∧ 25 ≤ l₀ ∧ l₀ ≤ 28 ∧
        (x₀ - x).natAbs ≤ 1 ∧ (l₀ - y).natAbs ≤ 1 ∧
        wallPt a pos x₀ l₀ ∈ s.burned ∧ s'.lastPyro = some (wallPt a pos x₀ l₀) := by
    intro y hy hnew hold
    have hcs : CanSpread (intStarGraph 2) s.burned s'.prot := by
      by_contra hnc
      have hburn := stepPyro_burned_eq_of_not_canSpread (intStarGraph 2) 2 strongPyroStrategy τ s
        (by simpa [hs'_prot] using hnc)
      rw [hs'_eq, hburn] at hnew
      exact hold hnew
    have hburn := stepPyro_burned_eq_of_canSpread (intStarGraph 2) 2 strongPyroStrategy τ s
      (by simpa [hs'_prot] using hcs)
    have hlast := stepPyro_lastPyro_eq_of_canSpread (intStarGraph 2) 2 strongPyroStrategy τ s
      (by simpa [hs'_prot] using hcs)
    rw [hs'_eq, hburn] at hnew
    rcases hnew with hold' | ⟨hadj, _⟩
    · exact False.elim (hold hold')
    · set u := τ.igniteFrom s (s.prot ∪ (strongPyroStrategy.protect s : Set (Fin 2 → ℤ)))
        (by simpa [hs'_prot] using hcs)
      have huB : u ∈ s.burned := τ.mem_burned s _ _
      have hu_lt : intLInfNorm u < 29 := hnorm_t u huB
      rw [intStarGraph_adj_wallPt_iff] at hadj
      have hl_bound : (wallSgn pos * u a).natAbs ≤ 28 := by
        have h1 : (u a).natAbs ≤ intLInfNorm u := natAbs_le_intLInfNorm u a
        rw [Int.natAbs_mul, wallSgn_natAbs, one_mul]
        omega
      have hy_range : y = 26 ∨ y = 27 ∨ y = 28 := by simpa using hy
      have hl1 : 25 ≤ wallSgn pos * u a := by omega
      have hl2 : wallSgn pos * u a ≤ 28 := by omega
      have hx₀ : (u (1 - a)).natAbs ≤ 24 := by omega
      refine ⟨u (1 - a), wallSgn pos * u a, hx₀, hl1, hl2, hadj.1, hadj.2.1, ?_, ?_⟩
      · rwa [wallPt_eta]
      · rw [hs'_eq, hlast, wallPt_eta]
  refine ⟨fun h26 ↦ ?_, fun h27 ↦ ?_, fun h28 ↦ ?_⟩
  · by_cases hold : wallPt a pos x 26 ∈ s.burned
    · have hih := (hwall a pos x hx23).1 hold
      exact ⟨hih.1.trans (window3_mono hmono_prot x), hih.2.trans (window5_mono hmono_prot x)⟩
    · obtain ⟨x₀, l₀, hx₀, hl1, hl2, hadj_x, _, _, hlast⟩ :=
        hstep_from_new (by simp) h26 hold
      have hcenter :=
        priority_center_mem τ hs'_step hlast hx₀ hl1 hl2 (by simpa using hnb_wall x₀ 0)
      have hw2 : 2 ≤ window3 a pos s''.prot x₀ := by
        rw [hs''_eq]
        exact priority_window3_ge_two τ hs'_step hlast hx₀ hl1 hl2 (fun d _ ↦ hnb_wall x₀ d)
      exact ⟨window3_ge_one_of_mem hadj_x (by rw [hs''_eq]; exact hcenter),
        hw2.trans (window3_shift_le_window5 hadj_x)⟩
  · by_cases hold : wallPt a pos x 27 ∈ s.burned
    · have hih := (hwall a pos x hx23).2.1 hold
      exact ⟨hih.1.trans (window3_mono hmono_prot x), hih.2.trans (window5_mono hmono_prot x)⟩
    · obtain ⟨x₀, l₀, hx₀, hl1, hl2, hadj_x, hadj_l, hu_burn, hlast⟩ :=
        hstep_from_new (by simp) h27 hold
      have hpre : 1 ≤ window3 a pos s'.prot x₀ ∧ 2 ≤ window5 a pos s'.prot x₀ := by
        by_cases hx₀23 : x₀.natAbs ≤ 23
        · have hl₀ : l₀ = 26 ∨ l₀ = 27 ∨ l₀ = 28 := by omega
          rcases hl₀ with rfl | rfl | rfl
          · exact (hwall a pos x₀ hx₀23).1 hu_burn
          · have hih : 2 ≤ window3 a pos s'.prot x₀ ∧ 3 ≤ window5 a pos s'.prot x₀ :=
              (hwall a pos x₀ hx₀23).2.1 hu_burn
            exact ⟨by omega, by omega⟩
          · have hih : 3 ≤ window3 a pos s'.prot x₀ := (hwall a pos x₀ hx₀23).2.2 hu_burn
            have h5 : 3 ≤ window5 a pos s'.prot x₀ :=
              hih.trans (window3_le_window5 a pos s'.prot x₀)
            exact ⟨by omega, by omega⟩
        · have h24 : x₀.natAbs = 24 := by omega
          have hw24 := window_of_corners_24 (a := a) (pos := pos) hT h24
          exact ⟨by omega, by omega⟩
      have hw3' : 3 ≤ window3 a pos s''.prot x₀ := by
        rw [hs''_eq]
        exact priority_window3_ge_three τ hs'_step hlast hx₀ hl1 hl2
          (fun d _ ↦ hnb_wall x₀ d) hpre.1
      have hw5' : 4 ≤ window5 a pos s''.prot x₀ := by
        rw [hs''_eq]
        exact priority_window5_ge_four τ hs'_step hlast hx₀ hl1 hl2
          (fun d _ ↦ hnb_wall x₀ d) hpre.2
      have hw5_shift := window5_shift_le_add_one (a := a) (pos := pos) (P := s''.prot) hadj_x
      exact ⟨window3_shift_ge_two hadj_x hw3', by omega⟩
  · by_cases hold : wallPt a pos x 28 ∈ s.burned
    · exact ((hwall a pos x hx23).2.2 hold).trans (window3_mono hmono_prot x)
    · obtain ⟨x₀, l₀, hx₀, hl1, hl2, hadj_x, hadj_l, hu_burn, hlast⟩ :=
        hstep_from_new (by simp) h28 hold
      have hpre : 3 ≤ window5 a pos s'.prot x₀ := by
        by_cases hx₀23 : x₀.natAbs ≤ 23
        · have hl₀ : l₀ = 27 ∨ l₀ = 28 := by omega
          rcases hl₀ with rfl | rfl
          · exact ((hwall a pos x₀ hx₀23).2.1 hu_burn).2
          · exact ((hwall a pos x₀ hx₀23).2.2 hu_burn).trans (window3_le_window5 a pos s'.prot x₀)
        · have h24 : x₀.natAbs = 24 := by omega
          have hw24 := window_of_corners_24 (a := a) (pos := pos) hT h24
          omega
      have hw5' : 5 ≤ window5 a pos s''.prot x₀ := by
        rw [hs''_eq]
        exact priority_window5_ge_five τ hs'_step hlast hx₀ hl1 hl2 (fun d _ ↦ hnb_wall x₀ d) hpre
      exact window3_of_window5_shift hadj_x hw5'

private lemma strongInvariant_all (τ : PyroAdvStrategy (intStarGraph 2)) :
    ∀ k : ℕ, StrongInvariant τ (25 + k) := by
  intro k
  induction k with
  | zero => simpa using strongInvariant_base τ
  | succ k ih =>
    simpa [Nat.add_assoc] using strongInvariant_step τ (by omega : 25 ≤ 25 + k) ih

/-- Under `strongPyroStrategy`, against every pyro strategy, every burned vertex at every time
step has $\ell_\infty$ norm strictly less than $29$. -/
theorem strongPyroStrategy_avoids_sphere29 (τ : PyroAdvStrategy (intStarGraph 2)) (t : ℕ) :
    ∀ v ∈ (playPyro (intStarGraph 2) 2 0 strongPyroStrategy τ t).burned,
      intLInfNorm v < 29 := by
  intro v hv
  by_cases ht : t ≤ 25
  · exact (playPyro_intStar_norm_le_step τ t hv).trans_lt (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, t = 25 + k := ⟨t - 25, by omega⟩
    exact (strongInvariant_all τ k).1 v hv

/-- `strongPyroStrategy` contains the Pyro on `intStarGraph 2` starting at the origin. -/
theorem strongPyroStrategy_contained : PyroContained (intStarGraph 2) 2 0 strongPyroStrategy := by
  refine pyroContained_of_subset_finite (intStarGraph 2) 2 0 strongPyroStrategy
    (B_bound := (intLInfBall (0 : Fin 2 → ℤ) 28 : Set (Fin 2 → ℤ)))
    (Finset.finite_toSet _) fun τ t v hv ↦ ?_
  rw [Finset.mem_coe, mem_intLInfBall, intLInfDist_zero_left]
  exact Nat.lt_succ_iff.mp (strongPyroStrategy_avoids_sphere29 τ t v hv)

/-- Two firefighters can contain a fire in the Pyro game on the infinite 2D strong grid
`intStarGraph 2`. -/
theorem pyroContained_intStar2_two : PyroCanContain (intStarGraph 2) 2 0 :=
  pyroCanContain_iff.mpr ⟨strongPyroStrategy, strongPyroStrategy_contained⟩

end MainContainmentProof

section Conjecture

/-- Conjecture (`NewFFandPyro.tex`, Section 4.1): one firefighter cannot contain a fire in the
Pyro game on the infinite 2D strong grid `intStarGraph 2`. -/
def strongGridPyroOneConjecture : Prop :=
  ¬ PyroCanContain (intStarGraph 2) 1 0

lemma strongGridPyroOneConjecture_def :
    strongGridPyroOneConjecture = (¬ PyroCanContain (intStarGraph 2) 1 0) := by rfl

@[simp] lemma strongGridPyroOneConjecture_iff :
    strongGridPyroOneConjecture ↔ ¬ PyroCanContain (intStarGraph 2) 1 0 := by rfl

end Conjecture

section SourceErrataCounterexamples

/-- Literal subset of `strongSphere29` obtained from the typographical inequality `-29 < x ≤ 23`
in the second clause on line 196 of `NewFFandPyro.tex` (instead of `-29 < x ≤ -23`). -/
def strongCornersTLiteral : Finset (Fin 2 → ℤ) :=
  strongSphere29.filter fun v ↦
    ((v 0 = 29 ∨ v 0 = -29) ∧ ((-29 ≤ v 1 ∧ v 1 ≤ -23) ∨ (23 ≤ v 1 ∧ v 1 ≤ 29))) ∨
    ((v 1 = 29 ∨ v 1 = -29) ∧ ((-29 < v 0 ∧ v 0 ≤ 23) ∨ (23 ≤ v 0 ∧ v 0 < 29)))

private lemma mem_strongCornersTLiteral {v : Fin 2 → ℤ} :
    v ∈ strongCornersTLiteral ↔ intLInfNorm v = 29 ∧
      (((v 0 = 29 ∨ v 0 = -29) ∧ ((-29 ≤ v 1 ∧ v 1 ≤ -23) ∨ (23 ≤ v 1 ∧ v 1 ≤ 29))) ∨
       ((v 1 = 29 ∨ v 1 = -29) ∧ ((-29 < v 0 ∧ v 0 ≤ 23) ∨ (23 ≤ v 0 ∧ v 0 < 29)))) := by
  simp [strongCornersTLiteral]

attribute [local irreducible] strongCornersTLiteral

private def pairPt2Emb : ℤ × ℤ ↪ (Fin 2 → ℤ) where
  toFun p := pt2 p.1 p.2
  inj' _ _ h := Prod.ext (pt2_inj.mp h).1 (pt2_inj.mp h).2

/-- The literal formula on line 196 of `NewFFandPyro.tex` yields `142` vertices (`≠ 52`),
confirming that `-29 < x ≤ 23` is a typographical slip for `-29 < x ≤ -23`. -/
theorem card_strongCornersTLiteral : strongCornersTLiteral.card = 142 := by
  let Smid : Finset ℤ := Finset.Icc (-22) 22
  let P29 : Finset ℤ := {-29, 29}
  let Textra : Finset (Fin 2 → ℤ) := (Smid ×ˢ P29).map pairPt2Emb
  have hemb : ∀ p : ℤ × ℤ, pairPt2Emb p = pt2 p.1 p.2 := fun _ ↦ rfl
  have hSmid_card : Smid.card = 45 := by rw [Int.card_Icc]; omega
  have hP29_card : P29.card = 2 := Finset.card_pair (by omega : (-29 : ℤ) ≠ 29)
  have hdisj : Disjoint strongCornersT Textra := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
    rw [mem_strongCornersT] at hv1
    simp only [Textra, Finset.mem_map, Finset.mem_product, hemb, Smid, Finset.mem_Icc] at hv2
    rcases hv2 with ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩
    simp only [pt2_zero] at hv1; omega
  have heq : strongCornersTLiteral = strongCornersT ∪ Textra := by
    ext v
    rw [mem_strongCornersTLiteral, Finset.mem_union, mem_strongCornersT, intLInfNorm_two_iff]
    simp only [Textra, Finset.mem_map, Finset.mem_product, hemb, P29, Smid,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · rintro ⟨hmax, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩
      · exact Or.inl ⟨hmax, by rcases h0 with h0 | h0 <;> omega,
          by rcases h1 with h1 | h1 <;> omega⟩
      · by_cases hx : 23 ≤ (v 0).natAbs
        · exact Or.inl ⟨hmax, hx, by rcases h1 with h1 | h1 <;> omega⟩
        · exact Or.inr ⟨(v 0, v 1), ⟨⟨by omega, by omega⟩, h1.symm⟩, pt2_eta v⟩
    · rintro (⟨hmax, h0, h1⟩ | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩)
      · rcases eq_or_ne (v 0).natAbs 29 with h29 | hne
        · exact ⟨hmax, Or.inl ⟨by omega, by omega⟩⟩
        · exact ⟨hmax, Or.inr ⟨by omega, by omega⟩⟩
      · simp only [pt2_zero, pt2_one]
        exact ⟨by rcases hb with rfl | rfl <;> omega,
          Or.inr ⟨hb.symm, Or.inl ⟨by omega, ha.2.trans (by omega)⟩⟩⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, card_strongCornersT]
  simp only [Textra, Finset.card_map, Finset.card_product, hSmid_card, hP29_card]

/-- In the corner strip `23 ≤ |x| ≤ 24`, `25 ≤ |y| ≤ 28`, every vertex `u = (x, y)` has
`25 ≤ ‖u‖_∞ ≤ 28`, yet neither `(x, y + i)` nor `(x + i, y)` lies in `strongBoundaryD` for any
offset `i` with `1 ≤ |i| ≤ 4`. -/
theorem strongBoundaryD_corner_strip_counterexample {x y : ℤ}
    (hx1 : 23 ≤ x.natAbs) (hx2 : x.natAbs ≤ 24) (hy1 : 25 ≤ y.natAbs) (hy2 : y.natAbs ≤ 28) :
    (25 ≤ intLInfNorm (pt2 x y) ∧ intLInfNorm (pt2 x y) ≤ 28) ∧ ∀ i : ℤ, 1 ≤ i.natAbs →
      i.natAbs ≤ 4 → pt2 x (y + i) ∉ strongBoundaryD ∧ pt2 (x + i) y ∉ strongBoundaryD := by
  have hnorm : intLInfNorm (pt2 x y) = y.natAbs :=
    intLInfNorm_two_iff.mpr (by simp only [pt2_zero, pt2_one]; omega)
  refine ⟨by omega, fun i hi1 hi2 ↦ ?_⟩
  rw [mem_strongBoundaryD, mem_strongBoundaryD, intLInfNorm_two_iff, intLInfNorm_two_iff]
  simp only [pt2_zero, pt2_one]; exact ⟨by omega, by omega⟩

private def literalOffsets : List ℤ := [-4, -3, -2, -1, 1, 2, 3, 4]

private def hasLiteralAxisD (u : Fin 2 → ℤ) : Bool :=
  literalOffsets.any fun i ↦
    decide (pt2 (u 0) (u 1 + i) ∈ strongBoundaryD ∨ pt2 (u 0 + i) (u 1) ∈ strongBoundaryD)

private lemma hasLiteralAxisD_false_of_corner_strip {x y : ℤ}
    (hx1 : 23 ≤ x.natAbs) (hx2 : x.natAbs ≤ 24) (hy1 : 25 ≤ y.natAbs) (hy2 : y.natAbs ≤ 28) :
    hasLiteralAxisD (pt2 x y) = false := by
  rw [hasLiteralAxisD, List.any_eq_false]; intro i hi
  have hi_abs : 1 ≤ i.natAbs ∧ i.natAbs ≤ 4 := by
    simp only [literalOffsets, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [decide_eq_true_eq, not_or, pt2_zero, pt2_one]
  exact (strongBoundaryD_corner_strip_counterexample hx1 hx2 hy1 hy2).2 i hi_abs.1 hi_abs.2

/-- Literal axis-membership variant of Algorithm 2: protects `strongCornersT` on the first 26
steps, applies the wall window when `hasLiteralAxisD u` holds, and otherwise falls back to
protecting available vertices in `strongBoundaryD.erase (pt2 22 29)`. -/
noncomputable def literalStrongPyroStrategy : PyroFFStrategy (intStarGraph 2) 2 where
  protect s :=
    let p := strongFilter s
    let fallbackD := strongBoundaryD.erase (pt2 22 29)
    if s.step < 26 then
      pickUpToTwo (strongCornersT.filter (fun v ↦ p v = true))
    else
      match s.lastPyro with
      | none => pickUpToTwo (fallbackD.filter (fun v ↦ p v = true))
      | some u =>
        if (25 ≤ intLInfNorm u ∧ intLInfNorm u ≤ 28) ∧ hasLiteralAxisD u = true then
          if literalOffsets.any (fun i ↦ decide (pt2 (u 0) (u 1 + i) ∈ strongBoundaryD)) then
            pickTwoFromList (wallTargetList 1 (decide (0 ≤ u 1)) (u 0)) fallbackD p
          else
            pickTwoFromList (wallTargetList 0 (decide (0 ≤ u 0)) (u 1)) fallbackD p
        else
          pickUpToTwo (fallbackD.filter (fun v ↦ p v = true))
  card_le s := by
    dsimp only; split_ifs with hlt
    · exact card_pickUpToTwo_le _
    · cases s.lastPyro with
      | none => exact card_pickUpToTwo_le _
      | some u => dsimp only; split_ifs <;>
          first | exact card_pickTwoFromList_le _ _ _ | exact card_pickUpToTwo_le _
  unburned s v hv := by
    have hsat : strongFilter s v = true := by
      dsimp only at hv; split_ifs at hv with hlt
      · exact (Finset.mem_filter.mp (pickUpToTwo_subset _ hv)).2
      · cases hlp : s.lastPyro with
        | none => rw [hlp] at hv; exact (Finset.mem_filter.mp (pickUpToTwo_subset _ hv)).2
        | some u =>
          rw [hlp] at hv; dsimp only at hv; split_ifs at hv
          · exact mem_pickTwoFromList_sat hv
          · exact mem_pickTwoFromList_sat hv
          · exact (Finset.mem_filter.mp (pickUpToTwo_subset _ hv)).2
    exact ((strongFilter_eq_true_iff s v).mp hsat).2

private def cornerEscapeVertex (n : ℕ) : Fin 2 → ℤ :=
  if n ≤ 24 then pt2 (n : ℤ) (n : ℤ)
  else if n ≤ 27 then pt2 24 (n : ℤ)
  else if n = 28 then pt2 23 28 else pt2 22 29

private lemma cornerEscapeVertex_adj {n : ℕ} (hn : n ≤ 28) :
    (intStarGraph 2).Adj (cornerEscapeVertex n) (cornerEscapeVertex (n + 1)) := by
  rw [intStarGraph_adj_iff, intLInfDist_def, intLInfNorm_two_iff]; unfold cornerEscapeVertex
  split_ifs <;> simp only [Pi.sub_apply, pt2_zero, pt2_one] <;> omega

private lemma cornerEscapeVertex_norm_lt {n : ℕ} (hn : n ≤ 28) :
    intLInfNorm (cornerEscapeVertex n) < 29 := by
  suffices intLInfNorm (cornerEscapeVertex n) ≤ 28 by omega
  rw [intLInfNorm_le_iff, Fin.forall_fin_two]; unfold cornerEscapeVertex
  split_ifs <;> simp only [pt2_zero, pt2_one] <;> omega

/-- Pyro strategy advancing along `(0,0) → ⋯ → (24,24) → (24,25) → (24,26) → (24,27) → (23,28) →
(22,29)` whenever that step is available. -/
noncomputable def cornerEscapeAdvStrategy : PyroAdvStrategy (intStarGraph 2) where
  igniteFrom s P' h :=
    have : Decidable (s.step ≤ 28 ∧ cornerEscapeVertex s.step ∈ s.burned ∧
        cornerEscapeVertex (s.step + 1) ∉ s.burned ∧
        cornerEscapeVertex (s.step + 1) ∉ P') := Classical.propDecidable _
    if s.step ≤ 28 ∧ cornerEscapeVertex s.step ∈ s.burned ∧
        cornerEscapeVertex (s.step + 1) ∉ s.burned ∧ cornerEscapeVertex (s.step + 1) ∉ P' then
      cornerEscapeVertex s.step else Classical.choose (canSpread_iff.mp h)
  mem_burned s P' h := by
    dsimp only; split_ifs with hc
    · exact hc.2.1
    · exact (Classical.choose_spec (canSpread_iff.mp h)).1
  has_unprotected_nbr s P' h := by
    dsimp only; split_ifs with hc
    · exact ⟨cornerEscapeVertex (s.step + 1), cornerEscapeVertex_adj hc.1, hc.2.2.1, hc.2.2.2⟩
    · exact (Classical.choose_spec (canSpread_iff.mp h)).2

/-- Against `cornerEscapeAdvStrategy`, `literalStrongPyroStrategy` fails to prevent the Pyro from
burning `pt2 22 29 ∈ strongSphere29` at step `29`. -/
theorem literalStrongPyroStrategy_burns_sphere29 :
    pt2 22 29 ∈ (playPyro (intStarGraph 2) 2 0 literalStrongPyroStrategy
      cornerEscapeAdvStrategy 29).burned ∧ pt2 22 29 ∈ strongSphere29 := by
  have hprot_avoid : ∀ n ≤ 29,
      (∀ v ∈ (playPyro (intStarGraph 2) 2 0 literalStrongPyroStrategy
          cornerEscapeAdvStrategy n).prot, intLInfNorm v = 29) ∧
      pt2 22 29 ∉ (playPyro (intStarGraph 2) 2 0 literalStrongPyroStrategy
        cornerEscapeAdvStrategy n).prot ∧
      cornerEscapeVertex n ∈ (playPyro (intStarGraph 2) 2 0 literalStrongPyroStrategy
        cornerEscapeAdvStrategy n).burned ∧
      (∀ w ∈ (playPyro (intStarGraph 2) 2 0 literalStrongPyroStrategy
          cornerEscapeAdvStrategy n).burned, n ≤ 28 → intLInfNorm w ≤ n) ∧
      (26 ≤ n → n ≤ 28 → (playPyro (intStarGraph 2) 2 0 literalStrongPyroStrategy
          cornerEscapeAdvStrategy n).lastPyro = some (cornerEscapeVertex (n - 1))) := by
    intro n hn; induction n with
    | zero =>
      refine ⟨by simp, by simp, ?_, ?_, fun h ↦ by omega⟩
      · simp only [cornerEscapeVertex, Nat.zero_le, ↓reduceIte, Int.natCast_zero, playPyro_zero,
          Set.mem_singleton_iff]
        ext i; fin_cases i <;> simp
      · intro w hw _; simp only [playPyro_zero, Set.mem_singleton_iff] at hw; subst hw; simp
    | succ m ih =>
      obtain ⟨hp_norm, hp_not22, hm_burn, hm_le, hm_lp⟩ := ih (by omega)
      set s := playPyro (intStarGraph 2) 2 0 literalStrongPyroStrategy cornerEscapeAdvStrategy m
      have hs_step : s.step = m := playPyro_step_eq _ _ _ _ _ m
      have hF_prop : (∀ v ∈ literalStrongPyroStrategy.protect s, intLInfNorm v = 29) ∧
          pt2 22 29 ∉ literalStrongPyroStrategy.protect s := by
        dsimp only [literalStrongPyroStrategy]; rw [hs_step]; split_ifs with hlt
        · refine ⟨fun v hv ↦ mem_strongSphere29.mp (strongCornersT_subset_sphere29
            (Finset.mem_of_mem_filter _ (pickUpToTwo_subset _ hv))), fun hv ↦ ?_⟩
          have hmT := Finset.mem_of_mem_filter _ (pickUpToTwo_subset _ hv)
          rw [mem_strongCornersT] at hmT; simp at hmT
        · rw [hm_lp (by omega) (by omega)]
          have hfalse : hasLiteralAxisD (cornerEscapeVertex (m - 1)) = false := by
            rcases (by omega : m = 26 ∨ m = 27 ∨ m = 28) with rfl | rfl | rfl <;>
              exact hasLiteralAxisD_false_of_corner_strip (by decide) (by decide)
                (by decide) (by decide)
          simp only [hfalse, Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨fun v hv ↦ mem_strongSphere29.mp (strongBoundaryD_subset_sphere29
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (pickUpToTwo_subset _ hv)))),
            fun hv ↦ (Finset.mem_erase.mp
              (Finset.mem_of_mem_filter _ (pickUpToTwo_subset _ hv))).1 rfl⟩
      have hP'_norm : ∀ v ∈ s.prot ∪ (literalStrongPyroStrategy.protect s : Set (Fin 2 → ℤ)),
          intLInfNorm v = 29 := fun v hv ↦ hv.elim (hp_norm v) (hF_prop.1 v)
      have hP'_not22 : pt2 22 29 ∉
          s.prot ∪ (literalStrongPyroStrategy.protect s : Set (Fin 2 → ℤ)) :=
        fun hv ↦ hv.elim hp_not22 hF_prop.2
      have hm28 : m ≤ 28 := by omega
      have hnext_not_burn : cornerEscapeVertex (m + 1) ∉ s.burned := fun hmem ↦ by
        have hle := hm_le _ hmem hm28
        have hnorm : intLInfNorm (cornerEscapeVertex (m + 1)) = m + 1 := by
          rw [intLInfNorm_two_iff]; unfold cornerEscapeVertex
          split_ifs <;> simp only [pt2_zero, pt2_one] <;> omega
        omega
      have hnext_not_P' : cornerEscapeVertex (m + 1) ∉
          s.prot ∪ (literalStrongPyroStrategy.protect s : Set (Fin 2 → ℤ)) := by
        by_cases hm28' : m = 28
        · subst hm28'; exact hP'_not22
        · exact fun hmem ↦ by
            have := hP'_norm _ hmem
            have := cornerEscapeVertex_norm_lt (by omega : m + 1 ≤ 28); omega
      have hcs : CanSpread (intStarGraph 2) s.burned
          (s.prot ∪ (literalStrongPyroStrategy.protect s : Set (Fin 2 → ℤ))) :=
        canSpread_iff.mpr ⟨cornerEscapeVertex m, hm_burn, cornerEscapeVertex (m + 1),
          cornerEscapeVertex_adj hm28, hnext_not_burn, hnext_not_P'⟩
      have hig : cornerEscapeAdvStrategy.igniteFrom s
          (s.prot ∪ (literalStrongPyroStrategy.protect s : Set (Fin 2 → ℤ))) hcs =
          cornerEscapeVertex m := by
        dsimp only [cornerEscapeAdvStrategy]
        split_ifs with hc
        · rw [hs_step]
        · exfalso; exact hc ⟨hs_step ▸ hm28, hs_step ▸ hm_burn,
            hs_step ▸ hnext_not_burn, hs_step ▸ hnext_not_P'⟩
      rw [playPyro_succ]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [stepPyro_prot]; exact hP'_norm
      · rw [stepPyro_prot]; exact hP'_not22
      · rw [stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs, hig]
        exact Or.inr ⟨cornerEscapeVertex_adj hm28, hnext_not_P'⟩
      · intro w hw _
        rw [stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs, hig] at hw
        rcases hw with hw | ⟨hadj, _⟩
        · exact (hm_le w hw hm28).trans (Nat.le_succ m)
        · have htri := intLInfDist_triangle 0 (cornerEscapeVertex m) w
          rw [intLInfDist_zero_left, intLInfDist_zero_left, intStarGraph_adj_iff.mp hadj] at htri
          exact htri.trans (Nat.succ_le_succ (hm_le _ hm_burn hm28))
      · intro _ _; rw [stepPyro_lastPyro_eq_of_canSpread _ _ _ _ _ hcs, hig, Nat.add_sub_cancel]
  exact ⟨(hprot_avoid 29 le_rfl).2.2.1, by rw [mem_strongSphere29, intLInfNorm_two_iff]; simp⟩

end SourceErrataCounterexamples

end Papers.arxiv_2108_00101

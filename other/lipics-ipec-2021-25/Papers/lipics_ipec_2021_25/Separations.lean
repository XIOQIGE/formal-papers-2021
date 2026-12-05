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

public import Papers.lipics_ipec_2021_25.Bounds

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation of `lu(G)` from `lmimw(G)` and `lsimw(G)`

This module formalizes Section 6 of the source paper, proving that `lu(G)` sits strictly between
`lsimw(G)` and `lmimw(G)` and that neither existing width parameter can characterize OBDD size
for monotone 2-CNFs:

1. **Graphs `H_r` (`cliquePathGrid r`, Theorem 24)**: `r × r` vertices where each row is a clique
   and each column is a path. We prove `lu(H_r) = 1` (and hence `lu(H_r) ≤ 2` and
   `obddSize (φ(H_r)) ≤ (r^2)^4`), while `2 * lmimw(H_r) ≥ r - 1`. (Note: Theorem 24 literally
   writes `lu(H_r) = 2` while its proof establishes `lu(H_r) ≤ 2`;
   `luMimWidth_cliquePathGrid_eq_one` and `luMimWidth_cliquePathGrid_ne_two` record the exact
   value `1`.)
2. **Graphs `X_r` (`layeredGraph r`, Definition 25)**: `2 * r^3` vertices in `2r` layers of `r`
   sublayers of `r` vertices. We prove:
   - **Lemma 26** (`lsimWidth_layeredGraph_le_three`): `lsimw(X_r) ≤ 3`.
   - **Claims 28 & 29** and **Lemma 27** (`luMimWidth_layeredGraph_ge`): `lu(X_r) ≥ r` for `r ≥ 2`.
   - **Theorem 30** (`no_poly_obdd_bound_in_lsimWidth`): there is no function `f : ℕ → ℕ` such
     that `obddSize (φ(G)) ≤ |V(G)| ^ f (lsimw(G))` for every finite graph `G`.

## Main definitions

* `Papers.«lipics-ipec-2021-25».cliquePathGrid`: the graph `H_r` of Theorem 24.
* `Papers.«lipics-ipec-2021-25».layeredGraph`: the graph `X_r` of Definition 25.

## Main results

* `Papers.«lipics-ipec-2021-25».luMimWidth_cliquePathGrid_eq_one`,
  `Papers.«lipics-ipec-2021-25».luMimWidth_cliquePathGrid_ne_two`,
  `Papers.«lipics-ipec-2021-25».lmimWidth_cliquePathGrid_ge`,
  `Papers.«lipics-ipec-2021-25».obddSize_cliquePathGrid_le`: Theorem 24.
* `Papers.«lipics-ipec-2021-25».lsimWidth_layeredGraph_le_three`: Lemma 26.
* `Papers.«lipics-ipec-2021-25».luMimWidth_layeredGraph_ge`: Lemma 27.
* `Papers.«lipics-ipec-2021-25».no_poly_obdd_bound_in_lsimWidth`: Theorem 30.
-/

public section

namespace Papers.lipics_ipec_2021_25

section PathTransitionHelper

/-- Along a discrete path `Fin m`, if `P a` holds and `¬ P b` holds with `a.val < b.val`, then
there is a step `t` (`a.val ≤ t`, `t + 1 ≤ b.val`) where `P` drops from true to false. -/
theorem exists_step_down {m : ℕ} (P : Fin m → Prop) {a b : Fin m}
    (hab : a.val < b.val) (ha : P a) (hb : ¬ P b) :
    ∃ (t : ℕ) (ht : t + 1 < m), P ⟨t, by omega⟩ ∧ ¬ P ⟨t + 1, ht⟩ := by
  induction hd : b.val - a.val generalizing a with
  | zero => omega
  | succ d ih =>
    let a' : Fin m := ⟨a.val + 1, by omega⟩
    have ha' : a'.val = a.val + 1 := rfl
    by_cases h1 : P a'
    · have hne : a'.val < b.val := by
        by_contra hge
        have heq : a' = b := Fin.ext (by omega)
        exact hb (heq ▸ h1)
      exact ih hne h1 (by omega)
    · exact ⟨a.val, by omega, by simpa using ha, h1⟩

/-- Along a discrete path `Fin m`, if `P a` holds and `¬ P b` holds, then there are consecutive
indices `u, v : Fin m` with `P u` and `¬ P v`. -/
theorem exists_adj_transition {m : ℕ} (P : Fin m → Prop) {a b : Fin m}
    (ha : P a) (hb : ¬ P b) :
    ∃ u v : Fin m, (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∧ P u ∧ ¬ P v := by
  have hne : a.val ≠ b.val := fun h => hb (Fin.ext h ▸ ha)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨t, ht, h1, h2⟩ := exists_step_down P hlt ha hb
    exact ⟨⟨t, by omega⟩, ⟨t + 1, ht⟩, Or.inl rfl, h1, h2⟩
  · obtain ⟨t, ht, h1, h2⟩ :=
      exists_step_down (fun x => ¬ P x) hgt hb (not_not.mpr ha)
    exact ⟨⟨t + 1, ht⟩, ⟨t, by omega⟩, Or.inr rfl, not_not.mp h2, h1⟩

/-- Pigeonhole on a parity partition of a `Finset`: either the even-keyed elements or the
odd-keyed elements account for at least half the set. -/
theorem exists_same_parity_half {α : Type*} (S : Finset α) (key : α → ℕ) :
    ∃ b : Bool, S.card ≤ 2 * (S.filter fun x => decide (key x % 2 = 0) = b).card := by
  classical
  let S0 := S.filter fun x => decide (key x % 2 = 0) = true
  let S1 := S.filter fun x => decide (key x % 2 = 0) = false
  have hsum : S0.card + S1.card = S.card := by
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [S0, S1, Finset.mem_filter] at hx0 hx1
      rw [hx0.2] at hx1
      cases hx1.2
    have hunion : S0 ∪ S1 = S := by
      ext x
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hx
        cases h : decide (key x % 2 = 0)
        · exact Or.inr ⟨hx, rfl⟩
        · exact Or.inl ⟨hx, rfl⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_cases h : S0.card ≤ S1.card
  · exact ⟨false, by change S.card ≤ 2 * S1.card; omega⟩
  · exact ⟨true, by change S.card ≤ 2 * S0.card; omega⟩

end PathTransitionHelper

section Theorem24

/-- The graph `H_r` of Theorem 24 on `Fin r × Fin r`: each row `V_i` is a clique, and each
column `j` is a path `v_{0, j} - v_{1, j} - ⋯ - v_{r-1, j}`. -/
def cliquePathGrid (r : ℕ) : SimpleGraph (Fin r × Fin r) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1 | h1⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, Or.inr h1⟩
    · exact Or.inr ⟨h2.symm, Or.inl h1⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, h2⟩ | ⟨_, h1 | h1⟩
    · exact h2 rfl
    · omega
    · omega⟩

private def pairLexPerm (r : ℕ) (hr : 0 < r) :
    Fin (Fintype.card (Fin r × Fin r)) ≃ Fin r × Fin r :=
  let eCard : Fin (Fintype.card (Fin r × Fin r)) ≃ Fin (r * r) :=
    (Fin.castOrderIso (by simp [Fintype.card_prod])).toEquiv
  eCard.trans
    { toFun := fun k =>
        (⟨k.val / r, Nat.div_lt_of_lt_mul k.isLt⟩,
         ⟨k.val % r, Nat.mod_lt k.val hr⟩)
      invFun := fun u =>
        ⟨u.1.val * r + u.2.val, by
          calc
            u.1.val * r + u.2.val < u.1.val * r + r := Nat.add_lt_add_left u.2.isLt _
            _ = (u.1.val + 1) * r := by ring
            _ ≤ r * r := Nat.mul_le_mul_right r u.1.isLt⟩
      left_inv := fun k => by
        ext
        dsimp
        have := Nat.div_add_mod k.val r
        linarith
      right_inv := fun u => by
        ext
        · dsimp
          rw [Nat.mul_comm u.1.val r, Nat.mul_add_div hr]
          simp [Nat.div_eq_of_lt u.2.isLt]
        · dsimp
          rw [Nat.mul_add_mod']
          exact Nat.mod_eq_of_lt u.2.isLt }

/-- Under the row-by-row ordering of `H_r`, every prefix upper subgraph has maximum induced cut
matching size at most `1`, so `lu(H_r) ≤ 1`. -/
theorem luMimWidth_cliquePathGrid_le_one (r : ℕ) (hr : 0 < r) :
    luMimWidth (cliquePathGrid r) ≤ 1 := by
  let π := pairLexPerm r hr
  have hmem_iff : ∀ k (u : Fin r × Fin r),
      u ∈ prefixSet π k ↔ u.1.val * r + u.2.val < k := by
    intro k u
    rw [mem_prefixSet]
    have hval : (π.symm u).val = u.1.val * r + u.2.val := by
      simp [π, pairLexPerm]
    rw [hval]
  refine (luMimWidth_le_permWidth (cliquePathGrid r) π).trans ?_
  rw [permWidth_le_iff]
  intro k _
  rw [maxCutInducedMatching_le_iff]
  intro M hM
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  by_contra hne
  obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := hM.2 e₁ he₁
  obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := hM.2 e₂ he₂
  have h12 : u₁ ≠ u₂ ∧ ¬ (upperSubgraph (cliquePathGrid r) (prefixSet π k)).Adj u₁ u₂ :=
    hM.1.2 he₁ he₂ hne (by simp) (by simp)
  have hrow_ne : u₁.1 ≠ u₂.1 := by
    intro hrow
    have hcol : u₁.2 ≠ u₂.2 := fun hcol => h12.1 (Prod.ext hrow hcol)
    exact h12.2 ⟨Or.inl ⟨hrow, hcol⟩, Or.inl hu₁⟩
  -- WLOG `u₁.1.val < u₂.1.val` (symmetric otherwise).
  have haux : ∀ (a₁ b₁ a₂ b₂ : Fin r × Fin r),
      s(a₁, b₁) ∈ M → s(a₂, b₂) ∈ M → s(a₁, b₁) ≠ s(a₂, b₂) →
      a₁ ∈ prefixSet π k → b₁ ∉ prefixSet π k →
      a₂ ∈ prefixSet π k → b₂ ∉ prefixSet π k →
      a₁.1.val < a₂.1.val → False := by
    intro a₁ b₁ a₂ b₂ hm₁ hm₂ hne' ha₁ hb₁ ha₂ hb₂ hlt
    have hadj₁ : (cliquePathGrid r).Adj a₁ b₁ := (hM.1.1 s(a₁, b₁) hm₁).1
    rw [hmem_iff] at ha₁ hb₁ ha₂ hb₂
    -- Every vertex in row `≤ a₁.1` lies strictly before `a₂`, hence in `prefixSet π k`.
    have hlt_row : ∀ x : Fin r × Fin r, x.1.val ≤ a₁.1.val → x.1.val * r + x.2.val < k := by
      intro x hx
      have h1 : x.1.val * r + x.2.val < (x.1.val + 1) * r := by
        have := x.2.isLt
        nlinarith
      have h2 : (x.1.val + 1) * r ≤ a₂.1.val * r := Nat.mul_le_mul_right r (by omega)
      omega
    -- Therefore `b₁.1.val > a₁.1.val`, forcing `b₁.1.val = a₁.1.val + 1`.
    have hb₁_row : b₁.1.val = a₁.1.val + 1 := by
      rcases hadj₁ with ⟨hrow, _⟩ | ⟨_, hstep | hstep⟩
      · exfalso
        exact hb₁ (hlt_row b₁ (by rw [← hrow]))
      · exact hstep.symm
      · exfalso
        exact hb₁ (hlt_row b₁ (by omega))
    -- Since `b₁ ∉ prefixSet π k` and `a₂ ∈ prefixSet π k`, we have `a₂.1.val ≤ b₁.1.val`.
    have ha₂_le_b₁ : a₂.1.val ≤ b₁.1.val := by
      by_contra hgt
      have h1 : b₁.1.val * r + b₁.2.val < (b₁.1.val + 1) * r := by
        have := b₁.2.isLt
        nlinarith
      have h2 : (b₁.1.val + 1) * r ≤ a₂.1.val * r := Nat.mul_le_mul_right r (by omega)
      omega
    have hsame_row : a₂.1 = b₁.1 := Fin.ext (by omega)
    have hne_col : a₂.2 ≠ b₁.2 := by
      intro hcol
      have : a₂ = b₁ := Prod.ext hsame_row hcol
      rw [this] at ha₂
      exact hb₁ ha₂
    have hadj_cross : (upperSubgraph (cliquePathGrid r) (prefixSet π k)).Adj a₂ b₁ :=
      ⟨Or.inl ⟨hsame_row, hne_col⟩, Or.inl (hmem_iff k a₂ |>.mpr ha₂)⟩
    exact (hM.1.2 hm₂ hm₁ hne'.symm (by simp) (by simp)).2 hadj_cross
  rcases Nat.lt_or_gt_of_ne (fun h => hrow_ne (Fin.ext h)) with hlt | hgt
  · exact haux u₁ v₁ u₂ v₂ he₁ he₂ hne hu₁ hv₁ hu₂ hv₂ hlt
  · exact haux u₂ v₂ u₁ v₁ he₂ he₁ (Ne.symm hne) hu₂ hv₂ hu₁ hv₁ hgt

/-- **Exact `lu`-width of `H_r`**: for every `r ≥ 2`, `lu(H_r) = 1`. -/
theorem luMimWidth_cliquePathGrid_eq_one (r : ℕ) (hr : 2 ≤ r) :
    luMimWidth (cliquePathGrid r) = 1 := by
  refine le_antisymm (luMimWidth_cliquePathGrid_le_one r (by omega)) ?_
  refine one_le_luMimWidth_of_adj (u := (⟨0, by omega⟩, ⟨0, by omega⟩))
    (v := (⟨0, by omega⟩, ⟨1, by omega⟩)) ?_
  exact Or.inl ⟨rfl, by simp⟩

/-- Counterexample witnessing that the literal equality `lu(H_r) = 2` stated in Theorem 24 does
not hold for any `r ≥ 2` (the exact value is `1`, while the paper's proof yields `lu(H_r) ≤ 2`). -/
theorem luMimWidth_cliquePathGrid_ne_two (r : ℕ) (hr : 2 ≤ r) :
    luMimWidth (cliquePathGrid r) ≠ 2 := by
  rw [luMimWidth_cliquePathGrid_eq_one r hr]
  decide

/-- Polynomial OBDD upper bound for `H_r` (Theorem 24): `obddSize (φ(H_r)) ≤ (r^2)^4`. -/
theorem obddSize_cliquePathGrid_le (r : ℕ) (hr : 2 ≤ r) :
    obddSize (monotoneTwoCNFFn (cliquePathGrid r)) ≤ (r * r) ^ 4 := by
  have h := obddSize_le_card_pow_four_mul_luMimWidth (cliquePathGrid r)
  rw [luMimWidth_cliquePathGrid_eq_one r hr] at h
  simpa [Fintype.card_prod] using h

/-- **Theorem 24 (`lmimw` lower bound)**: for every `r ≥ 2`, `r - 1 ≤ 2 * lmimw(H_r)`, i.e.,
`lmimw(H_r) ≥ (r - 1) / 2`. -/
theorem lmimWidth_cliquePathGrid_ge (r : ℕ) (hr : 2 ≤ r) :
    r - 1 ≤ 2 * lmimWidth (cliquePathGrid r) := by
  classical
  have hhalf : ∀ m : ℕ, (r - 1 ≤ 2 * m) ↔ (r / 2 ≤ m) := by
    intro m; omega
  rw [hhalf]
  refine le_lmimWidth_of_forall_perm fun π => ?_
  let hitsAllRows (k : ℕ) : Prop := ∀ i : Fin r, ∃ j : Fin r, (i, j) ∈ prefixSet π k
  let hitsAllCols (k : ℕ) : Prop := ∀ j : Fin r, ∃ i : Fin r, (i, j) ∈ prefixSet π k
  let P (k : ℕ) : Prop := hitsAllRows k ∨ hitsAllCols k
  have hPn : P (Fintype.card (Fin r × Fin r)) := Or.inl fun i =>
    ⟨⟨0, by omega⟩, by rw [prefixSet_card]; exact Finset.mem_univ _⟩
  let k1 := Nat.find (⟨Fintype.card (Fin r × Fin r), hPn⟩ : ∃ k, P k)
  have hk1_spec : P k1 := Nat.find_spec _
  have hk1_le : k1 ≤ Fintype.card (Fin r × Fin r) := Nat.find_min' _ hPn
  have hk1_pos : 0 < k1 := by
    by_contra h0
    have hk10 : k1 = 0 := by omega
    rw [hk10] at hk1_spec
    rcases hk1_spec with hr' | hc'
    · obtain ⟨j, hj⟩ := hr' ⟨0, by omega⟩
      rw [prefixSet_zero] at hj
      exact Finset.notMem_empty _ hj
    · obtain ⟨i, hi⟩ := hc' ⟨0, by omega⟩
      rw [prefixSet_zero] at hi
      exact Finset.notMem_empty _ hi
  let k0 := k1 - 1
  have hk0_le : k0 ≤ Fintype.card (Fin r × Fin r) := by omega
  have hnotP : ¬ P k0 := Nat.find_min _ (by omega : k0 < k1)
  obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ :
      (∃ i₀ : Fin r, ∀ j : Fin r, (i₀, j) ∉ prefixSet π k0) ∧
      (∃ j₀ : Fin r, ∀ i : Fin r, (i, j₀) ∉ prefixSet π k0) := by
    simpa [P, hitsAllRows, hitsAllCols] using hnotP
  let U := prefixSet π k0
  let w : Fin r × Fin r := π ⟨k0, by omega⟩
  have hdiff : ∀ x : Fin r × Fin r, x ∈ prefixSet π k1 ↔ x ∈ U ∨ x = w := by
    intro x
    simp only [U, mem_prefixSet, w]
    have hk1_eq : k1 = k0 + 1 := by omega
    rw [hk1_eq, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq]
    constructor
    · rintro (hlt | heq)
      · exact Or.inl hlt
      · right
        rw [← π.apply_symm_apply x]
        congr 1
        exact Fin.ext heq
    · rintro (hlt | rfl)
      · exact Or.inl hlt
      · exact Or.inr (by simp)
  rcases hk1_spec with hrows | hcols
  · -- Case 1: every row `i ≠ w.1` intersects `U`, and `(i, j₀) ∉ U`.
    let I : Finset (Fin r) := Finset.univ.erase w.1
    have hI_card : I.card = r - 1 := by simp [I]
    obtain ⟨b, hb⟩ := exists_same_parity_half I (fun i => i.val)
    let J := I.filter fun i => decide (i.val % 2 = 0) = b
    have hJ_half : r / 2 ≤ J.card := by
      rw [hI_card] at hb
      change r - 1 ≤ 2 * J.card at hb
      omega
    have hrow_hit : ∀ i ∈ J, ∃ j : Fin r, (i, j) ∈ U := by
      intro i hi
      have hne : i ≠ w.1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
      obtain ⟨j, hj⟩ := hrows i
      rcases (hdiff (i, j)).mp hj with hjU | hjeq
      · exact ⟨j, hjU⟩
      · exact absurd (congrArg Prod.fst hjeq) hne
    let pickCol : Fin r → Fin r := fun i =>
      if h : i ∈ J then (hrow_hit i h).choose else ⟨0, by omega⟩
    have hpick_mem : ∀ i ∈ J, (i, pickCol i) ∈ U := fun i hi => by
      rw [show pickCol i = (hrow_hit i hi).choose from dite_eq_left hi]
      exact (hrow_hit i hi).choose_spec
    let edgeOf : Fin r → Sym2 (Fin r × Fin r) := fun i => s((i, pickCol i), (i, j₀))
    let M : Finset (Sym2 (Fin r × Fin r)) := J.image edgeOf
    have hinj : Set.InjOn edgeOf (J : Set (Fin r)) := by
      intro i₁ _ i₂ _ heq
      have hmem : (i₁, j₀) ∈ s((i₂, pickCol i₂), (i₂, j₀)) := by
        have h0 : (i₁, j₀) ∈ edgeOf i₁ := by simp [edgeOf]
        rw [heq] at h0
        exact h0
      rcases Sym2.mem_iff.mp hmem with h | h <;> exact congrArg Prod.fst h
    have hM_card : M.card = J.card := Finset.card_image_of_injOn hinj
    have hM : IsCutInducedMatching (cutSubgraph (cliquePathGrid r) U) U M := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        have hin := hpick_mem i hi
        have hout := hj₀ i
        have hcol_ne : pickCol i ≠ j₀ := fun h => hout (h ▸ hin)
        exact ⟨Or.inl ⟨rfl, hcol_ne⟩, Or.inl ⟨hin, hout⟩⟩
      · intro e₁ he₁ e₂ he₂ hne x hx y hy
        obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp he₂
        have hi_ne : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
        have hpar₁ := (Finset.mem_filter.mp hi₁).2
        have hpar₂ := (Finset.mem_filter.mp hi₂).2
        have hrow_x : x.1 = i₁ := by
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rfl
        have hrow_y : y.1 = i₂ := by
          rcases Sym2.mem_iff.mp hy with rfl | rfl <;> rfl
        have hxy_ne : x ≠ y := fun h =>
          hi_ne (hrow_x.symm.trans (congrArg Prod.fst h |>.trans hrow_y))
        refine ⟨hxy_ne, fun hadj => ?_⟩
        rcases hadj.1 with ⟨hrow, _⟩ | ⟨_, hstep | hstep⟩
        · exact hi_ne (hrow_x.symm.trans (hrow.trans hrow_y))
        · rw [hrow_x, hrow_y] at hstep
          have hdec : decide (i₁.val % 2 = 0) = decide (i₂.val % 2 = 0) :=
            hpar₁.trans hpar₂.symm
          rw [decide_eq_decide] at hdec
          omega
        · rw [hrow_x, hrow_y] at hstep
          have hdec : decide (i₁.val % 2 = 0) = decide (i₂.val % 2 = 0) :=
            hpar₁.trans hpar₂.symm
          rw [decide_eq_decide] at hdec
          omega
      · intro e he
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        exact ⟨(i, pickCol i), hpick_mem i hi, (i, j₀), hj₀ i, rfl⟩
    calc
      r / 2 ≤ J.card := hJ_half
      _ = M.card := hM_card.symm
      _ ≤ maxCutInducedMatching (cutSubgraph (cliquePathGrid r) U) U :=
        le_maxCutInducedMatching_of_matching hM
      _ ≤ permWidth (cutSubgraph (cliquePathGrid r)) π :=
        permWidth_le_iff.mp (le_refl _) k0 hk0_le
  · -- Case 2: every column `j ≠ w.2` intersects `U`, and `(i₀, j) ∉ U`.
    let I : Finset (Fin r) := Finset.univ.erase w.2
    have hI_card : I.card = r - 1 := by simp [I]
    have hcol_edge : ∀ j ∈ I,
        ∃ a b : Fin r, (a.val + 1 = b.val ∨ b.val + 1 = a.val) ∧ (a, j) ∈ U ∧ (b, j) ∉ U := by
      intro j hj
      have hne : j ≠ w.2 := (Finset.mem_erase.mp hj).1
      obtain ⟨i, hi⟩ := hcols j
      have hiU : (i, j) ∈ U := by
        rcases (hdiff (i, j)).mp hi with h | heq
        · exact h
        · exact absurd (congrArg Prod.snd heq) hne
      exact exists_adj_transition (fun x : Fin r => (x, j) ∈ U) hiU (hi₀ j)
    let innerRow : Fin r → Fin r := fun j =>
      if h : j ∈ I then (hcol_edge j h).choose else ⟨0, by omega⟩
    let outerRow : Fin r → Fin r := fun j =>
      if h : j ∈ I then (hcol_edge j h).choose_spec.choose else ⟨0, by omega⟩
    have hedge_spec : ∀ j ∈ I,
        ((innerRow j).val + 1 = (outerRow j).val ∨ (outerRow j).val + 1 = (innerRow j).val) ∧
        (innerRow j, j) ∈ U ∧ (outerRow j, j) ∉ U := fun j hj => by
      have h1 : innerRow j = (hcol_edge j hj).choose := dite_eq_left hj
      have h2 : outerRow j = (hcol_edge j hj).choose_spec.choose := dite_eq_left hj
      rw [h1, h2]
      exact (hcol_edge j hj).choose_spec.choose_spec
    obtain ⟨b, hb⟩ := exists_same_parity_half I (fun j => (innerRow j).val)
    let J := I.filter fun j => decide ((innerRow j).val % 2 = 0) = b
    have hJ_half : r / 2 ≤ J.card := by
      rw [hI_card] at hb
      change r - 1 ≤ 2 * J.card at hb
      omega
    let edgeOf : Fin r → Sym2 (Fin r × Fin r) := fun j => s((innerRow j, j), (outerRow j, j))
    let M : Finset (Sym2 (Fin r × Fin r)) := J.image edgeOf
    have hinj : Set.InjOn edgeOf (J : Set (Fin r)) := by
      intro j₁ _ j₂ _ heq
      have hmem : (innerRow j₁, j₁) ∈ s((innerRow j₂, j₂), (outerRow j₂, j₂)) := by
        have h0 : (innerRow j₁, j₁) ∈ edgeOf j₁ := by simp [edgeOf]
        rw [heq] at h0
        exact h0
      rcases Sym2.mem_iff.mp hmem with h | h <;> exact congrArg Prod.snd h
    have hM_card : M.card = J.card := Finset.card_image_of_injOn hinj
    have hM : IsCutInducedMatching (cutSubgraph (cliquePathGrid r) U) U M := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
        have hs := hedge_spec j (Finset.mem_filter.mp hj).1
        exact ⟨Or.inr ⟨rfl, hs.1⟩, Or.inl ⟨hs.2.1, hs.2.2⟩⟩
      · intro e₁ he₁ e₂ he₂ hne x hx y hy
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp he₂
        have hj_ne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
        have hs₁ := hedge_spec j₁ (Finset.mem_filter.mp hj₁).1
        have hs₂ := hedge_spec j₂ (Finset.mem_filter.mp hj₂).1
        have hpar₁ := (Finset.mem_filter.mp hj₁).2
        have hpar₂ := (Finset.mem_filter.mp hj₂).2
        have hcol_x : x.2 = j₁ := by
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rfl
        have hcol_y : y.2 = j₂ := by
          rcases Sym2.mem_iff.mp hy with rfl | rfl <;> rfl
        have hxy_ne : x ≠ y := fun h =>
          hj_ne (hcol_x.symm.trans (congrArg Prod.snd h |>.trans hcol_y))
        refine ⟨hxy_ne, fun hadj => ?_⟩
        -- Since `j₁ ≠ j₂`, adjacency in `H_r` forces `x.1 = y.1`, while `cutSubgraph` forces one
        -- endpoint in `U` (inner) and one outside `U` (outer), giving opposite row parities!
        have hrow_eq : x.1 = y.1 := by
          rcases hadj.1 with ⟨hrow, _⟩ | ⟨hcol, _⟩
          · exact hrow
          · exact absurd (hcol_x.symm.trans (hcol.trans hcol_y)) hj_ne
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
        · rcases hadj.2 with ⟨_, h2⟩ | ⟨_, h1⟩
          · exact h2 hs₂.2.1
          · exact h1 hs₁.2.1
        · -- `innerRow j₁ = outerRow j₂` contradicts same parity of `innerRow j₁, innerRow j₂`!
          have heq : (innerRow j₁).val = (outerRow j₂).val := congrArg Fin.val hrow_eq
          have hdec : decide ((innerRow j₁).val % 2 = 0) = decide ((innerRow j₂).val % 2 = 0) :=
            hpar₁.trans hpar₂.symm
          rw [decide_eq_decide] at hdec
          rcases hs₂.1 with h | h <;> omega
        · have heq : (outerRow j₁).val = (innerRow j₂).val := congrArg Fin.val hrow_eq
          have hdec : decide ((innerRow j₁).val % 2 = 0) = decide ((innerRow j₂).val % 2 = 0) :=
            hpar₁.trans hpar₂.symm
          rw [decide_eq_decide] at hdec
          rcases hs₁.1 with h | h <;> omega
        · rcases hadj.2 with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hs₁.2.2 h1
          · exact hs₂.2.2 h2
      · intro e he
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
        have hs := hedge_spec j (Finset.mem_filter.mp hj).1
        exact ⟨(innerRow j, j), hs.2.1, (outerRow j, j), hs.2.2, rfl⟩
    calc
      r / 2 ≤ J.card := hJ_half
      _ = M.card := hM_card.symm
      _ ≤ maxCutInducedMatching (cutSubgraph (cliquePathGrid r) U) U :=
        le_maxCutInducedMatching_of_matching hM
      _ ≤ permWidth (cutSubgraph (cliquePathGrid r)) π :=
        permWidth_le_iff.mp (le_refl _) k0 hk0_le

end Theorem24

section Definition25ToTheorem30

/-- Vertex type of the graph `X_r` (Definition 25): `(layer, sublayer, number)` in
`Fin (2 * r) × Fin r × Fin r`, with `2 * r^3` vertices.
Here `i.val % 2 = 0` corresponds to paper-odd layers `L_1, L_3, ..., L_{2r-1}` and
`i.val % 2 = 1` corresponds to paper-even layers `L_2, L_4, ..., L_{2r}`. -/
abbrev LayeredV (r : ℕ) := Fin (2 * r) × Fin r × Fin r

/-- The graph `X_r` of Definition 25:
1. Inter-layer edges between `(i, j, k)` and `(i + 1, j, k)`.
2. In each paper-odd layer (`i.val % 2 = 0`), a complete `r`-partite graph across sublayers `j`.
3. In each paper-even layer (`i.val % 2 = 1`), each sublayer `j` is a clique. -/
def layeredGraph (r : ℕ) : SimpleGraph (LayeredV r) where
  Adj u v :=
    ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2) ∨
    (u.1 = v.1 ∧ u.1.val % 2 = 0 ∧ u.2.1 ≠ v.2.1) ∨
    (u.1 = v.1 ∧ u.1.val % 2 = 1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1 | h1, h2, h3⟩ | ⟨h1, hp, h2⟩ | ⟨h1, hp, h2, h3⟩
    · exact Or.inl ⟨Or.inr h1, h2.symm, h3.symm⟩
    · exact Or.inl ⟨Or.inl h1, h2.symm, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h1 ▸ hp, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h1 ▸ hp, h2.symm, h3.symm⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1 | h1, _, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h3⟩
    · omega
    · omega
    · exact h2 rfl
    · exact h3 rfl⟩

private def layeredRank {r : ℕ} (u : LayeredV r) : ℕ :=
  u.1.val * (r * r) + u.2.1.val * r + u.2.2.val

private theorem layeredRank_lt {r : ℕ} (u : LayeredV r) :
    layeredRank u < 2 * r * (r * r) := by
  have h1 : u.2.1.val * r + u.2.2.val < r * r := by
    calc
      u.2.1.val * r + u.2.2.val < u.2.1.val * r + r := Nat.add_lt_add_left u.2.2.isLt _
      _ = (u.2.1.val + 1) * r := by ring
      _ ≤ r * r := Nat.mul_le_mul_right r u.2.1.isLt
  calc
    layeredRank u = u.1.val * (r * r) + (u.2.1.val * r + u.2.2.val) := by
      simp [layeredRank, Nat.add_assoc]
    _ < u.1.val * (r * r) + r * r := Nat.add_lt_add_left h1 _
    _ = (u.1.val + 1) * (r * r) := by ring
    _ ≤ 2 * r * (r * r) := Nat.mul_le_mul_right (r * r) u.1.isLt

private def layeredLexPerm (r : ℕ) (hr : 0 < r) :
    Fin (Fintype.card (LayeredV r)) ≃ LayeredV r :=
  let eCard : Fin (Fintype.card (LayeredV r)) ≃ Fin (2 * r * (r * r)) :=
    (Fin.castOrderIso (by simp [LayeredV, Fintype.card_prod])).toEquiv
  have hr2 : 0 < r * r := Nat.mul_pos hr hr
  eCard.trans
    { toFun := fun m =>
        let i := m.val / (r * r)
        let rem := m.val % (r * r)
        let j := rem / r
        let k := rem % r
        (⟨i, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m.isLt (Nat.mul_comm (2 * r) (r * r)))⟩,
         ⟨j, Nat.div_lt_of_lt_mul (Nat.mod_lt m.val hr2)⟩,
         ⟨k, Nat.mod_lt rem hr⟩)
      invFun := fun u => ⟨layeredRank u, layeredRank_lt u⟩
      left_inv := fun m => by
        ext
        dsimp [layeredRank]
        have h1 : m.val / (r * r) * (r * r) + m.val % (r * r) = m.val := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod m.val (r * r)
        have h2 : (m.val % (r * r)) / r * r + (m.val % (r * r)) % r = m.val % (r * r) := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod (m.val % (r * r)) r
        omega
      right_inv := fun u => by
        have hrem : u.2.1.val * r + u.2.2.val < r * r := by
          calc
            u.2.1.val * r + u.2.2.val < u.2.1.val * r + r := Nat.add_lt_add_left u.2.2.isLt _
            _ = (u.2.1.val + 1) * r := by ring
            _ ≤ r * r := Nat.mul_le_mul_right r u.2.1.isLt
        have hdiv1 : layeredRank u / (r * r) = u.1.val := by
          rw [show layeredRank u = (r * r) * u.1.val + (u.2.1.val * r + u.2.2.val) by
            simp only [layeredRank]; ring]
          rw [Nat.mul_add_div hr2, Nat.div_eq_of_lt hrem, Nat.add_zero]
        have hmod1 : layeredRank u % (r * r) = u.2.1.val * r + u.2.2.val := by
          rw [show layeredRank u = u.1.val * (r * r) + (u.2.1.val * r + u.2.2.val) by
            simp [layeredRank, Nat.add_assoc]]
          rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hrem]
        ext
        · exact hdiv1
        · dsimp
          rw [hmod1, Nat.mul_comm u.2.1.val r, Nat.mul_add_div hr,
            Nat.div_eq_of_lt u.2.2.isLt, Nat.add_zero]
        · dsimp
          rw [hmod1, Nat.mul_add_mod', Nat.mod_eq_of_lt u.2.2.isLt] }

/-- **Lemma 26**: For every `r ≥ 1`, `lsimw(X_r) ≤ 3`. -/
theorem lsimWidth_layeredGraph_le_three (r : ℕ) (hr : 1 ≤ r) :
    lsimWidth (layeredGraph r) ≤ 3 := by
  let π := layeredLexPerm r hr
  have hmem_iff : ∀ m (u : LayeredV r), u ∈ prefixSet π m ↔ layeredRank u < m := by
    intro m u
    rw [mem_prefixSet]
    have hval : (π.symm u).val = layeredRank u := by
      simp [π, layeredLexPerm]
    rw [hval]
  refine (lsimWidth_le_permWidth (layeredGraph r) π).trans ?_
  rw [permWidth_le_iff]
  intro m hm
  rw [maxCutInducedMatching_le_iff]
  intro M hM
  -- If `m = 0`, `M = ∅`.
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hM0 : M = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      obtain ⟨u, hu, _, _, _⟩ := hM.2 e he
      rw [prefixSet_zero] at hu
      exact Finset.notMem_empty _ hu
    simp [hM0]
  · -- Let `q` be the layer of the last vertex `π (m - 1)` in `prefixSet π m`.
    have hm1 : m - 1 < Fintype.card (LayeredV r) := by omega
    let lastV : LayeredV r := π ⟨m - 1, hm1⟩
    have hlast_rank : layeredRank lastV = m - 1 := by
      have : (π.symm lastV).val = m - 1 := by simp [lastV]
      simpa [π, layeredLexPerm] using this
    let q := lastV.1.val
    -- Classify every edge `e ∈ M` into one of 3 categories (`Fin 3`):
    -- 0: between layer `q` and `q + 1`
    -- 1: between layer `q - 1` and `q`
    -- 2: both endpoints in layer `q`
    -- Show `cat : Sym2 (LayeredV r) → Fin 3` is injective on `M`!
    have hlayer_bound : ∀ u ∈ prefixSet π m, u.1.val ≤ q := by
      intro u hu
      rw [hmem_iff] at hu
      by_contra hgt
      have h1 : layeredRank lastV < (q + 1) * (r * r) := by
        have : lastV.2.1.val * r + lastV.2.2.val < r * r := by
          have h2 := lastV.2.2.isLt
          have h3 := lastV.2.1.isLt
          nlinarith
        simp only [layeredRank, q]
        nlinarith
      have h2 : (q + 1) * (r * r) ≤ u.1.val * (r * r) := Nat.mul_le_mul_right (r * r) (by omega)
      simp only [layeredRank] at hu
      omega
    have hlayer_out : ∀ v, v ∉ prefixSet π m → q ≤ v.1.val := by
      intro v hv
      rw [hmem_iff] at hv
      by_contra hlt
      have h1 : layeredRank v < (v.1.val + 1) * (r * r) := by
        have h2 := v.2.2.isLt
        have h3 := v.2.1.isLt
        simp only [layeredRank]
        nlinarith
      have h2 : (v.1.val + 1) * (r * r) ≤ q * (r * r) := Nat.mul_le_mul_right (r * r) (by omega)
      have h3 : q * (r * r) ≤ layeredRank lastV := by
        simp only [layeredRank, q]; omega
      omega
    -- Any two edges in `M` joining the same consecutive layers `(a, a + 1)` must be equal.
    have hinter_unique : ∀ (a : ℕ) {u₁ v₁ u₂ v₂ : LayeredV r},
        s(u₁, v₁) ∈ M → s(u₂, v₂) ∈ M →
        (u₁.1.val = a ∧ v₁.1.val = a + 1) →
        (u₂.1.val = a ∧ v₂.1.val = a + 1) →
        s(u₁, v₁) = s(u₂, v₂) := by
      intro a u₁ v₁ u₂ v₂ hm₁ hm₂ h1 h2
      by_contra hne
      have hadj₁ : (layeredGraph r).Adj u₁ v₁ := hM.1.1 s(u₁, v₁) hm₁
      have hadj₂ : (layeredGraph r).Adj u₂ v₂ := hM.1.1 s(u₂, v₂) hm₂
      have hsub₁ : u₁.2.1 = v₁.2.1 := by
        rcases hadj₁ with ⟨_, hs, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
        · exact hs
        · exfalso; have := congrArg Fin.val heq; omega
        · exfalso; have := congrArg Fin.val heq; omega
      have hsub₂ : u₂.2.1 = v₂.2.1 := by
        rcases hadj₂ with ⟨_, hs, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
        · exact hs
        · exfalso; have := congrArg Fin.val heq; omega
        · exfalso; have := congrArg Fin.val heq; omega
      have hu_eq : u₁.1 = u₂.1 := Fin.ext (by omega)
      have hv_eq : v₁.1 = v₂.1 := Fin.ext (by omega)
      by_cases hsub : u₁.2.1 = u₂.2.1
      · -- Same sublayer: the paper-even endpoints (`% 2 = 1`) are adjacent!
        by_cases ha : a % 2 = 1
        · have hne_u : u₁ ≠ u₂ := (hM.1.2 hm₁ hm₂ hne (by simp) (by simp)).1
          have hnum : u₁.2.2 ≠ u₂.2.2 := fun h =>
            hne_u (Prod.ext hu_eq (Prod.ext hsub h))
          exact (hM.1.2 hm₁ hm₂ hne (by simp) (by simp)).2
            (Or.inr (Or.inr ⟨hu_eq, by rw [h1.1]; exact ha, hsub, hnum⟩))
        · have hne_v : v₁ ≠ v₂ := (hM.1.2 hm₁ hm₂ hne (by simp) (by simp)).1
          have hsub_v : v₁.2.1 = v₂.2.1 := hsub₁.symm.trans (hsub.trans hsub₂)
          have hnum : v₁.2.2 ≠ v₂.2.2 := fun h =>
            hne_v (Prod.ext hv_eq (Prod.ext hsub_v h))
          exact (hM.1.2 hm₁ hm₂ hne (by simp) (by simp)).2
            (Or.inr (Or.inr ⟨hv_eq, by omega, hsub_v, hnum⟩))
      · -- Different sublayers: the paper-odd endpoints (`% 2 = 0`) are adjacent!
        by_cases ha : a % 2 = 0
        · exact (hM.1.2 hm₁ hm₂ hne (by simp) (by simp)).2
            (Or.inr (Or.inl ⟨hu_eq, by rw [h1.1]; exact ha, hsub⟩))
        · have hsub_v : v₁.2.1 ≠ v₂.2.1 := fun h => hsub (hsub₁.trans (h.trans hsub₂.symm))
          exact (hM.1.2 hm₁ hm₂ hne (by simp) (by simp)).2
            (Or.inr (Or.inl ⟨hv_eq, by omega, hsub_v⟩))
    -- Helper: any two edges in `M` with both endpoints in layer `q` must be equal!
    have hintra_unique : ∀ {u₁ v₁ u₂ v₂ : LayeredV r},
        s(u₁, v₁) ∈ M → s(u₂, v₂) ∈ M →
        u₁ ∈ prefixSet π m → v₁ ∉ prefixSet π m →
        u₂ ∈ prefixSet π m → v₂ ∉ prefixSet π m →
        u₁.1.val = q → v₁.1.val = q → u₂.1.val = q → v₂.1.val = q →
        s(u₁, v₁) = s(u₂, v₂) := by
      intro u₁ v₁ u₂ v₂ hm₁ hm₂ hu₁ hv₁ hu₂ hv₂ hq1 hq2 hq3 hq4
      by_contra hne
      have hadj₁ : (layeredGraph r).Adj u₁ v₁ := hM.1.1 s(u₁, v₁) hm₁
      have hadj₂ : (layeredGraph r).Adj u₂ v₂ := hM.1.1 s(u₂, v₂) hm₂
      by_cases hq : q % 2 = 0
      · -- Paper-odd layer: `u₁.2.1 ≠ v₁.2.1`, so `u₂.2.1` differs from at least one of them!
        have hdiff₁ : u₁.2.1 ≠ v₁.2.1 := by
          rcases hadj₁ with ⟨h | h, _, _⟩ | ⟨_, _, hd⟩ | ⟨_, hp, _, _⟩ <;> omega
        by_cases hsub : u₂.2.1 = u₁.2.1
        · exact (hM.1.2 hm₂ hm₁ (Ne.symm hne) (by simp) (by simp)).2
            (Or.inr (Or.inl ⟨Fin.ext (by omega), by omega, hsub ▸ hdiff₁⟩))
        · exact (hM.1.2 hm₂ hm₁ (Ne.symm hne) (by simp) (by simp)).2
            (Or.inr (Or.inl ⟨Fin.ext (by omega), by omega, hsub⟩))
      · -- Paper-even layer: both edges lie in the unique sublayer containing `lastV`!
        have hsub₁ : u₁.2.1 = v₁.2.1 := by
          rcases hadj₁ with ⟨h | h, _, _⟩ | ⟨_, hp, _⟩ | ⟨_, _, hs, _⟩
          · omega
          · omega
          · omega
          · exact hs
        have hsub₂ : u₂.2.1 = v₂.2.1 := by
          rcases hadj₂ with ⟨h | h, _, _⟩ | ⟨_, hp, _⟩ | ⟨_, _, hs, _⟩
          · omega
          · omega
          · omega
          · exact hs
        -- Since `u₁ ∈ prefixSet π m` and `v₁ ∉ prefixSet π m`, both in layer `q` and same sublayer:
        -- `u₁.2.1 = lastV.2.1` (and similarly `u₂.2.1 = lastV.2.1`)!
        have hsub_eq_last : ∀ (a b : LayeredV r),
            a ∈ prefixSet π m → b ∉ prefixSet π m →
            a.1.val = q → b.1.val = q → a.2.1 = b.2.1 → a.2.1 = lastV.2.1 := by
          intro a b ha hb haq hbq hab
          rw [hmem_iff] at ha hb
          have ha_le : layeredRank a ≤ layeredRank lastV := by omega
          have hb_gt : layeredRank lastV < layeredRank b := by omega
          simp only [layeredRank, haq, hbq, q] at ha_le hb_gt
          have h1 : a.2.1.val ≤ lastV.2.1.val := by
            by_contra hgt
            have : (lastV.2.1.val + 1) * r ≤ a.2.1.val * r := Nat.mul_le_mul_right r (by omega)
            have := lastV.2.2.isLt
            nlinarith
          have h2 : lastV.2.1.val ≤ b.2.1.val := by
            by_contra hgt
            have : (b.2.1.val + 1) * r ≤ lastV.2.1.val * r := Nat.mul_le_mul_right r (by omega)
            have := b.2.2.isLt
            nlinarith
          have hab' : a.2.1.val = b.2.1.val := congrArg Fin.val hab
          exact Fin.ext (by omega)
        have hs1 := hsub_eq_last u₁ v₁ hu₁ hv₁ hq1 hq2 hsub₁
        have hs2 := hsub_eq_last u₂ v₂ hu₂ hv₂ hq3 hq4 hsub₂
        have hsame : u₁.2.1 = u₂.2.1 := hs1.trans hs2.symm
        have hne_u : u₁ ≠ u₂ := (hM.1.2 hm₁ hm₂ hne (by simp) (by simp)).1
        have hnum : u₁.2.2 ≠ u₂.2.2 := fun h =>
          hne_u (Prod.ext (Fin.ext (by omega)) (Prod.ext hsame h))
        exact (hM.1.2 hm₁ hm₂ hne (by simp) (by simp)).2
          (Or.inr (Or.inr ⟨Fin.ext (by omega), by omega, hsame, hnum⟩))
    -- Assign each edge `e ∈ M` a category in `Fin 3`.
    classical
    let catOf : LayeredV r → LayeredV r → Fin 3 := fun u v =>
      if u.1.val = q ∧ v.1.val = q + 1 then 0
      else if u.1.val + 1 = q ∧ v.1.val = q then 1
      else 2
    let cat : Sym2 (LayeredV r) → Fin 3 := fun e =>
      if h : e ∈ M then
        catOf (hM.2 e h).choose (hM.2 e h).choose_spec.2.choose
      else 0
    have hcat_inj : Set.InjOn cat (M : Set (Sym2 (LayeredV r))) := by
      intro e₁ he₁ e₂ he₂ hcat
      have he₁M : e₁ ∈ M := he₁
      have he₂M : e₂ ∈ M := he₂
      have hs₁ := (hM.2 e₁ he₁M).choose_spec
      have hs₂ := (hM.2 e₂ he₂M).choose_spec
      set u₁ := (hM.2 e₁ he₁M).choose
      set v₁ := hs₁.2.choose
      set u₂ := (hM.2 e₂ he₂M).choose
      set v₂ := hs₂.2.choose
      have hu₁ : u₁ ∈ prefixSet π m := hs₁.1
      have hv₁ : v₁ ∉ prefixSet π m := hs₁.2.choose_spec.1
      have he₁_eq : e₁ = s(u₁, v₁) := hs₁.2.choose_spec.2
      have hu₂ : u₂ ∈ prefixSet π m := hs₂.1
      have hv₂ : v₂ ∉ prefixSet π m := hs₂.2.choose_spec.1
      have he₂_eq : e₂ = s(u₂, v₂) := hs₂.2.choose_spec.2
      have hcases : ∀ (u v : LayeredV r), s(u, v) ∈ M →
          u ∈ prefixSet π m → v ∉ prefixSet π m →
          (u.1.val = q ∧ v.1.val = q + 1) ∨
          (u.1.val + 1 = q ∧ v.1.val = q) ∨
          (u.1.val = q ∧ v.1.val = q) := by
        intro u v huv hu hv
        have huq := hlayer_bound u hu
        have hvq := hlayer_out v hv
        have hadj : (layeredGraph r).Adj u v := hM.1.1 s(u, v) huv
        rcases hadj with ⟨h | h, _, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
        · omega
        · omega
        · have := congrArg Fin.val heq; omega
        · have := congrArg Fin.val heq; omega
      have hc₁ : cat e₁ = catOf u₁ v₁ := by
        simp only [cat, he₁M, ↓reduceDIte]
        rfl
      have hc₂ : cat e₂ = catOf u₂ v₂ := by
        simp only [cat, he₂M, ↓reduceDIte]
        rfl
      have hval0 : ∀ u v : LayeredV r, u.1.val = q ∧ v.1.val = q + 1 → catOf u v = 0 := by
        intro u v h; simp [catOf, h]
      have hval1 : ∀ u v : LayeredV r, u.1.val + 1 = q ∧ v.1.val = q → catOf u v = 1 := by
        intro u v h
        simp [catOf, h]
      have hval2 : ∀ u v : LayeredV r, u.1.val = q ∧ v.1.val = q → catOf u v = 2 := by
        intro u v h
        have hne0 : ¬ (u.1.val = q ∧ v.1.val = q + 1) := by omega
        have hne1 : ¬ (u.1.val + 1 = q ∧ v.1.val = q) := by omega
        simp [catOf, hne0, hne1]
      rw [hc₁, hc₂] at hcat
      rw [he₁_eq] at he₁M ⊢
      rw [he₂_eq] at he₂M ⊢
      rcases hcases u₁ v₁ he₁M hu₁ hv₁ with h1 | h1 | h1 <;>
        rcases hcases u₂ v₂ he₂M hu₂ hv₂ with h2 | h2 | h2
      · exact hinter_unique q he₁M he₂M h1 h2
      · rw [hval0 _ _ h1, hval1 _ _ h2] at hcat; cases hcat
      · rw [hval0 _ _ h1, hval2 _ _ h2] at hcat; cases hcat
      · rw [hval1 _ _ h1, hval0 _ _ h2] at hcat; cases hcat
      · exact hinter_unique (q - 1) he₁M he₂M (by omega) (by omega)
      · rw [hval1 _ _ h1, hval2 _ _ h2] at hcat; cases hcat
      · rw [hval2 _ _ h1, hval0 _ _ h2] at hcat; cases hcat
      · rw [hval2 _ _ h1, hval1 _ _ h2] at hcat; cases hcat
      · exact hintra_unique he₁M he₂M hu₁ hv₁ hu₂ hv₂ h1.1 h1.2 h2.1 h2.2
    calc
      M.card = (M.image cat).card := (Finset.card_image_of_injOn hcat_inj).symm
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
      _ = 3 := by simp

/-- **Claim 28**: If a vertex subset `U ⊆ V(X_r)` (`r ≥ 2`) both intersects and misses every
paper-odd layer `L_{2t}`, then `X_r^U` has an induced `(U, V \ U)`-matching of size `r`. -/
theorem claim28_odd_layers_cut {r : ℕ} (hr : 2 ≤ r) (U : Finset (LayeredV r))
    (hcut : ∀ t : Fin r,
      (∃ j k : Fin r, (⟨2 * t.val, by omega⟩, j, k) ∈ U) ∧
      (∃ j k : Fin r, (⟨2 * t.val, by omega⟩, j, k) ∉ U)) :
    r ≤ maxCutInducedMatching (upperSubgraph (layeredGraph r) U) U := by
  classical
  -- Each paper-odd layer is a complete `r`-partite graph (`r ≥ 2`), hence connected!
  have hedge : ∀ t : Fin r, ∃ u v : LayeredV r,
      u.1 = ⟨2 * t.val, by omega⟩ ∧ v.1 = ⟨2 * t.val, by omega⟩ ∧
      (layeredGraph r).Adj u v ∧ u ∈ U ∧ v ∉ U := by
    intro t
    obtain ⟨⟨j₁, k₁, hin⟩, ⟨j₂, k₂, hout⟩⟩ := hcut t
    let i : Fin (2 * r) := ⟨2 * t.val, by omega⟩
    by_cases hsub : j₁ = j₂
    · -- Pick another sublayer `j₃ ≠ j₁`; vertex `(i, j₃, k₁)` is adjacent to both!
      have hex : ∃ j₃ : Fin r, j₃ ≠ j₁ := by
        by_cases h0 : j₁.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      obtain ⟨j₃, hj₃⟩ := hex
      by_cases h3 : (i, j₃, k₁) ∈ U
      · exact ⟨(i, j₃, k₁), (i, j₂, k₂), rfl, rfl,
          Or.inr (Or.inl ⟨rfl, by simp [i], hsub ▸ hj₃⟩), h3, hout⟩
      · exact ⟨(i, j₁, k₁), (i, j₃, k₁), rfl, rfl,
          Or.inr (Or.inl ⟨rfl, by simp [i], hj₃.symm⟩), hin, h3⟩
    · exact ⟨(i, j₁, k₁), (i, j₂, k₂), rfl, rfl,
        Or.inr (Or.inl ⟨rfl, by simp [i], hsub⟩), hin, hout⟩
  let uOf : Fin r → LayeredV r := fun t => (hedge t).choose
  let vOf : Fin r → LayeredV r := fun t => (hedge t).choose_spec.choose
  have hspec : ∀ t : Fin r,
      (uOf t).1 = ⟨2 * t.val, by omega⟩ ∧ (vOf t).1 = ⟨2 * t.val, by omega⟩ ∧
      (layeredGraph r).Adj (uOf t) (vOf t) ∧ uOf t ∈ U ∧ vOf t ∉ U :=
    fun t => (hedge t).choose_spec.choose_spec
  let edgeOf : Fin r → Sym2 (LayeredV r) := fun t => s(uOf t, vOf t)
  let M : Finset (Sym2 (LayeredV r)) := Finset.univ.image edgeOf
  have hinj : Function.Injective edgeOf := by
    intro t₁ t₂ heq
    have hmem : uOf t₁ ∈ s(uOf t₂, vOf t₂) := by
      have h0 : uOf t₁ ∈ edgeOf t₁ := by simp [edgeOf]
      rw [heq] at h0
      exact h0
    have h1 : (uOf t₁).1.val = 2 * t₁.val := congrArg Fin.val (hspec t₁).1
    rcases Sym2.mem_iff.mp hmem with h | h
    · have h2 : (uOf t₂).1.val = 2 * t₂.val := congrArg Fin.val (hspec t₂).1
      exact Fin.ext (by have := congrArg (fun x : LayeredV r => x.1.val) h; omega)
    · have h2 : (vOf t₂).1.val = 2 * t₂.val := congrArg Fin.val (hspec t₂).2.1
      exact Fin.ext (by have := congrArg (fun x : LayeredV r => x.1.val) h; omega)
  have hM_card : M.card = r := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hM : IsCutInducedMatching (upperSubgraph (layeredGraph r) U) U M := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨(hspec t).2.2.1, Or.inl (hspec t).2.2.2.1⟩
    · intro e₁ he₁ e₂ he₂ hne x hx y hy
      obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp he₂
      have ht_ne : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
      have hx1 : x.1.val = 2 * t₁.val := by
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact congrArg Fin.val (hspec t₁).1
        · exact congrArg Fin.val (hspec t₁).2.1
      have hy1 : y.1.val = 2 * t₂.val := by
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact congrArg Fin.val (hspec t₂).1
        · exact congrArg Fin.val (hspec t₂).2.1
      have hxy : x ≠ y := fun h => ht_ne (Fin.ext (by
        have := congrArg (fun z : LayeredV r => z.1.val) h; omega))
      refine ⟨hxy, fun hadj => ?_⟩
      rcases hadj.1 with ⟨h | h, _, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
      · omega
      · omega
      · exact ht_ne (Fin.ext (by have := congrArg Fin.val heq; omega))
      · exact ht_ne (Fin.ext (by have := congrArg Fin.val heq; omega))
    · intro e he
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨uOf t, (hspec t).2.2.2.1, vOf t, (hspec t).2.2.2.2, rfl⟩
  calc
    r = M.card := hM_card.symm
    _ ≤ maxCutInducedMatching (upperSubgraph (layeredGraph r) U) U :=
      le_maxCutInducedMatching_of_matching hM

/-- **Claim 29**: If for every sublayer `j : Fin r`, there is an inter-layer edge in sublayer `j`
whose paper-even endpoint (`i % 2 = 1`) lies in `U` and whose paper-odd endpoint (`i % 2 = 0`)
lies outside `U`, then those `r` edges form an induced `(U, V \ U)`-matching of `X_r^U`. -/
theorem claim29_even_to_odd_interlayer {r : ℕ} (U : Finset (LayeredV r))
    (hsub : ∀ j : Fin r, ∃ (i₁ i₂ : Fin (2 * r)) (k : Fin r),
      (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val) ∧
      i₁.val % 2 = 1 ∧ i₂.val % 2 = 0 ∧
      (i₁, j, k) ∈ U ∧ (i₂, j, k) ∉ U) :
    r ≤ maxCutInducedMatching (upperSubgraph (layeredGraph r) U) U := by
  classical
  let uOf : Fin r → LayeredV r := fun j =>
    ((hsub j).choose, j, (hsub j).choose_spec.choose_spec.choose)
  let vOf : Fin r → LayeredV r := fun j =>
    ((hsub j).choose_spec.choose, j, (hsub j).choose_spec.choose_spec.choose)
  have hspec : ∀ j : Fin r,
      ((uOf j).1.val + 1 = (vOf j).1.val ∨ (vOf j).1.val + 1 = (uOf j).1.val) ∧
      (uOf j).1.val % 2 = 1 ∧ (vOf j).1.val % 2 = 0 ∧
      uOf j ∈ U ∧ vOf j ∉ U :=
    fun j => (hsub j).choose_spec.choose_spec.choose_spec
  let edgeOf : Fin r → Sym2 (LayeredV r) := fun j => s(uOf j, vOf j)
  let M : Finset (Sym2 (LayeredV r)) := Finset.univ.image edgeOf
  have hinj : Function.Injective edgeOf := by
    intro j₁ j₂ heq
    have hmem : uOf j₁ ∈ s(uOf j₂, vOf j₂) := by
      have h0 : uOf j₁ ∈ edgeOf j₁ := by simp [edgeOf]
      rw [heq] at h0
      exact h0
    rcases Sym2.mem_iff.mp hmem with h | h <;> exact congrArg (fun z : LayeredV r => z.2.1) h
  have hM_card : M.card = r := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hM : IsCutInducedMatching (upperSubgraph (layeredGraph r) U) U M := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨Or.inl ⟨(hspec j).1, rfl, rfl⟩, Or.inl (hspec j).2.2.2.1⟩
    · intro e₁ he₁ e₂ he₂ hne x hx y hy
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp he₂
      have hj_ne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      have hx2 : x.2.1 = j₁ := by
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rfl
      have hy2 : y.2.1 = j₂ := by
        rcases Sym2.mem_iff.mp hy with rfl | rfl <;> rfl
      have hxy : x ≠ y := fun h => hj_ne (hx2.symm.trans (congrArg (fun z => z.2.1) h |>.trans hy2))
      refine ⟨hxy, fun hadj => ?_⟩
      -- Different sublayers `j₁ ≠ j₂`: only possible edge in `X_r` is inside a paper-odd layer!
      -- But both endpoints in a paper-odd layer are `vOf j₁, vOf j₂ ∉ U`, forbidden in `X_r^U`!
      rcases hadj.1 with ⟨_, hs, _⟩ | ⟨heq, hp, _⟩ | ⟨_, _, hs, _⟩
      · exact hj_ne (hx2.symm.trans (hs.trans hy2))
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · have := (hspec j₁).2.1; omega
        · rcases Sym2.mem_iff.mp hy with rfl | rfl
          · have := (hspec j₂).2.1
            have := congrArg Fin.val heq
            omega
          · exact upperSubgraph_compl_indep (layeredGraph r) U _ _
              (hspec j₁).2.2.2.2 (hspec j₂).2.2.2.2 hadj
      · exact hj_ne (hx2.symm.trans (hs.trans hy2))
    · intro e he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨uOf j, (hspec j).2.2.2.1, vOf j, (hspec j).2.2.2.2, rfl⟩
  calc
    r = M.card := hM_card.symm
    _ ≤ maxCutInducedMatching (upperSubgraph (layeredGraph r) U) U :=
      le_maxCutInducedMatching_of_matching hM

/-- **Lemma 27**: For every `r ≥ 2`, `lu(X_r) ≥ r`. -/
theorem luMimWidth_layeredGraph_ge (r : ℕ) (hr : 2 ≤ r) :
    r ≤ luMimWidth (layeredGraph r) := by
  classical
  refine le_luMimWidth_of_forall_perm fun π => ?_
  -- Let `k0` be the shortest prefix containing all vertices of some paper-odd layer `2 * t₀`.
  let hasFullOdd (m : ℕ) : Prop :=
    ∃ t : Fin r, ∀ j k : Fin r, (⟨2 * t.val, by omega⟩, j, k) ∈ prefixSet π m
  have hfull_n : hasFullOdd (Fintype.card (LayeredV r)) :=
    ⟨⟨0, by omega⟩, fun j k => by rw [prefixSet_card]; exact Finset.mem_univ _⟩
  let k0 := Nat.find (⟨Fintype.card (LayeredV r), hfull_n⟩ : ∃ m, hasFullOdd m)
  have hk0_spec : hasFullOdd k0 := Nat.find_spec _
  have hk0_le : k0 ≤ Fintype.card (LayeredV r) := Nat.find_min' _ hfull_n
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hk00 : k0 = 0 := by omega
    rw [hk00] at hk0_spec
    obtain ⟨t, ht⟩ := hk0_spec
    have := ht ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [prefixSet_zero] at this
    exact Finset.notMem_empty _ this
  let U0 := prefixSet π k0
  -- Check whether some paper-odd layer is completely disjoint from `U0`.
  by_cases hempty : ∃ t₁ : Fin r, ∀ j k : Fin r, (⟨2 * t₁.val, by omega⟩, j, k) ∉ U0
  · -- Check whether Claim 29 applies to `U0`.
    by_cases h29 : ∀ j : Fin r, ∃ (i₁ i₂ : Fin (2 * r)) (k : Fin r),
        (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val) ∧
        i₁.val % 2 = 1 ∧ i₂.val % 2 = 0 ∧
        (i₁, j, k) ∈ U0 ∧ (i₂, j, k) ∉ U0
    · exact (claim29_even_to_odd_interlayer U0 h29).trans
        (permWidth_le_iff.mp (le_refl _) k0 hk0_le)
    · -- Pick sublayer `s` with no paper-even-in-`U0` to paper-odd-outside-`U0` edge.
      push Not at h29
      obtain ⟨s, hs⟩ := h29
      obtain ⟨t₀, ht₀⟩ := hk0_spec
      obtain ⟨t₁, ht₁⟩ := hempty
      -- For each `k : Fin r`, find a crossing inter-layer edge in sublayer `s` with number `k`.
      have hpath : ∀ k : Fin r, ∃ i₁ i₂ : Fin (2 * r),
          (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val) ∧
          (i₁, s, k) ∈ U0 ∧ (i₂, s, k) ∉ U0 := fun k =>
        exists_adj_transition (fun i : Fin (2 * r) => (i, s, k) ∈ U0)
          (ht₀ s k) (ht₁ s k)
      let iIn : Fin r → Fin (2 * r) := fun k => (hpath k).choose
      let iOut : Fin r → Fin (2 * r) := fun k => (hpath k).choose_spec.choose
      have hps : ∀ k : Fin r,
          ((iIn k).val + 1 = (iOut k).val ∨ (iOut k).val + 1 = (iIn k).val) ∧
          (iIn k, s, k) ∈ U0 ∧ (iOut k, s, k) ∉ U0 :=
        fun k => (hpath k).choose_spec.choose_spec
      -- By choice of `s`, `iIn k` is paper-odd (`% 2 = 0`) and `iOut k` is paper-even (`% 2 = 1`).
      have hpar : ∀ k : Fin r, (iIn k).val % 2 = 0 ∧ (iOut k).val % 2 = 1 := by
        intro k
        have hstep := (hps k).1
        by_cases h0 : (iIn k).val % 2 = 0
        · exact ⟨h0, by rcases hstep with h | h <;> omega⟩
        · exfalso
          exact (hps k).2.2
            (hs (iIn k) (iOut k) k hstep (by omega) (by rcases hstep with h | h <;> omega)
              (hps k).2.1)
      let edgeOf : Fin r → Sym2 (LayeredV r) := fun k => s((iIn k, s, k), (iOut k, s, k))
      let M : Finset (Sym2 (LayeredV r)) := Finset.univ.image edgeOf
      have hinj : Function.Injective edgeOf := by
        intro k₁ k₂ heq
        have hmem : (iIn k₁, s, k₁) ∈ s((iIn k₂, s, k₂), (iOut k₂, s, k₂)) := by
          have h0 : (iIn k₁, s, k₁) ∈ edgeOf k₁ := by simp [edgeOf]
          rw [heq] at h0
          exact h0
        rcases Sym2.mem_iff.mp hmem with h | h <;> exact congrArg (fun z : LayeredV r => z.2.2) h
      have hM_card : M.card = r := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hM : IsCutInducedMatching (upperSubgraph (layeredGraph r) U0) U0 M := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro e he
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
          exact ⟨Or.inl ⟨(hps k).1, rfl, rfl⟩, Or.inl (hps k).2.1⟩
        · intro e₁ he₁ e₂ he₂ hne x hx y hy
          obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp he₁
          obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp he₂
          have hk_ne : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
          have hx3 : x.2.2 = k₁ := by
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rfl
          have hy3 : y.2.2 = k₂ := by
            rcases Sym2.mem_iff.mp hy with rfl | rfl <;> rfl
          have hxy : x ≠ y := fun h =>
            hk_ne (hx3.symm.trans (congrArg (fun z => z.2.2) h |>.trans hy3))
          refine ⟨hxy, fun hadj => ?_⟩
          rcases hadj.1 with ⟨_, _, hk_eq⟩ | ⟨_, _, hsub_ne⟩ | ⟨heq, hp, _, _⟩
          · exact hk_ne (hx3.symm.trans (hk_eq.trans hy3))
          · -- Both endpoints are in sublayer `s`!
            have hxs : x.2.1 = s := by
              rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rfl
            have hys : y.2.1 = s := by
              rcases Sym2.mem_iff.mp hy with rfl | rfl <;> rfl
            exact hsub_ne (hxs.trans hys.symm)
          · -- Paper-even layer (`% 2 = 1`) puts both endpoints outside `U0`.
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · have := (hpar k₁).1; dsimp at hp; omega
            · rcases Sym2.mem_iff.mp hy with rfl | rfl
              · have := (hpar k₂).1
                have := congrArg Fin.val heq
                dsimp at hp this
                omega
              · exact upperSubgraph_compl_indep (layeredGraph r) U0 _ _
                  (hps k₁).2.2 (hps k₂).2.2 hadj
        · intro e he
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
          exact ⟨(iIn k, s, k), (hps k).2.1, (iOut k, s, k), (hps k).2.2, rfl⟩
      calc
        r = M.card := hM_card.symm
        _ ≤ maxCutInducedMatching (upperSubgraph (layeredGraph r) U0) U0 :=
          le_maxCutInducedMatching_of_matching hM
        _ ≤ permWidth (upperSubgraph (layeredGraph r)) π :=
          permWidth_le_iff.mp (le_refl _) k0 hk0_le
  · -- Every paper-odd layer intersects `U0`; apply Claim 28 to `U1 = prefixSet π (k0 - 1)`.
    push Not at hempty
    let k1 := k0 - 1
    have hk1_le : k1 ≤ Fintype.card (LayeredV r) := by omega
    let U1 := prefixSet π k1
    have hnotFull : ¬ hasFullOdd k1 := Nat.find_min _ (by omega : k1 < k0)
    let lastV : LayeredV r := π ⟨k1, by omega⟩
    have hdiff : ∀ x : LayeredV r, x ∈ U0 ↔ x ∈ U1 ∨ x = lastV := by
      intro x
      simp only [U0, U1, mem_prefixSet, lastV]
      have hk0_eq : k0 = k1 + 1 := by omega
      rw [hk0_eq, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq]
      constructor
      · rintro (hlt | heq)
        · exact Or.inl hlt
        · right
          rw [← π.apply_symm_apply x]
          congr 1
          exact Fin.ext heq
      · rintro (hlt | rfl)
        · exact Or.inl hlt
        · exact Or.inr (by simp)
    obtain ⟨t₀, ht₀⟩ := hk0_spec
    have hlast_layer : lastV.1 = ⟨2 * t₀.val, by omega⟩ := by
      by_contra hne
      apply hnotFull
      refine ⟨t₀, fun j k => ?_⟩
      rcases (hdiff _).mp (ht₀ j k) with h | heq
      · exact h
      · exact absurd (congrArg Prod.fst heq).symm hne
    have hcut : ∀ t : Fin r,
        (∃ j k : Fin r, (⟨2 * t.val, by omega⟩, j, k) ∈ U1) ∧
        (∃ j k : Fin r, (⟨2 * t.val, by omega⟩, j, k) ∉ U1) := by
      intro t
      constructor
      · by_cases ht : t = t₀
        · subst ht
          -- Layer `t₀` has `r^2 ≥ 4 ≥ 2` vertices in `U0`, so removing `lastV` leaves one in `U1`.
          have hex : ∃ j : Fin r, j ≠ lastV.2.1 := by
            by_cases h0 : lastV.2.1.val = 0
            · exact ⟨⟨1, by omega⟩, fun h => by
                have := congrArg Fin.val h; dsimp at this; omega⟩
            · exact ⟨⟨0, by omega⟩, fun h => by
                have := congrArg Fin.val h; dsimp at this; omega⟩
          obtain ⟨j, hj⟩ := hex
          refine ⟨j, ⟨0, by omega⟩, ?_⟩
          rcases (hdiff _).mp (ht₀ j ⟨0, by omega⟩) with h | heq
          · exact h
          · exact absurd (congrArg (fun z : LayeredV r => z.2.1) heq) hj
        · obtain ⟨j, k, hjk⟩ := hempty t
          refine ⟨j, k, ?_⟩
          rcases (hdiff _).mp hjk with h | heq
          · exact h
          · exfalso
            have h1 : (2 * t.val) = lastV.1.val := congrArg (fun z : LayeredV r => z.1.val) heq
            have h2 : lastV.1.val = 2 * t₀.val := congrArg Fin.val hlast_layer
            exact ht (Fin.ext (by omega))
      · by_contra hall
        push Not at hall
        exact hnotFull ⟨t, hall⟩
    exact (claim28_odd_layers_cut hr U1 hcut).trans
      (permWidth_le_iff.mp (le_refl _) k1 hk1_le)

private theorem four_mul_sq_lt_two_pow : ∀ m : ℕ, 10 ≤ m → 4 * m ^ 2 < 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (show 10 ≤ m + 1 from hm) with h10 | hgt
    · have hm9 : m = 9 := by omega
      subst hm9
      decide
    · have hih := ih (by omega)
      have hsq : 4 * (m + 1) ^ 2 ≤ 2 * (4 * m ^ 2) := by nlinarith
      calc
        4 * (m + 1) ^ 2 ≤ 2 * (4 * m ^ 2) := hsq
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left hih (by omega)
        _ = 2 ^ (m + 1) := by rw [pow_succ']

private theorem exists_pow_lt_two_pow (c : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧ (2 * r ^ 3) ^ c < 2 ^ r := by
  let k := c + 10
  refine ⟨2 ^ k, ?_, ?_⟩
  · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  · have hbase : 2 * (2 ^ k) ^ 3 = 2 ^ (3 * k + 1) := by
      rw [← pow_mul, Nat.mul_comm k 3, ← pow_succ']
    rw [hbase, ← pow_mul]
    refine Nat.pow_lt_pow_right (by omega) ?_
    have hk : k = c + 10 := rfl
    have h1 : (3 * k + 1) * c < 4 * k ^ 2 := by nlinarith
    exact h1.trans (four_mul_sq_lt_two_pow k (by omega))

/-- **Theorem 30**: There is no function `f : ℕ → ℕ` such that for every finite graph `G` with
`n = |V(G)|`, `obddSize (φ(G)) ≤ n ^ f (lsimw(G))`. -/
theorem no_poly_obdd_bound_in_lsimWidth :
    ¬ ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      obddSize (monotoneTwoCNFFn G) ≤ (Fintype.card V) ^ f (lsimWidth G) := by
  rintro ⟨f, hf⟩
  let c := max (max (f 0) (f 1)) (max (f 2) (f 3))
  have hc : ∀ w ≤ 3, f w ≤ c := by
    intro w hw
    have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [c]
  obtain ⟨r, hr, hlt⟩ := exists_pow_lt_two_pow c
  have h1 : 2 ^ r ≤ obddSize (monotoneTwoCNFFn (layeredGraph r)) :=
    (Nat.pow_le_pow_right (by omega) (luMimWidth_layeredGraph_ge r hr)).trans
      (two_pow_luMimWidth_le_obddSize (layeredGraph r))
  have h2 := hf (LayeredV r) (layeredGraph r)
  have hcard : Fintype.card (LayeredV r) = 2 * r ^ 3 := by
    simp only [LayeredV, Fintype.card_prod, Fintype.card_fin]
    ring
  have hlsim : lsimWidth (layeredGraph r) ≤ 3 :=
    lsimWidth_layeredGraph_le_three r (by omega)
  have hpow : (Fintype.card (LayeredV r)) ^ f (lsimWidth (layeredGraph r)) ≤ (2 * r ^ 3) ^ c := by
    rw [hcard]
    exact Nat.pow_le_pow_right (by positivity) (hc _ hlsim)
  omega

end Definition25ToTheorem30

end Papers.lipics_ipec_2021_25

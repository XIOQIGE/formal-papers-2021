module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Ovenhouse, "$q$-Rationals and
   Finite Schubert Varieties", arXiv:2111.07912, https://arxiv.org/abs/2111.07912, DOI:
   https://doi.org/10.5802/crmath.446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07912.GaussianGenerating
public import Papers.arxiv_2111_07912.SnakeGraph
public import Papers.arxiv_2111_07912.SnakeSkewShape
public import TauCeti.Combinatorics.Young.Diagram

import Mathlib.Tactic.Linarith

/-!
# Snake Graphs as Intervals in Young's Lattice

This module formalizes Proposition 2.2.3 (`qrats.tex` lines 868–878) of Nicholas Ovenhouse,
*"$q$-Rationals and Finite Schubert Varieties"* (`arXiv:2111.07912`,
`qrats.tex`), establishing the order isomorphism
$P(G) \simeq [\mu(G), \lambda(G)]$ between lattice paths on a snake graph $G$ and the interval in
Young's lattice from $\mu(G)$ to $\lambda(G)$, together with the rank-generating formula
$\mathcal{R}(q) = q^{-|\mu|} \sum_{\mu \le \nu \le \lambda} q^{|\nu|}$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_07912.snakePathOrderIsoYoungIcc`,
  `Papers.arxiv_2111_07912.ratSnakePathOrderIsoYoungIcc`: order isomorphisms
  $P(G) \simeq [\mu(G), \lambda(G)]$ and $P(r/s) \simeq [\mu(r/s), \lambda(r/s)]$ in Young's
  lattice.
- `Papers.arxiv_2111_07912.card_apply_snakePathOrderIsoYoungIcc`: rank shift identity
  $|\nu| = |\mu(G)| + |p|$.
- `Papers.arxiv_2111_07912.SnakeGraph.youngIntervalFinset`,
  `Papers.arxiv_2111_07912.ratYoungIntervalFinset`: finite Young-lattice intervals
  $[\mu(G), \lambda(G)]$ and $[\mu(x), \lambda(x)]$ as `Finset YoungDiagram`.
- `Papers.arxiv_2111_07912.X_pow_mul_numPoly_eq_sum_youngInterval`,
  `Papers.arxiv_2111_07912.X_pow_mul_qRationalNum_eq_sum_youngInterval`,
  `Papers.arxiv_2111_07912.qRationalNum_eq_div_sum_youngInterval`,
  `Papers.arxiv_2111_07912.coeff_qRationalNum_eq_card_youngInterval`: polynomial,
  rational-function, and coefficient forms of Proposition 2.2.3.

## Source correspondence

- `qrats.tex`, Subsection 2.2 (lines 868–878):
  - `\label{prop:youngs_lattice_gen_fn}` (Proposition 2.2.3):
    `snakePathOrderIsoYoungIcc`, `ratSnakePathOrderIsoYoungIcc`,
    `card_apply_snakePathOrderIsoYoungIcc`, `SnakeGraph.youngIntervalFinset`,
    `ratYoungIntervalFinset`, `X_pow_mul_numPoly_eq_sum_youngInterval`,
    `X_pow_mul_qRationalNum_eq_sum_youngInterval`, `qRationalNum_eq_div_sum_youngInterval`,
    `coeff_qRationalNum_eq_card_youngInterval`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_07912

open scoped Polynomial

/-! ### Boundary-path geometry of `boxDiagramEquivGridPath` -/

private def boxUIdx {n k : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))
    (i : Fin k) : Fin n :=
  Fin.rev ((lam.pivotEmb i).cast (Nat.add_sub_of_le hk))

private lemma steps_boxUIdx {n k : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))
    (i : Fin k) : (boxDiagramEquivGridPath hk lam).steps (boxUIdx hk lam i) = Step.U := by
  rw [steps_boxDiagramEquivGridPath_apply]
  have hmem : ((Fin.rev (boxUIdx hk lam i)).cast (Nat.add_sub_of_le hk).symm) ∈ lam.pivotFinset :=
    YoungDiagram.BoxDiagram.mem_pivotFinset_iff.mpr ⟨i, by simp [boxUIdx]⟩
  simp [hmem]

private lemma pos_boxUIdx {n k : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))
    (i : Fin k) :
    (boxDiagramEquivGridPath hk lam).pos (boxUIdx hk lam i).castSucc =
      (lam.1.rowLen i.val, k - 1 - i.val) := by
  set p := boxDiagramEquivGridPath hk lam
  let f : Fin k → Fin n := boxUIdx hk lam
  have hinj : Function.Injective f := fun a b hab ↦ by
    dsimp [f, boxUIdx] at hab
    have h' : (lam.pivotEmb a).cast (Nat.add_sub_of_le hk) =
        (lam.pivotEmb b).cast (Nat.add_sub_of_le hk) := Fin.rev_inj.mp hab
    exact lam.pivotEmb.injective <| Fin.ext (congrArg (Fin.val : Fin n → ℕ) h')
  have hfilt : (Finset.univ.filter fun m : Fin n ↦
      m.val < (f i).val ∧ p.steps m = Step.U) = (Finset.Ioi i).image f := by
    ext m
    rw [Finset.mem_filter_univ, Finset.mem_image]
    refine ⟨fun ⟨hlt, hmU⟩ ↦ ?_, fun ⟨r, hr, hm⟩ ↦ ?_⟩
    · by_cases hmem : (Fin.rev m).cast (Nat.add_sub_of_le hk).symm ∈ lam.pivotFinset
      · obtain ⟨r, hr_eq⟩ := YoungDiagram.BoxDiagram.mem_pivotFinset_iff.mp hmem
        have hmr : f r = m := by simp [f, boxUIdx, hr_eq]
        have hlt' : Fin.rev ((lam.pivotEmb r).cast (Nat.add_sub_of_le hk)) <
            Fin.rev ((lam.pivotEmb i).cast (Nat.add_sub_of_le hk)) := by
          change f r < f i; exact hmr ▸ Fin.lt_def.mpr hlt
        have hlt'' : lam.pivotEmb i < lam.pivotEmb r :=
          Fin.lt_def.mpr (Fin.lt_def.mp ((@Fin.rev_lt_rev n _ _).mp hlt'))
        exact ⟨r, Finset.mem_Ioi.mpr (lam.pivotEmb.lt_iff_lt.mp hlt''), hmr⟩
      · rw [steps_boxDiagramEquivGridPath_apply] at hmU
        simp only [hmem, ↓reduceIte] at hmU
        exact Step.noConfusion hmU
    · subst hm
      exact ⟨Fin.lt_def.mp (Fin.rev_lt_rev.mpr
        (Fin.lt_def.mpr (lam.pivotEmb.lt_iff_lt.mpr (Finset.mem_Ioi.mp hr)))),
        steps_boxUIdx hk lam r⟩
  have hy : (p.pos (boxUIdx hk lam i).castSucc).2 = k - 1 - i.val := by
    rw [GridPath.pos_def, Fin.val_castSucc]; dsimp only
    change (Finset.univ.filter fun m : Fin n ↦ m.val < (f i).val ∧ p.steps m = Step.U).card = _
    rw [hfilt, Finset.card_image_of_injective _ hinj, Fin.card_Ioi]
  have hsum := p.fst_pos_add_snd_pos (boxUIdx hk lam i).castSucc
  have hval : (boxUIdx hk lam i).val = (k - 1 - i.val) + lam.1.rowLen i.val := by
    simp only [boxUIdx, Fin.val_rev, Fin.val_cast, YoungDiagram.BoxDiagram.coe_pivotEmb_apply]
    have := i.isLt; have := lam.rowLen_le i.val; omega
  rw [Fin.val_castSucc, hval, hy] at hsum
  exact Prod.ext (by omega) hy

private lemma coord_lt_of_step {n k : ℕ} (p : GridPath n k) {a b : Fin n} (hab : a < b) :
    ((p.pos a.castSucc).1 ≤ (p.pos b.castSucc).1 ∧
      (p.steps a = Step.R → (p.pos a.castSucc).1 < (p.pos b.castSucc).1)) ∧
    ((p.pos a.castSucc).2 ≤ (p.pos b.castSucc).2 ∧
      (p.steps a = Step.U → (p.pos a.castSucc).2 < (p.pos b.castSucc).2)) := by
  have hle : ∀ s : Step,
      (Finset.univ.filter fun m : Fin n ↦ m.val < a.val ∧ p.steps m = s).card ≤
        (Finset.univ.filter fun m : Fin n ↦ m.val < b.val ∧ p.steps m = s).card := fun s ↦
    Finset.card_le_card fun m hm ↦ by
      rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨hm.1.trans hab, hm.2⟩
  have hlt : ∀ s : Step, p.steps a = s →
      (Finset.univ.filter fun m : Fin n ↦ m.val < a.val ∧ p.steps m = s).card <
        (Finset.univ.filter fun m : Fin n ↦ m.val < b.val ∧ p.steps m = s).card := fun s ha ↦
    Finset.card_lt_card
      ⟨fun m hm ↦ by rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨hm.1.trans hab, hm.2⟩,
       fun hsub ↦ lt_irrefl a.val
         (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab, ha⟩))).2.1⟩
  rw [GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_castSucc]
  exact ⟨⟨hle Step.R, hlt Step.R⟩, ⟨hle Step.U, hlt Step.U⟩⟩

private lemma mem_boxesAbove_boxDiagramEquivGridPath_iff {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (x y : ℕ) :
    (x, y) ∈ (boxDiagramEquivGridPath hk lam).boxesAbove ↔
      x < n - k ∧ y < k ∧ (k - 1 - y, x) ∈ lam.1 := by
  set p := boxDiagramEquivGridPath hk lam
  rw [p.mem_boxesAbove_iff]
  constructor
  · rintro ⟨hyk, s, hsR, hx_eq, hsy⟩
    let i : Fin k := ⟨k - 1 - y, by omega⟩
    let u := boxUIdx hk lam i
    have hpos_u := pos_boxUIdx hk lam i
    have hy_eq : k - 1 - i.val = y := by dsimp [i]; omega
    rw [hy_eq] at hpos_u
    have hsu : s < u := by
      by_contra hnot
      have hne : s ≠ u := fun h ↦ by
        have hU : p.steps u = Step.U := steps_boxUIdx hk lam i
        rw [← h, hsR] at hU; exact Step.noConfusion hU
      have hlt_y := (coord_lt_of_step p (lt_of_le_of_ne (not_lt.mp hnot) hne.symm)).2.2
        (steps_boxUIdx hk lam i)
      rw [hpos_u] at hlt_y; omega
    have hx_lt := (coord_lt_of_step p hsu).1.2 hsR
    rw [hx_eq, hpos_u] at hx_lt
    exact ⟨hx_lt.trans_le (lam.rowLen_le _), hyk, YoungDiagram.mem_iff_lt_rowLen.mpr hx_lt⟩
  · rintro ⟨_, hyk, hmem⟩
    let i : Fin k := ⟨k - 1 - y, by omega⟩
    let u := boxUIdx hk lam i
    have hpos_u := pos_boxUIdx hk lam i
    have hy_eq : k - 1 - i.val = y := by dsimp [i]; omega
    rw [hy_eq] at hpos_u
    have hx_lt : x < lam.1.rowLen i.val := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    let S : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦
      m.val < u.val ∧ p.steps m = Step.R
    have hcard : S.card = lam.1.rowLen i.val := by
      have hfst := congrArg Prod.fst hpos_u
      rw [GridPath.pos_def, Fin.val_castSucc] at hfst; exact hfst
    let s := (S.orderEmbOfFin hcard) ⟨x, hx_lt⟩
    have hs_mem := Finset.orderEmbOfFin_mem S hcard ⟨x, hx_lt⟩
    rw [Finset.mem_filter_univ] at hs_mem
    have hxs : (p.pos s.castSucc).1 = x := by
      have hsub : (Finset.univ.filter fun m : Fin n ↦ m.val < s.val ∧ p.steps m = Step.R) =
          (Finset.Iio (⟨x, hx_lt⟩ : Fin (lam.1.rowLen i.val))).image (S.orderEmbOfFin hcard) := by
        ext m; rw [Finset.mem_filter_univ, Finset.mem_image]
        refine ⟨fun ⟨hm_lt, hmR⟩ ↦ ?_, fun ⟨r, hr, hm⟩ ↦ ?_⟩
        · have hmS : m ∈ Finset.univ.image (S.orderEmbOfFin hcard) := by
            rw [Finset.image_orderEmbOfFin_univ, Finset.mem_filter_univ]
            exact ⟨hm_lt.trans hs_mem.1, hmR⟩
          obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hmS
          exact ⟨r, Finset.mem_Iio.mpr
            ((S.orderEmbOfFin hcard).lt_iff_lt.mp (Fin.lt_def.mpr hm_lt)), rfl⟩
        · subst hm
          have hmS := Finset.orderEmbOfFin_mem S hcard r
          rw [Finset.mem_filter_univ] at hmS
          exact ⟨Fin.lt_def.mp ((S.orderEmbOfFin hcard).lt_iff_lt.mpr (Finset.mem_Iio.mp hr)),
            hmS.2⟩
      rw [GridPath.pos_def, Fin.val_castSucc]; dsimp only
      rw [hsub, Finset.card_image_of_injective _ (S.orderEmbOfFin hcard).injective, Fin.card_Iio]
    have hyle : (p.pos s.castSucc).2 ≤ y := by
      have h := (coord_lt_of_step p hs_mem.1).2.1
      rwa [hpos_u] at h
    exact ⟨hyk, s, hs_mem.2, hxs, hyle⟩

private lemma rowLen_diag_of_boxDiagram {n k : ℕ} (hk : k ≤ n) (p : GridPath n k)
    {s : Fin n} (hs : p.steps s = Step.U) :
    (p.pos s.castSucc).2 < k ∧
      ((boxDiagramEquivGridPath hk).symm p).1.rowLen (k - 1 - (p.pos s.castSucc).2) =
        (p.pos s.castSucc).1 := by
  set d := (boxDiagramEquivGridPath hk).symm p
  have hp : boxDiagramEquivGridPath hk d = p := Equiv.apply_symm_apply _ p
  have hlast : (p.pos (Fin.last n)).2 = k := congrArg Prod.snd p.pos_last
  have hyk : (p.pos s.castSucc).2 < k := by
    calc (p.pos s.castSucc).2
        < (p.pos (Fin.last n)).2 := by
          rw [GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_last]
          dsimp only
          refine Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hsub ↦ ?_⟩
          · rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨m.isLt, hm.2⟩
          · exact lt_irrefl s.val (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
              ⟨Finset.mem_univ s, s.isLt, hs⟩))).2.1
      _ = k := hlast
  let i : Fin k := ⟨k - 1 - (p.pos s.castSucc).2, by omega⟩
  let u := boxUIdx hk d i
  have hy_eq : k - 1 - i.val = (p.pos s.castSucc).2 := by dsimp [i]; omega
  have hpos_u : p.pos u.castSucc = (d.1.rowLen i.val, (p.pos s.castSucc).2) := by
    rw [← hy_eq]; conv_lhs => rw [← hp]
    exact pos_boxUIdx hk d i
  have hsu : s = u := by
    rcases lt_trichotomy s u with hlt | heq | hgt
    · have h := (coord_lt_of_step p hlt).2.2 hs
      rw [hpos_u] at h; exact absurd h (lt_irrefl _)
    · exact heq
    · have hU : p.steps u = Step.U := by rw [← hp]; exact steps_boxUIdx hk d i
      have h := (coord_lt_of_step p hgt).2.2 hU
      rw [hpos_u] at h; exact absurd h (lt_irrefl _)
  refine ⟨hyk, ?_⟩
  have hfst := congrArg (fun t : Fin n ↦ (p.pos t.castSucc).1) hsu
  rw [hpos_u] at hfst
  exact hfst.symm

private lemma rowLen_bounds_of_R_step {n k : ℕ} (hk : k ≤ n) (p : GridPath n k)
    {s : Fin n} (hs : p.steps s = Step.R) :
    (0 < (p.pos s.castSucc).2 →
        ((boxDiagramEquivGridPath hk).symm p).1.rowLen
          (k - 1 - ((p.pos s.castSucc).2 - 1)) ≤ (p.pos s.castSucc).1) ∧
      ((p.pos s.castSucc).2 < k →
        (p.pos s.castSucc).1 <
          ((boxDiagramEquivGridPath hk).symm p).1.rowLen (k - 1 - (p.pos s.castSucc).2)) := by
  set d := (boxDiagramEquivGridPath hk).symm p
  have hp : boxDiagramEquivGridPath hk d = p := Equiv.apply_symm_apply _ p
  set x := (p.pos s.castSucc).1
  set y := (p.pos s.castSucc).2
  have hyk_le : y ≤ k := by
    have hlast : (p.pos (Fin.last n)).2 = k := congrArg Prod.snd p.pos_last
    calc y
        ≤ (p.pos (Fin.last n)).2 := by
          dsimp [y]
          rw [GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_last]; dsimp only
          exact Finset.card_le_card fun m hm ↦ by
            rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨m.isLt, hm.2⟩
      _ = k := hlast
  refine ⟨fun hy0 ↦ ?_, fun hyk ↦ ?_⟩
  · let i : Fin k := ⟨k - 1 - (y - 1), by omega⟩
    let u := boxUIdx hk d i
    have hy_eq : k - 1 - i.val = y - 1 := by dsimp [i]; omega
    have hpos_u : p.pos u.castSucc = (d.1.rowLen i.val, y - 1) := by
      rw [← hy_eq]; conv_lhs => rw [← hp]
      exact pos_boxUIdx hk d i
    have hus : u < s := by
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
      · have hU : p.steps s = Step.U := by rw [heq, ← hp]; exact steps_boxUIdx hk d i
        rw [hs] at hU; exact Step.noConfusion hU
      · have h := (coord_lt_of_step p hlt).2.1
        rw [hpos_u] at h; change y ≤ y - 1 at h; omega
    have hle := (coord_lt_of_step p hus).1.1
    rw [hpos_u] at hle; exact hle
  · let i : Fin k := ⟨k - 1 - y, by omega⟩
    let u := boxUIdx hk d i
    have hy_eq : k - 1 - i.val = y := by dsimp [i]; omega
    have hpos_u : p.pos u.castSucc = (d.1.rowLen i.val, y) := by
      rw [← hy_eq]; conv_lhs => rw [← hp]
      exact pos_boxUIdx hk d i
    have hsu : s < u := by
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
      · have hU : p.steps s = Step.U := by rw [← heq, ← hp]; exact steps_boxUIdx hk d i
        rw [hs] at hU; exact Step.noConfusion hU
      · have hU : p.steps u = Step.U := by rw [← hp]; exact steps_boxUIdx hk d i
        have h := (coord_lt_of_step p hlt).2.2 hU
        rw [hpos_u] at h; exact lt_irrefl y h
    have hlt := (coord_lt_of_step p hsu).1.2 hs
    rw [hpos_u] at hlt; exact hlt

private lemma isValidGridPath_iff_mem_Icc (G : SnakeGraph)
    (p : GridPath (G.width + G.height) G.height) :
    G.IsValidGridPath p ↔
      G.mu ≤ ((boxDiagramEquivGridPath (Nat.le_add_left G.height G.width)).symm p).1 ∧
        ((boxDiagramEquivGridPath (Nat.le_add_left G.height G.width)).symm p).1 ≤ G.lambda := by
  set hk := Nat.le_add_left G.height G.width
  set d := (boxDiagramEquivGridPath hk).symm p
  have hp : boxDiagramEquivGridPath hk d = p := Equiv.apply_symm_apply _ p
  rw [SnakeGraph.isValidGridPath_def, G.rowLen_mem_Icc_iff d.colLen_zero_le]
  constructor
  · intro hvalid y
    let s := boxUIdx hk d ⟨G.height - 1 - y.val, by omega⟩
    have hsU : p.steps s = Step.U := by
      rw [← hp]; exact steps_boxUIdx hk d ⟨G.height - 1 - y.val, by omega⟩
    have hpos : p.pos s.castSucc = (d.1.rowLen (G.height - 1 - y.val), y.val) := by
      rw [← hp, pos_boxUIdx]
      exact Prod.ext rfl (by dsimp only; omega)
    have hvs := hvalid s
    rw [hsU, hpos] at hvs; dsimp only at hvs
    obtain ⟨t, ht | ⟨hx0, ht⟩⟩ := hvs
    · obtain ⟨_, h1, h2⟩ :=
        (exists_tilePos_eq_row_iff G.word (d.1.rowLen (G.height - 1 - y.val)) y.val).mp ⟨t, ht⟩
      exact ⟨h1, Nat.le_succ_of_le h2⟩
    · obtain ⟨_, h1, h2⟩ :=
        (exists_tilePos_eq_row_iff G.word (d.1.rowLen (G.height - 1 - y.val) - 1) y.val).mp
          ⟨t, ht⟩
      omega
  · intro hrow s
    cases hs : p.steps s
    · set x := (p.pos s.castSucc).1; set y := (p.pos s.castSucc).2
      have hb := rowLen_bounds_of_R_step hk p hs
      have hx_lt : x < G.width := by
        have hlast : (p.pos (Fin.last (G.width + G.height))).1 = G.width := by simp
        calc x
            < (p.pos (Fin.last (G.width + G.height))).1 := by
              dsimp [x]
              rw [GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_last]; dsimp only
              refine Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hsub' ↦ ?_⟩
              · rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨m.isLt, hm.2⟩
              · exact lt_irrefl s.val (Finset.mem_filter.mp (hsub' (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ s, s.isLt, hs⟩))).2.1
          _ = G.width := hlast
      change ∃ t : Fin G.numTiles, G.tilePos t = (x, y) ∨ (0 < y ∧ G.tilePos t = (x, y - 1))
      by_cases hy0 : y = 0
      · have hyH : y < G.height := by rw [hy0, SnakeGraph.height_def]; exact Nat.succ_pos _
        have h2 : d.1.rowLen (G.height - 1 - y) ≤ wordRowMax G.word y + 1 :=
          (hrow ⟨y, hyH⟩).2
        have hlt : x < d.1.rowLen (G.height - 1 - y) := hb.2 hyH
        have hyU : y < G.word.count Step.U + 1 := hyH.trans_eq (SnakeGraph.height_def G)
        have hm0 : wordRowMin G.word y = 0 := by rw [hy0]; exact wordRowMin_zero G.word
        obtain ⟨t, ht⟩ := (exists_tilePos_eq_row_iff G.word x y).mpr ⟨hyU, by omega, by omega⟩
        exact ⟨t, Or.inl ht⟩
      · have hy_pos : 0 < y := Nat.pos_of_ne_zero hy0
        have hy_le : y ≤ G.height := by
          have hlast : (p.pos (Fin.last (G.width + G.height))).2 = G.height :=
            congrArg Prod.snd p.pos_last
          calc y
              ≤ (p.pos (Fin.last (G.width + G.height))).2 := by
                dsimp [y]
                rw [GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_last]
                dsimp only
                exact Finset.card_le_card fun m hm ↦ by
                  rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨m.isLt, hm.2⟩
            _ = G.height := hlast
        have hprev : d.1.rowLen (G.height - 1 - (y - 1)) ≤ x := hb.1 hy_pos
        have hrow_prev : wordRowMin G.word (y - 1) ≤ d.1.rowLen (G.height - 1 - (y - 1)) :=
          (hrow ⟨y - 1, by omega⟩).1
        have hy1U : y - 1 < G.word.count Step.U + 1 := by
          have := SnakeGraph.height_def G; omega
        by_cases hx_prev : x ≤ wordRowMax G.word (y - 1)
        · obtain ⟨t, ht⟩ := (exists_tilePos_eq_row_iff G.word x (y - 1)).mpr
            ⟨hy1U, by omega, hx_prev⟩
          exact ⟨t, Or.inr ⟨hy_pos, ht⟩⟩
        · have hyH : y < G.height := by
            by_contra hge
            have hy_eq : y = G.height := by omega
            have hsub' : y - 1 = G.word.count Step.U := by
              rw [hy_eq, SnakeGraph.height_def]; omega
            rw [hsub', wordRowMax_last] at hx_prev
            rw [SnakeGraph.width_def] at hx_lt; omega
          have hyU : y < G.word.count Step.U + 1 := hyH.trans_eq (SnakeGraph.height_def G)
          have hjoin : wordRowMin G.word y = wordRowMax G.word (y - 1) := by
            rw [← wordRowMin_succ G.word (y - 1), Nat.sub_add_cancel hy_pos]
          have hlt : x < d.1.rowLen (G.height - 1 - y) := hb.2 hyH
          have h2 : d.1.rowLen (G.height - 1 - y) ≤ wordRowMax G.word y + 1 :=
            (hrow ⟨y, hyH⟩).2
          obtain ⟨t, ht⟩ := (exists_tilePos_eq_row_iff G.word x y).mpr ⟨hyU, by omega, by omega⟩
          exact ⟨t, Or.inl ht⟩
    · set x := (p.pos s.castSucc).1; set y := (p.pos s.castSucc).2
      obtain ⟨hyH, hx_eq⟩ := rowLen_diag_of_boxDiagram hk p hs
      change d.1.rowLen (G.height - 1 - y) = x at hx_eq
      have h1 : wordRowMin G.word y ≤ d.1.rowLen (G.height - 1 - y) := (hrow ⟨y, hyH⟩).1
      have h2 : d.1.rowLen (G.height - 1 - y) ≤ wordRowMax G.word y + 1 := (hrow ⟨y, hyH⟩).2
      have hyU : y < G.word.count Step.U + 1 := hyH.trans_eq (SnakeGraph.height_def G)
      change ∃ t : Fin G.numTiles, G.tilePos t = (x, y) ∨ (0 < x ∧ G.tilePos t = (x - 1, y))
      by_cases hxmax : x ≤ wordRowMax G.word y
      · obtain ⟨t, ht⟩ := (exists_tilePos_eq_row_iff G.word x y).mpr
          ⟨hyU, by omega, hxmax⟩
        exact ⟨t, Or.inl ht⟩
      · have hx_pos : 0 < x := by omega
        have hx_sub : x - 1 = wordRowMax G.word y := by omega
        obtain ⟨t, ht⟩ := (exists_tilePos_eq_row_iff G.word (x - 1) y).mpr
          ⟨hyU, by rw [hx_sub]; exact wordRowMin_le_wordRowMax G.word y, by omega⟩
        exact ⟨t, Or.inr ⟨hx_pos, ht⟩⟩

/-! ### Order isomorphism $P(G) \simeq [\mu(G), \lambda(G)]$ and Proposition 2.2.3 -/

/-- Order isomorphism $P(G) \simeq [\mu(G), \lambda(G)]$ between snake paths on `G` and the
interval in Young's lattice from `G.mu` to `G.lambda`. -/
def snakePathOrderIsoYoungIcc (G : SnakeGraph) :
    SnakePath G ≃o Set.Icc G.mu G.lambda where
  toFun p :=
    ⟨((boxDiagramEquivGridPath (Nat.le_add_left G.height G.width)).symm p.toGridPath).1,
      (isValidGridPath_iff_mem_Icc G p.toGridPath).mp p.valid⟩
  invFun ν :=
    have hk := Nat.le_add_left G.height G.width
    have hfit : ν.1.FitsInBox G.height (G.width + G.height - G.height) := by
      rw [Nat.add_sub_cancel, YoungDiagram.fitsInBox_iff]
      have hlam := YoungDiagram.fitsInBox_iff.mp G.lambda_fitsInBox
      exact ⟨not_lt.mp fun hc ↦ (YoungDiagram.mem_iff_lt_colLen.mp
          (ν.2.2 (YoungDiagram.mem_iff_lt_colLen.mpr hc))).not_ge hlam.1,
        not_lt.mp fun hr ↦ (YoungDiagram.mem_iff_lt_rowLen.mp
          (ν.2.2 (YoungDiagram.mem_iff_lt_rowLen.mpr hr))).not_ge hlam.2⟩
    ⟨boxDiagramEquivGridPath hk ⟨ν.1, hfit⟩,
      (isValidGridPath_iff_mem_Icc G _).mpr <| by
        rw [Equiv.symm_apply_apply]; exact ν.2⟩
  left_inv p := SnakePath.ext <| by
    dsimp only
    exact Equiv.apply_symm_apply (boxDiagramEquivGridPath (Nat.le_add_left G.height G.width))
      p.toGridPath
  right_inv ν := Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val
      (Equiv.symm_apply_apply (boxDiagramEquivGridPath (Nat.le_add_left G.height G.width)) _)
  map_rel_iff' {p q} := by
    rw [SnakePath.le_iff]
    set hk := Nat.le_add_left G.height G.width
    set dp := (boxDiagramEquivGridPath hk).symm p.toGridPath
    set dq := (boxDiagramEquivGridPath hk).symm q.toGridPath
    have hp : boxDiagramEquivGridPath hk dp = p.toGridPath := Equiv.apply_symm_apply _ _
    have hq : boxDiagramEquivGridPath hk dq = q.toGridPath := Equiv.apply_symm_apply _ _
    have hmu_q : G.mu ≤ dq.1 := ((isValidGridPath_iff_mem_Icc G q.toGridPath).mp q.valid).1
    have hlam_p : dp.1 ≤ G.lambda := ((isValidGridPath_iff_mem_Icc G p.toGridPath).mp p.valid).2
    change dp.1 ≤ dq.1 ↔ p.tilesAbove ⊆ q.tilesAbove
    constructor
    · intro hdp t ht
      rw [SnakePath.mem_tilesAbove_iff] at ht ⊢
      rw [← hp, mem_boxesAbove_boxDiagramEquivGridPath_iff] at ht
      rw [← hq, mem_boxesAbove_boxDiagramEquivGridPath_iff]
      exact ⟨ht.1, ht.2.1, hdp ht.2.2⟩
    · intro hsub ⟨i, j⟩ hij
      by_cases hmu : (i, j) ∈ G.mu
      · exact hmu_q hmu
      · obtain ⟨hi, t, ht⟩ := (G.mem_lambda_and_notMem_mu_iff i j).mp ⟨hlam_p hij, hmu⟩
        have htp : t ∈ p.tilesAbove := by
          rw [SnakePath.mem_tilesAbove_iff, ht, ← hp, mem_boxesAbove_boxDiagramEquivGridPath_iff]
          have hsub_eq : G.height - 1 - (G.height - 1 - i) = i := by omega
          have hj : j < G.width + G.height - G.height := by
            rw [Nat.add_sub_cancel]
            have h1 : (G.tilePos t).1 < G.width := by
              rw [SnakeGraph.tilePos_def, SnakeGraph.width_def]; dsimp only
              exact Nat.lt_succ_of_le ((List.take_sublist _ _).count_le Step.R)
            rwa [ht] at h1
          exact ⟨hj, by omega, by rwa [hsub_eq]⟩
        have htq := hsub htp
        rw [SnakePath.mem_tilesAbove_iff, ht, ← hq, mem_boxesAbove_boxDiagramEquivGridPath_iff]
          at htq
        have hsub_eq : G.height - 1 - (G.height - 1 - i) = i := by omega
        exact hsub_eq ▸ htq.2.2

/-- Rational-input form of the order isomorphism $P(x) \simeq [\mu(x), \lambda(x)]$ for $x > 1$.
-/
def ratSnakePathOrderIsoYoungIcc {x : ℚ} (hx : 1 < x) :
    RatSnakePath x hx ≃o Set.Icc (ratMu x hx) (ratLambda x hx) := by
  rw [ratMu_def, ratLambda_def]
  exact snakePathOrderIsoYoungIcc (ratSnakeGraph x hx)

/-- Under `snakePathOrderIsoYoungIcc`, $|\nu| = |\mu| + |p|$. -/
theorem card_apply_snakePathOrderIsoYoungIcc {G : SnakeGraph} (p : SnakePath G) :
    (snakePathOrderIsoYoungIcc G p : YoungDiagram).card = G.mu.card + p.rank := by
  set ν : YoungDiagram := (snakePathOrderIsoYoungIcc G p : YoungDiagram)
  set hk := Nat.le_add_left G.height G.width
  set dp := (boxDiagramEquivGridPath hk).symm p.toGridPath
  have hp : boxDiagramEquivGridPath hk dp = p.toGridPath := Equiv.apply_symm_apply _ _
  have hmem := (snakePathOrderIsoYoungIcc G p).2
  change G.mu ≤ ν ∧ ν ≤ G.lambda at hmem
  have hsub : G.mu.cells ⊆ ν.cells := YoungDiagram.cells_subset_iff.mpr hmem.1
  have hcard : (ν.cells \ G.mu.cells).card = p.tilesAbove.card := by
    let f : ℕ × ℕ → ℕ × ℕ := fun c ↦ (c.2, G.height - 1 - c.1)
    have hinj : Set.InjOn f ↑(ν.cells \ G.mu.cells) := by
      rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_sdiff, YoungDiagram.mem_cells] at h₁ h₂
      have h1_lt : i₁ < G.height := ((G.mem_lambda_and_notMem_mu_iff i₁ j₁).mp
        ⟨hmem.2 h₁.1, h₁.2⟩).1
      have h2_lt : i₂ < G.height := ((G.mem_lambda_and_notMem_mu_iff i₂ j₂).mp
        ⟨hmem.2 h₂.1, h₂.2⟩).1
      obtain ⟨hj, hi⟩ := Prod.mk.inj heq
      exact Prod.ext (by omega) hj
    have himg : (ν.cells \ G.mu.cells).image f = p.tilesAbove.image G.tilePos := by
      ext ⟨x, y⟩
      simp only [Finset.mem_image, Finset.mem_sdiff, YoungDiagram.mem_cells,
        SnakePath.mem_tilesAbove_iff]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨hiν, himu⟩, heq⟩
        dsimp only [f] at heq
        obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj heq
        obtain ⟨hi_lt, t, ht⟩ := (G.mem_lambda_and_notMem_mu_iff i j).mp ⟨hmem.2 hiν, himu⟩
        refine ⟨t, ?_, by rw [ht, hx_eq, hy_eq]⟩
        rw [ht, ← hp, mem_boxesAbove_boxDiagramEquivGridPath_iff]
        have hxW : x < G.width := by
          have ht1 : (G.tilePos t).1 < G.width := by
            rw [SnakeGraph.tilePos_def, SnakeGraph.width_def]; dsimp only
            exact Nat.lt_succ_of_le ((List.take_sublist _ _).count_le Step.R)
          rwa [ht, hx_eq] at ht1
        have hsub_eq : G.height - 1 - (G.height - 1 - i) = i := by omega
        refine ⟨?_, by omega, by rwa [hsub_eq]⟩
        rw [Nat.add_sub_cancel, hx_eq]; exact hxW
      · rintro ⟨t, ht_above, ht_pos⟩
        rw [← hp, mem_boxesAbove_boxDiagramEquivGridPath_iff, ht_pos] at ht_above
        have hyH : y < G.height := ht_above.2.1
        have hmem_skew : (G.height - 1 - y, x) ∈ G.lambda ∧ (G.height - 1 - y, x) ∉ G.mu :=
          (G.mem_lambda_and_notMem_mu_iff (G.height - 1 - y) x).mpr
            ⟨by omega, t, by rw [ht_pos, show G.height - 1 - (G.height - 1 - y) = y by omega]⟩
        refine ⟨(G.height - 1 - y, x), ⟨ht_above.2.2, hmem_skew.2⟩, ?_⟩
        dsimp [f]; rw [show G.height - 1 - (G.height - 1 - y) = y by omega]
    have h1 : (ν.cells \ G.mu.cells).card = ((ν.cells \ G.mu.cells).image f).card :=
      (Finset.card_image_of_injOn hinj).symm
    have h2 : (p.tilesAbove.image G.tilePos).card = p.tilesAbove.card :=
      Finset.card_image_of_injective _ G.tilePos_injective
    rw [h1, himg, h2]
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  rw [hcard, ← SnakePath.rank_def] at hadd
  change ν.cells.card = G.mu.cells.card + p.rank; omega

/-- Finite interval $[\mu(G), \lambda(G)] \subseteq Y_{H, W}$ as a `Finset YoungDiagram`. -/
noncomputable def SnakeGraph.youngIntervalFinset (G : SnakeGraph) : Finset YoungDiagram :=
  by classical exact (YoungDiagram.finite_Iic G.lambda).toFinset.filter (G.mu ≤ ·)

@[simp] theorem SnakeGraph.mem_youngIntervalFinset_iff {G : SnakeGraph} {ν : YoungDiagram} :
    ν ∈ G.youngIntervalFinset ↔ G.mu ≤ ν ∧ ν ≤ G.lambda := by
  classical
  change ν ∈ (YoungDiagram.finite_Iic G.lambda).toFinset.filter (G.mu ≤ ·) ↔ _
  simp [and_comm]

/-- Finite interval $[\mu(x), \lambda(x)]$ in Young's lattice as a `Finset YoungDiagram`. -/
noncomputable def ratYoungIntervalFinset (x : ℚ) (hx : 1 < x) : Finset YoungDiagram :=
  (ratSnakeGraph x hx).youngIntervalFinset

@[simp] theorem mem_ratYoungIntervalFinset_iff {x : ℚ} (hx : 1 < x) {ν : YoungDiagram} :
    ν ∈ ratYoungIntervalFinset x hx ↔ ratMu x hx ≤ ν ∧ ν ≤ ratLambda x hx := by
  rw [ratYoungIntervalFinset, ratMu_def, ratLambda_def]
  exact SnakeGraph.mem_youngIntervalFinset_iff

private noncomputable def youngIntervalFinsetEquivIcc (G : SnakeGraph) :
    G.youngIntervalFinset ≃ Set.Icc G.mu G.lambda where
  toFun ν := ⟨ν.1, SnakeGraph.mem_youngIntervalFinset_iff.mp ν.2⟩
  invFun ν := ⟨ν.1, SnakeGraph.mem_youngIntervalFinset_iff.mpr ν.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Polynomial rank-generating identity
$X^{|\mu|} \cdot \mathcal{R}(X) = \sum_{\mu \le \nu \le \lambda} X^{|\nu|}$ in $\mathbb{Z}[X]$. -/
theorem X_pow_mul_numPoly_eq_sum_youngInterval (cf : EvenCF) :
    (Polynomial.X : ℤ[X]) ^ cf.snakeGraph.mu.card * cf.numPoly =
      ∑ ν ∈ cf.snakeGraph.youngIntervalFinset, (Polynomial.X : ℤ[X]) ^ ν.card := by
  rw [← sum_snakePath_rank_eq_numPoly, Finset.mul_sum]
  let e : SnakePath cf.snakeGraph ≃ cf.snakeGraph.youngIntervalFinset :=
    (snakePathOrderIsoYoungIcc cf.snakeGraph).toEquiv.trans
      (youngIntervalFinsetEquivIcc cf.snakeGraph).symm
  rw [← Finset.sum_attach cf.snakeGraph.youngIntervalFinset]
  exact Fintype.sum_equiv e _ _ fun p ↦ by
    change (Polynomial.X : ℤ[X]) ^ cf.snakeGraph.mu.card * (Polynomial.X : ℤ[X]) ^ p.rank =
      (Polynomial.X : ℤ[X]) ^ (snakePathOrderIsoYoungIcc cf.snakeGraph p : YoungDiagram).card
    rw [card_apply_snakePathOrderIsoYoungIcc, pow_add]

/-- Rational-input polynomial rank-generating identity
$X^{|\mu(x)|} \cdot \mathcal{R}_x(X) = \sum_{\mu(x) \le \nu \le \lambda(x)} X^{|\nu|}$ in
$\mathbb{Z}[X]$. -/
theorem X_pow_mul_qRationalNum_eq_sum_youngInterval {x : ℚ} (hx : 1 < x) :
    (Polynomial.X : ℤ[X]) ^ (ratMu x hx).card * qRationalNum x hx =
      ∑ ν ∈ ratYoungIntervalFinset x hx, (Polynomial.X : ℤ[X]) ^ ν.card := by
  rw [qRationalNum_def, ratMu_def, ratYoungIntervalFinset, ratSnakeGraph_def]
  exact X_pow_mul_numPoly_eq_sum_youngInterval (EvenCF.ofRat x hx)

/-- Rational-function rank-generating identity in $\mathbb{Q}(X)$:
$\mathcal{R}(q) = \frac{1}{q^{|\mu|}} \sum_{\mu \le \nu \le \lambda} q^{|\nu|}$. -/
theorem qRationalNum_eq_div_sum_youngInterval {x : ℚ} (hx : 1 < x) :
    intPolyToRatFunc (qRationalNum x hx) =
      (∑ ν ∈ ratYoungIntervalFinset x hx, (RatFunc.X : RatFunc ℚ) ^ ν.card) /
        (RatFunc.X : RatFunc ℚ) ^ (ratMu x hx).card := by
  have h := congrArg intPolyToRatFunc (X_pow_mul_qRationalNum_eq_sum_youngInterval hx)
  simp only [map_mul, map_pow, map_sum, intPolyToRatFunc_X] at h
  exact (eq_div_iff (pow_ne_zero _ RatFunc.X_ne_zero)).mpr (by rw [mul_comm, ← h])

/-- The coefficient of $X^k$ in `qRationalNum x hx` counts Young diagrams
$\nu \in [\mu(x), \lambda(x)]$ of size $|\mu(x)| + k$. -/
theorem coeff_qRationalNum_eq_card_youngInterval {x : ℚ} (hx : 1 < x) (k : ℕ) :
    (qRationalNum x hx).coeff k =
      ((ratYoungIntervalFinset x hx).filter fun ν : YoungDiagram ↦
        ν.card = (ratMu x hx).card + k).card := by
  have h : (qRationalNum x hx).coeff k =
      ((Polynomial.X : ℤ[X]) ^ (ratMu x hx).card * qRationalNum x hx).coeff
        ((ratMu x hx).card + k) := by
    rw [Polynomial.coeff_X_pow_mul']
    simp
  rw [h, X_pow_mul_qRationalNum_eq_sum_youngInterval hx, ← Polynomial.lcoeff_apply (R := ℤ),
    map_sum]
  simp [Polynomial.coeff_X_pow, eq_comm]

end Papers.arxiv_2111_07912

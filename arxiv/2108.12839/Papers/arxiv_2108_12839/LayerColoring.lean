module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav Avadhanam, Siddhartha G. Jena,
   "Restricted Positional Games", arXiv:2108.12839 (v1), https://arxiv.org/abs/2108.12839.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12839.ConnectTacToe

/-!
# Color-Flips and the Layer Halving Lemma for Connect-Tac-Toe

Formalization of boolean color-flips, layer-by-layer composite $2$-colorings of $[n]^d$, horizontal
and vertical geometric line non-monochromaticity, and the repaired Section 4 Layer Halving Lemma for
$n^d$ Connect-Tac-Toe (`arXiv:2108.12839v1`, Section 4), together with explicit $d = 1$
counterexamples for $n \ge 2$ and the exact dimension characterization $d \ge 2 \lor n = 1$.

## Main declarations

- `Papers.arxiv_2108_12839.colorFlip`, `Papers.arxiv_2108_12839.colorFlip_def`,
  `Papers.arxiv_2108_12839.colorFlip_apply`, `Papers.arxiv_2108_12839.colorFlip_colorFlip`,
  `Papers.arxiv_2108_12839.colorFlip_eq_true_iff`,
  `Papers.arxiv_2108_12839.colorFlip_eq_false_iff`,
  `Papers.arxiv_2108_12839.isProperGeometricColoring_colorFlip_iff`,
  `Papers.arxiv_2108_12839.card_filter_colorFlip_eq_false`,
  `Papers.arxiv_2108_12839.card_filter_colorFlip_eq_true`,
  `Papers.arxiv_2108_12839.isHalvingColoring_colorFlip_iff`
- `Papers.arxiv_2108_12839.layerCompositeColoring`,
  `Papers.arxiv_2108_12839.layerCompositeColoring_def`,
  `Papers.arxiv_2108_12839.layerCompositeColoring_colVertEquiv`,
  `Papers.arxiv_2108_12839.colProj_image_mem_geometricLines_of_subset_gridLayer`,
  `Papers.arxiv_2108_12839.not_monochromatic_layerCompositeColoring_of_subset_gridLayer`,
  `Papers.arxiv_2108_12839.not_monochromatic_layerCompositeColoring_gridColumn`,
  `Papers.arxiv_2108_12839.not_monochromatic_layerCompositeColoring_horizontal_and_vertical`
- `Papers.arxiv_2108_12839.layerCompositeColoring_three_one_notMem_terminalPositions`,
  `Papers.arxiv_2108_12839.exists_layerCompositeColoring_notMem_terminalPositions_three_one`,
  `Papers.arxiv_2108_12839.exists_layerCompositeColoring_notMem_terminalPositions_dim_one`
- `Papers.arxiv_2108_12839.layerCompositeColoring_mem_terminalPositions_connectTacToeGame`,
  `Papers.arxiv_2108_12839.mem_terminalPositions_connectTacToeGame_of_layer_halving`,
  `Papers.arxiv_2108_12839.forall_layerCompositeColoring_mem_terminalPositions_iff`

## Source correspondence

- `arXiv:2108.12839v1`, Section 4 (`main.tex`, lines 90–96, 108): color-flip $C'$ of a $2$-coloring
  $C$, horizontal and vertical line non-monochromaticity under composite layer colorings, and the
  layer halving lemma into $\mathrm{TP}_{\mathrm{C2T}}(n, d)$ (proved under the sharp hypothesis
  $d \ge 2$ with explicit $d = 1$ counterexamples for $n \ge 2$; see `README.md`
  `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2108_12839

open Combinatorics

/-! ### Color-Flips and Layer Composite Colorings -/

section ColorFlipAndComposite

/-- The color-flip $C'$ of a boolean coloring `c : X → Bool`, negating the color at every board
element. -/
def colorFlip {X : Type*} (c : X → Bool) (x : X) : Bool := !c x

/-- Definitional unfolding of `Papers.arxiv_2108_12839.colorFlip`. -/
lemma colorFlip_def {X : Type*} (c : X → Bool) : colorFlip c = fun x ↦ !c x := rfl

@[simp, grind =]
lemma colorFlip_apply {X : Type*} (c : X → Bool) (x : X) : colorFlip c x = !c x := rfl

@[simp]
lemma colorFlip_colorFlip {X : Type*} (c : X → Bool) : colorFlip (colorFlip c) = c :=
  funext fun x ↦ Bool.not_not (c x)

/-- `colorFlip c x = true` if and only if `c x = false`. -/
theorem colorFlip_eq_true_iff {X : Type*} (c : X → Bool) (x : X) :
    colorFlip c x = true ↔ c x = false := by simp

/-- `colorFlip c x = false` if and only if `c x = true`. -/
theorem colorFlip_eq_false_iff {X : Type*} (c : X → Bool) (x : X) :
    colorFlip c x = false ↔ c x = true := by simp

/-- Properness of a boolean coloring of $[n]^d$ is invariant under `colorFlip`. -/
theorem isProperGeometricColoring_colorFlip_iff {n d : ℕ} (c : (Fin d → Fin n) → Bool) :
    IsProperGeometricColoring (colorFlip c) ↔ IsProperGeometricColoring c :=
  isProperGeometricColoring_not_comp c

/-- The number of elements colored `false` by `colorFlip c` equals the number colored `true` by
`c`. -/
theorem card_filter_colorFlip_eq_false {X : Type*} [Fintype X] (c : X → Bool) :
    (Finset.univ.filter (fun x ↦ colorFlip c x = false)).card =
      (Finset.univ.filter (fun x ↦ c x = true)).card :=
  congr_arg Finset.card (by ext x; simp)

/-- The number of elements colored `true` by `colorFlip c` equals the number colored `false` by
`c`. -/
theorem card_filter_colorFlip_eq_true {X : Type*} [Fintype X] (c : X → Bool) :
    (Finset.univ.filter (fun x ↦ colorFlip c x = true)).card =
      (Finset.univ.filter (fun x ↦ c x = false)).card :=
  congr_arg Finset.card (by ext x; simp)

/-- On a finite board `X` of even cardinality, `colorFlip c` is a halving coloring if and only if
`c` is a halving coloring. -/
theorem isHalvingColoring_colorFlip_iff {X : Type*} [Fintype X] (hEven : Even (Fintype.card X))
    (c : X → Bool) : IsHalvingColoring (colorFlip c) ↔ IsHalvingColoring c := by
  rw [isHalvingColoring_iff, card_filter_colorFlip_eq_false, isHalvingColoring_iff_card_true]
  obtain ⟨m, hm⟩ := hEven; omega

/-- Layer-by-layer composite $2$-coloring of $[n]^d$ ($d \ge 1$) determined by a layer selector
`sel : Fin n → Bool` and a column coloring `C : (Fin (d - 1) → Fin n) → Bool`, coloring horizontal
layer $L_i$ by `C` when `sel i = true` and by `colorFlip C` when `sel i = false`. -/
def layerCompositeColoring {n d : ℕ} (hd : 1 ≤ d) (sel : Fin n → Bool)
    (C : (Fin (d - 1) → Fin n) → Bool) (x : Fin d → Fin n) : Bool :=
  if sel (vertCoord hd x) then C (colProj x) else colorFlip C (colProj x)

/-- Definitional unfolding of `Papers.arxiv_2108_12839.layerCompositeColoring`. -/
lemma layerCompositeColoring_def {n d : ℕ} (hd : 1 ≤ d) (sel : Fin n → Bool)
    (C : (Fin (d - 1) → Fin n) → Bool) (x : Fin d → Fin n) :
    layerCompositeColoring hd sel C x =
      if sel (vertCoord hd x) then C (colProj x) else colorFlip C (colProj x) := rfl

@[simp, grind =]
lemma layerCompositeColoring_colVertEquiv {n d : ℕ} (hd : 1 ≤ d) (sel : Fin n → Bool)
    (C : (Fin (d - 1) → Fin n) → Bool) (u : Fin (d - 1) → Fin n) (i : Fin n) :
    layerCompositeColoring hd sel C (colVertEquiv hd (u, i)) =
      if sel i then C u else colorFlip C u := by
  rw [layerCompositeColoring_def, colProj_colVertEquiv, vertCoord_colVertEquiv]

lemma layerCompositeColoring_eq_of_sel_true {n d : ℕ} (hd : 1 ≤ d) {sel : Fin n → Bool}
    (C : (Fin (d - 1) → Fin n) → Bool) {x : Fin d → Fin n} (h : sel (vertCoord hd x) = true) :
    layerCompositeColoring hd sel C x = C (colProj x) := by
  simp [layerCompositeColoring_def, h]

lemma layerCompositeColoring_eq_of_sel_false {n d : ℕ} (hd : 1 ≤ d) {sel : Fin n → Bool}
    (C : (Fin (d - 1) → Fin n) → Bool) {x : Fin d → Fin n} (h : sel (vertCoord hd x) = false) :
    layerCompositeColoring hd sel C x = colorFlip C (colProj x) := by
  rw [layerCompositeColoring_def, h]; rfl

/-- Projecting any horizontal geometric line $g \subseteq L_i$ in $[n]^d$ ($d \ge 1$) onto its first
$d - 1$ coordinates yields a geometric line in $[n]^{d-1}$. -/
theorem colProj_image_mem_geometricLines_of_subset_gridLayer {n d : ℕ} (hd : 1 ≤ d) {i : Fin n}
    {g : Finset (Fin d → Fin n)} (hg : g ∈ geometricLines n d) (hSub : g ⊆ gridLayer hd i) :
    g.image colProj ∈ geometricLines n (d - 1) := by
  obtain ⟨v, hv, rfl, hcol⟩ := isGeometricLine_iff.mp (mem_geometricLines.mp hg)
  rw [Finset.image_image, mem_geometricLines, isGeometricLine_iff]
  refine ⟨colProj ∘ v, fun k₁ k₂ hEq ↦ hv ?_, rfl, fun j ↦ ?_⟩
  · have hk₁ := (mem_gridLayer hd).mp (hSub (Finset.mem_image_of_mem v (Finset.mem_univ k₁)))
    have hk₂ := (mem_gridLayer hd).mp (hSub (Finset.mem_image_of_mem v (Finset.mem_univ k₂)))
    rw [← colVertEquiv_colProj_vertCoord hd (v k₁), ← colVertEquiv_colProj_vertCoord hd (v k₂),
      hk₁, hk₂]
    exact congr_arg (fun u ↦ colVertEquiv hd (u, i)) hEq
  · obtain ⟨a, δ, hδ, hk⟩ := hcol ⟨j.1, by omega⟩; exact ⟨a, δ, hδ, hk⟩

/-- If `C` is a proper coloring of $[n]^{d-1}$, then no horizontal geometric line contained in a
single layer $L_i$ is monochromatic under `layerCompositeColoring hd sel C`. -/
theorem not_monochromatic_layerCompositeColoring_of_subset_gridLayer {n d : ℕ} (hd : 1 ≤ d)
    (sel : Fin n → Bool) {C : (Fin (d - 1) → Fin n) → Bool} (hC : IsProperGeometricColoring C)
    {i : Fin n} {g : Finset (Fin d → Fin n)} (hg : g ∈ geometricLines n d)
    (hSub : g ⊆ gridLayer hd i) :
    ¬ ∃ b : Bool, ∀ x ∈ g, layerCompositeColoring hd sel C x = b := by
  rintro ⟨b, hb⟩
  have hgProj := colProj_image_mem_geometricLines_of_subset_gridLayer hd hg hSub
  cases hsi : sel i
  · refine isProperGeometricColoring_iff.mp ((isProperGeometricColoring_colorFlip_iff C).mpr hC)
      (g.image colProj) hgProj ⟨b, fun u hu ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    rw [← layerCompositeColoring_eq_of_sel_false hd C (((mem_gridLayer hd).mp (hSub hx)) ▸ hsi)]
    exact hb x hx
  · refine isProperGeometricColoring_iff.mp hC (g.image colProj) hgProj ⟨b, fun u hu ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    rw [← layerCompositeColoring_eq_of_sel_true hd C (((mem_gridLayer hd).mp (hSub hx)) ▸ hsi)]
    exact hb x hx

/-- Whenever `sel` takes both `true` and `false`, no vertical column `gridColumn u` in $[n]^d$
($d \ge 1$) is monochromatic under `layerCompositeColoring hd sel C`. -/
theorem not_monochromatic_layerCompositeColoring_gridColumn {n d : ℕ} (hd : 1 ≤ d)
    {sel : Fin n → Bool} (hTrue : ∃ i, sel i = true) (hFalse : ∃ j, sel j = false)
    (C : (Fin (d - 1) → Fin n) → Bool) (u : Fin (d - 1) → Fin n) :
    ¬ ∃ b : Bool, ∀ x ∈ gridColumn u, layerCompositeColoring hd sel C x = b := by
  obtain ⟨i, hi⟩ := hTrue; obtain ⟨j, hj⟩ := hFalse; rintro ⟨b, hb⟩
  have h₁ := hb (colVertEquiv hd (u, i)) (mem_gridColumn.mpr (colProj_colVertEquiv hd u i))
  have h₂ := hb (colVertEquiv hd (u, j)) (mem_gridColumn.mpr (colProj_colVertEquiv hd u j))
  simp only [layerCompositeColoring_colVertEquiv, hi, hj, ↓reduceIte, Bool.false_eq_true,
    colorFlip_apply] at h₁ h₂
  cases hCu : C u <;> simp_all

/-- Combined horizontal and vertical non-monochromaticity under `layerCompositeColoring hd sel C`
when `C` is proper and `sel` attains both boolean values. -/
theorem not_monochromatic_layerCompositeColoring_horizontal_and_vertical {n d : ℕ} (hd : 1 ≤ d)
    {sel : Fin n → Bool} (hTrue : ∃ i, sel i = true) (hFalse : ∃ j, sel j = false)
    {C : (Fin (d - 1) → Fin n) → Bool} (hC : IsProperGeometricColoring C) :
    (∀ (i : Fin n), ∀ g ∈ geometricLines n d, g ⊆ gridLayer hd i →
      ¬ ∃ b : Bool, ∀ x ∈ g, layerCompositeColoring hd sel C x = b) ∧
    (∀ u : Fin (d - 1) → Fin n,
      ¬ ∃ b : Bool, ∀ x ∈ gridColumn u, layerCompositeColoring hd sel C x = b) :=
  ⟨fun _ _ hg hSub ↦ not_monochromatic_layerCompositeColoring_of_subset_gridLayer hd sel hC hg hSub,
   not_monochromatic_layerCompositeColoring_gridColumn hd hTrue hFalse C⟩

end ColorFlipAndComposite

/-! ### Dimension $d = 1$ Counterexamples -/

section DimOneCounterexamples

/-- Explicit $n = 3, d = 1$ counterexample: `C = fun _ ↦ true` is a halving coloring of $[3]^0$ and
`sel = ![false, true, true]` assigns `true` to $\lceil 3 / 2 \rceil = 2$ layers and `false` to
$\lfloor 3 / 2 \rfloor = 1$ layer, yet the composite coloring is not in
$\mathrm{TP}_{\mathrm{C2T}}(3, 1)$. -/
theorem layerCompositeColoring_three_one_notMem_terminalPositions :
    IsHalvingColoring (fun _ : Fin 0 → Fin 3 ↦ true) ∧
      (Finset.univ.filter (fun i : Fin 3 ↦ (![false, true, true] : Fin 3 → Bool) i = true)).card =
        (3 + 1) / 2 ∧
      (Finset.univ.filter (fun i : Fin 3 ↦ (![false, true, true] : Fin 3 → Bool) i = false)).card =
        3 / 2 ∧
      layerCompositeColoring (by decide : 1 ≤ 1) ![false, true, true] (fun _ ↦ true) ∉
        (connectTacToeGame 3 1).terminalPositions := by
  refine ⟨by decide, by decide, by decide,
    notMem_terminalPositions_connectTacToeGame_of_bottom_false (by decide : 1 ≤ 3)
      (by decide : 1 ≤ 1) fun x hx ↦ ?_⟩
  rw [layerCompositeColoring_def, (mem_gridLayer (by decide : 1 ≤ 1)).mp hx]; rfl

/-- Existential $n = 3, d = 1$ refutation of the unrestricted layer halving statement. -/
theorem exists_layerCompositeColoring_notMem_terminalPositions_three_one :
    ∃ (C : (Fin 0 → Fin 3) → Bool) (sel : Fin 3 → Bool),
      IsHalvingColoring C ∧
      (Finset.univ.filter (fun i ↦ sel i = true)).card = (3 + 1) / 2 ∧
      (Finset.univ.filter (fun i ↦ sel i = false)).card = 3 / 2 ∧
      layerCompositeColoring (by decide : 1 ≤ 1) sel C ∉
        (connectTacToeGame 3 1).terminalPositions :=
  ⟨fun _ ↦ true, ![false, true, true], layerCompositeColoring_three_one_notMem_terminalPositions⟩

/-- General $d = 1$ refutation for every side length $n \ge 2$: there exist a halving coloring `C`
of $[n]^0$ and a layer selector `sel : Fin n → Bool` with $\lceil n / 2 \rceil$ `true` layers and
$\lfloor n / 2 \rfloor$ `false` layers whose composite coloring is not a terminal position of
$n^1$ Connect-Tac-Toe. -/
theorem exists_layerCompositeColoring_notMem_terminalPositions_dim_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ (C : (Fin 0 → Fin n) → Bool) (sel : Fin n → Bool),
      IsHalvingColoring C ∧
      (Finset.univ.filter (fun i ↦ sel i = true)).card = (n + 1) / 2 ∧
      (Finset.univ.filter (fun i ↦ sel i = false)).card = n / 2 ∧
      layerCompositeColoring (le_refl 1) sel C ∉ (connectTacToeGame n 1).terminalPositions := by
  let C : (Fin 0 → Fin n) → Bool := fun _ ↦ true
  let sel : Fin n → Bool := fun i ↦ decide (1 ≤ i.1 ∧ i.1 ≤ (n + 1) / 2)
  have hC : IsHalvingColoring C := by rw [isHalvingColoring_iff]; simp [C]
  have hTrueCard : (Finset.univ.filter (fun i : Fin n ↦ sel i = true)).card = (n + 1) / 2 := by
    have hBij : (Finset.univ.filter (fun i : Fin n ↦ sel i = true)).card =
        (Finset.Icc 1 ((n + 1) / 2)).card := Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_Icc.mpr (by simpa [sel] using (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ hEq ↦ Fin.ext hEq) fun m hm ↦ by
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sel, hm1, hm2]⟩,
          rfl⟩
    rw [hBij, Nat.card_Icc]; omega
  have hFalseCard : (Finset.univ.filter (fun i : Fin n ↦ sel i = false)).card = n / 2 := by
    have hEq : Finset.univ.filter (fun i : Fin n ↦ sel i = false) =
        Finset.univ.filter (fun i : Fin n ↦ ¬ sel i = true) := by ext i; cases sel i <;> simp
    have hSum : (Finset.univ.filter (fun i : Fin n ↦ sel i = true)).card +
        (Finset.univ.filter (fun i : Fin n ↦ sel i = false)).card = n := by
      rw [hEq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨C, sel, hC, hTrueCard, hFalseCard,
    notMem_terminalPositions_connectTacToeGame_of_bottom_false (by omega : 1 ≤ n) (le_refl 1)
      fun x hx ↦ ?_⟩
  have hv : vertCoord (le_refl 1) x = ⟨0, by omega⟩ := (mem_gridLayer (le_refl 1)).mp hx
  have hs0 : sel ⟨0, by omega⟩ = false := by simp [sel]
  rw [layerCompositeColoring_eq_of_sel_false (le_refl 1) C (hv ▸ hs0)]; rfl

end DimOneCounterexamples

/-! ### Repaired Layer Halving Lemma ($d \ge 2$) -/

section LayerHalvingLemma

private def HasBalancedPartialPlay {n d : ℕ} (c : (Fin d → Fin n) → Bool)
    (S : Finset (Fin d → Fin n)) : Prop :=
  ∃ p : List (Fin d → Fin n),
    (connectTacToeGame n d).IsValidPartialPlay p ∧ Even p.length ∧ p.toFinset = S ∧
    firstPlayerStones p = S.filter (fun x ↦ c x = true) ∧
    secondPlayerStones p = S.filter (fun x ↦ c x = false)

private lemma hasBalancedPartialPlay_empty {n d : ℕ} (c : (Fin d → Fin n) → Bool) :
    HasBalancedPartialPlay c ∅ := ⟨[], .nil, Even.zero, by simp, by simp, by simp⟩

private lemma HasBalancedPartialPlay.congr {n d : ℕ} {c : (Fin d → Fin n) → Bool}
    {S₁ S₂ : Finset (Fin d → Fin n)} (h : HasBalancedPartialPlay c S₁) (hEq : S₁ = S₂) :
    HasBalancedPartialPlay c S₂ := hEq ▸ h

private lemma HasBalancedPartialPlay.insert_pair {n d : ℕ} (hd : 1 ≤ d)
    {c : (Fin d → Fin n) → Bool} {S : Finset (Fin d → Fin n)} (hS : HasBalancedPartialPlay c S)
    {a b : Fin d → Fin n} (haNot : a ∉ S)
    (haLow : ∀ k : Fin n, k < vertCoord hd a → colVertEquiv hd (colProj a, k) ∈ S)
    (hab : b ≠ a) (hbNot : b ∉ S)
    (hbLow : ∀ k : Fin n, k < vertCoord hd b → colVertEquiv hd (colProj b, k) ∈ insert a S)
    (hca : c a = true) (hcb : c b = false) :
    HasBalancedPartialPlay c (insert b (insert a S)) := by
  obtain ⟨p, hpValid, hpEven, hpSet, hpFirst, hpSecond⟩ := hS
  have haAv : a ∈ (connectTacToeGame n d).available p := by
    rw [available_connectTacToeGame, mem_connectTacToeAvailableSet_iff hd, hpSet]
    exact ⟨haNot, haLow⟩
  have hp1Set : (p ++ [a]).toFinset = insert a S := by ext x; simp [← hpSet]
  have hbAv : b ∈ (connectTacToeGame n d).available (p ++ [a]) := by
    rw [available_connectTacToeGame, mem_connectTacToeAvailableSet_iff hd, hp1Set]
    exact ⟨fun hMem ↦ (Finset.mem_insert.mp hMem).elim hab hbNot, hbLow⟩
  have hp1NotEven : ¬ Even (p ++ [a]).length := by
    rw [List.length_append, List.length_singleton, Nat.even_add_one]; exact not_not.mpr hpEven
  have hp2Even : Even ((p ++ [a]) ++ [b]).length := by
    rw [List.length_append, List.length_singleton, Nat.even_add_one]; exact hp1NotEven
  refine ⟨(p ++ [a]) ++ [b], .snoc (.snoc hpValid haAv) hbAv, hp2Even,
    by ext x; simp [← hpSet, or_left_comm], ?_, ?_⟩
  · simp only [firstPlayerStones_snoc, hp1NotEven, hpEven, ↓reduceIte, hpFirst]
    ext x; simp only [Finset.mem_insert, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨Or.inr (Or.inl hx), hx ▸ hca⟩)
        fun ⟨hxS, hcx⟩ ↦ ⟨Or.inr (Or.inr hxS), hcx⟩,
      fun ⟨hMem, hcx⟩ ↦ hMem.elim (fun hxb ↦ Bool.noConfusion ((hxb ▸ hcb).symm.trans hcx))
        fun h' ↦ h'.elim Or.inl fun hxS ↦ Or.inr ⟨hxS, hcx⟩⟩
  · simp only [secondPlayerStones_snoc, hp1NotEven, hpEven, ↓reduceIte, hpSecond]
    ext x; simp only [Finset.mem_insert, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨Or.inl hx, hx ▸ hcb⟩)
        fun ⟨hxS, hcx⟩ ↦ ⟨Or.inr (Or.inr hxS), hcx⟩,
      fun ⟨hMem, hcx⟩ ↦ hMem.elim Or.inl fun h' ↦ h'.elim
        (fun hxa ↦ Bool.noConfusion ((hxa ▸ hca).symm.trans hcx)) fun hxS ↦ Or.inr ⟨hxS, hcx⟩⟩

private lemma HasBalancedPartialPlay.append_indexed_pairs {n d : ℕ} (hd : 1 ≤ d)
    {c : (Fin d → Fin n) → Bool} {S : Finset (Fin d → Fin n)} (hS : HasBalancedPartialPlay c S)
    (r : ℕ) (a b : Fin r → (Fin d → Fin n))
    (haInj : Function.Injective a) (hbInj : Function.Injective b)
    (haNotS : ∀ i, a i ∉ S) (hbNotS : ∀ i, b i ∉ S)
    (hca : ∀ i, c (a i) = true) (hcb : ∀ i, c (b i) = false)
    (haLow : ∀ (i : Fin r) (k : Fin n), k < vertCoord hd (a i) →
      colVertEquiv hd (colProj (a i), k) ∈
        S ∪ (Finset.univ.filter (fun j : Fin r ↦ j.1 < i.1)).image b)
    (hbLow : ∀ (i : Fin r) (k : Fin n), k < vertCoord hd (b i) →
      colVertEquiv hd (colProj (b i), k) ∈ insert (a i) S) :
    HasBalancedPartialPlay c (S ∪ (Finset.univ.image a ∪ Finset.univ.image b)) := by
  let pref (m : ℕ) : Finset (Fin d → Fin n) := S ∪
    ((Finset.univ.filter (fun j : Fin r ↦ j.1 < m)).image a ∪
     (Finset.univ.filter (fun j : Fin r ↦ j.1 < m)).image b)
  have hDisjAB : ∀ i j, a i ≠ b j := fun i j hEq ↦
    Bool.noConfusion ((hca i).symm.trans (hEq ▸ hcb j))
  suffices hAll : ∀ m ≤ r, HasBalancedPartialPlay c (pref m) by
    refine (hAll r le_rfl).congr ?_
    have hUniv : Finset.univ.filter (fun j : Fin r ↦ j.1 < r) = Finset.univ := by ext j; simp
    simp only [pref, hUniv]
  intro m; induction m with
  | zero => intro _; exact hS.congr (by ext x; simp [pref])
  | succ m ih =>
    intro hm; let i₀ : Fin r := ⟨m, hm⟩
    have haNotPref : a i₀ ∉ pref m := by
      simp only [pref, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or]
      refine ⟨haNotS i₀, ?_, ?_⟩
      · rintro ⟨j, hjLt, hEq⟩; exact (Nat.ne_of_lt hjLt) (congr_arg Fin.val (haInj hEq))
      · rintro ⟨j, _, hEq⟩; exact hDisjAB i₀ j hEq.symm
    have hbNotPref : b i₀ ∉ pref m := by
      simp only [pref, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or]
      refine ⟨hbNotS i₀, ?_, ?_⟩
      · rintro ⟨j, _, hEq⟩; exact hDisjAB j i₀ hEq
      · rintro ⟨j, hjLt, hEq⟩; exact (Nat.ne_of_lt hjLt) (congr_arg Fin.val (hbInj hEq))
    have hStep := (ih (Nat.le_of_lt hm)).insert_pair hd haNotPref
      (fun k hk ↦ by
        rcases Finset.mem_union.mp (haLow i₀ k hk) with hInS | hInB
        · exact Finset.mem_union_left _ hInS
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hInB))
      (hDisjAB i₀ i₀).symm hbNotPref
      (fun k hk ↦ by
        rcases Finset.mem_insert.mp (hbLow i₀ k hk) with hEq | hInS
        · exact Finset.mem_insert.mpr (Or.inl hEq)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hInS))
      (hca i₀) (hcb i₀)
    have hFilt : Finset.univ.filter (fun j : Fin r ↦ j.1 < m + 1) =
        insert i₀ (Finset.univ.filter (fun j : Fin r ↦ j.1 < m)) := by
      ext j; simp only [i₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).symm.imp Fin.ext id,
        fun h ↦ h.elim (fun hEq ↦ by rw [hEq]; exact Nat.lt_succ_self m) (by omega)⟩
    refine hStep.congr ?_
    simp only [pref, hFilt, Finset.image_insert]
    ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto

private noncomputable def enumFinset {α : Type*} (s : Finset α) :
    Fin s.card ≃ {x // x ∈ s} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm

private lemma enumFinset_injective {α : Type*} (s : Finset α) :
    Function.Injective (fun i : Fin s.card ↦ (enumFinset s i).1) :=
  fun _ _ h ↦ (enumFinset s).injective (Subtype.ext h)

private lemma image_enumFinset {α : Type*} [DecidableEq α] (s : Finset α) :
    Finset.univ.image (fun i : Fin s.card ↦ (enumFinset s i).1) = s := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (enumFinset s i).2, fun hx ↦ ⟨(enumFinset s).symm ⟨x, hx⟩, by simp⟩⟩

private lemma HasBalancedPartialPlay.union_of_card_eq {n d : ℕ} (hd : 1 ≤ d)
    {c : (Fin d → Fin n) → Bool} {S A B : Finset (Fin d → Fin n)}
    (hS : HasBalancedPartialPlay c S) (hCard : A.card = B.card)
    (hSA : Disjoint S A) (hSB : Disjoint S B)
    (hcA : ∀ x ∈ A, c x = true) (hcB : ∀ y ∈ B, c y = false)
    (hLow : ∀ z ∈ A ∪ B, ∀ k : Fin n, k < vertCoord hd z → colVertEquiv hd (colProj z, k) ∈ S) :
    HasBalancedPartialPlay c (S ∪ (A ∪ B)) := by
  let a (i : Fin A.card) : Fin d → Fin n := (enumFinset A i).1
  let b (i : Fin A.card) : Fin d → Fin n := (enumFinset B (i.cast hCard)).1
  have hImgA : Finset.univ.image a = A := image_enumFinset A
  have hImgB : Finset.univ.image b = B := by
    ext y; simp only [b, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (enumFinset B _).2, fun hy ↦ ?_⟩
    let j := (enumFinset B).symm ⟨y, hy⟩
    exact ⟨j.cast hCard.symm, by simp [j]⟩
  refine (hS.append_indexed_pairs hd A.card a b (enumFinset_injective A)
    (fun i₁ i₂ hEq ↦ Fin.cast_injective hCard (enumFinset_injective B hEq))
    (fun i ↦ Finset.disjoint_right.mp hSA (enumFinset A i).2)
    (fun i ↦ Finset.disjoint_right.mp hSB (enumFinset B _).2)
    (fun i ↦ hcA _ (enumFinset A i).2) (fun i ↦ hcB _ (enumFinset B _).2)
    (fun i k hk ↦ Finset.mem_union_left _
      (hLow _ (Finset.mem_union_left B (enumFinset A i).2) k hk))
    (fun i k hk ↦ Finset.mem_insert_of_mem
      (hLow _ (Finset.mem_union_right A (enumFinset B _).2) k hk))).congr ?_
  rw [hImgA, hImgB]

private lemma card_layer_filter_true_and_false {n d : ℕ} (hd : 1 ≤ d) (sel : Fin n → Bool)
    {C : (Fin (d - 1) → Fin n) → Bool} (hC : IsHalvingColoring C) (i : Fin n) :
    ((gridLayer hd i).filter (fun x ↦ layerCompositeColoring hd sel C x = true)).card =
      (if sel i then (n ^ (d - 1) + 1) / 2 else n ^ (d - 1) / 2) ∧
    ((gridLayer hd i).filter (fun x ↦ layerCompositeColoring hd sel C x = false)).card =
      (if sel i then n ^ (d - 1) / 2 else (n ^ (d - 1) + 1) / 2) := by
  have hFalseC : (Finset.univ.filter (fun u ↦ C u = false)).card = n ^ (d - 1) / 2 := by
    simpa [Fintype.card_fun, Fintype.card_fin] using isHalvingColoring_iff.mp hC
  have hTrueC : (Finset.univ.filter (fun u ↦ C u = true)).card = (n ^ (d - 1) + 1) / 2 := by
    simpa [Fintype.card_fun, Fintype.card_fin] using isHalvingColoring_iff_card_true.mp hC
  have hBij (b : Bool) :
      ((gridLayer hd i).filter (fun x ↦ layerCompositeColoring hd sel C x = b)).card =
        (Finset.univ.filter (fun u : Fin (d - 1) → Fin n ↦
          (if sel i then C u else colorFlip C u) = b)).card :=
    Finset.card_bij (fun x _ ↦ colProj x)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        obtain ⟨hxL, hxb⟩ := Finset.mem_filter.mp hx
        simpa [layerCompositeColoring_def, (mem_gridLayer hd).mp hxL] using hxb⟩)
      (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
        rw [← colVertEquiv_colProj_vertCoord hd x₁, ← colVertEquiv_colProj_vertCoord hd x₂, hEq,
          (mem_gridLayer hd).mp (Finset.mem_filter.mp hx₁).1,
          (mem_gridLayer hd).mp (Finset.mem_filter.mp hx₂).1])
      fun u hu ↦ ⟨colVertEquiv hd (u, i), Finset.mem_filter.mpr
        ⟨(mem_gridLayer hd).mpr (vertCoord_colVertEquiv hd u i), by
          simpa using (Finset.mem_filter.mp hu).2⟩, colProj_colVertEquiv hd u i⟩
  rw [hBij true, hBij false]
  cases sel i <;> simp [hFalseC, hTrueC]

private def prefixBoard {n d : ℕ} (hd : 1 ≤ d) (w : ℕ) : Finset (Fin d → Fin n) :=
  Finset.univ.filter (fun x ↦ (vertCoord hd x).1 < w)

@[simp]
private lemma mem_prefixBoard {n d : ℕ} (hd : 1 ≤ d) {w : ℕ} {x : Fin d → Fin n} :
    x ∈ prefixBoard hd w ↔ (vertCoord hd x).1 < w := by simp [prefixBoard]

private lemma prefixBoard_zero {n d : ℕ} (hd : 1 ≤ d) : prefixBoard (n := n) hd 0 = ∅ := by
  ext x; simp

private lemma prefixBoard_self {n d : ℕ} (hd : 1 ≤ d) :
    prefixBoard (n := n) hd n = Finset.univ := by ext x; simp

private lemma disjoint_prefixBoard_gridLayer {n d : ℕ} (hd : 1 ≤ d) {w : ℕ} (hw : w < n) :
    Disjoint (prefixBoard hd w) (gridLayer hd ⟨w, hw⟩) :=
  Finset.disjoint_left.mpr fun _ hxU hxL ↦ by
    have h1 := (mem_prefixBoard hd).mp hxU; rw [(mem_gridLayer hd).mp hxL] at h1
    exact Nat.lt_irrefl w h1

private lemma mem_terminalPositions_of_valid_univ {n d : ℕ} {c : (Fin d → Fin n) → Bool}
    {p : List (Fin d → Fin n)} (hpValid : (connectTacToeGame n d).IsValidPartialPlay p)
    (hpSet : p.toFinset = Finset.univ)
    (hpFirst : firstPlayerStones p = Finset.univ.filter (fun x ↦ c x = true)) :
    c ∈ (connectTacToeGame n d).terminalPositions := by
  refine RestrictedPositionalGame.mem_terminalPositions _ _ |>.mpr ⟨p, ?_, funext fun x ↦ ?_⟩
  · rw [RestrictedPositionalGame.mem_plays, RestrictedPositionalGame.isValidPlay_def]
    exact ⟨hpValid, by rw [← List.toFinset_card_of_nodup hpValid.nodup, hpSet, Finset.card_univ]⟩
  · cases hcx : c x <;>
      simp [hcx, terminalPosition_eq_false_iff, terminalPosition_eq_true_iff, hpFirst]

private lemma layerCompositeColoring_mem_terminalPositions_even {n d : ℕ} (hd : 2 ≤ d)
    (hEvenN : Even n) {C : (Fin (d - 1) → Fin n) → Bool} (hC : IsHalvingColoring C)
    (sel : Fin n → Bool) :
    layerCompositeColoring (by omega : 1 ≤ d) sel C ∈
      (connectTacToeGame n d).terminalPositions := by
  let hd1 : 1 ≤ d := by omega
  let c := layerCompositeColoring hd1 sel C
  have hEvenM : Even (n ^ (d - 1)) := hEvenN.pow_of_ne_zero (by omega)
  suffices hAll : ∀ w ≤ n, HasBalancedPartialPlay c (prefixBoard hd1 w) by
    obtain ⟨p, hpV, _, hpS, hpF, _⟩ := prefixBoard_self hd1 ▸ hAll n le_rfl
    exact mem_terminalPositions_of_valid_univ hpV hpS hpF
  intro w; induction w with
  | zero => intro _; exact prefixBoard_zero hd1 ▸ hasBalancedPartialPlay_empty c
  | succ w ih =>
    intro hw; let Lw := gridLayer hd1 ⟨w, hw⟩
    let Aw := Lw.filter (fun x ↦ c x = true); let Bw := Lw.filter (fun x ↦ c x = false)
    obtain ⟨hCardA, hCardB⟩ := card_layer_filter_true_and_false hd1 sel hC ⟨w, hw⟩
    have hHalfEq : (n ^ (d - 1) + 1) / 2 = n ^ (d - 1) / 2 := by obtain ⟨m, hm⟩ := hEvenM; omega
    have hCardEq : Aw.card = Bw.card := by dsimp [Aw, Bw, c]; rw [hCardA, hCardB, hHalfEq]
    have hDisj := disjoint_prefixBoard_gridLayer hd1 hw
    refine ((ih (Nat.le_of_lt hw)).union_of_card_eq hd1 hCardEq
      (hDisj.mono_right (Finset.filter_subset _ _)) (hDisj.mono_right (Finset.filter_subset _ _))
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2) (fun _ hy ↦ (Finset.mem_filter.mp hy).2)
      fun z hz k hk ↦ by
        have hzL : z ∈ Lw := (Finset.mem_union.mp hz).elim
          (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).1)
        rw [(mem_gridLayer hd1).mp hzL] at hk
        rw [mem_prefixBoard, vertCoord_colVertEquiv]; exact Fin.lt_def.mp hk).congr ?_
    ext x; simp only [Lw, Aw, Bw, Finset.mem_union, Finset.mem_filter, mem_prefixBoard,
      mem_gridLayer]
    refine ⟨fun h ↦ h.elim (fun _ ↦ by omega) fun h' ↦ h'.elim
      (fun ⟨hEq, _⟩ ↦ by rw [hEq]; exact Nat.lt_succ_self w)
      fun ⟨hEq, _⟩ ↦ by rw [hEq]; exact Nat.lt_succ_self w, fun hLtSucc ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hLtSucc with hLt | hEq
    · exact Or.inl hLt
    · cases c x <;> [exact Or.inr (Or.inr ⟨Fin.ext hEq, rfl⟩);
        exact Or.inr (Or.inl ⟨Fin.ext hEq, rfl⟩)]

private def layerUp {n d : ℕ} (hd : 1 ≤ d) {w : ℕ} (hw : w < n) (x : Fin d → Fin n) :
    Fin d → Fin n := colVertEquiv hd (colProj x, ⟨w, hw⟩)

private lemma layerUp_injOn {n d : ℕ} (hd : 1 ≤ d) {w : ℕ} (hw : w < n) {i : Fin n}
    {X : Finset (Fin d → Fin n)} (hX : X ⊆ gridLayer hd i) :
    Set.InjOn (layerUp hd hw) X := fun x₁ hx₁ x₂ hx₂ hEq ↦ by
  have hc : colProj x₁ = colProj x₂ := by
    simpa [layerUp, colProj_colVertEquiv] using congr_arg colProj hEq
  rw [← colVertEquiv_colProj_vertCoord hd x₁, ← colVertEquiv_colProj_vertCoord hd x₂, hc,
    (mem_gridLayer hd).mp (hX hx₁), (mem_gridLayer hd).mp (hX hx₂)]

private lemma layerUp_low {n d : ℕ} (hd : 1 ≤ d) {w : ℕ} (hw1 : 1 ≤ w) (hw : w < n)
    {S : Finset (Fin d → Fin n)} {x : Fin d → Fin n}
    (hxV : vertCoord hd x = ⟨w - 1, by omega⟩)
    (hBelow : ∀ k : Fin n, k.1 < w - 1 → colVertEquiv hd (colProj x, k) ∈ S) :
    ∀ k : Fin n, k < vertCoord hd (layerUp hd hw x) →
      colVertEquiv hd (colProj (layerUp hd hw x), k) ∈ insert x S := fun k hk ↦ by
  have hkVal : k.1 < w := by simpa [layerUp, vertCoord_colVertEquiv] using Fin.lt_def.mp hk
  simp only [layerUp, colProj_colVertEquiv]
  rcases Nat.lt_succ_iff_lt_or_eq.mp (show k.1 < (w - 1) + 1 by omega) with hkLt | hkEq
  · exact Finset.mem_insert_of_mem (hBelow k hkLt)
  · have hkFin : k = vertCoord hd x := Fin.ext (by rw [hxV]; exact hkEq)
    exact Finset.mem_insert.mpr (Or.inl (by rw [hkFin, colVertEquiv_colProj_vertCoord]))

private lemma layerCompositeColoring_layerUp {n d : ℕ} (hd : 1 ≤ d) (sel : Fin n → Bool)
    (C : (Fin (d - 1) → Fin n) → Bool) {w : ℕ} (hw : w < n) {i : Fin n}
    {x : Fin d → Fin n} (hx : x ∈ gridLayer hd i) :
    layerCompositeColoring hd sel C (layerUp hd hw x) =
      if sel i = sel ⟨w, hw⟩ then layerCompositeColoring hd sel C x
      else !(layerCompositeColoring hd sel C x) := by
  rw [layerUp, layerCompositeColoring_colVertEquiv, layerCompositeColoring_def,
    (mem_gridLayer hd).mp hx]
  cases sel i <;> cases sel ⟨w, hw⟩ <;> simp [colorFlip_apply]

private def prefixSelCnt {n : ℕ} (sel : Fin n → Bool) (b : Bool) (w : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ i.1 < w ∧ sel i = b)).card

private def prefixSelDiff {n : ℕ} (sel : Fin n → Bool) (w : ℕ) : ℤ :=
  (prefixSelCnt sel true w : ℤ) - (prefixSelCnt sel false w : ℤ)

private lemma prefixSelDiff_zero {n : ℕ} (sel : Fin n → Bool) : prefixSelDiff sel 0 = 0 := by
  simp [prefixSelDiff, prefixSelCnt]

private lemma prefixSelCnt_self {n : ℕ} (sel : Fin n → Bool) (b : Bool) :
    prefixSelCnt sel b n = (Finset.univ.filter (fun i : Fin n ↦ sel i = b)).card := by
  dsimp [prefixSelCnt]; congr 1; ext i; simp

private lemma prefixSelCnt_succ {n : ℕ} (sel : Fin n → Bool) (b : Bool) {w : ℕ} (hw : w < n) :
    prefixSelCnt sel b (w + 1) = prefixSelCnt sel b w + (if sel ⟨w, hw⟩ = b then 1 else 0) := by
  dsimp [prefixSelCnt]
  by_cases hsb : sel ⟨w, hw⟩ = b
  · have hEq : Finset.univ.filter (fun i : Fin n ↦ i.1 < w + 1 ∧ sel i = b) =
        insert ⟨w, hw⟩ (Finset.univ.filter (fun i : Fin n ↦ i.1 < w ∧ sel i = b)) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hlt, hs⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h ↦ Or.inr ⟨h, hs⟩)
        (fun h ↦ Or.inl (Fin.ext h)), fun h ↦ h.elim
        (fun hEq ↦ ⟨by rw [hEq]; exact Nat.lt_succ_self w, hEq ▸ hsb⟩)
        fun ⟨hlt, hs⟩ ↦ ⟨by omega, hs⟩⟩
    rw [hEq, Finset.card_insert_of_notMem (by simp)]; simp only [hsb, ↓reduceIte]
  · have hEq : Finset.univ.filter (fun i : Fin n ↦ i.1 < w + 1 ∧ sel i = b) =
        Finset.univ.filter (fun i : Fin n ↦ i.1 < w ∧ sel i = b) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hlt, hs⟩ ↦ ⟨?_, hs⟩, fun ⟨hlt, hs⟩ ↦ ⟨by omega, hs⟩⟩
      exact (Nat.lt_succ_iff_lt_or_eq.mp hlt).resolve_right fun hVal ↦
        hsb ((Fin.ext hVal : i = ⟨w, hw⟩) ▸ hs)
    rw [hEq]; simp only [hsb, ↓reduceIte, add_zero]

private lemma prefixSelDiff_succ {n : ℕ} (sel : Fin n → Bool) {w : ℕ} (hw : w < n) :
    prefixSelDiff sel (w + 1) = prefixSelDiff sel w + (if sel ⟨w, hw⟩ then 1 else -1) := by
  dsimp [prefixSelDiff]; rw [prefixSelCnt_succ sel true hw, prefixSelCnt_succ sel false hw]
  cases sel ⟨w, hw⟩ <;> simp <;> omega

private lemma prefixSelCnt_le_total {n : ℕ} (sel : Fin n → Bool) (b : Bool) (w : ℕ) :
    prefixSelCnt sel b w ≤ (Finset.univ.filter (fun i : Fin n ↦ sel i = b)).card :=
  Finset.card_le_card fun _ hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩

private lemma prefixSelCnt_add_one_le_of_eq {n : ℕ} (sel : Fin n → Bool) (b : Bool) {w : ℕ}
    (hw : w < n) (hsb : sel ⟨w, hw⟩ = b) :
    prefixSelCnt sel b w + 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ sel i = b)).card := by
  have hSub : Finset.univ.filter (fun i : Fin n ↦ i.1 < w ∧ sel i = b) ⊆
      (Finset.univ.filter (fun i : Fin n ↦ sel i = b)).erase ⟨w, hw⟩ := fun i hi ↦ by
    obtain ⟨_, hiLt, his⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨fun hEq ↦ by simp [hEq] at hiLt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩⟩
  have hMem : (⟨w, hw⟩ : Fin n) ∈ Finset.univ.filter (fun i : Fin n ↦ sel i = b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsb⟩
  have hLe := Finset.card_le_card hSub; rw [Finset.card_erase_of_mem hMem] at hLe
  have hPos := Finset.card_pos.mpr ⟨(⟨w, hw⟩ : Fin n), hMem⟩
  dsimp [prefixSelCnt] at hLe ⊢; omega

private lemma one_le_prefixSelCnt_of_prev {n : ℕ} (sel : Fin n → Bool) (b : Bool) {w : ℕ}
    (hw1 : 1 ≤ w) (hw : w < n) (hprev : sel ⟨w - 1, by omega⟩ = b) :
    1 ≤ prefixSelCnt sel b w :=
  Finset.card_pos.mpr ⟨⟨w - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    show (⟨w - 1, _⟩ : Fin n).1 < w by dsimp; omega, hprev⟩⟩

private lemma absorb_false_leftover_aux {n d k : ℕ} (hd : 2 ≤ d)
    (hkHalf1 : k ≤ n ^ (d - 1) / 2) (hkHalf2 : k + 1 ≤ (n ^ (d - 1) + 1) / 2)
    {C : (Fin (d - 1) → Fin n) → Bool} (hC : IsHalvingColoring C) {sel : Fin n → Bool}
    (hFalse : (Finset.univ.filter (fun i ↦ sel i = false)).card = k)
    {w : ℕ} (hw1 : 1 ≤ w) (hw : w < n) {X : Finset (Fin d → Fin n)}
    (hXSubU : X ⊆ prefixBoard (by omega : 1 ≤ d) w)
    (hXLayer : X ⊆ gridLayer (by omega : 1 ≤ d) ⟨w - 1, by omega⟩)
    (hBal : HasBalancedPartialPlay (layerCompositeColoring (by omega : 1 ≤ d) sel C)
      (prefixBoard (by omega : 1 ≤ d) w \ X))
    (hXCard : X.card = (prefixSelDiff sel w).natAbs) (hXPos : 0 < X.card)
    (hΔNeg : ¬ 0 ≤ prefixSelDiff sel w)
    (hXFalse : ∀ x ∈ X, layerCompositeColoring (by omega : 1 ≤ d) sel C x = false)
    (hLowBelow : ∀ x ∈ X, ∀ q : Fin n, q.1 < w - 1 →
      colVertEquiv (by omega : 1 ≤ d) (colProj x, q) ∈ prefixBoard (by omega : 1 ≤ d) w \ X)
    (hLowX : ∀ x ∈ X, ∀ q : Fin n, q < vertCoord (by omega : 1 ≤ d) x →
      colVertEquiv (by omega : 1 ≤ d) (colProj x, q) ∈ prefixBoard (by omega : 1 ≤ d) w \ X)
    (hLowLwNotUp : ∀ z ∈ gridLayer (by omega : 1 ≤ d) ⟨w, hw⟩,
      z ∉ X.image (layerUp (by omega : 1 ≤ d) hw) →
      ∀ q : Fin n, q < vertCoord (by omega : 1 ≤ d) z →
        colVertEquiv (by omega : 1 ≤ d) (colProj z, q) ∈ prefixBoard (by omega : 1 ≤ d) w \ X) :
    ∃ Z ⊆ (gridLayer (by omega : 1 ≤ d) ⟨w, hw⟩).filter
        (fun x ↦ layerCompositeColoring (by omega : 1 ≤ d) sel C x = true),
      Z.card = X.card ∧
      HasBalancedPartialPlay (layerCompositeColoring (by omega : 1 ≤ d) sel C)
        (prefixBoard (by omega : 1 ≤ d) w ∪ Z) := by
  let hd1 : 1 ≤ d := by omega
  let c := layerCompositeColoring hd1 sel C
  let Lw := gridLayer hd1 ⟨w, hw⟩
  set Aw := Lw.filter (fun x ↦ c x = true)
  have hDisjSLw : Disjoint (prefixBoard hd1 w \ X) Lw :=
    (disjoint_prefixBoard_gridLayer hd1 hw).mono_left Finset.sdiff_subset
  have hUpSubLw : X.image (layerUp hd1 hw) ⊆ Lw := fun z hz ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact (mem_gridLayer hd1).mpr (vertCoord_colVertEquiv hd1 _ _)
  have hUnionSdiff {Q : Finset (Fin d → Fin n)} :
      (prefixBoard hd1 w \ X) ∪ (Q ∪ X) = prefixBoard hd1 w ∪ Q := by
    ext z; simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) fun h2 ↦ h2.elim Or.inr (Or.inl ∘ @hXSubU z),
      fun h ↦ h.elim (fun hU ↦ (em (z ∈ X)).elim (Or.inr ∘ Or.inr) fun hx ↦ Or.inl ⟨hU, hx⟩)
        (Or.inr ∘ Or.inl)⟩
  have hDiffDef : prefixSelDiff sel w =
      (prefixSelCnt sel true w : ℤ) - (prefixSelCnt sel false w : ℤ) := rfl
  have hAwEq := (card_layer_filter_true_and_false hd1 sel hC ⟨w, hw⟩).1
  by_cases hSameSel : sel ⟨w - 1, by omega⟩ = sel ⟨w, hw⟩
  · have hAwNotUp : ∀ z ∈ Aw, z ∉ X.image (layerUp hd1 hw) := fun z hz hIn ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hIn
      have hF : c (layerUp hd1 hw x) = false := by
        simp [c, layerCompositeColoring_layerUp hd1 sel C hw (hXLayer hx), hSameSel, hXFalse x hx]
      exact Bool.noConfusion (((Finset.mem_filter.mp hz).2).symm.trans hF)
    have hRLeAw : X.card ≤ Aw.card := by
      have hfLe := prefixSelCnt_le_total sel false w; rw [hFalse] at hfLe
      change X.card ≤ (Lw.filter (fun x ↦ c x = true)).card; rw [hAwEq]; split_ifs <;> omega
    obtain ⟨Z, hZSubAw, hZCard⟩ := Finset.exists_subset_card_eq hRLeAw
    have hZLw := hZSubAw.trans (Finset.filter_subset _ _)
    exact ⟨Z, hZSubAw, hZCard, (hBal.union_of_card_eq hd1 hZCard
      (hDisjSLw.mono_right hZLw) Finset.sdiff_disjoint
      (fun z hz ↦ (Finset.mem_filter.mp (hZSubAw hz)).2)
      hXFalse fun z hz q hq ↦ (Finset.mem_union.mp hz).elim
        (fun hzZ ↦ hLowLwNotUp z (hZLw hzZ) (hAwNotUp z (hZSubAw hzZ)) q hq)
        fun hzX ↦ hLowX z hzX q hq).congr hUnionSdiff⟩
  · have hUpTrue : ∀ x ∈ X, c (layerUp hd1 hw x) = true := fun x hx ↦ by
      simp [c, layerCompositeColoring_layerUp hd1 sel C hw (hXLayer hx), hSameSel, hXFalse x hx]
    have hUpSubAw : X.image (layerUp hd1 hw) ⊆ Aw := fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨hUpSubLw hz, hUpTrue x hx⟩
    have hRLtAw : X.card < Aw.card := by
      have hfLe := prefixSelCnt_le_total sel false w; rw [hFalse] at hfLe
      change X.card < (Lw.filter (fun x ↦ c x = true)).card; rw [hAwEq]
      cases hsw : sel ⟨w, hw⟩
      · have hfLt := prefixSelCnt_add_one_le_of_eq sel false hw hsw; rw [hFalse] at hfLt
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega
    obtain ⟨t₀, ht₀Diff⟩ := Finset.card_pos.mp (show 0 < (Aw \ X.image (layerUp hd1 hw)).card by
      rw [Finset.card_sdiff_of_subset hUpSubAw,
        Finset.card_image_of_injOn (layerUp_injOn hd1 hw hXLayer)]; omega)
    obtain ⟨ht₀Aw, ht₀NotUp⟩ := Finset.mem_sdiff.mp ht₀Diff
    let xFn (i : Fin X.card) : Fin d → Fin n := (enumFinset X i).1
    have hxFnMem (i : Fin X.card) : xFn i ∈ X := (enumFinset X i).2
    have hxFnInj : Function.Injective xFn := enumFinset_injective X
    let aFn (i : Fin X.card) : Fin d → Fin n :=
      if hi : i.1 = 0 then t₀ else layerUp hd1 hw (xFn ⟨i.1 - 1, by omega⟩)
    have haFnSubAw (i : Fin X.card) : aFn i ∈ Aw := by
      dsimp [aFn]; split_ifs
      · exact ht₀Aw
      · exact hUpSubAw (Finset.mem_image_of_mem _ (hxFnMem _))
    have haFnInj : Function.Injective aFn := fun i₁ i₂ hEq ↦ by
      dsimp [aFn] at hEq; split_ifs at hEq with h₁ h₂ h₂
      · exact Fin.ext (h₁.trans h₂.symm)
      · exact absurd (hEq ▸ Finset.mem_image_of_mem _ (hxFnMem _)) ht₀NotUp
      · exact absurd (hEq.symm ▸ Finset.mem_image_of_mem _ (hxFnMem _)) ht₀NotUp
      · have hIdx := Fin.mk.inj (hxFnInj
          (layerUp_injOn hd1 hw hXLayer (hxFnMem _) (hxFnMem _) hEq))
        exact Fin.ext (by omega)
    have hPair := hBal.append_indexed_pairs hd1 X.card aFn xFn haFnInj hxFnInj
      (fun i ↦ Finset.disjoint_right.mp hDisjSLw (Finset.mem_filter.mp (haFnSubAw i)).1)
      (fun i ↦ Finset.disjoint_right.mp Finset.sdiff_disjoint (hxFnMem i))
      (fun i ↦ (Finset.mem_filter.mp (haFnSubAw i)).2) (fun i ↦ hXFalse _ (hxFnMem i))
      (fun i q hq ↦ by
        by_cases hi0 : i.1 = 0
        · have haEq : aFn i = t₀ := by simp [aFn, hi0]
          rw [haEq] at hq ⊢
          exact Finset.mem_union_left _
            (hLowLwNotUp t₀ (Finset.mem_filter.mp ht₀Aw).1 ht₀NotUp q hq)
        · have haEq : aFn i = layerUp hd1 hw (xFn ⟨i.1 - 1, by omega⟩) := by simp [aFn, hi0]
          rw [haEq] at hq ⊢
          rcases Finset.mem_insert.mp (layerUp_low hd1 hw1 hw
            ((mem_gridLayer hd1).mp (hXLayer (hxFnMem _))) (hLowBelow _ (hxFnMem _)) q hq)
            with hTop | hInS
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i.1 - 1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, hTop.symm⟩)
          · exact Finset.mem_union_left _ hInS)
      (fun i q hq ↦ Finset.mem_insert_of_mem (hLowX _ (hxFnMem i) q hq))
    exact ⟨Finset.univ.image aFn,
      fun z hz ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz; exact haFnSubAw i,
      by rw [Finset.card_image_of_injective _ haFnInj, Finset.card_fin],
      hPair.congr (by rw [image_enumFinset X]; exact hUnionSdiff)⟩

private lemma absorb_layer_leftover {n d k : ℕ} (hd : 2 ≤ d) (hnEq : n = 2 * k + 1)
    (hk1 : 1 ≤ k) {C : (Fin (d - 1) → Fin n) → Bool} (hC : IsHalvingColoring C)
    {sel : Fin n → Bool}
    (hTrue : (Finset.univ.filter (fun i ↦ sel i = true)).card = k + 1)
    (hFalse : (Finset.univ.filter (fun i ↦ sel i = false)).card = k)
    {w : ℕ} (hw : w < n) {X : Finset (Fin d → Fin n)}
    (hXSubU : X ⊆ prefixBoard (by omega : 1 ≤ d) w)
    (hXVert : ∀ x ∈ X, (vertCoord (by omega : 1 ≤ d) x).1 = w - 1)
    (hBal : HasBalancedPartialPlay (layerCompositeColoring (by omega : 1 ≤ d) sel C)
      (prefixBoard (by omega : 1 ≤ d) w \ X))
    (hXCard : X.card = (prefixSelDiff sel w).natAbs)
    (hXColor : ∀ x ∈ X, layerCompositeColoring (by omega : 1 ≤ d) sel C x =
      decide (0 ≤ prefixSelDiff sel w)) :
    let hd1 : 1 ≤ d := by omega
    let c := layerCompositeColoring hd1 sel C
    let Lw := gridLayer hd1 ⟨w, hw⟩
    ∃ P ⊆ Lw, HasBalancedPartialPlay c (prefixBoard hd1 w ∪ P) ∧
      (((Lw.filter (fun x ↦ c x = true)) \ P).card : ℤ) -
        (((Lw.filter (fun x ↦ c x = false)) \ P).card : ℤ) = prefixSelDiff sel (w + 1) := by
  intro hd1 c Lw
  set Aw := Lw.filter (fun x ↦ c x = true)
  set Bw := Lw.filter (fun x ↦ c x = false)
  have hOddM : Odd (n ^ (d - 1)) := Odd.pow ⟨k, hnEq⟩
  have hMGeN : n ≤ n ^ (d - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n) (by omega : 1 ≤ d - 1)
  have hkHalf1 : k ≤ n ^ (d - 1) / 2 := by obtain ⟨m, hm⟩ := hOddM; omega
  have hkHalf2 : k + 1 ≤ (n ^ (d - 1) + 1) / 2 := by obtain ⟨m, hm⟩ := hOddM; omega
  obtain ⟨hAwEq, hBwEq⟩ := card_layer_filter_true_and_false hd1 sel hC ⟨w, hw⟩
  have hAwBwDiff : (Aw.card : ℤ) - (Bw.card : ℤ) = if sel ⟨w, hw⟩ then 1 else -1 := by
    change ((Lw.filter (fun x ↦ c x = true)).card : ℤ) -
      ((Lw.filter (fun x ↦ c x = false)).card : ℤ) = _
    rw [hAwEq, hBwEq]; obtain ⟨m, hm⟩ := hOddM
    cases sel ⟨w, hw⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hΔStep := prefixSelDiff_succ sel hw
  rcases Nat.eq_zero_or_pos X.card with hX0 | hXPos
  · refine ⟨∅, Finset.empty_subset _, by simpa [Finset.card_eq_zero.mp hX0] using hBal, ?_⟩
    have hΔ0 : prefixSelDiff sel w = 0 := by omega
    simp only [Finset.sdiff_empty, hAwBwDiff, hΔStep, hΔ0, zero_add]
  · have hw1 : 1 ≤ w := by
      by_contra hw0; have hwz : w = 0 := by omega
      subst hwz; rw [prefixSelDiff_zero] at hXCard; omega
    have hXLayer : X ⊆ gridLayer hd1 ⟨w - 1, by omega⟩ := fun x hx ↦
      (mem_gridLayer hd1).mpr (Fin.ext (hXVert x hx))
    have hLowBelow : ∀ x ∈ X, ∀ q : Fin n, q.1 < w - 1 →
        colVertEquiv hd1 (colProj x, q) ∈ prefixBoard hd1 w \ X := fun _ _ q hq ↦
      Finset.mem_sdiff.mpr ⟨(mem_prefixBoard hd1).mpr (by rw [vertCoord_colVertEquiv]; omega),
        fun hInX ↦ by have := hXVert _ hInX; rw [vertCoord_colVertEquiv] at this; omega⟩
    have hLowX : ∀ x ∈ X, ∀ q : Fin n, q < vertCoord hd1 x →
        colVertEquiv hd1 (colProj x, q) ∈ prefixBoard hd1 w \ X := fun x hx q hq ↦
      hLowBelow x hx q (by have := hXVert x hx; have := Fin.lt_def.mp hq; omega)
    have hLowLwNotUp : ∀ z ∈ Lw, z ∉ X.image (layerUp hd1 hw) → ∀ q : Fin n, q < vertCoord hd1 z →
        colVertEquiv hd1 (colProj z, q) ∈ prefixBoard hd1 w \ X := fun z hz hzNot q hq ↦ by
      have hvz : vertCoord hd1 z = ⟨w, hw⟩ := (mem_gridLayer hd1).mp hz; rw [hvz] at hq
      refine Finset.mem_sdiff.mpr ⟨(mem_prefixBoard hd1).mpr
        (by rw [vertCoord_colVertEquiv]; exact Fin.lt_def.mp hq), fun hInX ↦ hzNot ?_⟩
      exact Finset.mem_image.mpr ⟨colVertEquiv hd1 (colProj z, q), hInX, by simp [layerUp, ← hvz]⟩
    by_cases hΔNonneg : 0 ≤ prefixSelDiff sel w
    · have hXTrue : ∀ x ∈ X, c x = true := fun x hx ↦ by simpa [hΔNonneg] using hXColor x hx
      have hDisjSLw : Disjoint (prefixBoard hd1 w \ X) Lw :=
        (disjoint_prefixBoard_gridLayer hd1 hw).mono_left Finset.sdiff_subset
      suffices hExY : ∃ Y ⊆ Bw, Y.card = X.card ∧
          HasBalancedPartialPlay c (prefixBoard hd1 w ∪ Y) by
        obtain ⟨Y, hYSubBw, hYCard, hBalY⟩ := hExY
        have hAwDisj : Aw \ Y = Aw := Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_left.mpr fun z hzA hzY ↦ Bool.noConfusion
            (((Finset.mem_filter.mp hzA).2).symm.trans (Finset.mem_filter.mp (hYSubBw hzY)).2))
        have hXLeBw : X.card ≤ Bw.card := hYCard ▸ Finset.card_le_card hYSubBw
        refine ⟨Y, hYSubBw.trans (Finset.filter_subset _ _), hBalY, ?_⟩
        rw [hAwDisj, Finset.card_sdiff_of_subset hYSubBw, hYCard]; omega
      by_cases hSameSel : sel ⟨w - 1, by omega⟩ = sel ⟨w, hw⟩
      · have hBwNotUp : ∀ y ∈ Bw, y ∉ X.image (layerUp hd1 hw) := fun y hy hIn ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hIn
          have hT : c (layerUp hd1 hw x) = true := by
            simp [c, layerCompositeColoring_layerUp hd1 sel C hw (hXLayer hx), hSameSel,
              hXTrue x hx]
          exact Bool.noConfusion (hT.symm.trans (Finset.mem_filter.mp hy).2)
        have hRLeBw : X.card ≤ Bw.card := by
          have hDiffDef : prefixSelDiff sel w =
              (prefixSelCnt sel true w : ℤ) - (prefixSelCnt sel false w : ℤ) := rfl
          have hcLe := prefixSelCnt_le_total sel true w; rw [hTrue] at hcLe
          change X.card ≤ (Lw.filter (fun x ↦ c x = false)).card; rw [hBwEq]
          cases hsw : sel ⟨w, hw⟩
          · have hfGe := one_le_prefixSelCnt_of_prev sel false hw1 hw (hSameSel.trans hsw)
            simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · have hcLt := prefixSelCnt_add_one_le_of_eq sel true hw hsw; rw [hTrue] at hcLt
            simp only [↓reduceIte]; omega
        obtain ⟨Y, hYSubBw, hYCard⟩ := Finset.exists_subset_card_eq hRLeBw
        have hYLw := hYSubBw.trans (Finset.filter_subset _ _)
        refine ⟨Y, hYSubBw, hYCard, (hBal.union_of_card_eq hd1 hYCard.symm Finset.sdiff_disjoint
          (hDisjSLw.mono_right hYLw) hXTrue (fun y hy ↦ (Finset.mem_filter.mp (hYSubBw hy)).2)
          fun z hz q hq ↦ (Finset.mem_union.mp hz).elim (fun hzX ↦ hLowX z hzX q hq)
            fun hzY ↦ hLowLwNotUp z (hYLw hzY) (hBwNotUp z (hYSubBw hzY)) q hq).congr ?_⟩
        rw [← Finset.union_assoc, Finset.sdiff_union_of_subset hXSubU]
      · have hUpFalse : ∀ x ∈ X, c (layerUp hd1 hw x) = false := fun x hx ↦ by
          simp [c, layerCompositeColoring_layerUp hd1 sel C hw (hXLayer hx), hSameSel, hXTrue x hx]
        have hUpSubBw : X.image (layerUp hd1 hw) ⊆ Bw := fun z hz ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_filter.mpr ⟨(mem_gridLayer hd1).mpr (vertCoord_colVertEquiv hd1 _ _),
            hUpFalse x hx⟩
        let xFn (i : Fin X.card) : Fin d → Fin n := (enumFinset X i).1
        have hxFnMem (i : Fin X.card) : xFn i ∈ X := (enumFinset X i).2
        have hxFnInj : Function.Injective xFn := enumFinset_injective X
        have hPair := hBal.append_indexed_pairs hd1 X.card xFn (fun i ↦ layerUp hd1 hw (xFn i))
          hxFnInj (fun _ _ hEq ↦ hxFnInj (layerUp_injOn hd1 hw hXLayer (hxFnMem _) (hxFnMem _) hEq))
          (fun i ↦ Finset.disjoint_right.mp Finset.sdiff_disjoint (hxFnMem i))
          (fun i ↦ Finset.disjoint_right.mp hDisjSLw ((Finset.mem_filter.mp
            (hUpSubBw (Finset.mem_image_of_mem _ (hxFnMem i)))).1))
          (fun i ↦ hXTrue _ (hxFnMem i)) (fun i ↦ hUpFalse _ (hxFnMem i))
          (fun i q hq ↦ Finset.mem_union_left _ (hLowX _ (hxFnMem i) q hq))
          (fun i q hq ↦ layerUp_low hd1 hw1 hw ((mem_gridLayer hd1).mp (hXLayer (hxFnMem i)))
            (hLowBelow _ (hxFnMem i)) q hq)
        have hImgUp : Finset.univ.image (fun i ↦ layerUp hd1 hw (xFn i)) =
            X.image (layerUp hd1 hw) := by
          conv_rhs => rw [← image_enumFinset X, Finset.image_image]
          rfl
        refine ⟨X.image (layerUp hd1 hw), hUpSubBw,
          Finset.card_image_of_injOn (layerUp_injOn hd1 hw hXLayer), hPair.congr ?_⟩
        rw [image_enumFinset X, hImgUp, ← Finset.union_assoc, Finset.sdiff_union_of_subset hXSubU]
    · obtain ⟨Z, hZSubAw, hZCard, hBalZ⟩ := absorb_false_leftover_aux hd hkHalf1 hkHalf2 hC
        hFalse hw1 hw hXSubU hXLayer hBal hXCard hXPos hΔNonneg
        (fun x hx ↦ by simpa [hΔNonneg] using hXColor x hx) hLowBelow hLowX hLowLwNotUp
      have hZSubAw' : Z ⊆ Aw := hZSubAw
      have hBwDisj : Bw \ Z = Bw := Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_left.mpr fun z hzB hzZ ↦ Bool.noConfusion
          (((Finset.mem_filter.mp hzB).2).symm.trans (Finset.mem_filter.mp (hZSubAw' hzZ)).2))
      have hXLeAw : X.card ≤ Aw.card := hZCard ▸ Finset.card_le_card hZSubAw'
      refine ⟨Z, hZSubAw'.trans (Finset.filter_subset _ _), hBalZ, ?_⟩
      rw [Finset.card_sdiff_of_subset hZSubAw', hZCard, hBwDisj]; omega

private lemma finish_layer_pairing {n d : ℕ} (hd : 1 ≤ d) {c : (Fin d → Fin n) → Bool}
    {w : ℕ} (hw : w < n) {P : Finset (Fin d → Fin n)} (hPSubLw : P ⊆ gridLayer hd ⟨w, hw⟩)
    (hBalP : HasBalancedPartialPlay c (prefixBoard hd w ∪ P)) {δ : ℤ}
    (hRemDiff : ((((gridLayer hd ⟨w, hw⟩).filter (fun x ↦ c x = true)) \ P).card : ℤ) -
      ((((gridLayer hd ⟨w, hw⟩).filter (fun x ↦ c x = false)) \ P).card : ℤ) = δ) :
    ∃ X' ⊆ prefixBoard hd (w + 1),
      (∀ x ∈ X', (vertCoord hd x).1 = w) ∧
      HasBalancedPartialPlay c (prefixBoard hd (w + 1) \ X') ∧
      X'.card = δ.natAbs ∧ (∀ x ∈ X', c x = decide (0 ≤ δ)) := by
  set Lw := gridLayer hd ⟨w, hw⟩
  set Arem := (Lw.filter (fun x ↦ c x = true)) \ P
  set Brem := (Lw.filter (fun x ↦ c x = false)) \ P
  have hPartLw : Lw \ P = Arem ∪ Brem := by
    ext z; simp only [Arem, Brem, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
    refine ⟨fun ⟨hzL, hzNotP⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨⟨hzL, _⟩, hzNotP⟩ ↦ ⟨hzL, hzNotP⟩)
      fun ⟨⟨hzL, _⟩, hzNotP⟩ ↦ ⟨hzL, hzNotP⟩⟩
    cases c z
    · exact Or.inr ⟨⟨hzL, rfl⟩, hzNotP⟩
    · exact Or.inl ⟨⟨hzL, rfl⟩, hzNotP⟩
  have hDisjAB : Disjoint Arem Brem := Finset.disjoint_left.mpr fun z hzA hzB ↦ Bool.noConfusion
    (((Finset.mem_filter.mp (Finset.mem_sdiff.mp hzA).1).2).symm.trans
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzB).1).2)
  have hPairCommon (X' : Finset (Fin d → Fin n)) (hX'Sub : X' ⊆ Lw \ P)
      (hCardEq : (Arem \ X').card = (Brem \ X').card) :
      HasBalancedPartialPlay c (prefixBoard hd (w + 1) \ X') := by
    have hDisjUP : Disjoint (prefixBoard hd w ∪ P) (Lw \ P) :=
      Finset.disjoint_left.mpr fun z hzUP hzRem ↦ by
        obtain ⟨hzLw, hzNotP⟩ := Finset.mem_sdiff.mp hzRem
        exact (Finset.mem_union.mp hzUP).elim
          (fun hzU ↦ Finset.disjoint_left.mp (disjoint_prefixBoard_gridLayer hd hw) hzU hzLw) hzNotP
    refine (hBalP.union_of_card_eq hd hCardEq
      (hDisjUP.mono_right (Finset.sdiff_subset.trans (hPartLw ▸ Finset.subset_union_left)))
      (hDisjUP.mono_right (Finset.sdiff_subset.trans (hPartLw ▸ Finset.subset_union_right)))
      (fun z hz ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1).2)
      (fun z hz ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1).2)
      fun z hz q hq ↦ by
        have hzRem : z ∈ Lw \ P := hPartLw ▸ (Finset.mem_union.mp hz).elim
          (fun h ↦ Finset.mem_union_left _ (Finset.sdiff_subset h))
          (fun h ↦ Finset.mem_union_right _ (Finset.sdiff_subset h))
        rw [(mem_gridLayer hd).mp (Finset.mem_sdiff.mp hzRem).1] at hq
        exact Finset.mem_union_left P ((mem_prefixBoard hd).mpr
          (by rw [vertCoord_colVertEquiv]; exact Fin.lt_def.mp hq))).congr ?_
    rw [← Finset.union_sdiff_distrib, ← hPartLw]
    ext z; simp only [Lw, Finset.mem_union, Finset.mem_sdiff, mem_prefixBoard, mem_gridLayer]
    constructor
    · rintro ((hzLt | hzP) | ⟨⟨hzEq, _⟩, hzNotX'⟩)
      · refine ⟨by omega, fun hzX' ↦ ?_⟩
        rw [(mem_gridLayer hd).mp (Finset.mem_sdiff.mp (hX'Sub hzX')).1] at hzLt
        exact Nat.lt_irrefl w hzLt
      · exact ⟨by rw [(mem_gridLayer hd).mp (hPSubLw hzP)]; exact Nat.lt_succ_self w,
          fun hzX' ↦ (Finset.mem_sdiff.mp (hX'Sub hzX')).2 hzP⟩
      · exact ⟨by rw [hzEq]; exact Nat.lt_succ_self w, hzNotX'⟩
    · rintro ⟨hzLtSucc, hzNotX'⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hzLtSucc with hzLt | hzEq
      · exact Or.inl (Or.inl hzLt)
      · exact (em (z ∈ P)).elim (Or.inl ∘ Or.inr) fun hzP ↦ Or.inr ⟨⟨Fin.ext hzEq, hzP⟩, hzNotX'⟩
  by_cases hδNonneg : 0 ≤ δ
  · obtain ⟨X', hX'SubA, hX'Card⟩ := Finset.exists_subset_card_eq (by omega : δ.natAbs ≤ Arem.card)
    have hX'SubRem : X' ⊆ Lw \ P := hX'SubA.trans (hPartLw ▸ Finset.subset_union_left)
    have hBDisj : Brem \ X' = Brem :=
      Finset.sdiff_eq_self_of_disjoint (hDisjAB.symm.mono_right hX'SubA)
    refine ⟨X', fun z hz ↦ (mem_prefixBoard hd).mpr (by
        rw [(mem_gridLayer hd).mp (Finset.mem_sdiff.mp (hX'SubRem hz)).1]
        exact Nat.lt_succ_self w),
      fun z hz ↦ by rw [(mem_gridLayer hd).mp (Finset.mem_sdiff.mp (hX'SubRem hz)).1],
      hPairCommon X' hX'SubRem (by
        rw [hBDisj, Finset.card_sdiff_of_subset hX'SubA, hX'Card]; omega), hX'Card,
      fun z hz ↦ by simp [hδNonneg, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hX'SubA hz)).1).2]⟩
  · obtain ⟨X', hX'SubB, hX'Card⟩ := Finset.exists_subset_card_eq (by omega : δ.natAbs ≤ Brem.card)
    have hX'SubRem : X' ⊆ Lw \ P := hX'SubB.trans (hPartLw ▸ Finset.subset_union_right)
    have hADisj : Arem \ X' = Arem := Finset.sdiff_eq_self_of_disjoint (hDisjAB.mono_right hX'SubB)
    refine ⟨X', fun z hz ↦ (mem_prefixBoard hd).mpr (by
        rw [(mem_gridLayer hd).mp (Finset.mem_sdiff.mp (hX'SubRem hz)).1]
        exact Nat.lt_succ_self w),
      fun z hz ↦ by rw [(mem_gridLayer hd).mp (Finset.mem_sdiff.mp (hX'SubRem hz)).1],
      hPairCommon X' hX'SubRem (by
        rw [hADisj, Finset.card_sdiff_of_subset hX'SubB, hX'Card]; omega), hX'Card,
      fun z hz ↦ by simp [hδNonneg, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hX'SubB hz)).1).2]⟩

private lemma layerCompositeColoring_mem_terminalPositions_odd {n d : ℕ} (hd : 2 ≤ d)
    {k : ℕ} (hnEq : n = 2 * k + 1) (hk1 : 1 ≤ k) {C : (Fin (d - 1) → Fin n) → Bool}
    (hC : IsHalvingColoring C) {sel : Fin n → Bool}
    (hTrue : (Finset.univ.filter (fun i ↦ sel i = true)).card = (n + 1) / 2) :
    layerCompositeColoring (by omega : 1 ≤ d) sel C ∈
      (connectTacToeGame n d).terminalPositions := by
  let hd1 : 1 ≤ d := by omega
  let c := layerCompositeColoring hd1 sel C
  have hTrueK : (Finset.univ.filter (fun i : Fin n ↦ sel i = true)).card = k + 1 := by omega
  have hFalseK : (Finset.univ.filter (fun i : Fin n ↦ sel i = false)).card = k := by
    have hEq : Finset.univ.filter (fun i : Fin n ↦ sel i = false) =
        Finset.univ.filter (fun i : Fin n ↦ ¬ sel i = true) := by ext i; cases sel i <;> simp
    have hSum : (Finset.univ.filter (fun i : Fin n ↦ sel i = true)).card +
        (Finset.univ.filter (fun i : Fin n ↦ sel i = false)).card = n := by
      rw [hEq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  have hInv : ∀ w ≤ n, ∃ X ⊆ prefixBoard hd1 w,
      (∀ x ∈ X, (vertCoord hd1 x).1 = w - 1) ∧
      HasBalancedPartialPlay c (prefixBoard hd1 w \ X) ∧
      X.card = (prefixSelDiff sel w).natAbs ∧
      (∀ x ∈ X, c x = decide (0 ≤ prefixSelDiff sel w)) := by
    intro w; induction w with
    | zero =>
      intro _; exact ⟨∅, Finset.empty_subset _, fun _ hx ↦ absurd hx (Finset.notMem_empty _),
        by simpa [prefixBoard_zero] using hasBalancedPartialPlay_empty c,
        by simp [prefixSelDiff_zero], fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩
    | succ w ih =>
      intro hwLe; have hw : w < n := hwLe
      obtain ⟨X, hXSubU, hXVert, hBal, hXCard, hXColor⟩ := ih (Nat.le_of_lt hw)
      obtain ⟨P, hPSubLw, hBalP, hRemDiff⟩ :=
        absorb_layer_leftover hd hnEq hk1 hC hTrueK hFalseK hw hXSubU hXVert hBal hXCard hXColor
      simpa using finish_layer_pairing hd1 hw hPSubLw hBalP hRemDiff
  obtain ⟨X, _, _, hBalN, hXCardN, hXColorN⟩ := hInv n le_rfl
  have hΔN : prefixSelDiff sel n = 1 := by
    dsimp [prefixSelDiff]; rw [prefixSelCnt_self, prefixSelCnt_self, hTrueK, hFalseK]; omega
  obtain ⟨χ, rfl⟩ := Finset.card_eq_one.mp (by rw [hXCardN, hΔN]; rfl : X.card = 1)
  have hcχ : c χ = true := by simpa [hΔN] using hXColorN χ (Finset.mem_singleton_self χ)
  rw [prefixBoard_self] at hBalN
  obtain ⟨p, hpValid, hpEven, hpSet, hpFirst, _⟩ := hBalN
  have hχAv : χ ∈ (connectTacToeGame n d).available p := by
    rw [available_connectTacToeGame, mem_connectTacToeAvailableSet_iff hd1, hpSet]
    refine ⟨by simp, fun q hq ↦ ?_⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    intro hEq; exact hq.ne (by simpa [vertCoord_colVertEquiv] using congr_arg (vertCoord hd1) hEq)
  refine mem_terminalPositions_of_valid_univ (.snoc hpValid hχAv)
    (by rw [List.toFinset_append, hpSet]; ext x; by_cases hx : x = χ <;> simp [hx]) ?_
  simp only [firstPlayerStones_snoc, hpEven, ↓reduceIte, hpFirst]
  ext y; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_singleton, true_and]
  exact ⟨fun h ↦ h.elim (fun hEq ↦ hEq ▸ hcχ) And.right,
    fun hy ↦ (em (y = χ)).elim Or.inl fun hne ↦ Or.inr ⟨hne, hy⟩⟩

private lemma layerCompositeColoring_mem_terminalPositions_side_one {d : ℕ} (hd : 1 ≤ d)
    {C : (Fin (d - 1) → Fin 1) → Bool} (hC : IsHalvingColoring C) {sel : Fin 1 → Bool}
    (hTrue : (Finset.univ.filter (fun i ↦ sel i = true)).card = (1 + 1) / 2) :
    layerCompositeColoring hd sel C ∈ (connectTacToeGame 1 d).terminalPositions := by
  have hsel0 : sel 0 = true := by
    by_contra h
    have hEmp : Finset.univ.filter (fun i : Fin 1 ↦ sel i = true) = ∅ := by
      ext i; simp [Subsingleton.elim i 0, Bool.eq_false_iff.mpr h]
    rw [hEmp] at hTrue; simp at hTrue
  have hC0 : C (fun _ ↦ 0) = true := by
    by_contra h
    have hMem : (fun _ : Fin (d - 1) ↦ (0 : Fin 1)) ∈ Finset.univ.filter (fun u ↦ C u = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr h⟩
    have hCard := isHalvingColoring_iff.mp hC
    simp only [Fintype.card_fun, Fintype.card_fin, one_pow, Nat.reduceDiv,
      Finset.card_eq_zero] at hCard
    rw [hCard] at hMem; exact Finset.notMem_empty _ hMem
  let x₀ : Fin d → Fin 1 := fun _ ↦ 0
  refine RestrictedPositionalGame.mem_terminalPositions _ _ |>.mpr ⟨[x₀], ?_, funext fun x ↦ ?_⟩
  · rw [RestrictedPositionalGame.mem_plays, isValidPlay_connectTacToeGame_iff hd]
    exact ⟨List.nodup_singleton x₀, by simp, fun i j hij _ ↦ absurd hij (by
      have hi : i.1 < 1 := by simp
      have hj : j.1 < 1 := by simp
      exact (Fin.ext (by omega) : i = j) ▸ lt_irrefl i)⟩
  · rw [Subsingleton.elim x x₀]
    have hcx : layerCompositeColoring hd sel C x₀ = true := by
      simp [layerCompositeColoring_def, Subsingleton.elim (vertCoord hd x₀) 0, hsel0,
        Subsingleton.elim (colProj x₀) (fun _ ↦ 0), hC0]
    rw [hcx, terminalPosition_eq_true_iff]
    exact mem_firstPlayerStones.mpr ⟨0, by simp, Even.zero, rfl⟩

/-- **Repaired Layer Halving Lemma**: for every dimension $d \ge 2$, halving coloring `C` of
$[n]^{d-1}$, and layer selector `sel : Fin n → Bool` assigning `true` to $\lceil n / 2 \rceil$
layers (and consequently `false` to $\lfloor n / 2 \rfloor$ layers), the composite coloring
`layerCompositeColoring _ sel C` is a terminal position of $n^d$ Connect-Tac-Toe. -/
theorem layerCompositeColoring_mem_terminalPositions_connectTacToeGame {n d : ℕ} (hd : 2 ≤ d)
    {C : (Fin (d - 1) → Fin n) → Bool} (hC : IsHalvingColoring C) {sel : Fin n → Bool}
    (hTrue : (Finset.univ.filter (fun i ↦ sel i = true)).card = (n + 1) / 2) :
    layerCompositeColoring (by omega : 1 ≤ d) sel C ∈
      (connectTacToeGame n d).terminalPositions := by
  rcases n with _ | _ | n'
  · rw [RestrictedPositionalGame.mem_terminalPositions]
    refine ⟨[], ?_, funext fun x ↦ Fin.elim0 (x ⟨0, by omega⟩)⟩
    rw [RestrictedPositionalGame.mem_plays, RestrictedPositionalGame.isValidPlay_def]
    exact ⟨.nil, by simp [Fintype.card_fin, zero_pow (by omega : d ≠ 0)]⟩
  · exact layerCompositeColoring_mem_terminalPositions_side_one (by omega) hC hTrue
  · rcases Nat.even_or_odd (n' + 2) with hEven | ⟨k, hk⟩
    · exact layerCompositeColoring_mem_terminalPositions_even hd hEven hC sel
    · exact layerCompositeColoring_mem_terminalPositions_odd hd hk (by omega) hC hTrue

/-- Direct-coloring formulation of the repaired Layer Halving Lemma ($n \ge 1$, $d \ge 2$): any
$2$-coloring `c` of $[n]^d$ for which $\lceil n / 2 \rceil$ layers are colored by a halving coloring
`C` and $\lfloor n / 2 \rfloor$ layers are colored by `colorFlip C` belongs to
$\mathrm{TP}_{\mathrm{C2T}}(n, d)$. -/
theorem mem_terminalPositions_connectTacToeGame_of_layer_halving {n d : ℕ} (hn : 1 ≤ n)
    (hd : 2 ≤ d) {C : (Fin (d - 1) → Fin n) → Bool} (hC : IsHalvingColoring C)
    {c : (Fin d → Fin n) → Bool}
    (hLayersC : (Finset.univ.filter (fun i : Fin n ↦
      ∀ u, c (colVertEquiv (by omega : 1 ≤ d) (u, i)) = C u)).card = (n + 1) / 2)
    (hLayersFlip : (Finset.univ.filter (fun i : Fin n ↦
      ∀ u, c (colVertEquiv (by omega : 1 ≤ d) (u, i)) = colorFlip C u)).card = n / 2) :
    c ∈ (connectTacToeGame n d).terminalPositions := by
  let hd1 : 1 ≤ d := by omega
  let S₁ := Finset.univ.filter (fun i : Fin n ↦ ∀ u, c (colVertEquiv hd1 (u, i)) = C u)
  let S₂ := Finset.univ.filter (fun i : Fin n ↦ ∀ u, c (colVertEquiv hd1 (u, i)) = colorFlip C u)
  have hDisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
    let u₀ : Fin (d - 1) → Fin n := fun _ ↦ ⟨0, hn⟩
    have h₁ := (Finset.mem_filter.mp hi₁).2 u₀
    have h₂ := (Finset.mem_filter.mp hi₂).2 u₀
    rw [h₁, colorFlip_apply] at h₂; cases C u₀ <;> simp at h₂
  have hUnion : S₁ ∪ S₂ = Finset.univ := Finset.eq_univ_of_card (S₁ ∪ S₂) (by
    rw [Finset.card_union_of_disjoint hDisj, hLayersC, hLayersFlip, Fintype.card_fin]; omega)
  let sel : Fin n → Bool := fun i ↦ decide (i ∈ S₁)
  have hSelTrue : (Finset.univ.filter (fun i : Fin n ↦ sel i = true)).card = (n + 1) / 2 := by
    rw [show Finset.univ.filter (fun i : Fin n ↦ sel i = true) = S₁ by ext i; simp [sel]]
    exact hLayersC
  have hcEq : c = layerCompositeColoring hd1 sel C := funext fun x ↦ by
    conv_lhs => rw [← colVertEquiv_colProj_vertCoord hd1 x]
    by_cases hi : vertCoord hd1 x ∈ S₁
    · rw [(Finset.mem_filter.mp hi).2 (colProj x), layerCompositeColoring_def]; simp [sel, hi]
    · have hi₂ : vertCoord hd1 x ∈ S₂ :=
        (Finset.mem_union.mp (hUnion ▸ Finset.mem_univ (vertCoord hd1 x))).resolve_left hi
      rw [(Finset.mem_filter.mp hi₂).2 (colProj x), layerCompositeColoring_def]; simp [sel, hi]
  rw [hcEq]; exact layerCompositeColoring_mem_terminalPositions_connectTacToeGame hd hC hSelTrue

/-- Sharp dimension characterization of the Layer Halving Lemma over positive parameters
($n, d \ge 1$): every composite coloring with $\lceil n / 2 \rceil$ layers colored by a halving
coloring `C` and $\lfloor n / 2 \rfloor$ layers colored by `colorFlip C` belongs to
$\mathrm{TP}_{\mathrm{C2T}}(n, d)$ if and only if $d \ge 2$ or $n = 1$. -/
theorem forall_layerCompositeColoring_mem_terminalPositions_iff {n d : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) :
    (∀ (C : (Fin (d - 1) → Fin n) → Bool) (sel : Fin n → Bool),
      IsHalvingColoring C →
      (Finset.univ.filter (fun i ↦ sel i = true)).card = (n + 1) / 2 →
      (Finset.univ.filter (fun i ↦ sel i = false)).card = n / 2 →
      layerCompositeColoring hd sel C ∈ (connectTacToeGame n d).terminalPositions) ↔
    2 ≤ d ∨ n = 1 := by
  refine ⟨fun hAll ↦ ?_, fun hCond C sel hC hTrue _ ↦ ?_⟩
  · by_contra hNeg
    have hdEq : d = 1 := by omega
    subst hdEq
    obtain ⟨C, sel, hC, hT, hF, hNotMem⟩ :=
      exists_layerCompositeColoring_notMem_terminalPositions_dim_one (by omega : 2 ≤ n)
    exact hNotMem (hAll C sel hC hT hF)
  · rcases hCond with hd2 | rfl
    · exact layerCompositeColoring_mem_terminalPositions_connectTacToeGame hd2 hC hTrue
    · exact layerCompositeColoring_mem_terminalPositions_side_one hd hC hTrue

end LayerHalvingLemma

end Papers.arxiv_2108_12839

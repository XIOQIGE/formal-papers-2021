module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Salkinder, "$n \times n \times n$
   Rubik's Cubes and God's Number", arXiv:2112.08602, https://arxiv.org/abs/2112.08602. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08602.OrbitBijection

/-!
# Orbit-Block Permutation Embeddings and Pairwise Commutation

This module defines injective monoid homomorphisms embedding each cubie orbit's sticker
permutation group into `Equiv.Perm (OrbitSticker n)` (the `of*Perm` family and multi-slice
`block*Perm` homomorphisms) and into `Equiv.Perm (Sticker n)` (the `embed*Perm` family),
together with pointwise evaluation rules and pairwise commutation theorems across distinct orbits.

## Main declarations

- `RubiksCube.ofCornerPerm`, `RubiksCube.ofSingleEdgePerm`, `RubiksCube.ofCoupledEdgePerm`,
  `RubiksCube.ofCenterCornerPerm`, `RubiksCube.ofCenterEdgePerm`, `RubiksCube.ofFixedCenterPerm`:
  single-orbit embeddings into `Equiv.Perm (OrbitSticker n)`.
- `RubiksCube.blockCoupledEdgePerm`, `RubiksCube.blockCenterCornerPerm`,
  `RubiksCube.blockCenterEdgePerm`: product-over-indices embeddings into
  `Equiv.Perm (OrbitSticker n)`.
- `RubiksCube.embedCornerPerm`, `RubiksCube.embedSingleEdgePerm`, `RubiksCube.embedCoupledEdgePerm`,
  `RubiksCube.embedCenterCornerPerm`, `RubiksCube.embedCenterEdgePerm`,
  `RubiksCube.embedFixedCenterPerm`: conjugate embeddings into `Equiv.Perm (Sticker n)`.

## Source correspondence

Supports the orbit-wise decomposition of $\mathcal{S}_{\mathrm{conf}}$ and $\mathbf{G}$ in
Sections 3.1–3.2 of `arXiv:2112.08602` (v1, 2021-12-15).

## Formalization Notes

None in this embedding layer.
-/

public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

/-! ### Single-Orbit Embeddings into `Equiv.Perm (OrbitSticker n)` -/

/-- Embeds `Equiv.Perm CornerSticker` into `Equiv.Perm (OrbitSticker n)`. -/
def ofCornerPerm (n : ℕ) : Equiv.Perm CornerSticker →* Equiv.Perm (OrbitSticker n) where
  toFun σ :=
    { toFun := fun x ↦ match x with
        | .corner s => .corner (σ s)
        | y => y
      invFun := fun x ↦ match x with
        | .corner s => .corner (σ⁻¹ s)
        | y => y
      left_inv x := by
        cases x
        all_goals simp
      right_inv x := by
        cases x
        all_goals simp }
  map_one' := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals rfl
  map_mul' _ _ := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals rfl

@[simp, grind =]
theorem ofCornerPerm_corner (n : ℕ) (σ : Equiv.Perm CornerSticker) (s : CornerSticker) :
    ofCornerPerm n σ (.corner s) = .corner (σ s) := by rfl

@[simp] theorem ofCornerPerm_singleEdge (n : ℕ) (σ : Equiv.Perm CornerSticker)
    (h : Odd n) (s : SingleEdgeSticker) :
    ofCornerPerm n σ (.singleEdge h s) = .singleEdge h s := by rfl

@[simp] theorem ofCornerPerm_coupledEdge (n : ℕ) (σ : Equiv.Perm CornerSticker)
    (i : CoupledSliceIdx n) (s : CoupledEdgeSticker) :
    ofCornerPerm n σ (.coupledEdge i s) = .coupledEdge i s := by rfl

@[simp] theorem ofCornerPerm_centerCorner (n : ℕ) (σ : Equiv.Perm CornerSticker)
    (i : CoupledSliceIdx n) (p : CenterCornerPos) :
    ofCornerPerm n σ (.centerCorner i p) = .centerCorner i p := by rfl

@[simp] theorem ofCornerPerm_centerEdge (n : ℕ) (σ : Equiv.Perm CornerSticker)
    (p : CenterEdgeOrbitIdx n) (q : CenterEdgePos) :
    ofCornerPerm n σ (.centerEdge p q) = .centerEdge p q := by rfl

@[simp] theorem ofCornerPerm_fixedCenter (n : ℕ) (σ : Equiv.Perm CornerSticker)
    (h : Odd n) (f : Face) :
    ofCornerPerm n σ (.fixedCenter h f) = .fixedCenter h f := by rfl

theorem ofCornerPerm_injective (n : ℕ) : Function.Injective (ofCornerPerm n) := by
  intro σ₁ σ₂ h; apply Equiv.Perm.ext; intro s
  have h1 := congrArg (fun π : Equiv.Perm (OrbitSticker n) ↦ π (.corner s)) h
  exact (OrbitSticker.corner.inj h1)

/-- Embeds `Equiv.Perm SingleEdgeSticker` into `Equiv.Perm (OrbitSticker n)`. -/
def ofSingleEdgePerm (n : ℕ) : Equiv.Perm SingleEdgeSticker →* Equiv.Perm (OrbitSticker n) where
  toFun σ :=
    { toFun := fun x ↦ match x with
        | .singleEdge h s => .singleEdge h (σ s)
        | y => y
      invFun := fun x ↦ match x with
        | .singleEdge h s => .singleEdge h (σ⁻¹ s)
        | y => y
      left_inv x := by
        cases x
        all_goals simp
      right_inv x := by
        cases x
        all_goals simp }
  map_one' := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals rfl
  map_mul' _ _ := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals rfl

@[simp] theorem ofSingleEdgePerm_corner (n : ℕ) (σ : Equiv.Perm SingleEdgeSticker)
    (s : CornerSticker) :
    ofSingleEdgePerm n σ (.corner s) = .corner s := by rfl

@[simp, grind =]
theorem ofSingleEdgePerm_singleEdge (n : ℕ) (σ : Equiv.Perm SingleEdgeSticker)
    (h : Odd n) (s : SingleEdgeSticker) :
    ofSingleEdgePerm n σ (.singleEdge h s) = .singleEdge h (σ s) := by rfl

@[simp] theorem ofSingleEdgePerm_coupledEdge (n : ℕ) (σ : Equiv.Perm SingleEdgeSticker)
    (i : CoupledSliceIdx n) (s : CoupledEdgeSticker) :
    ofSingleEdgePerm n σ (.coupledEdge i s) = .coupledEdge i s := by rfl

@[simp] theorem ofSingleEdgePerm_centerCorner (n : ℕ) (σ : Equiv.Perm SingleEdgeSticker)
    (i : CoupledSliceIdx n) (p : CenterCornerPos) :
    ofSingleEdgePerm n σ (.centerCorner i p) = .centerCorner i p := by rfl

@[simp] theorem ofSingleEdgePerm_centerEdge (n : ℕ) (σ : Equiv.Perm SingleEdgeSticker)
    (p : CenterEdgeOrbitIdx n) (q : CenterEdgePos) :
    ofSingleEdgePerm n σ (.centerEdge p q) = .centerEdge p q := by rfl

@[simp] theorem ofSingleEdgePerm_fixedCenter (n : ℕ) (σ : Equiv.Perm SingleEdgeSticker)
    (h : Odd n) (f : Face) :
    ofSingleEdgePerm n σ (.fixedCenter h f) = .fixedCenter h f := by rfl

theorem ofSingleEdgePerm_injective {n : ℕ} (hodd : Odd n) :
    Function.Injective (ofSingleEdgePerm n) := by
  intro σ₁ σ₂ h; apply Equiv.Perm.ext; intro s
  have h1 := congrArg (fun π : Equiv.Perm (OrbitSticker n) ↦ π (.singleEdge hodd s)) h
  exact (OrbitSticker.singleEdge.inj h1)

/-- Embeds `Equiv.Perm CoupledEdgeSticker` on slice `i` into `Equiv.Perm (OrbitSticker n)`. -/
def ofCoupledEdgePerm (n : ℕ) (i : CoupledSliceIdx n) :
    Equiv.Perm CoupledEdgeSticker →* Equiv.Perm (OrbitSticker n) where
  toFun σ :=
    { toFun := fun x ↦ match x with
        | .coupledEdge j s => if j = i then .coupledEdge j (σ s) else .coupledEdge j s
        | y => y
      invFun := fun x ↦ match x with
        | .coupledEdge j s => if j = i then .coupledEdge j (σ⁻¹ s) else .coupledEdge j s
        | y => y
      left_inv x := by
        cases x with
        | coupledEdge j s =>
          by_cases h : j = i
          all_goals simp [h]
        | _ => rfl
      right_inv x := by
        cases x with
        | coupledEdge j s =>
          by_cases h : j = i
          all_goals simp [h]
        | _ => rfl }
  map_one' := by
    apply Equiv.Perm.ext; intro x
    cases x with
    | coupledEdge j s => simp
    | _ => rfl
  map_mul' σ₁ σ₂ := by
    apply Equiv.Perm.ext; intro x
    cases x with
    | coupledEdge j s =>
      by_cases h : j = i
      all_goals simp [h]
    | _ => rfl

@[simp] theorem ofCoupledEdgePerm_corner (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CoupledEdgeSticker) (s : CornerSticker) :
    ofCoupledEdgePerm n i σ (.corner s) = .corner s := by rfl

@[simp] theorem ofCoupledEdgePerm_singleEdge (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CoupledEdgeSticker) (h : Odd n) (s : SingleEdgeSticker) :
    ofCoupledEdgePerm n i σ (.singleEdge h s) = .singleEdge h s := by rfl

@[simp, grind =]
theorem ofCoupledEdgePerm_coupledEdge (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CoupledEdgeSticker) (j : CoupledSliceIdx n) (s : CoupledEdgeSticker) :
    ofCoupledEdgePerm n i σ (.coupledEdge j s) =
      if j = i then .coupledEdge j (σ s) else .coupledEdge j s := by rfl

@[simp] theorem ofCoupledEdgePerm_centerCorner (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CoupledEdgeSticker) (j : CoupledSliceIdx n) (p : CenterCornerPos) :
    ofCoupledEdgePerm n i σ (.centerCorner j p) = .centerCorner j p := by rfl

@[simp] theorem ofCoupledEdgePerm_centerEdge (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CoupledEdgeSticker) (p : CenterEdgeOrbitIdx n) (q : CenterEdgePos) :
    ofCoupledEdgePerm n i σ (.centerEdge p q) = .centerEdge p q := by rfl

@[simp] theorem ofCoupledEdgePerm_fixedCenter (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CoupledEdgeSticker) (h : Odd n) (f : Face) :
    ofCoupledEdgePerm n i σ (.fixedCenter h f) = .fixedCenter h f := by rfl

theorem ofCoupledEdgePerm_injective (n : ℕ) (i : CoupledSliceIdx n) :
    Function.Injective (ofCoupledEdgePerm n i) := by
  intro σ₁ σ₂ h; apply Equiv.Perm.ext; intro s
  have h1 := congrArg (fun π : Equiv.Perm (OrbitSticker n) ↦ π (.coupledEdge i s)) h
  simp only [ofCoupledEdgePerm_coupledEdge, ↓reduceIte, OrbitSticker.coupledEdge.injEq,
    true_and] at h1
  exact h1

/-- Embeds `Equiv.Perm CenterCornerPos` on slice `i` into `Equiv.Perm (OrbitSticker n)`. -/
def ofCenterCornerPerm (n : ℕ) (i : CoupledSliceIdx n) :
    Equiv.Perm CenterCornerPos →* Equiv.Perm (OrbitSticker n) where
  toFun σ :=
    { toFun := fun x ↦ match x with
        | .centerCorner j p => if j = i then .centerCorner j (σ p) else .centerCorner j p
        | y => y
      invFun := fun x ↦ match x with
        | .centerCorner j p => if j = i then .centerCorner j (σ⁻¹ p) else .centerCorner j p
        | y => y
      left_inv x := by
        cases x with
        | centerCorner j p =>
          by_cases h : j = i
          all_goals simp [h]
        | _ => rfl
      right_inv x := by
        cases x with
        | centerCorner j p =>
          by_cases h : j = i
          all_goals simp [h]
        | _ => rfl }
  map_one' := by
    apply Equiv.Perm.ext; intro x
    cases x with
    | centerCorner j p => simp
    | _ => rfl
  map_mul' σ₁ σ₂ := by
    apply Equiv.Perm.ext; intro x
    cases x with
    | centerCorner j p =>
      by_cases h : j = i
      all_goals simp [h]
    | _ => rfl

@[simp] theorem ofCenterCornerPerm_corner (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CenterCornerPos) (s : CornerSticker) :
    ofCenterCornerPerm n i σ (.corner s) = .corner s := by rfl

@[simp] theorem ofCenterCornerPerm_singleEdge (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CenterCornerPos) (h : Odd n) (s : SingleEdgeSticker) :
    ofCenterCornerPerm n i σ (.singleEdge h s) = .singleEdge h s := by rfl

@[simp] theorem ofCenterCornerPerm_coupledEdge (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CenterCornerPos) (j : CoupledSliceIdx n) (s : CoupledEdgeSticker) :
    ofCenterCornerPerm n i σ (.coupledEdge j s) = .coupledEdge j s := by rfl

@[simp, grind =]
theorem ofCenterCornerPerm_centerCorner (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CenterCornerPos) (j : CoupledSliceIdx n) (p : CenterCornerPos) :
    ofCenterCornerPerm n i σ (.centerCorner j p) =
      if j = i then .centerCorner j (σ p) else .centerCorner j p := by rfl

@[simp] theorem ofCenterCornerPerm_centerEdge (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CenterCornerPos) (p : CenterEdgeOrbitIdx n) (q : CenterEdgePos) :
    ofCenterCornerPerm n i σ (.centerEdge p q) = .centerEdge p q := by rfl

@[simp] theorem ofCenterCornerPerm_fixedCenter (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CenterCornerPos) (h : Odd n) (f : Face) :
    ofCenterCornerPerm n i σ (.fixedCenter h f) = .fixedCenter h f := by rfl

theorem ofCenterCornerPerm_injective (n : ℕ) (i : CoupledSliceIdx n) :
    Function.Injective (ofCenterCornerPerm n i) := by
  intro σ₁ σ₂ h; apply Equiv.Perm.ext; intro p
  have h1 := congrArg (fun π : Equiv.Perm (OrbitSticker n) ↦ π (.centerCorner i p)) h
  simp only [ofCenterCornerPerm_centerCorner, ↓reduceIte, OrbitSticker.centerCorner.injEq,
    true_and] at h1
  exact h1

/-- Embeds `Equiv.Perm CenterEdgePos` on orbit `p` into `Equiv.Perm (OrbitSticker n)`. -/
def ofCenterEdgePerm (n : ℕ) (p : CenterEdgeOrbitIdx n) :
    Equiv.Perm CenterEdgePos →* Equiv.Perm (OrbitSticker n) where
  toFun σ :=
    { toFun := fun x ↦ match x with
        | .centerEdge q r => if q = p then .centerEdge q (σ r) else .centerEdge q r
        | y => y
      invFun := fun x ↦ match x with
        | .centerEdge q r => if q = p then .centerEdge q (σ⁻¹ r) else .centerEdge q r
        | y => y
      left_inv x := by
        cases x with
        | centerEdge q r =>
          by_cases h : q = p
          all_goals simp [h]
        | _ => rfl
      right_inv x := by
        cases x with
        | centerEdge q r =>
          by_cases h : q = p
          all_goals simp [h]
        | _ => rfl }
  map_one' := by
    apply Equiv.Perm.ext; intro x
    cases x with
    | centerEdge q r => simp
    | _ => rfl
  map_mul' σ₁ σ₂ := by
    apply Equiv.Perm.ext; intro x
    cases x with
    | centerEdge q r =>
      by_cases h : q = p
      all_goals simp [h]
    | _ => rfl

@[simp] theorem ofCenterEdgePerm_corner (n : ℕ) (p : CenterEdgeOrbitIdx n)
    (σ : Equiv.Perm CenterEdgePos) (s : CornerSticker) :
    ofCenterEdgePerm n p σ (.corner s) = .corner s := by rfl

@[simp] theorem ofCenterEdgePerm_singleEdge (n : ℕ) (p : CenterEdgeOrbitIdx n)
    (σ : Equiv.Perm CenterEdgePos) (h : Odd n) (s : SingleEdgeSticker) :
    ofCenterEdgePerm n p σ (.singleEdge h s) = .singleEdge h s := by rfl

@[simp] theorem ofCenterEdgePerm_coupledEdge (n : ℕ) (p : CenterEdgeOrbitIdx n)
    (σ : Equiv.Perm CenterEdgePos) (j : CoupledSliceIdx n) (s : CoupledEdgeSticker) :
    ofCenterEdgePerm n p σ (.coupledEdge j s) = .coupledEdge j s := by rfl

@[simp] theorem ofCenterEdgePerm_centerCorner (n : ℕ) (p : CenterEdgeOrbitIdx n)
    (σ : Equiv.Perm CenterEdgePos) (j : CoupledSliceIdx n) (r : CenterCornerPos) :
    ofCenterEdgePerm n p σ (.centerCorner j r) = .centerCorner j r := by rfl

@[simp, grind =]
theorem ofCenterEdgePerm_centerEdge (n : ℕ) (p : CenterEdgeOrbitIdx n)
    (σ : Equiv.Perm CenterEdgePos) (q : CenterEdgeOrbitIdx n) (r : CenterEdgePos) :
    ofCenterEdgePerm n p σ (.centerEdge q r) =
      if q = p then .centerEdge q (σ r) else .centerEdge q r := by rfl

@[simp] theorem ofCenterEdgePerm_fixedCenter (n : ℕ) (p : CenterEdgeOrbitIdx n)
    (σ : Equiv.Perm CenterEdgePos) (h : Odd n) (f : Face) :
    ofCenterEdgePerm n p σ (.fixedCenter h f) = .fixedCenter h f := by rfl

theorem ofCenterEdgePerm_injective (n : ℕ) (p : CenterEdgeOrbitIdx n) :
    Function.Injective (ofCenterEdgePerm n p) := by
  intro σ₁ σ₂ h; apply Equiv.Perm.ext; intro r
  have h1 := congrArg (fun π : Equiv.Perm (OrbitSticker n) ↦ π (.centerEdge p r)) h
  simp only [ofCenterEdgePerm_centerEdge, ↓reduceIte, OrbitSticker.centerEdge.injEq,
    true_and] at h1
  exact h1

/-- Embeds `Equiv.Perm Face` (fixed centers) into `Equiv.Perm (OrbitSticker n)`. -/
def ofFixedCenterPerm (n : ℕ) : Equiv.Perm Face →* Equiv.Perm (OrbitSticker n) where
  toFun σ :=
    { toFun := fun x ↦ match x with
        | .fixedCenter h f => .fixedCenter h (σ f)
        | y => y
      invFun := fun x ↦ match x with
        | .fixedCenter h f => .fixedCenter h (σ⁻¹ f)
        | y => y
      left_inv x := by
        cases x
        all_goals simp
      right_inv x := by
        cases x
        all_goals simp }
  map_one' := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals rfl
  map_mul' _ _ := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals rfl

@[simp] theorem ofFixedCenterPerm_corner (n : ℕ) (σ : Equiv.Perm Face) (s : CornerSticker) :
    ofFixedCenterPerm n σ (.corner s) = .corner s := by rfl

@[simp] theorem ofFixedCenterPerm_singleEdge (n : ℕ) (σ : Equiv.Perm Face) (h : Odd n)
    (s : SingleEdgeSticker) :
    ofFixedCenterPerm n σ (.singleEdge h s) = .singleEdge h s := by rfl

@[simp] theorem ofFixedCenterPerm_coupledEdge (n : ℕ) (σ : Equiv.Perm Face)
    (i : CoupledSliceIdx n) (s : CoupledEdgeSticker) :
    ofFixedCenterPerm n σ (.coupledEdge i s) = .coupledEdge i s := by rfl

@[simp] theorem ofFixedCenterPerm_centerCorner (n : ℕ) (σ : Equiv.Perm Face)
    (i : CoupledSliceIdx n) (p : CenterCornerPos) :
    ofFixedCenterPerm n σ (.centerCorner i p) = .centerCorner i p := by rfl

@[simp] theorem ofFixedCenterPerm_centerEdge (n : ℕ) (σ : Equiv.Perm Face)
    (p : CenterEdgeOrbitIdx n) (q : CenterEdgePos) :
    ofFixedCenterPerm n σ (.centerEdge p q) = .centerEdge p q := by rfl

@[simp, grind =]
theorem ofFixedCenterPerm_fixedCenter (n : ℕ) (σ : Equiv.Perm Face)
    (h : Odd n) (f : Face) :
    ofFixedCenterPerm n σ (.fixedCenter h f) = .fixedCenter h (σ f) := by rfl

theorem ofFixedCenterPerm_injective {n : ℕ} (hodd : Odd n) :
    Function.Injective (ofFixedCenterPerm n) := by
  intro σ₁ σ₂ h; apply Equiv.Perm.ext; intro f
  have h1 := congrArg (fun π : Equiv.Perm (OrbitSticker n) ↦ π (.fixedCenter hodd f)) h
  exact (OrbitSticker.fixedCenter.inj h1)

/-! ### Indexed Block Embeddings `block*Perm` -/

/-- Embeds an indexed family of coupled-edge permutations into `Equiv.Perm (OrbitSticker n)`. -/
def blockCoupledEdgePerm (n : ℕ) :
    (CoupledSliceIdx n → Equiv.Perm CoupledEdgeSticker) →* Equiv.Perm (OrbitSticker n) where
  toFun g :=
    { toFun := fun x ↦ match x with
        | .coupledEdge i s => .coupledEdge i (g i s)
        | y => y
      invFun := fun x ↦ match x with
        | .coupledEdge i s => .coupledEdge i ((g i)⁻¹ s)
        | y => y
      left_inv x := by
        cases x
        all_goals simp
      right_inv x := by
        cases x
        all_goals simp }
  map_one' := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals rfl
  map_mul' _ _ := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals rfl

@[simp] theorem blockCoupledEdgePerm_corner (n : ℕ)
    (g : CoupledSliceIdx n → Equiv.Perm CoupledEdgeSticker) (s : CornerSticker) :
    blockCoupledEdgePerm n g (.corner s) = .corner s := by rfl

@[simp] theorem blockCoupledEdgePerm_singleEdge (n : ℕ)
    (g : CoupledSliceIdx n → Equiv.Perm CoupledEdgeSticker) (h : Odd n) (s : SingleEdgeSticker) :
    blockCoupledEdgePerm n g (.singleEdge h s) = .singleEdge h s := by rfl

@[simp, grind =]
theorem blockCoupledEdgePerm_coupledEdge (n : ℕ)
    (g : CoupledSliceIdx n → Equiv.Perm CoupledEdgeSticker) (i : CoupledSliceIdx n)
    (s : CoupledEdgeSticker) :
    blockCoupledEdgePerm n g (.coupledEdge i s) = .coupledEdge i (g i s) := by rfl

@[simp] theorem blockCoupledEdgePerm_centerCorner (n : ℕ)
    (g : CoupledSliceIdx n → Equiv.Perm CoupledEdgeSticker) (i : CoupledSliceIdx n)
    (p : CenterCornerPos) :
    blockCoupledEdgePerm n g (.centerCorner i p) = .centerCorner i p := by rfl

@[simp] theorem blockCoupledEdgePerm_centerEdge (n : ℕ)
    (g : CoupledSliceIdx n → Equiv.Perm CoupledEdgeSticker) (p : CenterEdgeOrbitIdx n)
    (q : CenterEdgePos) :
    blockCoupledEdgePerm n g (.centerEdge p q) = .centerEdge p q := by rfl

@[simp] theorem blockCoupledEdgePerm_fixedCenter (n : ℕ)
    (g : CoupledSliceIdx n → Equiv.Perm CoupledEdgeSticker) (h : Odd n) (f : Face) :
    blockCoupledEdgePerm n g (.fixedCenter h f) = .fixedCenter h f := by rfl

theorem blockCoupledEdgePerm_mulSingle (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CoupledEdgeSticker) :
    blockCoupledEdgePerm n (Pi.mulSingle i σ) = ofCoupledEdgePerm n i σ := by
  apply Equiv.Perm.ext; intro x
  cases x with
  | coupledEdge j s =>
    by_cases h : j = i
    all_goals simp [h]
  | _ => rfl

/-- Embeds an indexed family of center-corner permutations into `Equiv.Perm (OrbitSticker n)`. -/
def blockCenterCornerPerm (n : ℕ) :
    (CoupledSliceIdx n → Equiv.Perm CenterCornerPos) →* Equiv.Perm (OrbitSticker n) where
  toFun g :=
    { toFun := fun x ↦ match x with
        | .centerCorner i p => .centerCorner i (g i p)
        | y => y
      invFun := fun x ↦ match x with
        | .centerCorner i p => .centerCorner i ((g i)⁻¹ p)
        | y => y
      left_inv x := by
        cases x
        all_goals simp
      right_inv x := by
        cases x
        all_goals simp }
  map_one' := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals rfl
  map_mul' _ _ := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals rfl

@[simp] theorem blockCenterCornerPerm_corner (n : ℕ)
    (g : CoupledSliceIdx n → Equiv.Perm CenterCornerPos) (s : CornerSticker) :
    blockCenterCornerPerm n g (.corner s) = .corner s := by rfl

@[simp] theorem blockCenterCornerPerm_singleEdge (n : ℕ)
    (g : CoupledSliceIdx n → Equiv.Perm CenterCornerPos) (h : Odd n) (s : SingleEdgeSticker) :
    blockCenterCornerPerm n g (.singleEdge h s) = .singleEdge h s := by rfl

@[simp] theorem blockCenterCornerPerm_coupledEdge (n : ℕ)
    (g : CoupledSliceIdx n → Equiv.Perm CenterCornerPos) (i : CoupledSliceIdx n)
    (s : CoupledEdgeSticker) :
    blockCenterCornerPerm n g (.coupledEdge i s) = .coupledEdge i s := by rfl

@[simp, grind =]
theorem blockCenterCornerPerm_centerCorner (n : ℕ)
    (g : CoupledSliceIdx n → Equiv.Perm CenterCornerPos) (i : CoupledSliceIdx n)
    (p : CenterCornerPos) :
    blockCenterCornerPerm n g (.centerCorner i p) = .centerCorner i (g i p) := by rfl

@[simp] theorem blockCenterCornerPerm_centerEdge (n : ℕ)
    (g : CoupledSliceIdx n → Equiv.Perm CenterCornerPos) (p : CenterEdgeOrbitIdx n)
    (q : CenterEdgePos) :
    blockCenterCornerPerm n g (.centerEdge p q) = .centerEdge p q := by rfl

@[simp] theorem blockCenterCornerPerm_fixedCenter (n : ℕ)
    (g : CoupledSliceIdx n → Equiv.Perm CenterCornerPos) (h : Odd n) (f : Face) :
    blockCenterCornerPerm n g (.fixedCenter h f) = .fixedCenter h f := by rfl

theorem blockCenterCornerPerm_mulSingle (n : ℕ) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CenterCornerPos) :
    blockCenterCornerPerm n (Pi.mulSingle i σ) = ofCenterCornerPerm n i σ := by
  apply Equiv.Perm.ext; intro x
  cases x with
  | centerCorner j p =>
    by_cases h : j = i
    all_goals simp [h]
  | _ => rfl

/-- Embeds an indexed family of center-edge permutations into `Equiv.Perm (OrbitSticker n)`. -/
def blockCenterEdgePerm (n : ℕ) :
    (CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos) →* Equiv.Perm (OrbitSticker n) where
  toFun g :=
    { toFun := fun x ↦ match x with
        | .centerEdge p q => .centerEdge p (g p q)
        | y => y
      invFun := fun x ↦ match x with
        | .centerEdge p q => .centerEdge p ((g p)⁻¹ q)
        | y => y
      left_inv x := by
        cases x
        all_goals simp
      right_inv x := by
        cases x
        all_goals simp }
  map_one' := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals rfl
  map_mul' _ _ := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals rfl

@[simp] theorem blockCenterEdgePerm_corner (n : ℕ)
    (g : CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos) (s : CornerSticker) :
    blockCenterEdgePerm n g (.corner s) = .corner s := by rfl

@[simp] theorem blockCenterEdgePerm_singleEdge (n : ℕ)
    (g : CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos) (h : Odd n) (s : SingleEdgeSticker) :
    blockCenterEdgePerm n g (.singleEdge h s) = .singleEdge h s := by rfl

@[simp] theorem blockCenterEdgePerm_coupledEdge (n : ℕ)
    (g : CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos) (i : CoupledSliceIdx n)
    (s : CoupledEdgeSticker) :
    blockCenterEdgePerm n g (.coupledEdge i s) = .coupledEdge i s := by rfl

@[simp] theorem blockCenterEdgePerm_centerCorner (n : ℕ)
    (g : CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos) (i : CoupledSliceIdx n)
    (p : CenterCornerPos) :
    blockCenterEdgePerm n g (.centerCorner i p) = .centerCorner i p := by rfl

@[simp, grind =]
theorem blockCenterEdgePerm_centerEdge (n : ℕ)
    (g : CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos) (p : CenterEdgeOrbitIdx n)
    (q : CenterEdgePos) :
    blockCenterEdgePerm n g (.centerEdge p q) = .centerEdge p (g p q) := by rfl

@[simp] theorem blockCenterEdgePerm_fixedCenter (n : ℕ)
    (g : CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos) (h : Odd n) (f : Face) :
    blockCenterEdgePerm n g (.fixedCenter h f) = .fixedCenter h f := by rfl

theorem blockCenterEdgePerm_mulSingle (n : ℕ) (p : CenterEdgeOrbitIdx n)
    (σ : Equiv.Perm CenterEdgePos) :
    blockCenterEdgePerm n (Pi.mulSingle p σ) = ofCenterEdgePerm n p σ := by
  apply Equiv.Perm.ext; intro x
  cases x with
  | centerEdge q r =>
    by_cases h : q = p
    all_goals simp [h]
  | _ => rfl

/-! ### Embeddings into `Equiv.Perm (Sticker n)` -/

/-- Embeds corner permutations into `Equiv.Perm (Sticker n)` (`2 ≤ n`). -/
noncomputable def embedCornerPerm {n : ℕ} (hn : 2 ≤ n) :
    Equiv.Perm CornerSticker →* Equiv.Perm (Sticker n) :=
  (orbitPermEquiv hn).toMonoidHom.comp (ofCornerPerm n)

/-- Embeds single-edge permutations into `Equiv.Perm (Sticker n)` (`2 ≤ n`). -/
noncomputable def embedSingleEdgePerm {n : ℕ} (hn : 2 ≤ n) :
    Equiv.Perm SingleEdgeSticker →* Equiv.Perm (Sticker n) :=
  (orbitPermEquiv hn).toMonoidHom.comp (ofSingleEdgePerm n)

/-- Embeds coupled-edge permutations on slice `i` into `Equiv.Perm (Sticker n)` (`2 ≤ n`). -/
noncomputable def embedCoupledEdgePerm {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    Equiv.Perm CoupledEdgeSticker →* Equiv.Perm (Sticker n) :=
  (orbitPermEquiv hn).toMonoidHom.comp (ofCoupledEdgePerm n i)

/-- Embeds center-corner permutations on slice `i` into `Equiv.Perm (Sticker n)` (`2 ≤ n`). -/
noncomputable def embedCenterCornerPerm {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    Equiv.Perm CenterCornerPos →* Equiv.Perm (Sticker n) :=
  (orbitPermEquiv hn).toMonoidHom.comp (ofCenterCornerPerm n i)

/-- Embeds center-edge permutations on orbit `p` into `Equiv.Perm (Sticker n)` (`2 ≤ n`). -/
noncomputable def embedCenterEdgePerm {n : ℕ} (hn : 2 ≤ n) (p : CenterEdgeOrbitIdx n) :
    Equiv.Perm CenterEdgePos →* Equiv.Perm (Sticker n) :=
  (orbitPermEquiv hn).toMonoidHom.comp (ofCenterEdgePerm n p)

/-- Embeds fixed-center permutations into `Equiv.Perm (Sticker n)` (`2 ≤ n`). -/
noncomputable def embedFixedCenterPerm {n : ℕ} (hn : 2 ≤ n) :
    Equiv.Perm Face →* Equiv.Perm (Sticker n) :=
  (orbitPermEquiv hn).toMonoidHom.comp (ofFixedCenterPerm n)

@[simp] theorem embedCornerPerm_apply {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm CornerSticker) :
    embedCornerPerm hn σ = orbitPermEquiv hn (ofCornerPerm n σ) := by rfl

@[simp] theorem embedSingleEdgePerm_apply {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm SingleEdgeSticker) :
    embedSingleEdgePerm hn σ = orbitPermEquiv hn (ofSingleEdgePerm n σ) := by rfl

@[simp] theorem embedCoupledEdgePerm_apply {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CoupledEdgeSticker) :
    embedCoupledEdgePerm hn i σ = orbitPermEquiv hn (ofCoupledEdgePerm n i σ) := by rfl

@[simp] theorem embedCenterCornerPerm_apply {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (σ : Equiv.Perm CenterCornerPos) :
    embedCenterCornerPerm hn i σ = orbitPermEquiv hn (ofCenterCornerPerm n i σ) := by rfl

@[simp] theorem embedCenterEdgePerm_apply {n : ℕ} (hn : 2 ≤ n) (p : CenterEdgeOrbitIdx n)
    (σ : Equiv.Perm CenterEdgePos) :
    embedCenterEdgePerm hn p σ = orbitPermEquiv hn (ofCenterEdgePerm n p σ) := by rfl

@[simp] theorem embedFixedCenterPerm_apply {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm Face) :
    embedFixedCenterPerm hn σ = orbitPermEquiv hn (ofFixedCenterPerm n σ) := by rfl

theorem embedCornerPerm_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (embedCornerPerm hn) :=
  (orbitPermEquiv hn).injective.comp (ofCornerPerm_injective n)

theorem embedSingleEdgePerm_injective {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    Function.Injective (embedSingleEdgePerm hn) :=
  (orbitPermEquiv hn).injective.comp (ofSingleEdgePerm_injective hodd)

theorem embedCoupledEdgePerm_injective {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    Function.Injective (embedCoupledEdgePerm hn i) :=
  (orbitPermEquiv hn).injective.comp (ofCoupledEdgePerm_injective n i)

theorem embedCenterCornerPerm_injective {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    Function.Injective (embedCenterCornerPerm hn i) :=
  (orbitPermEquiv hn).injective.comp (ofCenterCornerPerm_injective n i)

theorem embedCenterEdgePerm_injective {n : ℕ} (hn : 2 ≤ n) (p : CenterEdgeOrbitIdx n) :
    Function.Injective (embedCenterEdgePerm hn p) :=
  (orbitPermEquiv hn).injective.comp (ofCenterEdgePerm_injective n p)

theorem embedFixedCenterPerm_injective {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    Function.Injective (embedFixedCenterPerm hn) :=
  (orbitPermEquiv hn).injective.comp (ofFixedCenterPerm_injective hodd)

end RubiksCube

end Papers.arxiv_2112_08602

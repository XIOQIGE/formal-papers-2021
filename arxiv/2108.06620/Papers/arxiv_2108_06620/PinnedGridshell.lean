module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schulze, Cameron Millar, Arek
   Mazurek, William Baker, "States of self-stress in symmetric frameworks and applications",
   arXiv:2108.06620 (v1), https://arxiv.org/abs/2108.06620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06620.PinnedFrameworks

/-!
# Concrete 561-Vertex Planar $\mathcal{C}_{2v}$ Gridshell Witness (Example 5, Figure 12)

Constructs the concrete 561-joint ($553$ internal, $8$ pinned boundary), 1102-bar non-crossing
planar $\mathcal{C}_{2v}$-symmetric gridshell form diagram witnessing every hypothesis and
conclusion of `pinned_c2v_example5_analysis` (Section 5, Example 5, ``,
lines 2365--2371 of `arXiv:2108.06620v1`).

## Source correspondence
* `stresses_symmetry_gridshells_arxiv.tex` (`arXiv:2108.06620v1`), Section 5, Example 5
  (lines 2365--2371), Figure 12 (``, `C2vgridshell_bill.png`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry

section Example5Witness

private theorem eq_c2v_grid (g : DihedralGroup 2) :
    g = c2vE ∨ g = c2vHalfTurn ∨ g = c2vReflH ∨ g = c2vReflV := by
  cases g with
  | r i => fin_cases i <;> [exact Or.inl c2vE_def.symm; exact Or.inr (Or.inl c2vHalfTurn_def.symm)]
  | sr i => fin_cases i <;> [exact Or.inr (Or.inr (Or.inr c2vReflV_def.symm));
      exact Or.inr (Or.inr (Or.inl c2vReflH_def.symm))]

private def rect (a b c d : ℤ) : Finset (ℤ × ℤ) := Finset.Icc a b ×ˢ Finset.Icc c d

private def rects : List (ℤ × ℤ × ℤ × ℤ) → Finset (ℤ × ℤ)
  | [] => ∅
  | (a, b, c, d) :: ls => rect a b c d ∪ rects ls

private def rectDisj (r₁ r₂ : ℤ × ℤ × ℤ × ℤ) : Bool :=
  decide (r₁.2.1 < r₂.1 ∨ r₂.2.1 < r₁.1 ∨ r₁.2.2.2 < r₂.2.2.1 ∨ r₂.2.2.2 < r₁.2.2.1)

private def rectsOk : List (ℤ × ℤ × ℤ × ℤ) → Bool
  | [] => true
  | r :: ls => ls.all (rectDisj r) && rectsOk ls

private def rectsSum : List (ℤ × ℤ × ℤ × ℤ) → ℕ
  | [] => 0
  | (a, b, c, d) :: ls => (b + 1 - a).toNat * (d + 1 - c).toNat + rectsSum ls

private def rectsMem (z : ℤ × ℤ) : List (ℤ × ℤ × ℤ × ℤ) → Prop
  | [] => False
  | (a, b, c, d) :: ls => (a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d) ∨ rectsMem z ls

private theorem mem_rects_iff (z : ℤ × ℤ) : ∀ l, z ∈ rects l ↔ rectsMem z l
  | [] => by simp [rects, rectsMem]
  | _ :: ls => by simp [rects, rect, rectsMem, Finset.mem_Icc, mem_rects_iff z ls, and_assoc]

private theorem disjoint_rect_rects (r : ℤ × ℤ × ℤ × ℤ) : ∀ ls,
    (∀ a ∈ ls, rectDisj r a = true) → Disjoint (rect r.1 r.2.1 r.2.2.1 r.2.2.2) (rects ls)
  | [], _ => disjoint_bot_right
  | (a, b, c, d) :: ls, h => by
    rw [rects, Finset.disjoint_union_right]
    refine ⟨Finset.disjoint_left.mpr fun z h1 h2 ↦ ?_,
      disjoint_rect_rects r ls fun x hx ↦ h x (List.mem_cons_of_mem _ hx)⟩
    have hd := h (a, b, c, d) (List.mem_cons_self ..)
    simp only [rectDisj, decide_eq_true_eq] at hd
    simp only [rect, Finset.mem_product, Finset.mem_Icc] at h1 h2
    omega

private theorem card_rects : ∀ l : List (ℤ × ℤ × ℤ × ℤ), rectsOk l = true →
    (rects l).card = rectsSum l
  | [], _ => rfl
  | r :: ls, h => by
    simp only [rectsOk, Bool.and_eq_true, List.all_eq_true] at h
    rw [rects, Finset.card_union_of_disjoint (disjoint_rect_rects r ls h.1), rect,
      Finset.card_product, Int.card_Icc, Int.card_Icc, card_rects ls h.2]
    rfl

private def intBoxes : List (ℤ × ℤ × ℤ × ℤ) :=
  [(0, 0, -9, 9), (-3, -1, 0, 0), (1, 3, 0, 0), (-11, -1, -12, -1), (-11, -1, 1, 12),
    (1, 11, -12, -1), (1, 11, 1, 12)]

private def pinBoxes : List (ℤ × ℤ × ℤ × ℤ) :=
  [(-12, -12, -2, -1), (-12, -12, 1, 2), (12, 12, -2, -1), (12, 12, 1, 2)]

private def hBoxes : List (ℤ × ℤ × ℤ × ℤ) :=
  [(-3, -2, 0, 0), (1, 2, 0, 0), (-12, 11, -2, -1), (-12, 11, 1, 2), (-11, 10, -9, -3),
    (-11, 10, 3, 9), (-11, -2, -12, -10), (1, 10, -12, -10), (-11, -2, 10, 12), (1, 10, 10, 12)]

private def vBoxes : List (ℤ × ℤ × ℤ × ℤ) :=
  [(0, 0, -9, 8), (-3, -1, -12, 11), (1, 3, -12, 11), (-11, -4, -12, -2), (-11, -4, 1, 11),
    (4, 11, -12, -2), (4, 11, 1, 11)]

private def dBoxes : List (ℤ × ℤ × ℤ × ℤ) :=
  [(-10, -1, -1, -1), (-10, -1, 1, 1), (1, 10, -1, -1), (1, 10, 1, 1), (-5, -1, -3, -3),
    (-5, -1, 3, 3), (1, 5, -3, -3), (1, 5, 3, 3)]

/-- Predicate characterizing the 561 integer grid coordinates of `Fig12Vertex`. -/
@[expose] def InFig12 (z : ℤ × ℤ) : Prop :=
  (z.1 = 0 ∧ -9 ≤ z.2 ∧ z.2 ≤ 9) ∨ (-3 ≤ z.1 ∧ z.1 ≤ -1 ∧ z.2 = 0) ∨
  (1 ≤ z.1 ∧ z.1 ≤ 3 ∧ z.2 = 0) ∨
  ((-11 ≤ z.1 ∧ z.1 ≤ -1 ∨ 1 ≤ z.1 ∧ z.1 ≤ 11) ∧ (-12 ≤ z.2 ∧ z.2 ≤ -1 ∨ 1 ≤ z.2 ∧ z.2 ≤ 12)) ∨
  ((z.1 = -12 ∨ z.1 = 12) ∧ (-2 ≤ z.2 ∧ z.2 ≤ -1 ∨ 1 ≤ z.2 ∧ z.2 ≤ 2))

private instance (z : ℤ × ℤ) : Decidable (InFig12 z) := by rw [InFig12]; infer_instance

private theorem mem_rects_inFig12 (z : ℤ × ℤ) : z ∈ rects (intBoxes ++ pinBoxes) ↔ InFig12 z := by
  rw [mem_rects_iff]; simp only [InFig12, rectsMem, intBoxes, pinBoxes, List.cons_append,
    List.nil_append, or_false]
  constructor <;> intro h
  · rcases h with h | h | h | h | h | h | h | h | h | h | h <;> omega
  · rcases h with h | h | h | ⟨h | h, h' | h'⟩ | ⟨h | h, h' | h'⟩ <;> omega

private def diagNext (a : ℤ) : ℤ := if 0 < a then a + 1 else a - 1
private def unitBox (a : ℤ) : ℤ := if 0 < a then a else a - 1

private abbrev fig12DirAdj (a b : ℤ × ℤ) : Prop :=
  (a ∈ rects hBoxes ∧ b = (a.1 + 1, a.2)) ∨ (a ∈ rects vBoxes ∧ b = (a.1, a.2 + 1)) ∨
  (a ∈ rects dBoxes ∧ b = (diagNext a.1, diagNext a.2))

private abbrev fig12AdjZ (a b : ℤ × ℤ) : Prop := fig12DirAdj a b ∨ fig12DirAdj b a

private def sx : DihedralGroup 2 → ℤ
  | .r i => if i = 0 then 1 else -1
  | .sr i => if i = 0 then -1 else 1

private def sy : DihedralGroup 2 → ℤ
  | .r i => if i = 0 then 1 else -1
  | .sr i => if i = 0 then 1 else -1

private theorem sx_one : sx 1 = 1 := by decide
private theorem sy_one : sy 1 = 1 := by decide
private theorem sx_mul (a b : DihedralGroup 2) : sx (a * b) = sx a * sx b := by revert a b; decide
private theorem sy_mul (a b : DihedralGroup 2) : sy (a * b) = sy a * sy b := by revert a b; decide
private theorem sx_vals (g : DihedralGroup 2) : sx g = 1 ∨ sx g = -1 := by revert g; decide
private theorem sy_vals (g : DihedralGroup 2) : sy g = 1 ∨ sy g = -1 := by revert g; decide

private theorem sxy_elems :
    sx c2vE = 1 ∧ sy c2vE = 1 ∧ sx c2vHalfTurn = -1 ∧ sy c2vHalfTurn = -1 ∧
    sx c2vReflH = 1 ∧ sy c2vReflH = -1 ∧ sx c2vReflV = -1 ∧ sy c2vReflV = 1 := by
  rw [c2vE_def, c2vHalfTurn_def, c2vReflH_def, c2vReflV_def]; decide

private theorem inFig12_sxy (g : DihedralGroup 2) {z : ℤ × ℤ} (hz : InFig12 z) :
    InFig12 (sx g * z.1, sy g * z.2) := by
  have hnx : ∀ {w : ℤ × ℤ}, InFig12 w → InFig12 (-w.1, w.2) := fun hw ↦ by
    simp only [InFig12] at hw ⊢; rcases hw with h | h | h | h | h <;> omega
  have hny : ∀ {w : ℤ × ℤ}, InFig12 w → InFig12 (w.1, -w.2) := fun hw ↦ by
    simp only [InFig12] at hw ⊢; rcases hw with h | h | h | h | h <;> omega
  rcases sx_vals g with hx | hx <;> rcases sy_vals g with hy | hy <;>
    simp only [hx, hy, one_mul, neg_mul]
  · exact hz
  · exact hny hz
  · exact hnx hz
  · exact hnx (hny hz)

private theorem fig12AdjZ_symm {a b : ℤ × ℤ} (h : fig12AdjZ a b) : fig12AdjZ b a := Or.symm h

private theorem fig12AdjZ_irrefl (a : ℤ × ℤ) (h : fig12AdjZ a a) : False := by
  rcases h with h | h <;> rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    simp only [diagNext, Prod.ext_iff] at h <;> omega

/-- 561-vertex joint type of the concrete planar $\mathcal{C}_{2v}$-pinned Example 5 witness. -/
abbrev Fig12Vertex : Type := {z : ℤ × ℤ // InFig12 z}

/-- Boundary pinning predicate on `Fig12Vertex` ($8$ blue corner joints $|x| = 12$). -/
def fig12IsPinned (u : Fig12Vertex) : Bool := decide (u.1.1 = 12 ∨ u.1.1 = -12)

private theorem fig12IsPinned_def (u : Fig12Vertex) :
    fig12IsPinned u = decide (u.1.1 = 12 ∨ u.1.1 = -12) := by rfl

/-- 1102-bar graph of the concrete Example 5 planar gridshell witness. -/
def fig12Graph : SimpleGraph Fig12Vertex where
  Adj u v := fig12AdjZ u.1 v.1
  symm := ⟨fun _ _ h ↦ fig12AdjZ_symm h⟩
  loopless := ⟨fun u h ↦ fig12AdjZ_irrefl u.1 h⟩

private theorem fig12Graph_adj (u v : Fig12Vertex) : fig12Graph.Adj u v ↔ fig12AdjZ u.1 v.1 := by
  rfl

/-- Exact rational coordinates of `Fig12Vertex`. -/
def fig12Coords (u : Fig12Vertex) : ℚ × ℚ := (u.1.1, u.1.2)

/-- Planar embedding of `Fig12Vertex` in $\mathbb{R}^2$. -/
noncomputable def fig12Config (u : Fig12Vertex) : Plane := ratPoint (fig12Coords u)

/-- `Fintype` instance on `Fig12Vertex`. -/
@[instance_reducible]
def fig12Fintype : Fintype Fig12Vertex :=
  Fintype.subtype (rects (intBoxes ++ pinBoxes)) mem_rects_inFig12

/-- $\mathcal{C}_{2v}$ action on `Fig12Vertex`. -/
@[instance_reducible]
def fig12MulAction : MulAction (DihedralGroup 2) Fig12Vertex where
  smul g u := ⟨(sx g * u.1.1, sy g * u.1.2), inFig12_sxy g u.2⟩
  one_smul u := Subtype.ext (by change (sx 1 * u.1.1, sy 1 * u.1.2) = u.1; simp [sx_one, sy_one])
  mul_smul g₁ g₂ u := Subtype.ext (by
    change (sx (g₁ * g₂) * u.1.1, sy (g₁ * g₂) * u.1.2) =
      (sx g₁ * (sx g₂ * u.1.1), sy g₁ * (sy g₂ * u.1.2))
    simp [sx_mul, sy_mul, mul_assoc])

private theorem fig12_hpin (g : DihedralGroup 2) (u : Fig12Vertex) :
    fig12IsPinned (fig12MulAction.smul g u) = fig12IsPinned u := by
  change decide (sx g * u.1.1 = 12 ∨ sx g * u.1.1 = -12) = decide (u.1.1 = 12 ∨ u.1.1 = -12)
  rcases sx_vals g with h | h <;> simp only [h, one_mul, neg_mul, decide_eq_decide]
  · constructor <;> intro h' <;> omega

/-- $\mathcal{C}_{2v}$ action on internal vertices `InternalVertex fig12IsPinned`. -/
@[instance_reducible]
def fig12InternalMulAction : MulAction (DihedralGroup 2) (InternalVertex fig12IsPinned) where
  smul g i := ⟨fig12MulAction.smul g i.1, by rw [fig12_hpin g i.1, i.2]⟩
  one_smul _ := Subtype.ext (fig12MulAction.one_smul _)
  mul_smul _ _ _ := Subtype.ext (fig12MulAction.mul_smul _ _ _)

attribute [local instance] fig12Fintype fig12MulAction fig12InternalMulAction

private theorem fig12_smul_val (g : DihedralGroup 2) (u : Fig12Vertex) :
    (g • u).1 = (sx g * u.1.1, sy g * u.1.2) := by rfl

/-- `fig12Graph` has $\mathcal{C}_{2v}$ graph symmetry. -/
theorem fig12_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 2) fig12Graph := by
  have hv : ∀ a b : ℤ × ℤ, fig12DirAdj a b → fig12AdjZ (-a.1, a.2) (-b.1, b.2) := by
    rintro ⟨x, y⟩ _ (⟨hh, rfl⟩ | ⟨hv', rfl⟩ | ⟨hd, rfl⟩)
    · right; left; refine ⟨?_, Prod.ext (by omega) rfl⟩
      rw [mem_rects_iff] at hh ⊢; simp only [hBoxes, rectsMem, or_false] at hh ⊢
      rcases hh with h | h | h | h | h | h | h | h | h | h <;> omega
    · left; right; left; refine ⟨?_, Prod.ext rfl rfl⟩
      rw [mem_rects_iff] at hv' ⊢; simp only [vBoxes, rectsMem, or_false] at hv' ⊢
      rcases hv' with h | h | h | h | h | h | h <;> omega
    · left; right; right
      rw [mem_rects_iff] at hd ⊢; simp only [dBoxes, rectsMem, or_false] at hd ⊢
      have hdn : diagNext (-x) = -diagNext x := by simp only [diagNext]; split_ifs <;> omega
      refine ⟨?_, Prod.ext hdn.symm rfl⟩; rcases hd with h | h | h | h | h | h | h | h <;> omega
  have hh : ∀ a b : ℤ × ℤ, fig12DirAdj a b → fig12AdjZ (a.1, -a.2) (b.1, -b.2) := by
    rintro ⟨x, y⟩ _ (⟨hh', rfl⟩ | ⟨hv', rfl⟩ | ⟨hd, rfl⟩)
    · left; left; refine ⟨?_, Prod.ext rfl rfl⟩
      rw [mem_rects_iff] at hh' ⊢; simp only [hBoxes, rectsMem, or_false] at hh' ⊢
      rcases hh' with h | h | h | h | h | h | h | h | h | h <;> omega
    · right; right; left; refine ⟨?_, Prod.ext rfl (by omega)⟩
      rw [mem_rects_iff] at hv' ⊢; simp only [vBoxes, rectsMem, or_false] at hv' ⊢
      rcases hv' with h | h | h | h | h | h | h <;> omega
    · left; right; right
      rw [mem_rects_iff] at hd ⊢; simp only [dBoxes, rectsMem, or_false] at hd ⊢
      have hdn : diagNext (-y) = -diagNext y := by simp only [diagNext]; split_ifs <;> omega
      refine ⟨?_, Prod.ext rfl hdn.symm⟩; rcases hd with h | h | h | h | h | h | h | h <;> omega
  have hv2 : ∀ a b, fig12AdjZ a b → fig12AdjZ (-a.1, a.2) (-b.1, b.2) := fun _ _ h ↦
    h.elim (hv _ _) (fun h' ↦ (hv _ _ h').symm)
  have hh2 : ∀ a b, fig12AdjZ a b → fig12AdjZ (a.1, -a.2) (b.1, -b.2) := fun _ _ h ↦
    h.elim (hh _ _) (fun h' ↦ (hh _ _ h').symm)
  rw [isGraphSymmetry_iff]; intro g u v huv
  rw [fig12Graph_adj, fig12_smul_val, fig12_smul_val]; rw [fig12Graph_adj] at huv
  rcases sx_vals g with hx | hx <;> rcases sy_vals g with hy | hy <;>
    simp only [hx, hy, one_mul, neg_mul]
  · exact huv
  · exact hh2 _ _ huv
  · exact hv2 _ _ huv
  · exact hv2 _ _ (hh2 _ _ huv)

/-- `fig12Config` is $\mathcal{C}_{2v}$-equivariant under `dihedralPlaneRep 2`. -/
theorem fig12_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 2) fig12Config := by
  rw [isEquivariantConfig_iff]; intro g u
  obtain ⟨_, _, hh1, hh2, hrh1, hrh2, hrv1, hrv2⟩ := sxy_elems
  rcases eq_c2v_grid g with rfl | rfl | rfl | rfl
  · rw [c2vE_eq_one, one_smul, map_one]; rfl
  · ext c; rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [fig12Config, fig12Coords, dihedralPlaneRep_c2vHalfTurn, fig12_smul_val, hh1, hh2]
  · ext c; rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [fig12Config, fig12Coords, dihedralPlaneRep_c2vReflH, fig12_smul_val, hrh1, hrh2]
  · ext c; rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [fig12Config, fig12Coords, dihedralPlaneRep_c2vReflV, fig12_smul_val, hrv1, hrv2]

private theorem unitBox_inj {a b : ℤ} (h : unitBox a = unitBox b) : a = b := by
  simp only [unitBox] at h; split_ifs at h <;> omega

private theorem mem_unitBox {a : ℤ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (unitBox a : ℝ) < (1 - t) * a + t * diagNext a ∧
      (1 - t) * a + t * diagNext a < (unitBox a : ℝ) + 1 := by
  simp only [unitBox, diagNext]; split_ifs <;> push_cast <;> constructor <;> nlinarith

private theorem no_int_in_open {m k : ℤ} {r : ℝ} (hr : r = (k : ℝ))
    (h1 : (m : ℝ) < r) (h2 : r < (m : ℝ) + 1) : False := by
  rw [hr] at h1 h2; have := Int.cast_lt (R := ℝ).mp h1
  have := Int.cast_lt (R := ℝ).mp (by exact_mod_cast h2 : (k : ℝ) < (m + 1 : ℤ)); omega

private theorem open_unit_eq {m₁ m₂ : ℤ} {r : ℝ} (h1 : (m₁ : ℝ) < r) (h1' : r < (m₁ : ℝ) + 1)
    (h2 : (m₂ : ℝ) < r) (h2' : r < (m₂ : ℝ) + 1) : m₁ = m₂ := by
  have := Int.cast_lt (R := ℝ).mp (by exact_mod_cast h1.trans h2' : (m₁ : ℝ) < (m₂ + 1 : ℤ))
  have := Int.cast_lt (R := ℝ).mp (by exact_mod_cast h2.trans h1' : (m₂ : ℝ) < (m₁ + 1 : ℤ)); omega

private theorem openSeg_coord_bounds {a b : ℤ × ℤ} {x : Plane} (hab : fig12DirAdj a b)
    (hx : x ∈ openSegment ℝ (ratPoint (a.1, a.2)) (ratPoint (b.1, b.2))) :
    (b = (a.1 + 1, a.2) ∧ (a.1 : ℝ) < x 0 ∧ x 0 < (a.1 : ℝ) + 1 ∧ x 1 = (a.2 : ℝ)) ∨
    (b = (a.1, a.2 + 1) ∧ x 0 = (a.1 : ℝ) ∧ (a.2 : ℝ) < x 1 ∧ x 1 < (a.2 : ℝ) + 1) ∨
    (b = (diagNext a.1, diagNext a.2) ∧ (unitBox a.1 : ℝ) < x 0 ∧ x 0 < (unitBox a.1 : ℝ) + 1 ∧
      (unitBox a.2 : ℝ) < x 1 ∧ x 1 < (unitBox a.2 : ℝ) + 1) := by
  rw [openSegment_eq_image_lineMap, Set.mem_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · left; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [AffineMap.lineMap_apply_module, ratPoint_apply_zero, ratPoint_apply_one] <;> linarith
  · right; left; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [AffineMap.lineMap_apply_module, ratPoint_apply_zero, ratPoint_apply_one] <;> linarith
  · right; right; have hdx := mem_unitBox (a := a.1) ht0 ht1
    have hdy := mem_unitBox (a := a.2) ht0 ht1
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [AffineMap.lineMap_apply_module, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, ratPoint_apply_zero, ratPoint_apply_one, Rat.cast_intCast] <;>
      [exact hdx.1; exact hdx.2; exact hdy.1; exact hdy.2]

/-- `fig12Graph` realized by `fig12Config` is a valid non-crossing planar framework. -/
theorem fig12_isPlanarFramework : IsPlanarFramework fig12Graph fig12Config := by
  rw [isPlanarFramework_iff]; refine ⟨?_, ?_, ?_⟩
  · intro u v huv; have hq := ratPoint_injective huv
    exact Subtype.ext (Prod.ext (Int.cast_injective (Rat.cast_injective (congr_arg Prod.fst hq)))
      (Int.cast_injective (Rat.cast_injective (congr_arg Prod.snd hq))))
  · rw [eq_top_iff]; intro w _
    let o : Fig12Vertex := ⟨(0, 0), by decide⟩
    let ex : Fig12Vertex := ⟨(1, 0), by decide⟩; let ey : Fig12Vertex := ⟨(0, 1), by decide⟩
    let idx : Fin 3 → Fig12Vertex := ![o, ex, ey]; let wts : Fin 3 → ℝ := ![1 - w 0 - w 1, w 0, w 1]
    have hsum : ∑ k : Fin 3, wts k = 1 := by simp [wts, Fin.sum_univ_three]; ring
    have heq : Finset.univ.affineCombination ℝ (fig12Config ∘ idx) wts = w := by
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum
        (fig12Config o)]
      ext c; rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
        simp [Fin.sum_univ_three, idx, wts, fig12Config, fig12Coords, o, ex, ey]
    rw [← heq]; exact affineSpan_mono ℝ (Set.range_comp_subset_range idx fig12Config)
      (affineCombination_mem_affineSpan hsum (fig12Config ∘ idx))
  · have dir_of_adj : ∀ {u v : Fig12Vertex}, fig12Graph.Adj u v →
        ∃ a b : ℤ × ℤ, fig12DirAdj a b ∧ (s(u.1, v.1) : Sym2 (ℤ × ℤ)) = s(a, b) ∧
          openSegment ℝ (fig12Config u) (fig12Config v) =
            openSegment ℝ (ratPoint (a.1, a.2)) (ratPoint (b.1, b.2)) := fun {u v} huv ↦
      (fig12Graph_adj u v).mp huv |>.elim (fun h ↦ ⟨u.1, v.1, h, rfl, rfl⟩)
        (fun h ↦ ⟨v.1, u.1, h, Sym2.eq_swap, openSegment_symm ℝ _ _⟩)
    rw [isNonCrossingBars_iff]; refine ⟨fun {u₁ v₁ u₂ v₂} h₁ h₂ hne ↦ ?_, fun {u v} k huv hmem ↦ ?_⟩
    · obtain ⟨a₁, b₁, hd₁, hs₁, hseg₁⟩ := dir_of_adj h₁
      obtain ⟨a₂, b₂, hd₂, hs₂, hseg₂⟩ := dir_of_adj h₂
      rw [hseg₁, hseg₂, Set.disjoint_left]; intro x hx₁ hx₂
      have heq : s(a₁, b₁) = s(a₂, b₂) → False := fun h ↦ hne <| by
        have h' := Sym2.eq_iff.mp (hs₁.trans (h.trans hs₂.symm))
        exact Sym2.eq_iff.mpr (h'.imp (fun ⟨p, q⟩ ↦ ⟨Subtype.ext p, Subtype.ext q⟩)
          (fun ⟨p, q⟩ ↦ ⟨Subtype.ext p, Subtype.ext q⟩))
      rcases openSeg_coord_bounds hd₁ hx₁ with ⟨rfl, hx0, hx0', hy⟩ |
          ⟨rfl, hx0, hy, hy'⟩ | ⟨rfl, hx0, hx0', hy, hy'⟩ <;>
        rcases openSeg_coord_bounds hd₂ hx₂ with ⟨rfl, hx20, hx20', hy2⟩ |
          ⟨rfl, hx20, hy2, hy2'⟩ | ⟨rfl, hx20, hx20', hy2, hy2'⟩ <;>
        first | exact no_int_in_open hx20 hx0 hx0' | exact no_int_in_open hx0 hx20 hx20' |
          exact no_int_in_open hy hy2 hy2' | exact no_int_in_open hy2 hy hy' |
          exact heq (by rw [Prod.ext (open_unit_eq hx0 hx0' hx20 hx20')
            (Int.cast_injective (hy.symm.trans hy2))]) |
          exact heq (by rw [Prod.ext (Int.cast_injective (hx0.symm.trans hx20))
            (open_unit_eq hy hy' hy2 hy2')]) |
          exact heq (by rw [Prod.ext (unitBox_inj (open_unit_eq hx0 hx0' hx20 hx20'))
            (unitBox_inj (open_unit_eq hy hy' hy2 hy2'))])
    · obtain ⟨a, b, hd, _, hseg⟩ := dir_of_adj huv; rw [hseg] at hmem
      have hk0 : fig12Config k 0 = (k.1.1 : ℝ) := by simp [fig12Config, fig12Coords]
      have hk1 : fig12Config k 1 = (k.1.2 : ℝ) := by simp [fig12Config, fig12Coords]
      rcases openSeg_coord_bounds hd hmem with ⟨_, hx0, hx0', _⟩ | ⟨_, _, hy, hy'⟩ |
          ⟨_, hx0, hx0', _, _⟩ <;>
        first | exact no_int_in_open hk0 hx0 hx0' | exact no_int_in_open hk1 hy hy'

private theorem fig12_hIn {z : ℤ × ℤ} (hz : z ∈ rects hBoxes) :
    InFig12 z ∧ InFig12 (z.1 + 1, z.2) := by
  rw [mem_rects_iff] at hz; simp only [hBoxes, rectsMem, or_false] at hz
  simp only [InFig12]; rcases hz with h | h | h | h | h | h | h | h | h | h <;> omega

private theorem fig12_vIn {z : ℤ × ℤ} (hz : z ∈ rects vBoxes) :
    InFig12 z ∧ InFig12 (z.1, z.2 + 1) := by
  rw [mem_rects_iff] at hz; simp only [vBoxes, rectsMem, or_false] at hz
  simp only [InFig12]; rcases hz with h | h | h | h | h | h | h <;> omega

private theorem fig12_dIn {z : ℤ × ℤ} (hz : z ∈ rects dBoxes) :
    InFig12 z ∧ InFig12 (diagNext z.1, diagNext z.2) := by
  rw [mem_rects_iff] at hz; simp only [dBoxes, rectsMem, or_false] at hz
  simp only [InFig12, diagNext]
  rcases hz with h | h | h | h | h | h | h | h <;> split_ifs <;> omega

private noncomputable def fig12EdgeMap :
    ↥(rects hBoxes) ⊕ ↥(rects vBoxes) ⊕ ↥(rects dBoxes) → fig12Graph.edgeSet
  | .inl z => ⟨s(⟨z.1, (fig12_hIn z.2).1⟩, ⟨(z.1.1 + 1, z.1.2), (fig12_hIn z.2).2⟩),
      fig12Graph.mem_edgeSet.mpr ((fig12Graph_adj _ _).mpr (Or.inl (Or.inl ⟨z.2, rfl⟩)))⟩
  | .inr (.inl z) => ⟨s(⟨z.1, (fig12_vIn z.2).1⟩, ⟨(z.1.1, z.1.2 + 1), (fig12_vIn z.2).2⟩),
      fig12Graph.mem_edgeSet.mpr ((fig12Graph_adj _ _).mpr (Or.inl (Or.inr (Or.inl ⟨z.2, rfl⟩))))⟩
  | .inr (.inr z) => ⟨s(⟨z.1, (fig12_dIn z.2).1⟩,
      ⟨(diagNext z.1.1, diagNext z.1.2), (fig12_dIn z.2).2⟩),
      fig12Graph.mem_edgeSet.mpr ((fig12Graph_adj _ _).mpr (Or.inl (Or.inr (Or.inr ⟨z.2, rfl⟩))))⟩

private theorem diagNext_ne (a : ℤ) : diagNext a ≠ a := by
  simp only [diagNext]; split_ifs <;> omega

private theorem diagNext_inv_ne {a b : ℤ} (h1 : a = diagNext b) (h2 : diagNext a = b) : False := by
  simp only [diagNext] at h1 h2; split_ifs at h1 h2 <;> omega

private theorem sym2_edge_proj {a₁ b₁ a₂ b₂ : Fig12Vertex}
    (h : (s(a₁, b₁) : Sym2 Fig12Vertex) = s(a₂, b₂)) :
    (a₁.1 = a₂.1 ∧ b₁.1 = b₂.1) ∨ (a₁.1 = b₂.1 ∧ b₁.1 = a₂.1) := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congr_arg Subtype.val h1, congr_arg Subtype.val h2⟩
  · exact Or.inr ⟨congr_arg Subtype.val h1, congr_arg Subtype.val h2⟩

private theorem fig12EdgeMap_bijective : Function.Bijective fig12EdgeMap := by
  refine ⟨fun x y hxy ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · rcases x with zx | zx | zx <;> rcases y with zy | zy | zy <;>
      (have hs := sym2_edge_proj (congr_arg Subtype.val hxy); dsimp only [fig12EdgeMap] at hs)
    · rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg Sum.inl (Subtype.ext h1)
      · have := congr_arg Prod.fst h1; have := congr_arg Prod.fst h2; omega
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        have := congr_arg Prod.fst h1 <;> have := congr_arg Prod.fst h2 <;> omega
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have s1 : zx.1.2 = zy.1.2 := congr_arg Prod.snd h1
        have s2 : zx.1.2 = diagNext zy.1.2 := congr_arg Prod.snd h2
        exact absurd (s1.symm.trans s2) (diagNext_ne zy.1.2).symm
      · have s1 : zx.1.2 = diagNext zy.1.2 := congr_arg Prod.snd h1
        have s2 : zx.1.2 = zy.1.2 := by simpa using congr_arg Prod.snd h2
        exact absurd (s2.symm.trans s1) (diagNext_ne zy.1.2).symm
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        have := congr_arg Prod.fst h1 <;> have := congr_arg Prod.fst h2 <;> omega
    · rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h1)
      · have := congr_arg Prod.snd h1; have := congr_arg Prod.snd h2; omega
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have s1 : zx.1.1 = zy.1.1 := congr_arg Prod.fst h1
        have s2 : zx.1.1 = diagNext zy.1.1 := congr_arg Prod.fst h2
        exact absurd (s1.symm.trans s2) (diagNext_ne zy.1.1).symm
      · have s1 : zx.1.1 = diagNext zy.1.1 := congr_arg Prod.fst h1
        have s2 : zx.1.1 = zy.1.1 := by simpa using congr_arg Prod.fst h2
        exact absurd (s2.symm.trans s1) (diagNext_ne zy.1.1).symm
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ((congr_arg Prod.snd h2).trans (congr_arg Prod.snd h1).symm)
          (diagNext_ne zx.1.2)
      · exact absurd ((congr_arg Prod.snd h2).trans (congr_arg Prod.snd h1).symm)
          (diagNext_ne zx.1.2)
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ((congr_arg Prod.fst h2).trans (congr_arg Prod.fst h1).symm)
          (diagNext_ne zx.1.1)
      · exact absurd ((congr_arg Prod.fst h2).trans (congr_arg Prod.fst h1).symm)
          (diagNext_ne zx.1.1)
    · rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h1)
      · exact False.elim (diagNext_inv_ne (congr_arg Prod.fst h1) (congr_arg Prod.fst h2))
  · revert he; refine Sym2.ind (fun u v huv ↦ ?_) e
    have dir_hit : ∀ {a b : Fig12Vertex} (hab : fig12DirAdj a.1 b.1),
        ∃ x, fig12EdgeMap x =
          ⟨s(a, b), fig12Graph.mem_edgeSet.mpr ((fig12Graph_adj a b).mpr (Or.inl hab))⟩ := by
      intro a b hab; rcases hab with ⟨hh, hb⟩ | ⟨hv', hb⟩ | ⟨hd, hb⟩
      · exact ⟨.inl ⟨a.1, hh⟩, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext rfl,
          Subtype.ext hb.symm⟩))⟩
      · exact ⟨.inr (.inl ⟨a.1, hv'⟩), Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext rfl,
          Subtype.ext hb.symm⟩))⟩
      · exact ⟨.inr (.inr ⟨a.1, hd⟩), Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext rfl,
          Subtype.ext hb.symm⟩))⟩
    rcases (fig12Graph_adj u v).mp (fig12Graph.mem_edgeSet.mp huv) with h | h
    · exact dir_hit h
    · obtain ⟨x, hx⟩ := dir_hit h; exact ⟨x, hx.trans (Subtype.ext Sym2.eq_swap)⟩

/-- **Concrete joint-satisfiability witness for Example 5**: `fig12Graph` on `Fig12Vertex`
(`553` internal joints, `8` pinned boundary joints, `1102` non-crossing planar bars, $k = 4$,
$v_c = 1$, $e_2 = 0$, $e_{\sigma_v} = 18$, $e_{\sigma_h} = 4$) eliminates all trivial motions and
satisfies every hypothesis and conclusion of `pinned_c2v_example5_analysis`. -/
theorem fig12_example5_witness :
    (trivialFlexSubmodule fig12Config).comap (extendPinnedZero fig12IsPinned) = ⊥ ∧
    Nat.card (InternalVertex fig12IsPinned) = 553 ∧ Nat.card fig12Graph.edgeSet = 1102 ∧
    fixedVertexCount (InternalVertex fig12IsPinned) c2vHalfTurn = 1 ∧
    fixedEdgeCount fig12_isGraphSymmetry c2vReflV = 18 ∧
    fixedEdgeCount fig12_isGraphSymmetry c2vReflH = 4 ∧
    pinnedFreedomNumber fig12Graph fig12IsPinned = 4 ∧
    fixedEdgeCount fig12_isGraphSymmetry c2vHalfTurn = 0 ∧
    pinnedC2vAlpha1 fig12IsPinned fig12_isGraphSymmetry = -5 ∧
    pinnedC2vAlpha2 fig12IsPinned fig12_isGraphSymmetry = 6 ∧
    pinnedC2vBeta1 fig12IsPinned fig12_isGraphSymmetry = 5 ∧
    pinnedC2vBeta2 fig12IsPinned fig12_isGraphSymmetry = -2 ∧
    (∀ g : DihedralGroup 2,
      pinnedC2vCharDiff (V := Fig12Vertex) (isPinned := fig12IsPinned)
        (fun g i ↦ by rfl) fig12_isGraphSymmetry fig12_isEquivariantConfig g =
        -5 * c2vCharA1 g + 6 * c2vCharA2 g + 5 * c2vCharB1 g - 2 * c2vCharB2 g) ∧
    7 ≤ pinnedSelfStressDim fig12Graph fig12IsPinned fig12Config ∧
    11 ≤ pinnedMechDim fig12Graph fig12IsPinned fig12Config := by
  classical
  obtain ⟨_, _, hh1, hh2, hrh1, hrh2, hrv1, hrv2⟩ := sxy_elems
  have htriv : (trivialFlexSubmodule fig12Config).comap (extendPinnedZero fig12IsPinned) = ⊥ :=
    trivialFlexSubmodule_comap_extendPinnedZero_eq_bot (k₁ := ⟨(12, 1), by decide⟩)
      (k₂ := ⟨(-12, 1), by decide⟩) (by rw [fig12IsPinned_def]; decide)
      (by rw [fig12IsPinned_def]; decide)
      (fun h ↦ by have := ratPoint_injective h; norm_num [fig12Coords] at this)
  have hint : Nat.card (InternalVertex fig12IsPinned) = 553 := by
    let eI : InternalVertex fig12IsPinned ≃ ↥(rects intBoxes) :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u.1, by
          have ha := u.2; rw [fig12IsPinned_def, decide_eq_false_iff_not] at hu
          rw [mem_rects_iff]; simp only [InFig12, intBoxes, rectsMem, or_false] at ha ⊢
          rcases ha with h | h | h | ⟨h | h, h' | h'⟩ | ⟨h, _⟩
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
          · omega⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨⟨z, by
          rw [mem_rects_iff] at hz; simp only [InFig12, intBoxes, rectsMem, or_false] at hz ⊢
          rcases hz with h | h | h | h | h | h | h <;> omega⟩, by
          rw [fig12IsPinned_def, decide_eq_false_iff_not]; dsimp only
          rw [mem_rects_iff] at hz; simp only [intBoxes, rectsMem, or_false] at hz
          rcases hz with h | h | h | h | h | h | h <;> omega⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr eI, Nat.card_eq_fintype_card, Fintype.card_coe,
      card_rects intBoxes (by decide)]
    decide
  have hedge : Nat.card fig12Graph.edgeSet = 1102 := by
    rw [← Nat.card_congr (Equiv.ofBijective fig12EdgeMap fig12EdgeMap_bijective),
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_coe, card_rects hBoxes (by decide),
      card_rects vBoxes (by decide), card_rects dBoxes (by decide)]
    decide
  have hvc : fixedVertexCount (InternalVertex fig12IsPinned) c2vHalfTurn = 1 := by
    rw [fixedVertexCount_eq_card_filter, Finset.card_eq_one]
    refine ⟨⟨⟨(0, 0), by decide⟩, by rw [fig12IsPinned_def]; decide⟩, Finset.ext fun u ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff]
    change (c2vHalfTurn • u.1).1 = u.1.1 ↔ u.1.1 = (0, 0)
    rw [fig12_smul_val, hh1, hh2]; simp only [Prod.ext_iff]; omega
  have he_iff : ∀ (g : DihedralGroup 2)
      (P : ↥(rects hBoxes) ⊕ ↥(rects vBoxes) ⊕ ↥(rects dBoxes) → Prop) [DecidablePred P],
      (∀ x, smulEdge fig12_isGraphSymmetry g (fig12EdgeMap x) = fig12EdgeMap x ↔ P x) →
      fixedEdgeCount fig12_isGraphSymmetry g = (Finset.univ.filter P).card := fun g P _ hP ↦ by
    rw [fixedEdgeCount_eq_card_filter, eq_comm]
    refine Finset.card_bij (fun x _ ↦ fig12EdgeMap x) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ fig12EdgeMap_bijective.injective h) fun e he ↦ ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP x).mpr (Finset.mem_filter.mp hx).2⟩
    · obtain ⟨x, rfl⟩ := fig12EdgeMap_bijective.surjective e
      exact ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hP x).mp (Finset.mem_filter.mp he).2⟩, rfl⟩
  have hev : fixedEdgeCount fig12_isGraphSymmetry c2vReflV = 18 := by
    rw [he_iff c2vReflV (fun x ↦ match x with | .inr (.inl z) => z.1.1 = 0 | _ => False) fun x ↦ by
      rcases x with z | z | z <;> simp only [fig12EdgeMap, smulEdge_mk, Sym2.eq_iff,
        Subtype.ext_iff, Prod.ext_iff, fig12_smul_val, hrv1, hrv2, one_mul, neg_mul]
      · simp only [iff_false]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
      · constructor
        · rintro (⟨⟨h1, _⟩, _⟩ | ⟨⟨_, h2⟩, _, h4⟩) <;> omega
        · intro hx; left; refine ⟨⟨by omega, trivial⟩, ⟨by omega, trivial⟩⟩
      · simp only [iff_false]
        rintro (⟨⟨h1, _⟩, ⟨h2, _⟩⟩ | ⟨⟨_, h2⟩, _⟩)
        · simp only [diagNext] at h2; split_ifs at h2 <;> omega
        · exact diagNext_ne z.1.2 h2.symm]
    let fV : ↥(rect 0 0 (-9) 8) → ↥(rects hBoxes) ⊕ ↥(rects vBoxes) ⊕ ↥(rects dBoxes) :=
      fun z ↦ .inr (.inl ⟨z.1, Finset.mem_union_left _ z.2⟩)
    have hbij := Finset.card_bij (s := (Finset.univ : Finset ↥(rect 0 0 (-9) 8)))
      (t := Finset.univ.filter fun x : ↥(rects hBoxes) ⊕ ↥(rects vBoxes) ⊕ ↥(rects dBoxes) ↦
        match x with | .inr (.inl z) => z.1.1 = 0 | _ => False)
      (fun z _ ↦ fV z)
      (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hz := z.2; simp only [rect, Finset.mem_product, Finset.mem_Icc] at hz
        dsimp only [fV]; omega⟩)
      (fun ⟨p₁, _⟩ _ ⟨p₂, _⟩ _ h ↦ by
        dsimp only [fV] at h; cases h; rfl)
      fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases x with _ | ⟨p, hp⟩ | _
        · exact hx.elim
        · dsimp only at hx
          rw [mem_rects_iff] at hp; simp only [vBoxes, rectsMem, or_false] at hp
          refine ⟨⟨p, by
            simp only [rect, Finset.mem_product, Finset.mem_Icc]
            rcases hp with h | h | h | h | h | h | h <;> omega⟩, Finset.mem_univ _, rfl⟩
        · exact hx.elim
    rw [← hbij, Finset.card_univ, Fintype.card_coe, rect, Finset.card_product]; simp
  have heh : fixedEdgeCount fig12_isGraphSymmetry c2vReflH = 4 := by
    rw [he_iff c2vReflH (fun x ↦ match x with | .inl z => z.1.2 = 0 | _ => False) fun x ↦ by
      rcases x with z | z | z <;> simp only [fig12EdgeMap, smulEdge_mk, Sym2.eq_iff,
        Subtype.ext_iff, Prod.ext_iff, fig12_smul_val, hrh1, hrh2, one_mul, neg_mul]
      · constructor
        · rintro (⟨⟨_, h1⟩, _⟩ | ⟨⟨h1, _⟩, _⟩) <;> omega
        · intro hy; left; refine ⟨⟨trivial, by omega⟩, ⟨trivial, by omega⟩⟩
      · simp only [iff_false]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
      · simp only [iff_false]
        rintro (⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨h1, _⟩, _⟩)
        · simp only [diagNext] at h2; split_ifs at h2 <;> omega
        · exact diagNext_ne z.1.1 h1.symm]
    have hHmem : ∀ z : ℤ × ℤ, z ∈ rects [(-3, -2, 0, 0), (1, 2, 0, 0)] → z ∈ rects hBoxes := by
      intro z hz; rw [mem_rects_iff] at hz ⊢; simp only [hBoxes, rectsMem, or_false] at hz ⊢
      rcases hz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    let fH : ↥(rects [(-3, -2, 0, 0), (1, 2, 0, 0)]) →
        ↥(rects hBoxes) ⊕ ↥(rects vBoxes) ⊕ ↥(rects dBoxes) :=
      fun z ↦ .inl ⟨z.1, hHmem z.1 z.2⟩
    have hbij := Finset.card_bij
      (s := (Finset.univ : Finset ↥(rects [(-3, -2, 0, 0), (1, 2, 0, 0)])))
      (t := Finset.univ.filter fun x : ↥(rects hBoxes) ⊕ ↥(rects vBoxes) ⊕ ↥(rects dBoxes) ↦
        match x with | .inl z => z.1.2 = 0 | _ => False)
      (fun z _ ↦ fH z)
      (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hz := z.2; rw [mem_rects_iff] at hz; simp only [rectsMem, or_false] at hz
        dsimp only [fH]; rcases hz with h | h <;> omega⟩)
      (fun ⟨p₁, _⟩ _ ⟨p₂, _⟩ _ h ↦ by
        dsimp only [fH] at h; cases h; rfl)
      fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases x with ⟨p, hp⟩ | _ | _
        · dsimp only at hx
          rw [mem_rects_iff] at hp; simp only [hBoxes, rectsMem, or_false] at hp
          refine ⟨⟨p, by
            rw [mem_rects_iff]; simp only [rectsMem, or_false]
            rcases hp with h | h | h | h | h | h | h | h | h | h <;> omega⟩,
            Finset.mem_univ _, rfl⟩
        · exact hx.elim
        · exact hx.elim
    rw [← hbij, Finset.card_univ, Fintype.card_coe,
      card_rects [(-3, -2, 0, 0), (1, 2, 0, 0)] (by decide)]
    decide
  have han := pinned_c2v_example5_analysis (fun _ _ ↦ rfl) fig12_isGraphSymmetry
    fig12_isPlanarFramework fig12_isEquivariantConfig hint hedge hvc hev heh
  exact ⟨htriv, hint, hedge, hvc, hev, heh, han.1, han.2.1, han.2.2.1, han.2.2.2.1,
    han.2.2.2.2.1, han.2.2.2.2.2.1, han.2.2.2.2.2.2.1, han.2.2.2.2.2.2.2.2.2.2.2.2.1,
    han.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Example5Witness

end Papers.arxiv_2108_06620

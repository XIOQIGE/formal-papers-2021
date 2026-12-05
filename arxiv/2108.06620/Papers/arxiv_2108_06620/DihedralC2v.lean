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

public import Papers.arxiv_2108_06620.RationalPlanar

/-!
# Dihedral Symmetry $\mathcal{C}_{2v}$, Parity Regimes, Subgroup Comparison, and Example 2

This module formalizes Section 3.4 (``, lines 858--1095) of Schulze, Millar,
Mazurek, and Baker (`arXiv:2108.06620v1`): Table 2 characters and `isCompleteCharSystem_c2v`,
subgroup restrictions to $\mathcal{C}_s$ mirrors $\sigma_v$ and $\sigma_h$, planar parity
equivalences `even_freedomNumber_iff_c2v` and `odd_freedomNumber_iff_c2v`, Equations (10)--(12)
(`c2v_eq10_charDiff`--`c2v_eq12_charDiff`), exact integer block index differences, Observations
(i)--(iii) (`c2v_obs_i_regime1`--`c2v_obs_iii_monotonicity`), and certified rational planar
$\mathcal{C}_{2v}$-frameworks for Example 2, Figure 6(a, b).
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry

/-! ### $\mathcal{C}_{2v}$ elements, subgroup restrictions, Table 2 characters, and completeness -/

/-- Identity element $E = \mathrm{r}\,0 \in \mathcal{C}_{2v} = \mathrm{DihedralGroup}\,2$. -/
def c2vE : DihedralGroup 2 := DihedralGroup.r 0
/-- Half-turn rotation $C_2 = \mathrm{r}\,1 \in \mathcal{C}_{2v} = \mathrm{DihedralGroup}\,2$. -/
def c2vHalfTurn : DihedralGroup 2 := DihedralGroup.r 1
/-- Vertical reflection $\sigma_v = \mathrm{sr}\,0 \in \mathcal{C}_{2v}$ across $x = 0$. -/
def c2vReflV : DihedralGroup 2 := DihedralGroup.sr 0
/-- Horizontal reflection $\sigma_h = \mathrm{sr}\,1 \in \mathcal{C}_{2v}$ across $y = 0$. -/
def c2vReflH : DihedralGroup 2 := DihedralGroup.sr 1

theorem c2vE_def : c2vE = DihedralGroup.r 0 := by rfl
theorem c2vHalfTurn_def : c2vHalfTurn = DihedralGroup.r 1 := by rfl
theorem c2vReflV_def : c2vReflV = DihedralGroup.sr 0 := by rfl
theorem c2vReflH_def : c2vReflH = DihedralGroup.sr 1 := by rfl
theorem c2vE_eq_one : c2vE = (1 : DihedralGroup 2) := by rw [c2vE_def, DihedralGroup.one_def]

theorem dihedralPlaneRep_c2vE : dihedralPlaneRep 2 c2vE = 1 := by rw [c2vE_eq_one, map_one]

theorem dihedralPlaneRep_c2vHalfTurn : dihedralPlaneRep 2 c2vHalfTurn = rotPlane Real.pi := by
  rw [c2vHalfTurn_def, dihedralPlaneRep_r]; congr 1; rw [dihedralAngle_def]
  change 2 * Real.pi * ((1 : ℕ) : ℝ) / (2 : ℝ) = Real.pi; ring

theorem dihedralPlaneRep_c2vReflV : dihedralPlaneRep 2 c2vReflV = reflPlane 0 := by
  rw [c2vReflV_def, dihedralPlaneRep_sr]; congr 1; rw [dihedralAngle_def, ZMod.val_zero]; simp

theorem dihedralPlaneRep_c2vReflH : dihedralPlaneRep 2 c2vReflH = reflPlane Real.pi := by
  rw [c2vReflH_def, dihedralPlaneRep_sr]; congr 1; rw [dihedralAngle_def]
  change 2 * Real.pi * ((1 : ℕ) : ℝ) / (2 : ℝ) = Real.pi; ring

private theorem eq_c2v_elems (g : DihedralGroup 2) :
    g = c2vE ∨ g = c2vHalfTurn ∨ g = c2vReflH ∨ g = c2vReflV := by
  cases g with
  | r i =>
    rcases (by decide +revert : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | sr i =>
    rcases (by decide +revert : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))

private theorem eq_fin4 (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide +revert

private theorem bijective_c2vTuple :
    Function.Bijective ![c2vE, c2vHalfTurn, c2vReflH, c2vReflV] := by
  refine ⟨by decide, fun g ↦ ?_⟩
  rcases eq_c2v_elems g with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

private theorem card_dihedralGroup_two : Fintype.card (DihedralGroup 2) = 4 := by
  rw [← Fintype.card_of_bijective bijective_c2vTuple, Fintype.card_fin]

theorem sum_dihedralGroup_two {M : Type*} [AddCommMonoid M] (f : DihedralGroup 2 → M) :
    ∑ g : DihedralGroup 2, f g = f c2vE + f c2vHalfTurn + f c2vReflH + f c2vReflV := by
  rw [← Fintype.sum_bijective ![c2vE, c2vHalfTurn, c2vReflH, c2vReflV] bijective_c2vTuple
    (fun i ↦ f (![c2vE, c2vHalfTurn, c2vReflH, c2vReflV] i)) f (fun _ ↦ rfl), Fin.sum_univ_four]
  rfl

private theorem inv_eq_self_dihedralGroup_two (g : DihedralGroup 2) : g⁻¹ = g := by
  rcases eq_c2v_elems g with rfl | rfl | rfl | rfl <;> decide

private theorem mul_self_eq_one_dihedralGroup_two (g : DihedralGroup 2) : g * g = 1 := by
  nth_rw 1 [← inv_eq_self_dihedralGroup_two g]; exact inv_mul_cancel g

/-- Restricting `dihedralPlaneRep 2` along `reflSubgroupHom 2 0` ($\sigma_v$) gives
`dihedralPlaneRep 1`. -/
theorem dihedralPlaneRep_two_comp_reflSubgroupHom_zero :
    (dihedralPlaneRep 2).comp (reflSubgroupHom 2 0) = dihedralPlaneRep 1 :=
  dihedralPlaneRep_comp_reflSubgroupHom_zero 2

/-- Restricting `dihedralPlaneRep 2` along `reflSubgroupHom 2 1` ($\sigma_h$) conjugates to
`dihedralPlaneRep 1` via `rotPlane (Real.pi / 2)`. -/
theorem rotPlane_half_pi_conj_reflSubgroupHom_one (g : DihedralGroup 1) :
    rotPlane (Real.pi / 2) ∘ₗ ((dihedralPlaneRep 2).comp (reflSubgroupHom 2 1)) g =
      dihedralPlaneRep 1 g ∘ₗ rotPlane (Real.pi / 2) := by
  have h0 : dihedralAngle 1 0 = 0 := by rw [dihedralAngle_def, ZMod.val_zero]; simp
  cases g with
  | r i =>
    rw [Subsingleton.elim i 0, MonoidHom.comp_apply, reflSubgroupHom_r, map_one,
      DihedralGroup.r_zero, map_one]
    ext x c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp
  | sr i =>
    rw [Subsingleton.elim i 0, MonoidHom.comp_apply, reflSubgroupHom_sr,
      show DihedralGroup.sr (1 : ZMod 2) = c2vReflH from rfl, dihedralPlaneRep_c2vReflH,
      dihedralPlaneRep_sr, h0, rotPlane_comp_reflPlane, reflPlane_comp_rotPlane]
    ext x c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]

/-- Restricting a $\mathcal{C}_{2v}$-framework along `reflSubgroupHom 2 j` preserves graph
symmetry, orthogonal equivariance, and unshifted-bar count $e_{\sigma_j}$. -/
theorem c2v_restrict_to_reflSubgroup {V : Type*} [Finite V] [MulAction (DihedralGroup 2) V]
    {G : SimpleGraph V} (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (j : ZMod 2) :
    let _ : MulAction (DihedralGroup 1) V := MulAction.compHom V (reflSubgroupHom 2 j)
    ∃ hG_sub : IsGraphSymmetry (DihedralGroup 1) G,
      IsOrthogonalRepresentation ((dihedralPlaneRep 2).comp (reflSubgroupHom 2 j)) ∧
      IsEquivariantConfig ((dihedralPlaneRep 2).comp (reflSubgroupHom 2 j)) p ∧
      fixedEdgeCount hG_sub (DihedralGroup.sr 0) = fixedEdgeCount hG (DihedralGroup.sr j) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : MulAction (DihedralGroup 1) V := MulAction.compHom V (reflSubgroupHom 2 j)
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hG_sub : IsGraphSymmetry (DihedralGroup 1) G := by
    rw [isGraphSymmetry_iff]; intro g _ _ huv; exact hG (reflSubgroupHom 2 j g) huv
  refine ⟨hG_sub, ?_, ?_, ?_⟩
  · rw [isOrthogonalRepresentation_iff]; intro g x y
    exact (isOrthogonalRepresentation_dihedralPlaneRep 2) (reflSubgroupHom 2 j g) x y
  · rw [isEquivariantConfig_iff]; intro g i; exact hp (reflSubgroupHom 2 j g) i
  · rw [fixedEdgeCount_eq_card_filter, fixedEdgeCount_eq_card_filter]
    congr 1; ext ⟨e, he⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    revert he; refine Sym2.ind (fun u v _ ↦ ?_) e; simp only [smulEdge_mk, Subtype.mk.injEq]
    change s(reflSubgroupHom 2 j (DihedralGroup.sr 0) • u,
      reflSubgroupHom 2 j (DihedralGroup.sr 0) • v) = s(u, v) ↔ _
    rw [reflSubgroupHom_sr]

/-- Irreducible character $A_1$ of $\mathcal{C}_{2v}$ (Table 2). -/
def c2vCharA1 : DihedralGroup 2 → ℝ := fun _ ↦ 1
/-- Irreducible character $A_2$ of $\mathcal{C}_{2v}$ (Table 2). -/
def c2vCharA2 : DihedralGroup 2 → ℝ | .r _ => 1 | .sr _ => -1
/-- Irreducible character $B_1$ of $\mathcal{C}_{2v}$ (Table 2). -/
def c2vCharB1 : DihedralGroup 2 → ℝ
  | .r i => if i = 0 then 1 else -1 | .sr i => if i = 0 then -1 else 1
/-- Irreducible character $B_2$ of $\mathcal{C}_{2v}$ (Table 2). -/
def c2vCharB2 : DihedralGroup 2 → ℝ
  | .r i => if i = 0 then 1 else -1 | .sr i => if i = 0 then 1 else -1

private theorem z2_ne : (1 : ZMod 2) ≠ 0 := by decide
private theorem z2_11 : (1 : ZMod 2) + 1 = 0 := by decide
private theorem z2_1s1 : (1 : ZMod 2) - 1 = 0 := by decide
private theorem z2_0s1 : (0 : ZMod 2) - 1 = 1 := by decide

@[simp] theorem c2vCharA1_apply (g : DihedralGroup 2) : c2vCharA1 g = 1 := by rfl
@[simp] theorem c2vCharA2_c2vE : c2vCharA2 c2vE = 1 := by rfl
@[simp] theorem c2vCharA2_c2vHalfTurn : c2vCharA2 c2vHalfTurn = 1 := by rfl
@[simp] theorem c2vCharA2_c2vReflH : c2vCharA2 c2vReflH = -1 := by rfl
@[simp] theorem c2vCharA2_c2vReflV : c2vCharA2 c2vReflV = -1 := by rfl
@[simp] theorem c2vCharB1_c2vE : c2vCharB1 c2vE = 1 := by rfl
@[simp] theorem c2vCharB1_c2vReflV : c2vCharB1 c2vReflV = -1 := by rfl
@[simp] theorem c2vCharB2_c2vE : c2vCharB2 c2vE = 1 := by rfl
@[simp] theorem c2vCharB2_c2vReflV : c2vCharB2 c2vReflV = 1 := by rfl
@[simp] theorem c2vCharB1_c2vHalfTurn : c2vCharB1 c2vHalfTurn = -1 := by
  simp only [c2vCharB1, c2vHalfTurn, z2_ne, ↓reduceIte]
@[simp] theorem c2vCharB1_c2vReflH : c2vCharB1 c2vReflH = 1 := by
  simp only [c2vCharB1, c2vReflH, z2_ne, ↓reduceIte]
@[simp] theorem c2vCharB2_c2vHalfTurn : c2vCharB2 c2vHalfTurn = -1 := by
  simp only [c2vCharB2, c2vHalfTurn, z2_ne, ↓reduceIte]
@[simp] theorem c2vCharB2_c2vReflH : c2vCharB2 c2vReflH = -1 := by
  simp only [c2vCharB2, c2vReflH, z2_ne, ↓reduceIte]

private theorem c2vTuple_two : ![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] 2 = c2vCharB1 := rfl
private theorem c2vTuple_three : ![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] 3 = c2vCharB2 := rfl

private theorem c2vChar_mul (a : Fin 4) (g₁ g₂ : DihedralGroup 2) :
    (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) (g₁ * g₂) =
      (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) g₁ *
        (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) g₂ := by
  rcases eq_fin4 a with rfl | rfl | rfl | rfl <;>
    rcases eq_c2v_elems g₁ with rfl | rfl | rfl | rfl <;>
    rcases eq_c2v_elems g₂ with rfl | rfl | rfl | rfl <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, c2vTuple_two, c2vTuple_three,
        c2vE_def, c2vHalfTurn_def, c2vReflH_def, c2vReflV_def, DihedralGroup.r_mul_r,
        DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, add_zero,
        zero_add, sub_zero, z2_11, z2_1s1, z2_0s1, c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2,
        z2_ne, ↓reduceIte]
      norm_num

private theorem charInner_c2v_self (a : Fin 4) :
    charInner (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a)
      (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) = 4 := by
  rw [charInner_def, sum_dihedralGroup_two]; simp only [inv_eq_self_dihedralGroup_two]
  rcases eq_fin4 a with rfl | rfl | rfl | rfl <;> norm_num

/-- Complete orthogonal system of irreducible central characters $(A_1, A_2, B_1, B_2)$ for
$\mathcal{C}_{2v}$. -/
theorem isCompleteCharSystem_c2v :
    IsCompleteCharSystem ℝ ![1, 1, 1, 1] ![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] where
  idempotent a := by
    refine isIdempotentElem_charProjector_of_conv
      (by rcases eq_fin4 a with rfl | rfl | rfl | rfl <;> decide) fun h ↦ ?_
    have hrew : ∀ g : DihedralGroup 2,
        (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) g⁻¹ *
          (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) (g⁻¹ * h)⁻¹ =
        ((![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) g *
          (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) g⁻¹) *
          (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) h⁻¹ := fun g ↦ by
      simp only [inv_eq_self_dihedralGroup_two, c2vChar_mul a g h]; ring
    simp_rw [hrew, ← Finset.sum_mul, ← charInner_def, charInner_c2v_self a, card_dihedralGroup_two]
    rcases eq_fin4 a with rfl | rfl | rfl | rfl <;> norm_num
  orthogonal a b hab := by
    refine charProjector_mul_eq_zero_of_conv _ _ fun h ↦ ?_
    have hrew : ∀ g : DihedralGroup 2,
        (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) g⁻¹ *
          (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] b) (g⁻¹ * h)⁻¹ =
        ((![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) g *
          (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] b) g) *
          (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] b) h := fun g ↦ by
      simp only [inv_eq_self_dihedralGroup_two, c2vChar_mul b g h]; ring
    simp_rw [hrew, ← Finset.sum_mul, sum_dihedralGroup_two]
    rcases eq_fin4 a with rfl | rfl | rfl | rfl <;>
      rcases eq_fin4 b with rfl | rfl | rfl | rfl <;>
      (try exact False.elim (hab rfl)) <;> norm_num
  sum_eq_one := by
    have hsum : ∀ g : DihedralGroup 2,
        (∑ a : Fin 4, (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) g⁻¹) =
          if g = c2vE then 4 else 0 := fun g ↦ by
      rw [Fin.sum_univ_four, inv_eq_self_dihedralGroup_two]
      rcases eq_c2v_elems g with rfl | rfl | rfl | rfl <;>
        simp [show c2vHalfTurn ≠ c2vE by decide, show c2vReflH ≠ c2vE by decide,
          show c2vReflV ≠ c2vE by decide]; norm_num
    have hlin : (∑ a : Fin 4, charProjector ℝ (![1, 1, 1, 1] a)
          (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a)) =
        (1 / 4 : ℝ) • ∑ g : DihedralGroup 2, MonoidAlgebra.single g
          (∑ a : Fin 4, (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) g⁻¹) := by
      rw [Fin.sum_univ_four]
      change charProjector ℝ 1 c2vCharA1 + charProjector ℝ 1 c2vCharA2 +
        charProjector ℝ 1 c2vCharB1 + charProjector ℝ 1 c2vCharB2 = _
      simp only [charProjector_def, card_dihedralGroup_two, Nat.cast_one, Nat.cast_ofNat,
        ← smul_add]
      congr 1; rw [sum_dihedralGroup_two, sum_dihedralGroup_two, sum_dihedralGroup_two,
        sum_dihedralGroup_two, sum_dihedralGroup_two]
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, c2vTuple_two,
        c2vTuple_three, MonoidAlgebra.single_add]
      abel
    rw [hlin]; simp_rw [hsum]; rw [sum_dihedralGroup_two]
    have h10 : c2vHalfTurn ≠ c2vE := by decide
    have h20 : c2vReflH ≠ c2vE := by decide
    have h30 : c2vReflV ≠ c2vE := by decide
    simp only [↓reduceIte, h10, h20, h30, MonoidAlgebra.single_zero, add_zero,
      MonoidAlgebra.smul_single, smul_eq_mul]
    norm_num; rw [c2vE_eq_one, MonoidAlgebra.one_def]

/-! ### Planar parity theorem and $(v_c, e_2)$ case classification for $\mathcal{C}_{2v}$ -/

section PlanarParity

private theorem even_card_iff_even_filter_fixed_of_involutive {α : Type*} [DecidableEq α]
    {f : α → α} (hf : Function.Involutive f) (s : Finset α) (hs : ∀ x ∈ s, f x ∈ s) :
    Even s.card ↔ Even (s.filter fun x ↦ f x = x).card := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hmove : ∃ x ∈ s, f x ≠ x
    · obtain ⟨x, hxs, hfx_ne⟩ := hmove
      let t : Finset α := (s.erase x).erase (f x)
      have hfx : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hs x hxs⟩
      have hcard : Even s.card ↔ Even t.card := by
        have h1 : t.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx
        have h2 := Finset.card_erase_add_one hxs
        rw [Nat.even_iff, Nat.even_iff]; omega
      have hinv : ∀ y ∈ t, f y ∈ t := fun y hy ↦ by
        simp only [t, Finset.mem_erase] at hy ⊢
        exact ⟨fun h ↦ hy.2.1 (by have h' := congr_arg f h; rwa [hf, hf] at h'),
          fun h ↦ hy.1 (by have h' := congr_arg f h; rwa [hf] at h'), hs y hy.2.2⟩
      have hfilt : (t.filter fun y ↦ f y = y) = s.filter fun y ↦ f y = y := by
        ext y; simp only [t, Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨⟨_, _, hy⟩, hfy⟩ ↦ ⟨hy, hfy⟩, fun ⟨hy, hfy⟩ ↦ ⟨⟨?_, ?_, hy⟩, hfy⟩⟩
        · rintro rfl; rw [hf x] at hfy; exact hfx_ne hfy.symm
        · rintro rfl; exact hfx_ne hfy
      rw [hcard, ih t ((Finset.erase_ssubset hfx).trans (Finset.erase_ssubset hxs)) hinv, hfilt]
    · push Not at hmove; rw [Finset.filter_eq_self.mpr hmove]

private theorem even_freedomNumber_iff_odd_card_edgeSet {V : Type*} (G : SimpleGraph V) :
    Even (freedomNumber G) ↔ Odd (Nat.card G.edgeSet) := by
  rw [freedomNumber_def, Int.even_iff, Nat.odd_iff]; omega

variable {V : Type*} [Finite V] [MulAction (DihedralGroup 2) V] {G : SimpleGraph V}

/-- In any planar $\mathcal{C}_{2v}$-framework, $(v_c, e_2) \in \{(0, 0), (0, 1), (1, 0)\}$. -/
theorem c2v_planar_cases (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) :
    (fixedVertexCount V c2vHalfTurn = 0 ∧ fixedEdgeCount hG c2vHalfTurn = 0) ∨
    (fixedVertexCount V c2vHalfTurn = 0 ∧ fixedEdgeCount hG c2vHalfTurn = 1) ∨
    (fixedVertexCount V c2vHalfTurn = 1 ∧ fixedEdgeCount hG c2vHalfTurn = 0) := by
  have := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp dihedralPlaneRep_c2vHalfTurn
  omega

private theorem even_card_edgeSet_iff_even_fixedEdgeCount
    (hG : IsGraphSymmetry (DihedralGroup 2) G) (g : DihedralGroup 2) :
    Even (Nat.card G.edgeSet) ↔ Even (fixedEdgeCount hG g) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, fixedEdgeCount_eq_card_filter]
  exact even_card_iff_even_filter_fixed_of_involutive
    (fun e ↦ by rw [← smulEdge_mul, mul_self_eq_one_dihedralGroup_two, smulEdge_one])
    Finset.univ (fun _ _ ↦ Finset.mem_univ _)

/-- **Planar even-$k$ parity theorem for $\mathcal{C}_{2v}$**: $k$ is even iff $e_2 = 1$ and both
$e_{\sigma_h}$ and $e_{\sigma_v}$ are odd. -/
theorem even_freedomNumber_iff_c2v (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) :
    Even (freedomNumber G) ↔ fixedEdgeCount hG c2vHalfTurn = 1 ∧
      Odd (fixedEdgeCount hG c2vReflH) ∧ Odd (fixedEdgeCount hG c2vReflV) := by
  have hle := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp
    dihedralPlaneRep_c2vHalfTurn
  have h2 := even_card_edgeSet_iff_even_fixedEdgeCount hG c2vHalfTurn
  have hh := even_card_edgeSet_iff_even_fixedEdgeCount hG c2vReflH
  have hv := even_card_edgeSet_iff_even_fixedEdgeCount hG c2vReflV
  rw [even_freedomNumber_iff_odd_card_edgeSet, ← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd,
    ← Nat.not_even_iff_odd, ← hh, ← hv, h2]
  refine ⟨fun hn2 ↦ ?_, fun ⟨he2, _, _⟩ ↦ by rw [he2]; decide⟩
  have hodd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hn2); exact ⟨by omega, hn2, hn2⟩

/-- **Planar odd-$k$ parity theorem for $\mathcal{C}_{2v}$**: $k$ is odd iff $e_2 = 0$ and both
$e_{\sigma_h}$ and $e_{\sigma_v}$ are even. -/
theorem odd_freedomNumber_iff_c2v (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) :
    Odd (freedomNumber G) ↔ fixedEdgeCount hG c2vHalfTurn = 0 ∧
      Even (fixedEdgeCount hG c2vReflH) ∧ Even (fixedEdgeCount hG c2vReflV) := by
  have hle := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp
    dihedralPlaneRep_c2vHalfTurn
  have h2 := even_card_edgeSet_iff_even_fixedEdgeCount hG c2vHalfTurn
  have hh := even_card_edgeSet_iff_even_fixedEdgeCount hG c2vReflH
  have hv := even_card_edgeSet_iff_even_fixedEdgeCount hG c2vReflV
  rw [← Int.not_even_iff_odd, even_freedomNumber_iff_odd_card_edgeSet, Nat.not_odd_iff_even]
  refine ⟨fun hev ↦ ?_, fun ⟨he2, _, _⟩ ↦ h2.mpr (by rw [he2]; exact ⟨0, rfl⟩)⟩
  have hev2 := Nat.even_iff.mp (h2.mp hev); exact ⟨by omega, hh.mp hev, hv.mp hev⟩

theorem fixedVertexCount_c2vHalfTurn_eq_zero_of_even_freedomNumber
    (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane} (hpl : IsPlanarFramework G p)
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hk : Even (freedomNumber G)) :
    fixedVertexCount V c2vHalfTurn = 0 := by
  have hle := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp
    dihedralPlaneRep_c2vHalfTurn
  have he2 := ((even_freedomNumber_iff_c2v hG hpl hp).mp hk).1; omega

end PlanarParity

/-! ### Character formulas, Equations (10)--(12), block indices, and Observations (i)--(iii) -/

section CharacterCounts

variable {V : Type*} [Fintype V] [MulAction (DihedralGroup 2) V] {G : SimpleGraph V}

/-- Integer multiplicity $\alpha_1$ of $A_1$ in $\Gamma(m) - \Gamma(s)$. -/
noncomputable def c2vAlpha1 (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  (freedomNumber G - 2 * (fixedVertexCount V c2vHalfTurn : ℤ) - (fixedEdgeCount hG c2vHalfTurn : ℤ)
    - (fixedEdgeCount hG c2vReflH : ℤ) - (fixedEdgeCount hG c2vReflV : ℤ) + 3) / 4
/-- Integer multiplicity $\alpha_2$ of $A_2$ in $\Gamma(m) - \Gamma(s)$. -/
noncomputable def c2vAlpha2 (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  (freedomNumber G - 2 * (fixedVertexCount V c2vHalfTurn : ℤ) - (fixedEdgeCount hG c2vHalfTurn : ℤ)
    + (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ) - 1) / 4
/-- Integer multiplicity $\beta_1$ of $B_1$ in $\Gamma(m) - \Gamma(s)$. -/
noncomputable def c2vBeta1 (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  (freedomNumber G + 2 * (fixedVertexCount V c2vHalfTurn : ℤ) + (fixedEdgeCount hG c2vHalfTurn : ℤ)
    - (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ) - 1) / 4
/-- Integer multiplicity $\beta_2$ of $B_2$ in $\Gamma(m) - \Gamma(s)$. -/
noncomputable def c2vBeta2 (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  (freedomNumber G + 2 * (fixedVertexCount V c2vHalfTurn : ℤ) + (fixedEdgeCount hG c2vHalfTurn : ℤ)
    + (fixedEdgeCount hG c2vReflH : ℤ) - (fixedEdgeCount hG c2vReflV : ℤ) - 1) / 4

theorem c2vAlpha1_def (hG : IsGraphSymmetry (DihedralGroup 2) G) : c2vAlpha1 hG =
  (freedomNumber G - 2 * (fixedVertexCount V c2vHalfTurn : ℤ) - (fixedEdgeCount hG c2vHalfTurn : ℤ)
    - (fixedEdgeCount hG c2vReflH : ℤ) - (fixedEdgeCount hG c2vReflV : ℤ) + 3) / 4 := by rfl
theorem c2vAlpha2_def (hG : IsGraphSymmetry (DihedralGroup 2) G) : c2vAlpha2 hG =
  (freedomNumber G - 2 * (fixedVertexCount V c2vHalfTurn : ℤ) - (fixedEdgeCount hG c2vHalfTurn : ℤ)
    + (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ) - 1) / 4 := by rfl
theorem c2vBeta1_def (hG : IsGraphSymmetry (DihedralGroup 2) G) : c2vBeta1 hG =
  (freedomNumber G + 2 * (fixedVertexCount V c2vHalfTurn : ℤ) + (fixedEdgeCount hG c2vHalfTurn : ℤ)
    - (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ) - 1) / 4 := by rfl
theorem c2vBeta2_def (hG : IsGraphSymmetry (DihedralGroup 2) G) : c2vBeta2 hG =
  (freedomNumber G + 2 * (fixedVertexCount V c2vHalfTurn : ℤ) + (fixedEdgeCount hG c2vHalfTurn : ℤ)
    + (fixedEdgeCount hG c2vReflH : ℤ) - (fixedEdgeCount hG c2vReflV : ℤ) - 1) / 4 := by rfl

/-- Total number of self-stresses detected by $\mathcal{C}_{2v}$. -/
noncomputable def c2vDetectedSelfStresses (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  max 0 (-c2vAlpha1 hG) + max 0 (-c2vAlpha2 hG) + max 0 (-c2vBeta1 hG) + max 0 (-c2vBeta2 hG)
/-- Total number of mechanisms detected by $\mathcal{C}_{2v}$. -/
noncomputable def c2vDetectedMechanisms (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  max 0 (c2vAlpha1 hG) + max 0 (c2vAlpha2 hG) + max 0 (c2vBeta1 hG) + max 0 (c2vBeta2 hG)
/-- Total number of self-stresses detected by the horizontal mirror subgroup
$\mathcal{C}_s(\sigma_h)$. -/
noncomputable def csDetectedSelfStressesReflH (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  max 0 (-(c2vAlpha1 hG + c2vBeta1 hG)) + max 0 (-(c2vAlpha2 hG + c2vBeta2 hG))
/-- Total number of self-stresses detected by the vertical mirror subgroup
$\mathcal{C}_s(\sigma_v)$. -/
noncomputable def csDetectedSelfStressesReflV (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  max 0 (-(c2vAlpha1 hG + c2vBeta2 hG)) + max 0 (-(c2vAlpha2 hG + c2vBeta1 hG))

theorem c2vDetectedSelfStresses_def (hG : IsGraphSymmetry (DihedralGroup 2) G) :
    c2vDetectedSelfStresses hG = max 0 (-c2vAlpha1 hG) + max 0 (-c2vAlpha2 hG) +
      max 0 (-c2vBeta1 hG) + max 0 (-c2vBeta2 hG) := by rfl
theorem c2vDetectedMechanisms_def (hG : IsGraphSymmetry (DihedralGroup 2) G) :
    c2vDetectedMechanisms hG = max 0 (c2vAlpha1 hG) + max 0 (c2vAlpha2 hG) +
      max 0 (c2vBeta1 hG) + max 0 (c2vBeta2 hG) := by rfl
theorem csDetectedSelfStressesReflH_def (hG : IsGraphSymmetry (DihedralGroup 2) G) :
    csDetectedSelfStressesReflH hG =
      max 0 (-(c2vAlpha1 hG + c2vBeta1 hG)) + max 0 (-(c2vAlpha2 hG + c2vBeta2 hG)) := by rfl
theorem csDetectedSelfStressesReflV_def (hG : IsGraphSymmetry (DihedralGroup 2) G) :
    csDetectedSelfStressesReflV hG =
      max 0 (-(c2vAlpha1 hG + c2vBeta2 hG)) + max 0 (-(c2vAlpha2 hG + c2vBeta1 hG)) := by rfl

/-- Virtual character $\Gamma(m) - \Gamma(s)$ of a $\mathcal{C}_{2v}$-symmetric framework. -/
noncomputable abbrev c2vCharDiff (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (g : DihedralGroup 2) : ℝ :=
  (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp).character g -
    (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp).character g

theorem c2vCharDiff_c2vE (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    c2vCharDiff hG hp c2vE = (freedomNumber G : ℝ) := by
  change _ - _ = _; rw [c2vE_eq_one]
  exact symmetry_extended_maxwell_one hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp hspan

theorem c2vCharDiff_c2vHalfTurn (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    c2vCharDiff hG hp c2vHalfTurn =
      -2 * (fixedVertexCount V c2vHalfTurn : ℝ) - (fixedEdgeCount hG c2vHalfTurn : ℝ) + 1 :=
  symmetry_extended_maxwell_halfTurn hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp hspan
    dihedralPlaneRep_c2vHalfTurn

theorem c2vCharDiff_c2vReflH (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    c2vCharDiff hG hp c2vReflH = -(fixedEdgeCount hG c2vReflH : ℝ) + 1 :=
  symmetry_extended_maxwell_reflPlane hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp hspan
    dihedralPlaneRep_c2vReflH

theorem c2vCharDiff_c2vReflV (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    c2vCharDiff hG hp c2vReflV = -(fixedEdgeCount hG c2vReflV : ℝ) + 1 :=
  symmetry_extended_maxwell_reflPlane hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp hspan
    dihedralPlaneRep_c2vReflV

private theorem charCoeff_c2v_eval (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (a : Fin 4) (χ : DihedralGroup 2 → ℝ)
    (hχ : χ = ![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) :
    charCoeff (c2vCharDiff hG hp) χ =
      ((freedomNumber G : ℝ) * χ c2vE +
        (-2 * (fixedVertexCount V c2vHalfTurn : ℝ) - (fixedEdgeCount hG c2vHalfTurn : ℝ) + 1) *
          χ c2vHalfTurn + (-(fixedEdgeCount hG c2vReflH : ℝ) + 1) * χ c2vReflH +
        (-(fixedEdgeCount hG c2vReflV : ℝ) + 1) * χ c2vReflV) / 4 := by
  rw [charCoeff_def, hχ, charInner_c2v_self a, ← hχ, charInner_def, sum_dihedralGroup_two,
    c2vCharDiff_c2vE hG hp hspan, c2vCharDiff_c2vHalfTurn hG hp hspan,
    c2vCharDiff_c2vReflH hG hp hspan, c2vCharDiff_c2vReflV hG hp hspan]
  simp only [inv_eq_self_dihedralGroup_two]; ring

theorem charCoeff_c2vCharDiff_c2vCharA1 (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    charCoeff (c2vCharDiff hG hp) c2vCharA1 =
      ((freedomNumber G : ℝ) - 2 * (fixedVertexCount V c2vHalfTurn : ℝ) -
        (fixedEdgeCount hG c2vHalfTurn : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ) + 3) / 4 := by
  have h := charCoeff_c2v_eval hG hp hspan 0 c2vCharA1 rfl
  simp only [c2vCharA1_apply] at h; linarith

theorem charCoeff_c2vCharDiff_c2vCharA2 (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    charCoeff (c2vCharDiff hG hp) c2vCharA2 =
      ((freedomNumber G : ℝ) - 2 * (fixedVertexCount V c2vHalfTurn : ℝ) -
        (fixedEdgeCount hG c2vHalfTurn : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ) - 1) / 4 := by
  have h := charCoeff_c2v_eval hG hp hspan 1 c2vCharA2 rfl
  simp only [c2vCharA2_c2vE, c2vCharA2_c2vHalfTurn, c2vCharA2_c2vReflH, c2vCharA2_c2vReflV] at h
  linarith

theorem charCoeff_c2vCharDiff_c2vCharB1 (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    charCoeff (c2vCharDiff hG hp) c2vCharB1 =
      ((freedomNumber G : ℝ) + 2 * (fixedVertexCount V c2vHalfTurn : ℝ) +
        (fixedEdgeCount hG c2vHalfTurn : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ) - 1) / 4 := by
  have h := charCoeff_c2v_eval hG hp hspan 2 c2vCharB1 rfl
  simp only [c2vCharB1_c2vE, c2vCharB1_c2vHalfTurn, c2vCharB1_c2vReflH, c2vCharB1_c2vReflV] at h
  linarith

theorem charCoeff_c2vCharDiff_c2vCharB2 (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    charCoeff (c2vCharDiff hG hp) c2vCharB2 =
      ((freedomNumber G : ℝ) + 2 * (fixedVertexCount V c2vHalfTurn : ℝ) +
        (fixedEdgeCount hG c2vHalfTurn : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ) - 1) / 4 := by
  have h := charCoeff_c2v_eval hG hp hspan 3 c2vCharB2 rfl
  simp only [c2vCharB2_c2vE, c2vCharB2_c2vHalfTurn, c2vCharB2_c2vReflH, c2vCharB2_c2vReflV] at h
  linarith

theorem c2vCharDiff_eq_linear_combination (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (g : DihedralGroup 2) :
    c2vCharDiff hG hp g =
      charCoeff (c2vCharDiff hG hp) c2vCharA1 * c2vCharA1 g +
      charCoeff (c2vCharDiff hG hp) c2vCharA2 * c2vCharA2 g +
      charCoeff (c2vCharDiff hG hp) c2vCharB1 * c2vCharB1 g +
      charCoeff (c2vCharDiff hG hp) c2vCharB2 * c2vCharB2 g := by
  rw [charCoeff_c2vCharDiff_c2vCharA1 hG hp hspan, charCoeff_c2vCharDiff_c2vCharA2 hG hp hspan,
    charCoeff_c2vCharDiff_c2vCharB1 hG hp hspan, charCoeff_c2vCharDiff_c2vCharB2 hG hp hspan]
  rcases eq_c2v_elems g with rfl | rfl | rfl | rfl
  · rw [c2vCharDiff_c2vE hG hp hspan, c2vCharA1_apply, c2vCharA2_c2vE, c2vCharB1_c2vE,
      c2vCharB2_c2vE]; ring
  · rw [c2vCharDiff_c2vHalfTurn hG hp hspan, c2vCharA1_apply, c2vCharA2_c2vHalfTurn,
      c2vCharB1_c2vHalfTurn, c2vCharB2_c2vHalfTurn]; ring
  · rw [c2vCharDiff_c2vReflH hG hp hspan, c2vCharA1_apply, c2vCharA2_c2vReflH,
      c2vCharB1_c2vReflH, c2vCharB2_c2vReflH]; ring
  · rw [c2vCharDiff_c2vReflV hG hp hspan, c2vCharA1_apply, c2vCharA2_c2vReflV,
      c2vCharB1_c2vReflV, c2vCharB2_c2vReflV]; ring

/-- Planar character expansion for $v_c = 0$ and $e_2 = 0$ (Equation (10)). -/
theorem c2v_eq10_charDiff (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (hvc : fixedVertexCount V c2vHalfTurn = 0) (he2 : fixedEdgeCount hG c2vHalfTurn = 0)
    (g : DihedralGroup 2) :
    c2vCharDiff hG hp g =
      (((freedomNumber G : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ) + 3) / 4) * c2vCharA1 g +
      (((freedomNumber G : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ) - 1) / 4) * c2vCharA2 g +
      (((freedomNumber G : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ) - 1) / 4) * c2vCharB1 g +
      (((freedomNumber G : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ) - 1) / 4) * c2vCharB2 g := by
  rw [c2vCharDiff_eq_linear_combination hG hp hspan g, charCoeff_c2vCharDiff_c2vCharA1 hG hp hspan,
    charCoeff_c2vCharDiff_c2vCharA2 hG hp hspan, charCoeff_c2vCharDiff_c2vCharB1 hG hp hspan,
    charCoeff_c2vCharDiff_c2vCharB2 hG hp hspan, hvc, he2]; push_cast; ring

/-- Planar character expansion for $v_c = 0$ and $e_2 = 1$ (Equation (11)). -/
theorem c2v_eq11_charDiff (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (hvc : fixedVertexCount V c2vHalfTurn = 0) (he2 : fixedEdgeCount hG c2vHalfTurn = 1)
    (g : DihedralGroup 2) :
    c2vCharDiff hG hp g =
      (((freedomNumber G : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ) + 2) / 4) * c2vCharA1 g +
      (((freedomNumber G : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ) - 2) / 4) * c2vCharA2 g +
      (((freedomNumber G : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ)) / 4) * c2vCharB1 g +
      (((freedomNumber G : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ)) / 4) * c2vCharB2 g := by
  rw [c2vCharDiff_eq_linear_combination hG hp hspan g, charCoeff_c2vCharDiff_c2vCharA1 hG hp hspan,
    charCoeff_c2vCharDiff_c2vCharA2 hG hp hspan, charCoeff_c2vCharDiff_c2vCharB1 hG hp hspan,
    charCoeff_c2vCharDiff_c2vCharB2 hG hp hspan, hvc, he2]; push_cast; ring

/-- Planar character expansion for $v_c = 1$, which forces $e_2 = 0$ (Equation (12)). -/
theorem c2v_eq12_charDiff (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hvc : fixedVertexCount V c2vHalfTurn = 1) (g : DihedralGroup 2) :
    c2vCharDiff hG hp g =
      (((freedomNumber G : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ) + 1) / 4) * c2vCharA1 g +
      (((freedomNumber G : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ) - 3) / 4) * c2vCharA2 g +
      (((freedomNumber G : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ) + 1) / 4) * c2vCharB1 g +
      (((freedomNumber G : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ) + 1) / 4) * c2vCharB2 g := by
  have hle := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp
    dihedralPlaneRep_c2vHalfTurn
  have he2 : fixedEdgeCount hG c2vHalfTurn = 0 := by omega
  have hspan := hpl.affineSpan_eq_top
  rw [c2vCharDiff_eq_linear_combination hG hp hspan g, charCoeff_c2vCharDiff_c2vCharA1 hG hp hspan,
    charCoeff_c2vCharDiff_c2vCharA2 hG hp hspan, charCoeff_c2vCharDiff_c2vCharB1 hG hp hspan,
    charCoeff_c2vCharDiff_c2vCharB2 hG hp hspan, hvc, he2]; push_cast; ring

private theorem finrank_sub_c2v_aux (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (a : Fin 4) {N : ℤ}
    (hcoeff : charCoeff (c2vCharDiff hG hp)
      (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) = (N : ℝ) / 4) :
    let χ := ![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a
    let hτ := isOrthogonalRepresentation_dihedralPlaneRep 2
    (Module.finrank ℝ (isotypicSubmodule (mechanismRep hG hτ hp) 1 χ) : ℤ) -
      (Module.finrank ℝ ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 χ) : ℤ) =
        N / 4 ∧ 4 * (N / 4) = N := by
  intro χ hτ
  have he : IsIdempotentElem (charProjector ℝ 1 χ) := by
    have h := isCompleteCharSystem_c2v.idempotent a
    have hd : (![1, 1, 1, 1] a : ℕ) = 1 := by rcases eq_fin4 a with rfl | rfl | rfl | rfl <;> rfl
    rwa [hd] at h
  have hdiff := finrank_mechanism_sub_selfStress_isotypic hG hτ hp he
  rw [finrank_isotypicSubmodule_selfStressRep_eq hG hτ hp he, card_dihedralGroup_two] at hdiff
  have h4 : (charInner χ χ)⁻¹ = (1 : ℝ) / 4 := by
    rw [show χ = ![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a from rfl, charInner_c2v_self a]
    norm_num
  set dm := Module.finrank ℝ (isotypicSubmodule (mechanismRep hG hτ hp) 1 χ)
  set ds := Module.finrank ℝ ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 χ)
  have hreal : (dm : ℝ) - (ds : ℝ) = (N : ℝ) / 4 := by
    rw [hdiff, Nat.cast_one, Nat.cast_ofNat, ← h4, ← charCoeff_def, hcoeff]
  have hmul : 4 * ((dm : ℤ) - (ds : ℤ)) = N := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  omega

theorem finrank_mechanism_sub_selfStress_c2vCharA1 (hG : IsGraphSymmetry (DihedralGroup 2) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    (Module.finrank ℝ (isotypicSubmodule
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp) 1 c2vCharA1) : ℤ) -
      (Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 c2vCharA1) : ℤ) =
      c2vAlpha1 hG ∧
    4 * c2vAlpha1 hG = freedomNumber G - 2 * (fixedVertexCount V c2vHalfTurn : ℤ) -
      (fixedEdgeCount hG c2vHalfTurn : ℤ) - (fixedEdgeCount hG c2vReflH : ℤ) -
      (fixedEdgeCount hG c2vReflV : ℤ) + 3 :=
  finrank_sub_c2v_aux hG hp 0 (by
    change charCoeff _ c2vCharA1 = _
    rw [charCoeff_c2vCharDiff_c2vCharA1 hG hp hspan]; push_cast; rfl)

theorem finrank_mechanism_sub_selfStress_c2vCharA2 (hG : IsGraphSymmetry (DihedralGroup 2) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    (Module.finrank ℝ (isotypicSubmodule
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp) 1 c2vCharA2) : ℤ) -
      (Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 c2vCharA2) : ℤ) =
      c2vAlpha2 hG ∧
    4 * c2vAlpha2 hG = freedomNumber G - 2 * (fixedVertexCount V c2vHalfTurn : ℤ) -
      (fixedEdgeCount hG c2vHalfTurn : ℤ) + (fixedEdgeCount hG c2vReflH : ℤ) +
      (fixedEdgeCount hG c2vReflV : ℤ) - 1 :=
  finrank_sub_c2v_aux hG hp 1 (by
    change charCoeff _ c2vCharA2 = _
    rw [charCoeff_c2vCharDiff_c2vCharA2 hG hp hspan]; push_cast; rfl)

theorem finrank_mechanism_sub_selfStress_c2vCharB1 (hG : IsGraphSymmetry (DihedralGroup 2) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    (Module.finrank ℝ (isotypicSubmodule
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp) 1 c2vCharB1) : ℤ) -
      (Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 c2vCharB1) : ℤ) =
      c2vBeta1 hG ∧
    4 * c2vBeta1 hG = freedomNumber G + 2 * (fixedVertexCount V c2vHalfTurn : ℤ) +
      (fixedEdgeCount hG c2vHalfTurn : ℤ) - (fixedEdgeCount hG c2vReflH : ℤ) +
      (fixedEdgeCount hG c2vReflV : ℤ) - 1 :=
  finrank_sub_c2v_aux hG hp 2 (by
    change charCoeff _ c2vCharB1 = _
    rw [charCoeff_c2vCharDiff_c2vCharB1 hG hp hspan]; push_cast; rfl)

theorem finrank_mechanism_sub_selfStress_c2vCharB2 (hG : IsGraphSymmetry (DihedralGroup 2) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    (Module.finrank ℝ (isotypicSubmodule
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp) 1 c2vCharB2) : ℤ) -
      (Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 c2vCharB2) : ℤ) =
      c2vBeta2 hG ∧
    4 * c2vBeta2 hG = freedomNumber G + 2 * (fixedVertexCount V c2vHalfTurn : ℤ) +
      (fixedEdgeCount hG c2vHalfTurn : ℤ) + (fixedEdgeCount hG c2vReflH : ℤ) -
      (fixedEdgeCount hG c2vReflV : ℤ) - 1 :=
  finrank_sub_c2v_aux hG hp 3 (by
    change charCoeff _ c2vCharB2 = _
    rw [charCoeff_c2vCharDiff_c2vCharB2 hG hp hspan]; push_cast; rfl)

theorem c2vAlpha1_add_c2vAlpha2_add_c2vBeta1_add_c2vBeta2 (hG : IsGraphSymmetry (DihedralGroup 2) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    c2vAlpha1 hG + c2vAlpha2 hG + c2vBeta1 hG + c2vBeta2 hG = freedomNumber G := by
  have h1 := (finrank_mechanism_sub_selfStress_c2vCharA1 hG hp hspan).2
  have h2 := (finrank_mechanism_sub_selfStress_c2vCharA2 hG hp hspan).2
  have h3 := (finrank_mechanism_sub_selfStress_c2vCharB1 hG hp hspan).2
  have h4 := (finrank_mechanism_sub_selfStress_c2vCharB2 hG hp hspan).2; omega

theorem c2v_branching_to_mirrors (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    2 * (c2vAlpha1 hG + c2vBeta1 hG) = freedomNumber G - (fixedEdgeCount hG c2vReflH : ℤ) + 1 ∧
    2 * (c2vAlpha2 hG + c2vBeta2 hG) = freedomNumber G + (fixedEdgeCount hG c2vReflH : ℤ) - 1 ∧
    2 * (c2vAlpha1 hG + c2vBeta2 hG) = freedomNumber G - (fixedEdgeCount hG c2vReflV : ℤ) + 1 ∧
    2 * (c2vAlpha2 hG + c2vBeta1 hG) = freedomNumber G + (fixedEdgeCount hG c2vReflV : ℤ) - 1 := by
  have h1 := (finrank_mechanism_sub_selfStress_c2vCharA1 hG hp hspan).2
  have h2 := (finrank_mechanism_sub_selfStress_c2vCharA2 hG hp hspan).2
  have h3 := (finrank_mechanism_sub_selfStress_c2vCharB1 hG hp hspan).2
  have h4 := (finrank_mechanism_sub_selfStress_c2vCharB2 hG hp hspan).2; omega

private theorem c2v_charSystem_hγ (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (a : Fin 4) :
    ((((![1, 1, 1, 1] : Fin 4 → ℕ) a : ℤ) *
        ![c2vAlpha1 hG, c2vAlpha2 hG, c2vBeta1 hG, c2vBeta2 hG] a : ℤ) : ℝ) =
      (((![1, 1, 1, 1] : Fin 4 → ℕ) a : ℝ) / (Fintype.card (DihedralGroup 2) : ℝ)) *
        charInner (c2vCharDiff hG hp) (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) := by
  rw [card_dihedralGroup_two]
  have h4 := charInner_c2v_self a
  rcases eq_fin4 a with rfl | rfl | rfl | rfl
  · have h := congr_arg (Int.cast (R := ℝ))
      (finrank_mechanism_sub_selfStress_c2vCharA1 hG hp hspan).2
    have hc := charCoeff_c2vCharDiff_c2vCharA1 hG hp hspan
    rw [charCoeff_def] at hc; dsimp at h4 ⊢; rw [h4] at hc; push_cast at h ⊢; linarith
  · have h := congr_arg (Int.cast (R := ℝ))
      (finrank_mechanism_sub_selfStress_c2vCharA2 hG hp hspan).2
    have hc := charCoeff_c2vCharDiff_c2vCharA2 hG hp hspan
    rw [charCoeff_def] at hc; dsimp at h4 ⊢; rw [h4] at hc; push_cast at h ⊢; linarith
  · have h := congr_arg (Int.cast (R := ℝ))
      (finrank_mechanism_sub_selfStress_c2vCharB1 hG hp hspan).2
    have hc := charCoeff_c2vCharDiff_c2vCharB1 hG hp hspan
    rw [charCoeff_def] at hc; dsimp at h4 ⊢; rw [h4] at hc; push_cast at h ⊢; linarith
  · have h := congr_arg (Int.cast (R := ℝ))
      (finrank_mechanism_sub_selfStress_c2vCharB2 hG hp hspan).2
    have hc := charCoeff_c2vCharDiff_c2vCharB2 hG hp hspan
    rw [charCoeff_def] at hc; dsimp at h4 ⊢; rw [h4] at hc; push_cast at h ⊢; linarith

theorem c2vDetectedSelfStresses_le_selfStressDim (hG : IsGraphSymmetry (DihedralGroup 2) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    c2vDetectedSelfStresses hG ≤ (selfStressDim G p : ℤ) := by
  have h := isCompleteCharSystem_c2v.sum_neg_part_le_selfStressDim hG
    (isOrthogonalRepresentation_dihedralPlaneRep 2) hp
    ![c2vAlpha1 hG, c2vAlpha2 hG, c2vBeta1 hG, c2vBeta2 hG] (c2v_charSystem_hγ hG hp hspan)
  rw [Fin.sum_univ_four] at h; simpa [c2vDetectedSelfStresses_def, add_assoc] using h

theorem c2vDetectedMechanisms_le_mechanismDim (hG : IsGraphSymmetry (DihedralGroup 2) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    c2vDetectedMechanisms hG ≤ (mechanismDim G p : ℤ) := by
  have h := isCompleteCharSystem_c2v.sum_pos_part_le_mechanismDim hG
    (isOrthogonalRepresentation_dihedralPlaneRep 2) hp
    ![c2vAlpha1 hG, c2vAlpha2 hG, c2vBeta1 hG, c2vBeta2 hG] (c2v_charSystem_hγ hG hp hspan)
  rw [Fin.sum_univ_four] at h; simpa [c2vDetectedMechanisms_def, add_assoc] using h

private theorem c2v_isotypic_lower_bounds (hG : IsGraphSymmetry (DihedralGroup 2) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    -c2vAlpha1 hG ≤ (Module.finrank ℝ
      ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 c2vCharA1) : ℤ) ∧
    -c2vBeta1 hG ≤ (Module.finrank ℝ
      ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 c2vCharB1) : ℤ) ∧
    -c2vBeta2 hG ≤ (Module.finrank ℝ
      ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 c2vCharB2) : ℤ) ∧
    c2vAlpha2 hG ≤ (Module.finrank ℝ (isotypicSubmodule
      (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp) 1 c2vCharA2) : ℤ) := by
  have h1 := (finrank_mechanism_sub_selfStress_c2vCharA1 hG hp hspan).1
  have h2 := (finrank_mechanism_sub_selfStress_c2vCharA2 hG hp hspan).1
  have h3 := (finrank_mechanism_sub_selfStress_c2vCharB1 hG hp hspan).1
  have h4 := (finrank_mechanism_sub_selfStress_c2vCharB2 hG hp hspan).1
  generalize Module.finrank ℝ (isotypicSubmodule (mechanismRep hG _ hp) 1 c2vCharA1) = m1 at h1
  generalize Module.finrank ℝ (isotypicSubmodule (mechanismRep hG _ hp) 1 c2vCharA2) = m2 at h2 ⊢
  generalize Module.finrank ℝ (isotypicSubmodule (mechanismRep hG _ hp) 1 c2vCharB1) = m3 at h3
  generalize Module.finrank ℝ (isotypicSubmodule (mechanismRep hG _ hp) 1 c2vCharB2) = m4 at h4
  generalize Module.finrank ℝ ↥(selfStressSubmodule G p ⊓
    isotypicSubmodule (edgePermRep hG) 1 c2vCharA1) = s1 at h1 ⊢
  generalize Module.finrank ℝ ↥(selfStressSubmodule G p ⊓
    isotypicSubmodule (edgePermRep hG) 1 c2vCharA2) = s2 at h2
  generalize Module.finrank ℝ ↥(selfStressSubmodule G p ⊓
    isotypicSubmodule (edgePermRep hG) 1 c2vCharB1) = s3 at h3 ⊢
  generalize Module.finrank ℝ ↥(selfStressSubmodule G p ⊓
    isotypicSubmodule (edgePermRep hG) 1 c2vCharB2) = s4 at h4 ⊢
  omega

private theorem even_k_four_mul_coeffs (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hk_even : Even (freedomNumber G)) :
    1 ≤ fixedEdgeCount hG c2vReflH ∧ 1 ≤ fixedEdgeCount hG c2vReflV ∧
    4 * c2vAlpha1 hG = freedomNumber G - (fixedEdgeCount hG c2vReflH : ℤ) -
      (fixedEdgeCount hG c2vReflV : ℤ) + 2 ∧
    4 * c2vAlpha2 hG = freedomNumber G + (fixedEdgeCount hG c2vReflH : ℤ) +
      (fixedEdgeCount hG c2vReflV : ℤ) - 2 ∧
    4 * c2vBeta1 hG = freedomNumber G - (fixedEdgeCount hG c2vReflH : ℤ) +
      (fixedEdgeCount hG c2vReflV : ℤ) ∧
    4 * c2vBeta2 hG = freedomNumber G + (fixedEdgeCount hG c2vReflH : ℤ) -
      (fixedEdgeCount hG c2vReflV : ℤ) := by
  have hspan := hpl.affineSpan_eq_top
  have hvc := fixedVertexCount_c2vHalfTurn_eq_zero_of_even_freedomNumber hG hpl hp hk_even
  obtain ⟨he2, hoh, hov⟩ := (even_freedomNumber_iff_c2v hG hpl hp).mp hk_even
  have hh1 : 1 ≤ fixedEdgeCount hG c2vReflH := by have := Nat.odd_iff.mp hoh; omega
  have hv1 : 1 ≤ fixedEdgeCount hG c2vReflV := by have := Nat.odd_iff.mp hov; omega
  have h1 := (finrank_mechanism_sub_selfStress_c2vCharA1 hG hp hspan).2
  have h2 := (finrank_mechanism_sub_selfStress_c2vCharA2 hG hp hspan).2
  have h3 := (finrank_mechanism_sub_selfStress_c2vCharB1 hG hp hspan).2
  have h4 := (finrank_mechanism_sub_selfStress_c2vCharB2 hG hp hspan).2
  rw [hvc, he2] at h1 h2 h3 h4; exact ⟨hh1, hv1, by omega, by omega, by omega, by omega⟩

/-- **Observation (i), baseline** ($k \le 0$ even, $e_{\sigma_v} \le e_{\sigma_h}$). -/
theorem c2v_obs_i_nonpos (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hk_le : freedomNumber G ≤ 0) (hk_even : Even (freedomNumber G))
    (heh : fixedEdgeCount hG c2vReflV ≤ fixedEdgeCount hG c2vReflH) :
    c2vAlpha1 hG ≤ 0 ∧ c2vBeta1 hG ≤ 0 ∧ c2vBeta2 hG ≤ c2vAlpha2 hG := by
  obtain ⟨_, _, _, _, _, _⟩ := even_k_four_mul_coeffs hG hpl hp hk_even; omega

/-- **Observation (i), Regime 1** ($e_{\sigma_h} + e_{\sigma_v} - 2 \le -k$). -/
theorem c2v_obs_i_regime1 (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hk_le : freedomNumber G ≤ 0) (hk_even : Even (freedomNumber G))
    (heh : fixedEdgeCount hG c2vReflV ≤ fixedEdgeCount hG c2vReflH)
    (hreg : (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ) - 2 ≤
      -freedomNumber G) :
    c2vAlpha2 hG ≤ 0 ∧ c2vBeta2 hG ≤ 0 ∧
      c2vDetectedSelfStresses hG = -freedomNumber G ∧ c2vDetectedMechanisms hG = 0 := by
  obtain ⟨_, _, _, _, _, _⟩ := even_k_four_mul_coeffs hG hpl hp hk_even
  rw [c2vDetectedSelfStresses_def, c2vDetectedMechanisms_def]; omega

/-- **Observation (i), Regime 2** ($-k < e_{\sigma_h} + e_{\sigma_v} - 2$ and
$-k \le e_{\sigma_h} - e_{\sigma_v}$): matches $\mathcal{C}_s$ on $\sigma_h$. -/
theorem c2v_obs_i_regime2 (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hk_le : freedomNumber G ≤ 0) (hk_even : Even (freedomNumber G))
    (heh : fixedEdgeCount hG c2vReflV ≤ fixedEdgeCount hG c2vReflH)
    (hsum : -freedomNumber G <
      (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ) - 2)
    (hdiff : -freedomNumber G ≤
      (fixedEdgeCount hG c2vReflH : ℤ) - (fixedEdgeCount hG c2vReflV : ℤ)) :
    0 < c2vAlpha2 hG ∧ 0 ≤ c2vBeta2 hG ∧
      c2vDetectedSelfStresses hG = -c2vAlpha1 hG - c2vBeta1 hG ∧
      c2vDetectedSelfStresses hG = (-freedomNumber G + (fixedEdgeCount hG c2vReflH : ℤ) - 1) / 2 ∧
      c2vDetectedSelfStresses hG = csDetectedSelfStressesReflH hG ∧
      c2vDetectedMechanisms hG = c2vAlpha2 hG + c2vBeta2 hG := by
  obtain ⟨_, _, _, _, _, _⟩ := even_k_four_mul_coeffs hG hpl hp hk_even
  rw [c2vDetectedSelfStresses_def, csDetectedSelfStressesReflH_def, c2vDetectedMechanisms_def]
  omega

/-- **Observation (i), Regime 3** ($e_{\sigma_h} - e_{\sigma_v} < -k < e_{\sigma_h} + e_{\sigma_v}
- 2$): strictly exceeds both $-k$ and $\mathcal{C}_s$ on $\sigma_h$. -/
theorem c2v_obs_i_regime3 (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hk_le : freedomNumber G ≤ 0) (hk_even : Even (freedomNumber G))
    (heh : fixedEdgeCount hG c2vReflV ≤ fixedEdgeCount hG c2vReflH)
    (hdiff : (fixedEdgeCount hG c2vReflH : ℤ) - (fixedEdgeCount hG c2vReflV : ℤ) <
      -freedomNumber G)
    (hsum : -freedomNumber G <
      (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ) - 2) :
    0 < c2vAlpha2 hG ∧ c2vBeta2 hG < 0 ∧
      c2vDetectedSelfStresses hG = -c2vAlpha1 hG - c2vBeta1 hG - c2vBeta2 hG ∧
      c2vDetectedSelfStresses hG = (-3 * freedomNumber G +
        (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ) - 2) / 4 ∧
      (-freedomNumber G + (fixedEdgeCount hG c2vReflH : ℤ) - 1) / 2 < c2vDetectedSelfStresses hG ∧
      csDetectedSelfStressesReflH hG < c2vDetectedSelfStresses hG ∧
      -freedomNumber G < c2vDetectedSelfStresses hG ∧
      1 ≤ Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 c2vCharA1) ∧
      1 ≤ Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 c2vCharB1) ∧
      1 ≤ Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 c2vCharB2) ∧
      1 ≤ Module.finrank ℝ (isotypicSubmodule
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp) 1 c2vCharA2) := by
  obtain ⟨_, _, _, _, _, _⟩ := even_k_four_mul_coeffs hG hpl hp hk_even
  obtain ⟨hbA1, hbB1, hbB2, hbA2⟩ := c2v_isotypic_lower_bounds hG hp hpl.affineSpan_eq_top
  generalize Module.finrank ℝ ↥(selfStressSubmodule G p ⊓
    isotypicSubmodule (edgePermRep hG) 1 c2vCharA1) = s1 at hbA1 ⊢
  generalize Module.finrank ℝ ↥(selfStressSubmodule G p ⊓
    isotypicSubmodule (edgePermRep hG) 1 c2vCharB1) = s3 at hbB1 ⊢
  generalize Module.finrank ℝ ↥(selfStressSubmodule G p ⊓
    isotypicSubmodule (edgePermRep hG) 1 c2vCharB2) = s4 at hbB2 ⊢
  generalize Module.finrank ℝ (isotypicSubmodule (mechanismRep hG _ hp) 1 c2vCharA2) = m2
    at hbA2 ⊢
  rw [c2vDetectedSelfStresses_def, csDetectedSelfStressesReflH_def]; omega

/-- **Observation (ii), baseline** ($k > 0$ even, $e_{\sigma_v} \le e_{\sigma_h}$). -/
theorem c2v_obs_ii_nonneg (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hk_pos : 0 < freedomNumber G) (hk_even : Even (freedomNumber G))
    (heh : fixedEdgeCount hG c2vReflV ≤ fixedEdgeCount hG c2vReflH) :
    0 ≤ c2vAlpha2 hG ∧ 0 ≤ c2vBeta2 hG ∧ c2vAlpha1 hG ≤ c2vBeta1 hG := by
  obtain ⟨_, _, _, _, _, _⟩ := even_k_four_mul_coeffs hG hpl hp hk_even; omega

/-- **Observation (ii), Subregime 1** ($k > 0$ even, $e_{\sigma_h} + e_{\sigma_v} - 2 \le k$). -/
theorem c2v_obs_ii_regime1 (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hk_pos : 0 < freedomNumber G) (hk_even : Even (freedomNumber G))
    (heh : fixedEdgeCount hG c2vReflV ≤ fixedEdgeCount hG c2vReflH)
    (hreg : (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ) - 2 ≤
      freedomNumber G) :
    0 ≤ c2vAlpha1 hG ∧ 0 ≤ c2vBeta1 hG ∧
      c2vDetectedSelfStresses hG = 0 ∧ c2vDetectedMechanisms hG = freedomNumber G := by
  obtain ⟨_, _, _, _, _, _⟩ := even_k_four_mul_coeffs hG hpl hp hk_even
  rw [c2vDetectedSelfStresses_def, c2vDetectedMechanisms_def]; omega

/-- **Observation (ii), Subregime 2** ($k > 0$ even, $k < e_{\sigma_h} + e_{\sigma_v} - 2$ and
$k \le e_{\sigma_h} - e_{\sigma_v}$): matches $\mathcal{C}_s$ on $\sigma_h$. -/
theorem c2v_obs_ii_regime2 (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hk_pos : 0 < freedomNumber G) (hk_even : Even (freedomNumber G))
    (heh : fixedEdgeCount hG c2vReflV ≤ fixedEdgeCount hG c2vReflH)
    (hsum : freedomNumber G <
      (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ) - 2)
    (hdiff : freedomNumber G ≤
      (fixedEdgeCount hG c2vReflH : ℤ) - (fixedEdgeCount hG c2vReflV : ℤ)) :
    c2vAlpha1 hG < 0 ∧ c2vBeta1 hG ≤ 0 ∧
      c2vDetectedSelfStresses hG = -c2vAlpha1 hG - c2vBeta1 hG ∧
      c2vDetectedSelfStresses hG = (-freedomNumber G + (fixedEdgeCount hG c2vReflH : ℤ) - 1) / 2 ∧
      c2vDetectedSelfStresses hG = csDetectedSelfStressesReflH hG := by
  obtain ⟨_, _, _, _, _, _⟩ := even_k_four_mul_coeffs hG hpl hp hk_even
  rw [c2vDetectedSelfStresses_def, csDetectedSelfStressesReflH_def]; omega

/-- **Observation (ii), Subregime 3** ($k > 0$ even,
$e_{\sigma_h} - e_{\sigma_v} < k < e_{\sigma_h} + e_{\sigma_v} - 2$): strictly exceeds
$\mathcal{C}_s$ on $\sigma_h$. -/
theorem c2v_obs_ii_strict (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hk_pos : 0 < freedomNumber G) (hk_even : Even (freedomNumber G))
    (heh : fixedEdgeCount hG c2vReflV ≤ fixedEdgeCount hG c2vReflH)
    (hdiff : (fixedEdgeCount hG c2vReflH : ℤ) - (fixedEdgeCount hG c2vReflV : ℤ) < freedomNumber G)
    (hsum : freedomNumber G <
      (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ) - 2) :
    c2vAlpha1 hG < 0 ∧ 0 < c2vBeta1 hG ∧ 0 < c2vAlpha2 hG ∧ 0 < c2vBeta2 hG ∧
      c2vDetectedSelfStresses hG = -c2vAlpha1 hG ∧
      c2vDetectedSelfStresses hG = (-freedomNumber G +
        (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ) - 2) / 4 ∧
      1 ≤ c2vDetectedSelfStresses hG ∧ csDetectedSelfStressesReflH hG < c2vDetectedSelfStresses hG ∧
      1 ≤ Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 c2vCharA1) := by
  obtain ⟨_, _, _, _, _, _⟩ := even_k_four_mul_coeffs hG hpl hp hk_even
  have hbA1 := (c2v_isotypic_lower_bounds hG hp hpl.affineSpan_eq_top).1
  generalize Module.finrank ℝ ↥(selfStressSubmodule G p ⊓
    isotypicSubmodule (edgePermRep hG) 1 c2vCharA1) = s1 at hbA1 ⊢
  rw [c2vDetectedSelfStresses_def, csDetectedSelfStressesReflH_def]; omega

/-- **Observation (iii), monotonicity** in $e_{\sigma_h} + e_{\sigma_v}$ and
$e_{\sigma_h} - e_{\sigma_v}$ at fixed even $k$. -/
theorem c2v_obs_iii_monotonicity {V₂ : Type*} [Fintype V₂] [MulAction (DihedralGroup 2) V₂]
    {G₂ : SimpleGraph V₂} (hG₁ : IsGraphSymmetry (DihedralGroup 2) G)
    (hG₂ : IsGraphSymmetry (DihedralGroup 2) G₂) {p₁ : V → Plane} {p₂ : V₂ → Plane}
    (hpl₁ : IsPlanarFramework G p₁) (hpl₂ : IsPlanarFramework G₂ p₂)
    (hp₁ : IsEquivariantConfig (dihedralPlaneRep 2) p₁)
    (hp₂ : IsEquivariantConfig (dihedralPlaneRep 2) p₂)
    (hk_eq : freedomNumber G = freedomNumber G₂) (hk_even : Even (freedomNumber G)) :
    (fixedEdgeCount hG₁ c2vReflH + fixedEdgeCount hG₁ c2vReflV ≤
        fixedEdgeCount hG₂ c2vReflH + fixedEdgeCount hG₂ c2vReflV →
      -c2vAlpha1 hG₁ ≤ -c2vAlpha1 hG₂ ∧ c2vAlpha2 hG₁ ≤ c2vAlpha2 hG₂) ∧
    ((fixedEdgeCount hG₁ c2vReflH : ℤ) - (fixedEdgeCount hG₁ c2vReflV : ℤ) ≤
        (fixedEdgeCount hG₂ c2vReflH : ℤ) - (fixedEdgeCount hG₂ c2vReflV : ℤ) →
      -c2vBeta1 hG₁ ≤ -c2vBeta1 hG₂) := by
  obtain ⟨_, _, _, _, _, _⟩ := even_k_four_mul_coeffs hG₁ hpl₁ hp₁ hk_even
  obtain ⟨_, _, _, _, _, _⟩ := even_k_four_mul_coeffs hG₂ hpl₂ hp₂ (hk_eq ▸ hk_even)
  exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

end CharacterCounts

/-! ### Example 2: Concrete planar $\mathcal{C}_{2v}$-frameworks of Figure 6(a) and Figure 6(b) -/

private def uEdges {n : ℕ} (adj : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ decide (p.1 < p.2) && adj p.1 p.2

private theorem fixedEdgeCount_eq_uEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool) (hsym : ∀ i j, adj i j = adj j i)
    (hdiag : ∀ i, adj i i = false) (hG_eq : G = graphOfBoolAdj adj hsym hdiag)
    [MulAction (DihedralGroup 2) (Fin n)] (hG : IsGraphSymmetry (DihedralGroup 2) G)
    (g : DihedralGroup 2) :
    fixedEdgeCount hG g = ((uEdges adj).filter fun p ↦
      (decide (g • p.1 = p.1) && decide (g • p.2 = p.2)) ||
      (decide (g • p.1 = p.2) && decide (g • p.2 = p.1))).card := by
  subst hG_eq
  let _ : Fintype (graphOfBoolAdj adj hsym hdiag).edgeSet := Fintype.ofFinite _
  let _ : DecidableEq (graphOfBoolAdj adj hsym hdiag).edgeSet := Classical.decEq _
  rw [fixedEdgeCount_eq_card_filter, eq_comm]
  refine Finset.card_bij (fun p hp ↦ ⟨s(p.1, p.2), ?_⟩) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun ⟨e, he⟩ hmem ↦ ?_)
  · have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (graphOfBoolAdj adj hsym hdiag).mem_edgeSet.mpr ((graphOfBoolAdj_adj _ _ _ _ _).mpr h.2)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, smulEdge_mk, Subtype.mk.injEq,
      Sym2.eq_iff]
    simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using (Finset.mem_filter.mp hp).2
  · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rcases Sym2.eq_iff.mp (congr_arg Subtype.val heq) with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Prod.ext h h'
    · exact False.elim (lt_asymm h1.1 (h ▸ h' ▸ h2.1))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    revert he hmem; refine Sym2.ind (fun u v he hmem ↦ ?_) e
    rw [smulEdge_mk, Subtype.mk.injEq, Sym2.eq_iff] at hmem
    have hadj_g := (graphOfBoolAdj adj hsym hdiag).mem_edgeSet.mp he
    have hadj : adj u v = true := (graphOfBoolAdj_adj _ _ _ u v).mp hadj_g
    rcases lt_or_gt_of_ne hadj_g.ne with hlt | hgt
    · refine ⟨(u, v), Finset.mem_filter.mpr ⟨by simp [uEdges, hlt, hadj], ?_⟩, rfl⟩
      simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hmem
    · refine ⟨(v, u), Finset.mem_filter.mpr ⟨by simp [uEdges, hgt, hsym v u, hadj], ?_⟩,
        Subtype.ext Sym2.eq_swap⟩
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

private theorem card_edgeSet_of_c2v {n : ℕ} (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool) (hsym : ∀ i j, adj i j = adj j i)
    (hdiag : ∀ i, adj i i = false) (hG_eq : G = graphOfBoolAdj adj hsym hdiag)
    [MulAction (DihedralGroup 2) (Fin n)] (hG : IsGraphSymmetry (DihedralGroup 2) G) :
    Nat.card G.edgeSet = (uEdges adj).card := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : DecidableEq G.edgeSet := Classical.decEq G.edgeSet
  have h1 := fixedEdgeCount_eq_uEdges G adj hsym hdiag hG_eq hG 1
  rw [fixedEdgeCount_eq_card_filter, Finset.filter_true_of_mem (fun _ _ ↦ smulEdge_one hG _),
    Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  simpa [one_smul] using h1

private def tenthQ (p : ℤ × ℤ) : ℚ × ℚ := ((p.1 : ℚ) / 10, (p.2 : ℚ) / 10)

private def c2vGridAct (g : DihedralGroup 2) (q : ℤ × ℤ) : ℤ × ℤ :=
  match g with
  | .r i => if i = 0 then q else (-q.1, -q.2)
  | .sr i => if i = 0 then (-q.1, q.2) else (q.1, -q.2)

private theorem isEquivariant_of_grid {n : ℕ} [MulAction (DihedralGroup 2) (Fin n)]
    (q : Fin n → ℤ × ℤ) (h : ∀ g : DihedralGroup 2, ∀ i : Fin n, q (g • i) = c2vGridAct g (q i)) :
    IsEquivariantConfig (dihedralPlaneRep 2) (fun i ↦ ratPoint (tenthQ (q i))) := by
  rw [isEquivariantConfig_iff]; intro g i; rw [h g i]
  rcases eq_c2v_elems g with rfl | rfl | rfl | rfl
  · rw [dihedralPlaneRep_c2vE]; rfl
  · rw [dihedralPlaneRep_c2vHalfTurn]; ext c
    rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [tenthQ, c2vGridAct, c2vHalfTurn, neg_div]
  · rw [dihedralPlaneRep_c2vReflH]; ext c
    rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [tenthQ, c2vGridAct, c2vReflH, neg_div]
  · rw [dihedralPlaneRep_c2vReflV]; ext c
    rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [tenthQ, c2vGridAct, c2vReflV, neg_div]

private def crossZ (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
private def dotZ (a b c d : ℤ × ℤ) : ℤ := (a.1 - b.1) * (c.1 - d.1) + (a.2 - b.2) * (c.2 - d.2)

private def sepZ (a b c d : ℤ × ℤ) : Bool :=
  let s1 := crossZ a b c; let s2 := crossZ a b d
  decide ((0 ≤ s1 ∧ 0 ≤ s2 ∧ (0 < s1 ∨ 0 < s2)) ∨ (s1 ≤ 0 ∧ s2 ≤ 0 ∧ (s1 < 0 ∨ s2 < 0)))

private def disjSegZ (a b c d : ℤ × ℤ) : Bool :=
  sepZ a b c d || sepZ c d a b || decide (crossZ a b c = 0 ∧ crossZ a b d = 0 ∧
    ((dotZ c a b a ≤ 0 ∧ dotZ d a b a ≤ 0) ∨ (dotZ c b a b ≤ 0 ∧ dotZ d b a b ≤ 0)))

private def planarGridOk {n : ℕ} (adj : Fin n → Fin n → Bool) (q : Fin n → ℤ × ℤ)
    (i₀ i₁ i₂ : Fin n) : Bool :=
  decide (∀ i j : Fin n, i < j → q i ≠ q j) && decide (crossZ (q i₀) (q i₁) (q i₂) ≠ 0) &&
  decide (∀ i j : Fin n, i < j → adj i j = true →
    ∀ k : Fin n, crossZ (q i) (q j) (q k) ≠ 0 ∨ 0 ≤ dotZ (q k) (q i) (q k) (q j)) &&
  decide (∀ i₁ j₁ : Fin n, i₁ < j₁ → adj i₁ j₁ = true →
    ∀ i₂ j₂ : Fin n, i₂ < j₂ → adj i₂ j₂ = true → (i₁, j₁) ≠ (i₂, j₂) →
      disjSegZ (q i₁) (q j₁) (q i₂) (q j₂) = true)

private theorem mem_openSeg_tenth {a b : ℤ × ℤ} {x : Plane}
    (hx : x ∈ openSegment ℝ (ratPoint (tenthQ a)) (ratPoint (tenthQ b))) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 10 * x 0 = (1 - t) * a.1 + t * b.1 ∧
      10 * x 1 = (1 - t) * a.2 + t * b.2 := by
  rw [openSegment_eq_image_lineMap, Set.mem_image] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  refine ⟨t, ht0, ht1, ?_, ?_⟩ <;> (simp [AffineMap.lineMap_apply_module, tenthQ]; ring)

private theorem sq_sum_pos_of_ne_z {a b : ℤ × ℤ} (hab : a ≠ b) :
    0 < ((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2 := by
  by_contra hle
  have h1 : (b.1 : ℝ) - a.1 = 0 := by
    nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
  have h2 : (b.2 : ℝ) - a.2 = 0 := by
    nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
  exact hab (Prod.ext (Int.cast_injective (sub_eq_zero.mp h1)).symm
    (Int.cast_injective (sub_eq_zero.mp h2)).symm)

private theorem sepZ_false_of_inter {a b c d : ℤ × ℤ} {x : Plane}
    (hab : x ∈ openSegment ℝ (ratPoint (tenthQ a)) (ratPoint (tenthQ b)))
    (hcd : x ∈ openSegment ℝ (ratPoint (tenthQ c)) (ratPoint (tenthQ d))) :
    sepZ a b c d = false := by
  by_contra ht; have hs := Bool.eq_true_of_not_eq_false ht
  obtain ⟨t, _, _, htx0, htx1⟩ := mem_openSeg_tenth hab
  obtain ⟨s, hs0, hs1, hsx0, hsx1⟩ := mem_openSeg_tenth hcd
  have h0 : (1 - s) * (crossZ a b c : ℝ) + s * (crossZ a b d : ℝ) = 0 := by
    have hL1 : ((b.1 : ℝ) - a.1) * (10 * x 1 - a.2) - ((b.2 : ℝ) - a.2) * (10 * x 0 - a.1) = 0 := by
      rw [htx0, htx1]; ring
    have hL2 : ((b.1 : ℝ) - a.1) * (10 * x 1 - a.2) - ((b.2 : ℝ) - a.2) * (10 * x 0 - a.1) =
        (1 - s) * (crossZ a b c : ℝ) + s * (crossZ a b d : ℝ) := by
      simp only [crossZ, Int.cast_sub, Int.cast_mul]; rw [hsx0, hsx1]; ring
    exact hL2.symm.trans hL1
  simp only [sepZ, decide_eq_true_eq] at hs
  rcases hs with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩
  · nlinarith [(by exact_mod_cast h2 : (0 : ℝ) ≤ crossZ a b d),
      (by exact_mod_cast h3 : (0 : ℝ) < crossZ a b c)]
  · nlinarith [(by exact_mod_cast h1 : (0 : ℝ) ≤ crossZ a b c),
      (by exact_mod_cast h3 : (0 : ℝ) < crossZ a b d)]
  · nlinarith [(by exact_mod_cast h2 : (crossZ a b d : ℝ) ≤ 0),
      (by exact_mod_cast h3 : (crossZ a b c : ℝ) < 0)]
  · nlinarith [(by exact_mod_cast h1 : (crossZ a b c : ℝ) ≤ 0),
      (by exact_mod_cast h3 : (crossZ a b d : ℝ) < 0)]

private theorem disj_collinear_z {a b c d : ℤ × ℤ} {x : Plane} (hab_ne : a ≠ b)
    (hx1 : x ∈ openSegment ℝ (ratPoint (tenthQ a)) (ratPoint (tenthQ b)))
    (hx2 : x ∈ openSegment ℝ (ratPoint (tenthQ c)) (ratPoint (tenthQ d)))
    (hc : dotZ c a b a ≤ 0) (hd : dotZ d a b a ≤ 0) : False := by
  obtain ⟨t, ht0, _, htx0, htx1⟩ := mem_openSeg_tenth hx1
  obtain ⟨s, hs0, hs1, hsx0, hsx1⟩ := mem_openSeg_tenth hx2
  have h1 : (10 * x 0 - a.1) * ((b.1 : ℝ) - a.1) + (10 * x 1 - a.2) * ((b.2 : ℝ) - a.2) =
      t * (((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2) := by rw [htx0, htx1]; ring
  have h2 : (10 * x 0 - a.1) * ((b.1 : ℝ) - a.1) + (10 * x 1 - a.2) * ((b.2 : ℝ) - a.2) =
      (1 - s) * (dotZ c a b a : ℝ) + s * (dotZ d a b a : ℝ) := by
    simp only [dotZ, Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [hsx0, hsx1]; ring
  nlinarith [mul_pos ht0 (sq_sum_pos_of_ne_z hab_ne),
    (by exact_mod_cast hc : (dotZ c a b a : ℝ) ≤ 0),
    (by exact_mod_cast hd : (dotZ d a b a : ℝ) ≤ 0)]

private theorem isPlanar_of_planarGridOk {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hdiag : ∀ i, adj i i = false)
    (q : Fin n → ℤ × ℤ) {i₀ i₁ i₂ : Fin n} (hok : planarGridOk adj q i₀ i₁ i₂ = true) :
    IsPlanarFramework (graphOfBoolAdj adj hsym hdiag) (fun i ↦ ratPoint (tenthQ (q i))) := by
  simp only [planarGridOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hinjZ, hcross⟩, hvtx⟩, hedge⟩
  rw [isPlanarFramework_iff]; refine ⟨fun i j hij ↦ ?_, ?_, ?_⟩
  · by_contra hne; have hq := ratPoint_injective hij
    have hp : q i = q j := Prod.ext
      (by exact_mod_cast mul_right_cancel₀ (by norm_num : (10 : ℚ)⁻¹ ≠ 0) (congr_arg Prod.fst hq))
      (by exact_mod_cast mul_right_cancel₀ (by norm_num : (10 : ℚ)⁻¹ ≠ 0) (congr_arg Prod.snd hq))
    exact (lt_or_gt_of_ne hne).elim (fun h ↦ hinjZ i j h hp) (fun h ↦ hinjZ j i h hp.symm)
  · rw [eq_top_iff]; intro w _
    set p : Fin n → Plane := fun i ↦ ratPoint (tenthQ (q i))
    have hdet : (crossZ (q i₀) (q i₁) (q i₂) : ℝ) ≠ 0 := by exact_mod_cast hcross
    set D : ℝ := (crossZ (q i₀) (q i₁) (q i₂) : ℝ)
    let α : ℝ := ((10 * w 0 - (q i₀).1) * ((q i₂).2 - (q i₀).2) -
      (10 * w 1 - (q i₀).2) * ((q i₂).1 - (q i₀).1)) / D
    let β : ℝ := (((q i₁).1 - (q i₀).1) * (10 * w 1 - (q i₀).2) -
      ((q i₁).2 - (q i₀).2) * (10 * w 0 - (q i₀).1)) / D
    let idx : Fin 3 → Fin n := ![i₀, i₁, i₂]; let wts : Fin 3 → ℝ := ![1 - α - β, α, β]
    have hw_sum : ∑ k : Fin 3, wts k = 1 := by simp [wts, Fin.sum_univ_three]; ring
    have hw_eq : Finset.univ.affineCombination ℝ (p ∘ idx) wts = w := by
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum (p i₀)]
      ext c; simp only [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, Function.comp_apply,
        vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change ((1 - α - β) * (p i₀ c - p i₀ c) + α * (p i₁ c - p i₀ c) +
        β * (p i₂ c - p i₀ c)) + p i₀ c = w c
      rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
        (simp only [p, tenthQ, ratPoint_apply_zero, ratPoint_apply_one, Rat.cast_div,
          Rat.cast_intCast, Rat.cast_ofNat, α, β]; field_simp [hdet];
         simp only [D, crossZ, Int.cast_sub, Int.cast_mul]; ring)
    rw [← hw_eq]; exact affineSpan_mono ℝ (Set.range_comp_subset_range idx p)
      (affineCombination_mem_affineSpan hw_sum (p ∘ idx))
  · rw [isNonCrossingBars_iff]
    have ord : ∀ u v : Fin n, adj u v = true → ∃ a b : Fin n, a < b ∧ adj a b = true ∧
        (s(u, v) : Sym2 (Fin n)) = s(a, b) ∧
        openSegment ℝ (ratPoint (tenthQ (q u))) (ratPoint (tenthQ (q v))) =
          openSegment ℝ (ratPoint (tenthQ (q a))) (ratPoint (tenthQ (q b))) := fun u v huv ↦ by
      have hne : u ≠ v := fun h ↦ by subst h; rw [hdiag u] at huv; cases huv
      exact (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨u, v, h, huv, rfl, rfl⟩)
        (fun h ↦ ⟨v, u, h, by rwa [hsym v u], Sym2.eq_swap, openSegment_symm ℝ _ _⟩)
    refine ⟨fun {u₁ v₁ u₂ v₂} h₁ h₂ hne_s ↦ ?_, fun ⦃u v⦄ k huv hmem ↦ ?_⟩
    · obtain ⟨a₁, b₁, hlt₁, hadj₁, hs₁, hseg₁⟩ := ord u₁ v₁ ((graphOfBoolAdj_adj _ _ _ _ _).mp h₁)
      obtain ⟨a₂, b₂, hlt₂, hadj₂, hs₂, hseg₂⟩ := ord u₂ v₂ ((graphOfBoolAdj_adj _ _ _ _ _).mp h₂)
      have hne_p : (a₁, b₁) ≠ (a₂, b₂) := fun hp ↦ by
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact hne_s (hs₁.trans hs₂.symm)
      rw [hseg₁, hseg₂, Set.disjoint_left]; intro x hx1 hx2
      have hd := hedge a₁ b₁ hlt₁ hadj₁ a₂ b₂ hlt₂ hadj₂ hne_p
      simp only [disjSegZ, sepZ_false_of_inter hx1 hx2, sepZ_false_of_inter hx2 hx1,
        Bool.false_or, decide_eq_true_eq] at hd
      rcases hd.2.2 with ⟨hc, hd'⟩ | ⟨hc, hd'⟩
      · exact disj_collinear_z (hinjZ a₁ b₁ hlt₁) hx1 hx2 hc hd'
      · exact disj_collinear_z (hinjZ a₁ b₁ hlt₁).symm (by rwa [openSegment_symm]) hx2 hc hd'
    · obtain ⟨a, b, hlt, hadj, _, hseg⟩ := ord u v ((graphOfBoolAdj_adj _ _ _ _ _).mp huv)
      rw [hseg] at hmem; obtain ⟨t, ht0, ht1, hx0, hx1⟩ := mem_openSeg_tenth hmem
      simp only [tenthQ, ratPoint_apply_zero, ratPoint_apply_one, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_ofNat] at hx0 hx1
      have hkx : ((q k).1 : ℝ) = (1 - t) * (q a).1 + t * (q b).1 := by linarith
      have hky : ((q k).2 : ℝ) = (1 - t) * (q a).2 + t * (q b).2 := by linarith
      have hcr : crossZ (q a) (q b) (q k) = 0 := (Int.cast_eq_zero (α := ℝ)).mp (by
        dsimp only [crossZ]; push_cast; rw [hkx, hky]; ring)
      have hdt : (dotZ (q k) (q a) (q k) (q b) : ℝ) < 0 := by
        have heq : (dotZ (q k) (q a) (q k) (q b) : ℝ) =
            -t * (1 - t) * (((q b).1 - (q a).1) ^ 2 + ((q b).2 - (q a).2) ^ 2) := by
          dsimp only [dotZ]; push_cast; rw [hkx, hky]; ring
        rw [heq]; nlinarith [mul_pos (mul_pos ht0 (by linarith : 0 < 1 - t))
          (sq_sum_pos_of_ne_z (hinjZ a b hlt))]
      exact (hvtx a b hlt hadj k).elim (· hcr) fun hge ↦ not_lt_of_ge (by exact_mod_cast hge) hdt

private def fig6aGrid : Fin 16 → ℤ × ℤ :=
  ![(-4, 0), (4, 0), (-4, 8), (4, 8), (-4, -8), (4, -8), (0, 13), (0, -13),
    (-12, 8), (12, 8), (-12, 0), (12, 0), (-12, -8), (12, -8), (-17, 0), (17, 0)]

/-- Exact rational joint coordinates of Figure 6(a). -/
def fig6aCoords (i : Fin 16) : ℚ × ℚ := tenthQ (fig6aGrid i)
/-- Boolean adjacency relation of Figure 6(a). -/
def fig6aAdj (i j : Fin 16) : Bool :=
  let u (a b : ℕ) : Bool := match a, b with
    | 0, 1 | 0, 2 | 0, 4 | 0, 10 | 1, 3 | 1, 5 | 1, 11 | 2, 3 | 2, 6 | 2, 8 => true
    | 3, 6 | 3, 9 | 4, 5 | 4, 7 | 4, 12 | 5, 7 | 5, 13 | 6, 8 | 6, 9 | 7, 12 => true
    | 7, 13 | 8, 10 | 8, 14 | 9, 11 | 9, 15 | 10, 12 | 10, 14 | 11, 13 | 11, 15 => true
    | 12, 14 | 13, 15 => true | _, _ => false
  u i.val j.val || u j.val i.val
/-- Underlying 16-vertex, 31-bar graph of Figure 6(a). -/
def fig6aGraph : SimpleGraph (Fin 16) := graphOfBoolAdj fig6aAdj (by decide) (by decide)
/-- Planar joint configuration of Figure 6(a). -/
noncomputable def fig6aConfig (i : Fin 16) : Plane := ratPoint (fig6aCoords i)
/-- Combinatorial $\mathcal{C}_{2v}$ vertex permutation of Figure 6(a). -/
def fig6aAct (g : DihedralGroup 2) (k : Fin 16) : Fin 16 :=
  let sv : Fin 16 → Fin 16 := ![1, 0, 3, 2, 5, 4, 6, 7, 9, 8, 11, 10, 13, 12, 15, 14]
  let sh : Fin 16 → Fin 16 := ![0, 1, 4, 5, 2, 3, 7, 6, 12, 13, 10, 11, 8, 9, 14, 15]
  match g with | .r i => if i = 0 then k else sv (sh k) | .sr i => if i = 0 then sv k else sh k

/-- $\mathcal{C}_{2v}$ action on the vertices of Figure 6(a). -/
@[instance_reducible]
def fig6aMulAction : MulAction (DihedralGroup 2) (Fin 16) where
  smul := fig6aAct
  one_smul := by decide
  mul_smul g₁ g₂ := by
    rcases eq_c2v_elems g₁ with rfl | rfl | rfl | rfl <;>
      rcases eq_c2v_elems g₂ with rfl | rfl | rfl | rfl <;> decide

section Example2Fig6a
attribute [local instance] fig6aMulAction

theorem fig6a_isPlanarFramework : IsPlanarFramework fig6aGraph fig6aConfig :=
  isPlanar_of_planarGridOk fig6aAdj (by decide) (by decide) fig6aGrid
    (i₀ := 0) (i₁ := 1) (i₂ := 2) (by decide)

theorem fig6a_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 2) fig6aGraph := by
  rw [isGraphSymmetry_iff]; intro g; simp only [fig6aGraph, graphOfBoolAdj_adj]
  rcases eq_c2v_elems g with rfl | rfl | rfl | rfl <;> decide

theorem fig6a_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 2) fig6aConfig :=
  isEquivariant_of_grid fig6aGrid fun g ↦ by
    rcases eq_c2v_elems g with rfl | rfl | rfl | rfl <;> decide

/-- Complete certification of Figure 6(a): $v = 16, e = 31, k = -2, e_{\sigma_h} = 5,
e_{\sigma_v} = 3$, $\Gamma(m) - \Gamma(s) = -2 A_1 + A_2 - B_1$, and $s \ge 3$. -/
theorem fig6a_example2_summary :
    Nat.card fig6aGraph.edgeSet = 31 ∧ freedomNumber fig6aGraph = -2 ∧
    fixedVertexCount (Fin 16) c2vHalfTurn = 0 ∧
    fixedEdgeCount fig6a_isGraphSymmetry c2vHalfTurn = 1 ∧
    fixedEdgeCount fig6a_isGraphSymmetry c2vReflH = 5 ∧
    fixedEdgeCount fig6a_isGraphSymmetry c2vReflV = 3 ∧
    c2vAlpha1 fig6a_isGraphSymmetry = -2 ∧ c2vAlpha2 fig6a_isGraphSymmetry = 1 ∧
    c2vBeta1 fig6a_isGraphSymmetry = -1 ∧ c2vBeta2 fig6a_isGraphSymmetry = 0 ∧
    (∀ g : DihedralGroup 2, c2vCharDiff fig6a_isGraphSymmetry fig6a_isEquivariantConfig g =
      -2 * c2vCharA1 g + c2vCharA2 g - c2vCharB1 g) ∧
    2 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig6aGraph fig6aConfig ⊓
      isotypicSubmodule (edgePermRep fig6a_isGraphSymmetry) 1 c2vCharA1) ∧
    1 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig6aGraph fig6aConfig ⊓
      isotypicSubmodule (edgePermRep fig6a_isGraphSymmetry) 1 c2vCharB1) ∧
    1 ≤ Module.finrank ℝ (isotypicSubmodule
      (mechanismRep fig6a_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 2)
        fig6a_isEquivariantConfig) 1 c2vCharA2) ∧
    3 ≤ selfStressDim fig6aGraph fig6aConfig ∧
    csDetectedSelfStressesReflH fig6a_isGraphSymmetry = 3 := by
  have hcard : Nat.card fig6aGraph.edgeSet = 31 := by
    rw [card_edgeSet_of_c2v fig6aGraph fig6aAdj _ _ rfl fig6a_isGraphSymmetry]; decide
  have hk : freedomNumber fig6aGraph = -2 := by
    rw [freedomNumber_def, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  have hvc : fixedVertexCount (Fin 16) c2vHalfTurn = 0 := by
    rw [fixedVertexCount_eq_card_filter]; decide
  have he2 : fixedEdgeCount fig6a_isGraphSymmetry c2vHalfTurn = 1 := by
    rw [fixedEdgeCount_eq_uEdges fig6aGraph fig6aAdj _ _ rfl]; decide
  have heh : fixedEdgeCount fig6a_isGraphSymmetry c2vReflH = 5 := by
    rw [fixedEdgeCount_eq_uEdges fig6aGraph fig6aAdj _ _ rfl]; decide
  have hev : fixedEdgeCount fig6a_isGraphSymmetry c2vReflV = 3 := by
    rw [fixedEdgeCount_eq_uEdges fig6aGraph fig6aAdj _ _ rfl]; decide
  have ha1 : c2vAlpha1 fig6a_isGraphSymmetry = -2 := by
    rw [c2vAlpha1_def, hk, hvc, he2, heh, hev]; norm_num
  have ha2 : c2vAlpha2 fig6a_isGraphSymmetry = 1 := by
    rw [c2vAlpha2_def, hk, hvc, he2, heh, hev]; norm_num
  have hb1 : c2vBeta1 fig6a_isGraphSymmetry = -1 := by
    rw [c2vBeta1_def, hk, hvc, he2, heh, hev]; norm_num
  have hb2 : c2vBeta2 fig6a_isGraphSymmetry = 0 := by
    rw [c2vBeta2_def, hk, hvc, he2, heh, hev]; norm_num
  have hspan := fig6a_isPlanarFramework.affineSpan_eq_top
  obtain ⟨hbA1, hbB1, _, hbA2⟩ :=
    c2v_isotypic_lower_bounds fig6a_isGraphSymmetry fig6a_isEquivariantConfig hspan
  have hss := c2vDetectedSelfStresses_le_selfStressDim fig6a_isGraphSymmetry
    fig6a_isEquivariantConfig hspan
  rw [c2vDetectedSelfStresses_def, ha1, ha2, hb1, hb2] at hss
  rw [ha1] at hbA1; rw [hb1] at hbB1; rw [ha2] at hbA2
  generalize Module.finrank ℝ ↥(selfStressSubmodule fig6aGraph fig6aConfig ⊓
    isotypicSubmodule (edgePermRep fig6a_isGraphSymmetry) 1 c2vCharA1) = s1 at hbA1 ⊢
  generalize Module.finrank ℝ ↥(selfStressSubmodule fig6aGraph fig6aConfig ⊓
    isotypicSubmodule (edgePermRep fig6a_isGraphSymmetry) 1 c2vCharB1) = s3 at hbB1 ⊢
  generalize Module.finrank ℝ (isotypicSubmodule
    (mechanismRep fig6a_isGraphSymmetry _ fig6a_isEquivariantConfig) 1 c2vCharA2) = m2 at hbA2 ⊢
  generalize selfStressDim fig6aGraph fig6aConfig = ss at hss ⊢
  refine ⟨hcard, hk, hvc, he2, heh, hev, ha1, ha2, hb1, hb2, fun g ↦ ?_,
    by omega, by omega, by omega, by omega, ?_⟩
  · rw [c2v_eq11_charDiff fig6a_isGraphSymmetry fig6a_isEquivariantConfig hspan hvc he2 g,
      hk, heh, hev]; push_cast; ring
  · rw [csDetectedSelfStressesReflH_def, ha1, ha2, hb1, hb2]; decide

end Example2Fig6a

private def fig6bGrid : Fin 18 → ℤ × ℤ :=
  ![(0, 3), (0, -3), (-5, 8), (5, 8), (-5, 13), (5, 13), (-5, -8), (5, -8), (-5, -13), (5, -13),
    (-10, 3), (-10, -3), (-15, 10), (-15, -10), (10, 3), (10, -3), (15, 10), (15, -10)]

/-- Exact rational joint coordinates of Figure 6(b). -/
def fig6bCoords (i : Fin 18) : ℚ × ℚ := tenthQ (fig6bGrid i)
/-- Boolean adjacency relation of Figure 6(b). -/
def fig6bAdj (i j : Fin 18) : Bool :=
  let u (a b : ℕ) : Bool := match a, b with
    | 0, 1 | 0, 2 | 0, 3 | 0, 10 | 0, 14 | 1, 6 | 1, 7 | 1, 11 | 1, 15 | 2, 3 => true
    | 2, 4 | 2, 10 | 2, 12 | 3, 5 | 3, 14 | 3, 16 | 4, 5 | 4, 12 | 5, 16 | 6, 7 => true
    | 6, 8 | 6, 11 | 6, 13 | 7, 9 | 7, 15 | 7, 17 | 8, 9 | 8, 13 | 9, 17 | 10, 11 => true
    | 10, 12 | 11, 13 | 12, 13 | 14, 15 | 14, 16 | 15, 17 | 16, 17 => true | _, _ => false
  u i.val j.val || u j.val i.val
/-- Underlying 18-vertex, 37-bar graph of Figure 6(b). -/
def fig6bGraph : SimpleGraph (Fin 18) := graphOfBoolAdj fig6bAdj (by decide) (by decide)
/-- Planar joint configuration of Figure 6(b). -/
noncomputable def fig6bConfig (i : Fin 18) : Plane := ratPoint (fig6bCoords i)
/-- Combinatorial $\mathcal{C}_{2v}$ vertex permutation of Figure 6(b). -/
def fig6bAct (g : DihedralGroup 2) (k : Fin 18) : Fin 18 :=
  let sv : Fin 18 → Fin 18 := ![0, 1, 3, 2, 5, 4, 7, 6, 9, 8, 14, 15, 16, 17, 10, 11, 12, 13]
  let sh : Fin 18 → Fin 18 := ![1, 0, 6, 7, 8, 9, 2, 3, 4, 5, 11, 10, 13, 12, 15, 14, 17, 16]
  match g with | .r i => if i = 0 then k else sv (sh k) | .sr i => if i = 0 then sv k else sh k

/-- $\mathcal{C}_{2v}$ action on the vertices of Figure 6(b). -/
@[instance_reducible]
def fig6bMulAction : MulAction (DihedralGroup 2) (Fin 18) where
  smul := fig6bAct
  one_smul := by decide
  mul_smul g₁ g₂ := by
    rcases eq_c2v_elems g₁ with rfl | rfl | rfl | rfl <;>
      rcases eq_c2v_elems g₂ with rfl | rfl | rfl | rfl <;> decide

section Example2Fig6b
attribute [local instance] fig6bMulAction

theorem fig6b_isPlanarFramework : IsPlanarFramework fig6bGraph fig6bConfig :=
  isPlanar_of_planarGridOk fig6bAdj (by decide) (by decide) fig6bGrid
    (i₀ := 0) (i₁ := 1) (i₂ := 2) (by decide)

theorem fig6b_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 2) fig6bGraph := by
  rw [isGraphSymmetry_iff]; intro g; simp only [fig6bGraph, graphOfBoolAdj_adj]
  rcases eq_c2v_elems g with rfl | rfl | rfl | rfl <;> decide

theorem fig6b_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 2) fig6bConfig :=
  isEquivariant_of_grid fig6bGrid fun g ↦ by
    rcases eq_c2v_elems g with rfl | rfl | rfl | rfl <;> decide

/-- Complete certification of Figure 6(b): $v = 18, e = 37, k = -4, e_{\sigma_h} = e_{\sigma_v} =
5$, $\Gamma(m) - \Gamma(s) = -3 A_1 + A_2 - B_1 - B_2$, and $s \ge 5$ (vs $4$ for $\mathcal{C}_s$).
-/
theorem fig6b_example2_summary :
    Nat.card fig6bGraph.edgeSet = 37 ∧ freedomNumber fig6bGraph = -4 ∧
    fixedVertexCount (Fin 18) c2vHalfTurn = 0 ∧
    fixedEdgeCount fig6b_isGraphSymmetry c2vHalfTurn = 1 ∧
    fixedEdgeCount fig6b_isGraphSymmetry c2vReflH = 5 ∧
    fixedEdgeCount fig6b_isGraphSymmetry c2vReflV = 5 ∧
    c2vAlpha1 fig6b_isGraphSymmetry = -3 ∧ c2vAlpha2 fig6b_isGraphSymmetry = 1 ∧
    c2vBeta1 fig6b_isGraphSymmetry = -1 ∧ c2vBeta2 fig6b_isGraphSymmetry = -1 ∧
    (∀ g : DihedralGroup 2, c2vCharDiff fig6b_isGraphSymmetry fig6b_isEquivariantConfig g =
      -3 * c2vCharA1 g + c2vCharA2 g - c2vCharB1 g - c2vCharB2 g) ∧
    3 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig6bGraph fig6bConfig ⊓
      isotypicSubmodule (edgePermRep fig6b_isGraphSymmetry) 1 c2vCharA1) ∧
    1 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig6bGraph fig6bConfig ⊓
      isotypicSubmodule (edgePermRep fig6b_isGraphSymmetry) 1 c2vCharB1) ∧
    1 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig6bGraph fig6bConfig ⊓
      isotypicSubmodule (edgePermRep fig6b_isGraphSymmetry) 1 c2vCharB2) ∧
    1 ≤ Module.finrank ℝ (isotypicSubmodule
      (mechanismRep fig6b_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 2)
        fig6b_isEquivariantConfig) 1 c2vCharA2) ∧
    5 ≤ selfStressDim fig6bGraph fig6bConfig ∧
    c2vDetectedSelfStresses fig6b_isGraphSymmetry = 5 ∧
    csDetectedSelfStressesReflH fig6b_isGraphSymmetry = 4 ∧
    csDetectedSelfStressesReflV fig6b_isGraphSymmetry = 4 := by
  have hcard : Nat.card fig6bGraph.edgeSet = 37 := by
    rw [card_edgeSet_of_c2v fig6bGraph fig6bAdj _ _ rfl fig6b_isGraphSymmetry]; decide
  have hk : freedomNumber fig6bGraph = -4 := by
    rw [freedomNumber_def, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  have hvc : fixedVertexCount (Fin 18) c2vHalfTurn = 0 := by
    rw [fixedVertexCount_eq_card_filter]; decide
  have he2 : fixedEdgeCount fig6b_isGraphSymmetry c2vHalfTurn = 1 := by
    rw [fixedEdgeCount_eq_uEdges fig6bGraph fig6bAdj _ _ rfl]; decide
  have heh : fixedEdgeCount fig6b_isGraphSymmetry c2vReflH = 5 := by
    rw [fixedEdgeCount_eq_uEdges fig6bGraph fig6bAdj _ _ rfl]; decide
  have hev : fixedEdgeCount fig6b_isGraphSymmetry c2vReflV = 5 := by
    rw [fixedEdgeCount_eq_uEdges fig6bGraph fig6bAdj _ _ rfl]; decide
  have ha1 : c2vAlpha1 fig6b_isGraphSymmetry = -3 := by
    rw [c2vAlpha1_def, hk, hvc, he2, heh, hev]; norm_num
  have ha2 : c2vAlpha2 fig6b_isGraphSymmetry = 1 := by
    rw [c2vAlpha2_def, hk, hvc, he2, heh, hev]; norm_num
  have hb1 : c2vBeta1 fig6b_isGraphSymmetry = -1 := by
    rw [c2vBeta1_def, hk, hvc, he2, heh, hev]; norm_num
  have hb2 : c2vBeta2 fig6b_isGraphSymmetry = -1 := by
    rw [c2vBeta2_def, hk, hvc, he2, heh, hev]; norm_num
  have hspan := fig6b_isPlanarFramework.affineSpan_eq_top
  obtain ⟨hbA1, hbB1, hbB2, hbA2⟩ :=
    c2v_isotypic_lower_bounds fig6b_isGraphSymmetry fig6b_isEquivariantConfig hspan
  have hss := c2vDetectedSelfStresses_le_selfStressDim fig6b_isGraphSymmetry
    fig6b_isEquivariantConfig hspan
  rw [c2vDetectedSelfStresses_def, ha1, ha2, hb1, hb2] at hss
  rw [ha1] at hbA1; rw [hb1] at hbB1; rw [hb2] at hbB2; rw [ha2] at hbA2
  generalize Module.finrank ℝ ↥(selfStressSubmodule fig6bGraph fig6bConfig ⊓
    isotypicSubmodule (edgePermRep fig6b_isGraphSymmetry) 1 c2vCharA1) = s1 at hbA1 ⊢
  generalize Module.finrank ℝ ↥(selfStressSubmodule fig6bGraph fig6bConfig ⊓
    isotypicSubmodule (edgePermRep fig6b_isGraphSymmetry) 1 c2vCharB1) = s3 at hbB1 ⊢
  generalize Module.finrank ℝ ↥(selfStressSubmodule fig6bGraph fig6bConfig ⊓
    isotypicSubmodule (edgePermRep fig6b_isGraphSymmetry) 1 c2vCharB2) = s4 at hbB2 ⊢
  generalize Module.finrank ℝ (isotypicSubmodule
    (mechanismRep fig6b_isGraphSymmetry _ fig6b_isEquivariantConfig) 1 c2vCharA2) = m2 at hbA2 ⊢
  generalize selfStressDim fig6bGraph fig6bConfig = ss at hss ⊢
  refine ⟨hcard, hk, hvc, he2, heh, hev, ha1, ha2, hb1, hb2, fun g ↦ ?_,
    by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [c2v_eq11_charDiff fig6b_isGraphSymmetry fig6b_isEquivariantConfig hspan hvc he2 g,
      hk, heh, hev]; push_cast; ring
  · rw [c2vDetectedSelfStresses_def, ha1, ha2, hb1, hb2]; decide
  · rw [csDetectedSelfStressesReflH_def, ha1, ha2, hb1, hb2]; decide
  · rw [csDetectedSelfStressesReflV_def, ha1, ha2, hb1, hb2]; decide

end Example2Fig6b

end Papers.arxiv_2108_06620

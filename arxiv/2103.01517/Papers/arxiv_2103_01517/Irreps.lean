module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilchand Mahto, Jagmohan Tanti, "Invariant
   bilinear forms under the rigid motions of a regular polygon", arXiv:2103.01517 (v1),
   https://arxiv.org/abs/2103.01517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Intertwining
public import Papers.arxiv_2103_01517.Defs
public import Papers.arxiv_2103_01517.ExplicitIrreps
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Pi.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.Irreducible

/-!
# Classification and Isotypic Decomposition of Complex Representations of `DihedralGroup m`

This module proves that the explicit real-orthogonal family `irrepRep m hm` (`m ≥ 1`) forms a
complete, pairwise non-isomorphic list of complex irreducible representations of `DihedralGroup m`,
establishes the degree-2 character orthonormality identity, and proves the canonical isotypic
decomposition `ρ ≃ ⨁ i, k_i · ρ_i` together with the degree-sum identity `∑ d_i k_i = dim V`
(`arXiv:2103.01517v1`).

## Main declarations

- `character_irrepRep_degOne`, `character_irrepRep_degTwo_r`, `character_irrepRep_degTwo_sr`:
  explicit character values of all irreducible representations of `DihedralGroup m`.
- `irrepRep_isIrreducible`, `irrepRep_pairwise_not_equiv`: irreducibility and pairwise
  non-equivalence of `irrepRep m hm`.
- `degTwo_character_orthonormal`: explicit cosine orthonormality formula for degree-2 characters.
- `card_conjClasses_dihedral`, `exists_unique_irrep_equiv`: completeness of `irrepRep m hm` and
  exact conjugacy class count `2|Z(D_m)| + ⌊(m - 1) / 2⌋` for `m ≥ 3`.
- `multiplicity`, `modelRep`, `equiv_modelRep`, `character_eq_sum_multiplicity`,
  `sum_irrepDeg_mul_multiplicity`, `nonempty_equiv_iff_multiplicity_eq`: isotypic decomposition,
  character expansion, degree-sum equation, and multiplicity classification.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.01517v1`), Section 2
(`main.tex:209-377`), including equations `(\ref{directsum})` and `(\ref{splitn})`, the subsequent
Note, and the degree-2 character orthonormality computation.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2103_01517

open Matrix DirectSum

section CharactersAndIrreducibility

/-- Explicit character of a degree-1 irreducible representation of `DihedralGroup m`. -/
@[simp]
theorem character_irrepRep_degOne {m : ℕ} (hm : 1 ≤ m)
    (j : Fin (if Even m then 4 else 2)) (g : DihedralGroup m) :
    (irrepRep m hm (.degOne j)).character g = degOneSign j g := by
  rw [character_eq_trace_repMatrix (irrepRep m hm (.degOne j))
    (Pi.basisFun ℂ (Fin (irrepDeg (.degOne j)))), repMatrix_irrepRep, irrepMat_degOne]
  change Matrix.trace (Matrix.of fun _ _ : Fin 1 ↦ degOneSign j g) = degOneSign j g
  simp [Matrix.trace]

/-- Explicit character of a degree-2 irreducible representation on a rotation `r s`. -/
@[simp]
theorem character_irrepRep_degTwo_r {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2)) (s : ZMod m) :
    (irrepRep m hm (.degTwo t)).character (.r s) =
      2 * (Real.cos ((s.val : ℝ) * degTwoAngle m t) : ℂ) := by
  rw [character_eq_trace_repMatrix (irrepRep m hm (.degTwo t))
    (Pi.basisFun ℂ (Fin (irrepDeg (.degTwo t)))), repMatrix_irrepRep, irrepMat_degTwo]
  change Matrix.trace (degTwoMat t (.r s)) = _
  simp only [degTwoMat_r, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
    rotMat_apply_zero_zero, rotMat_apply_one_one]
  ring

/-- Explicit character of a degree-2 irreducible representation on a reflection `sr s`: trace is
identically `0`. -/
@[simp]
theorem character_irrepRep_degTwo_sr {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2)) (s : ZMod m) :
    (irrepRep m hm (.degTwo t)).character (.sr s) = 0 := by
  rw [character_eq_trace_repMatrix (irrepRep m hm (.degTwo t))
    (Pi.basisFun ℂ (Fin (irrepDeg (.degTwo t)))), repMatrix_irrepRep, irrepMat_degTwo]
  change Matrix.trace (degTwoMat t (.sr s)) = 0
  simp only [degTwoMat_sr, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
    Matrix.mul_apply, rotMat_apply_zero_zero, rotMat_apply_zero_one, rotMat_apply_one_zero,
    rotMat_apply_one_one, reflMat_apply_zero_zero, reflMat_apply_zero_one,
    reflMat_apply_one_zero, reflMat_apply_one_one]
  ring

/-- For `t : Fin ((m - 1) / 2)`, the rotation angle `θ_t = 2π (t + 1) / m` satisfies
`0 < θ_t < π`. -/
theorem degTwoAngle_pos_and_lt_pi {m : ℕ} (t : Fin ((m - 1) / 2)) :
    0 < degTwoAngle m t ∧ degTwoAngle m t < Real.pi := by
  have hm : 3 ≤ m := by
    have := t.isLt
    omega
  have ht : 2 * (t.val + 1) < m := by
    have := t.isLt
    omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have htpos : (0 : ℝ) < ((t.val + 1 : ℕ) : ℝ) := by positivity
  rw [degTwoAngle_def]
  constructor
  · exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) htpos) hmpos
  · rw [div_lt_iff₀ hmpos]
    have hltR : (2 : ℝ) * ((t.val + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast ht
    nlinarith [Real.pi_pos]

/-- `sin (degTwoAngle m t) > 0` for every degree-2 representation index `t`. -/
theorem sin_degTwoAngle_pos {m : ℕ} (t : Fin ((m - 1) / 2)) :
    0 < Real.sin (degTwoAngle m t) :=
  Real.sin_pos_of_pos_of_lt_pi (degTwoAngle_pos_and_lt_pi t).1 (degTwoAngle_pos_and_lt_pi t).2

private theorem isIrreducible_degTwo_aux {m : ℕ} (t : Fin ((m - 1) / 2))
    (ρ : Representation ℂ (DihedralGroup m) (Fin 2 → ℂ))
    (hsr : ∀ v, ρ (.sr 0) v = reflMat *ᵥ v)
    (hr : ∀ v, ρ (.r 1) v = rotMat (degTwoAngle m t) *ᵥ v) :
    ρ.IsIrreducible := by
  have hsin : (Real.sin (degTwoAngle m t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_degTwoAngle_pos t).ne'
  have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    have hmem : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ (⊤ : Subrepresentation ρ).toSubmodule := trivial
    rw [← h] at hmem
    have h0 := congrFun (show (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) = 0 from hmem) 0
    simp at h0
  have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  refine ⟨fun W ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    by_contra htop
    have hdim_pos : 0 < Module.finrank ℂ W.toSubmodule := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      exact hbot (Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp h0))
    have hdim_lt : Module.finrank ℂ W.toSubmodule < 2 := by
      have hle : Module.finrank ℂ W.toSubmodule ≤ 2 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le W.toSubmodule
      by_contra hge
      have heq : Module.finrank ℂ W.toSubmodule = 2 := by omega
      exact htop (Subrepresentation.toSubmodule_injective
        (Submodule.eq_top_of_finrank_eq (by rw [heq, Module.finrank_fin_fun])))
    have hdim1 : Module.finrank ℂ W.toSubmodule = 1 := by omega
    obtain ⟨v, hvW, hv_ne⟩ : ∃ v ∈ W.toSubmodule, v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hbot (Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).mpr hall))
    have hspan : ∀ u ∈ W.toSubmodule, ∃ c : ℂ, u = c • v := by
      intro u hu
      have hsub : Submodule.span ℂ ({v} : Set (Fin 2 → ℂ)) ≤ W.toSubmodule :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)
      have heq : Submodule.span ℂ ({v} : Set (Fin 2 → ℂ)) = W.toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq hsub (by rw [finrank_span_singleton hv_ne, hdim1])
      rw [← heq, Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      exact ⟨c, rfl⟩
    obtain ⟨c, hc⟩ := hspan _ (W.apply_mem_toSubmodule (.sr 0) hvW)
    have hc0 : v 0 = c * v 0 := by
      have h := congrFun hc 0
      simpa [hsr, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hc1 : -v 1 = c * v 1 := by
      have h := congrFun hc 1
      simpa [hsr, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    obtain ⟨d, hd⟩ := hspan _ (W.apply_mem_toSubmodule (.r 1) hvW)
    have hrot0 : (Real.cos (degTwoAngle m t) : ℂ) * v 0 -
        (Real.sin (degTwoAngle m t) : ℂ) * v 1 = d * v 0 := by
      have h := congrFun hd 0
      simp only [hr, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMat_apply_zero_zero,
        rotMat_apply_zero_one, Pi.smul_apply, smul_eq_mul] at h
      linear_combination h
    have hrot1 : (Real.sin (degTwoAngle m t) : ℂ) * v 0 +
        (Real.cos (degTwoAngle m t) : ℂ) * v 1 = d * v 1 := by
      have h := congrFun hd 1
      simp only [hr, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMat_apply_one_zero,
        rotMat_apply_one_one, Pi.smul_apply, smul_eq_mul] at h
      linear_combination h
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv_ne (by ext k; fin_cases k; exacts [hv0, h1])
      rw [hv0, mul_zero, zero_sub, mul_zero, neg_eq_zero, mul_eq_zero] at hrot0
      exact hrot0.elim hsin hv1
    · by_cases hv1 : v 1 = 0
      · rw [hv1, mul_zero, add_zero, mul_zero, mul_eq_zero] at hrot1
        exact hrot1.elim hsin hv0
      · have hc1' : c = 1 := by
          have : (c - 1) * v 0 = 0 := by linear_combination -hc0
          linear_combination (mul_eq_zero.mp this).resolve_right hv0
        have hc2' : c = -1 := by
          have : (c + 1) * v 1 = 0 := by linear_combination -hc1
          linear_combination (mul_eq_zero.mp this).resolve_right hv1
        have : (1 : ℂ) = -1 := hc1'.symm.trans hc2'
        norm_num at this

/-- Every explicit irreducible representation `irrepRep m hm i` is irreducible. -/
theorem irrepRep_isIrreducible {m : ℕ} (hm : 1 ≤ m) (i : IrrepIdx m) :
    (irrepRep m hm i).IsIrreducible := by
  cases i with
  | degOne j =>
    apply Representation.isIrreducible_of_finrank_eq_one
    exact Module.finrank_fin_fun ℂ
  | degTwo t =>
    have hm3 : 3 ≤ m := by have := t.isLt; omega
    have : Fact (1 < m) := ⟨by omega⟩
    exact isIrreducible_degTwo_aux t (irrepRep m hm (.degTwo t))
      (fun v ↦ (irrepRep_apply m hm (.degTwo t) (.sr 0) v).trans
        (by rw [irrepMat_degTwo, degTwoMat_sr]; simp; rfl))
      (fun v ↦ (irrepRep_apply m hm (.degTwo t) (.r 1) v).trans
        (by rw [irrepMat_degTwo, degTwoMat_r]; simp [ZMod.val_one]; rfl))

/-- Typeclass instance registering irreducibility of `irrepRep m hm i`. -/
instance instIsIrreducibleIrrepRep (m : ℕ) (hm : 1 ≤ m) (i : IrrepIdx m) :
    (irrepRep m hm i).IsIrreducible :=
  irrepRep_isIrreducible hm i

/-- Distinct indices in `IrrepIdx m` yield non-isomorphic irreducible representations. -/
theorem irrepRep_pairwise_not_equiv {m : ℕ} (hm : 1 ≤ m) :
    Pairwise fun i j : IrrepIdx m ↦ IsEmpty ((irrepRep m hm i).Equiv (irrepRep m hm j)) := by
  intro i j hij
  refine ⟨fun e ↦ hij ?_⟩
  have hchar := Representation.char_iso e
  cases i with
  | degOne a =>
    cases j with
    | degOne b =>
      congr 1
      have hsr := congrFun hchar (.sr 0)
      have hr1 := congrFun hchar (.r 1)
      simp only [character_irrepRep_degOne] at hsr hr1
      have ha_lt : a.val < 4 := by have := a.isLt; split_ifs at this <;> omega
      have hb_lt : b.val < 4 := by have := b.isLt; split_ifs at this <;> omega
      have h1val : Even m → (1 : ZMod m).val = 1 := by
        intro heven
        have hm2 : 1 < m := by obtain ⟨k, rfl⟩ := heven; omega
        have : Fact (1 < m) := ⟨hm2⟩
        exact ZMod.val_one m
      have heven_of : ∀ k : Fin (if Even m then 4 else 2), (k.val = 2 ∨ k.val = 3) → Even m := by
        intro k hk
        by_contra hne
        have hlt := k.isLt; simp [hne] at hlt; omega
      ext
      simp only [degOneSign_sr, degOneSign_r, ZMod.val_zero, pow_zero] at hsr hr1
      match hav : a.val, hbv : b.val with
      | 0, 0 => rfl
      | 1, 1 => rfl
      | 2, 2 => rfl
      | 3, 3 => rfl
      | 0, 1 => simp [hav, hbv] at hsr; norm_num at hsr
      | 1, 0 => simp [hav, hbv] at hsr; norm_num at hsr
      | 0, 2 => simp [hav, hbv] at hsr; norm_num at hsr
      | 2, 0 => simp [hav, hbv] at hsr; norm_num at hsr
      | 0, 3 =>
        have hv1 := h1val (heven_of b (Or.inr hbv))
        simp [hav, hbv, hv1] at hr1; norm_num at hr1
      | 3, 0 =>
        have hv1 := h1val (heven_of a (Or.inr hav))
        simp [hav, hbv, hv1] at hr1; norm_num at hr1
      | 1, 2 =>
        have hv1 := h1val (heven_of b (Or.inl hbv))
        simp [hav, hbv, hv1] at hr1; norm_num at hr1
      | 2, 1 =>
        have hv1 := h1val (heven_of a (Or.inl hav))
        simp [hav, hbv, hv1] at hr1; norm_num at hr1
      | 1, 3 => simp [hav, hbv] at hsr; norm_num at hsr
      | 3, 1 => simp [hav, hbv] at hsr; norm_num at hsr
      | 2, 3 => simp [hav, hbv] at hsr; norm_num at hsr
      | 3, 2 => simp [hav, hbv] at hsr; norm_num at hsr
      | _ + 4, _ => omega
      | _, _ + 4 => omega
    | degTwo t =>
      have h1 := congrFun hchar 1
      rw [Representation.char_one, Representation.char_one, Module.finrank_fin_fun,
        Module.finrank_fin_fun, irrepDeg_degOne, irrepDeg_degTwo] at h1
      norm_num at h1
  | degTwo t =>
    cases j with
    | degOne b =>
      have h1 := congrFun hchar 1
      rw [Representation.char_one, Representation.char_one, Module.finrank_fin_fun,
        Module.finrank_fin_fun, irrepDeg_degOne, irrepDeg_degTwo] at h1
      norm_num at h1
    | degTwo t' =>
      congr 1
      have hm3 : 3 ≤ m := by have := t.isLt; omega
      have h1val : (1 : ZMod m).val = 1 := by
        have : Fact (1 < m) := ⟨by omega⟩
        exact ZMod.val_one m
      have hr1 := congrFun hchar (.r 1)
      simp only [character_irrepRep_degTwo_r, h1val, Nat.cast_one, one_mul] at hr1
      have hcosC : (Real.cos (degTwoAngle m t) : ℂ) = (Real.cos (degTwoAngle m t') : ℂ) := by
        linear_combination hr1 / 2
      have hcosR : Real.cos (degTwoAngle m t) = Real.cos (degTwoAngle m t') :=
        Complex.ofReal_injective hcosC
      have ht_mem : degTwoAngle m t ∈ Set.Icc 0 Real.pi :=
        ⟨(degTwoAngle_pos_and_lt_pi t).1.le, (degTwoAngle_pos_and_lt_pi t).2.le⟩
      have ht'_mem : degTwoAngle m t' ∈ Set.Icc 0 Real.pi :=
        ⟨(degTwoAngle_pos_and_lt_pi t').1.le, (degTwoAngle_pos_and_lt_pi t').2.le⟩
      have hang : degTwoAngle m t = degTwoAngle m t' :=
        Real.strictAntiOn_cos.injOn ht_mem ht'_mem hcosR
      rw [degTwoAngle_def, degTwoAngle_def] at hang
      have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hvalR : ((t.val + 1 : ℕ) : ℝ) = ((t'.val + 1 : ℕ) : ℝ) := by
        have h1 := (div_left_inj₀ hmpos).mp hang
        exact mul_left_cancel₀ h2pi h1
      have hval : t.val + 1 = t'.val + 1 := Nat.cast_injective hvalR
      exact Fin.ext (by omega)

/-- Degree-2 character orthonormality identity:
`(4 / |D_m|) * ∑_{s=0}^{m-1} cos(s θ_{t₁}) cos(s θ_{t₂}) = δ_{t₁, t₂}`. -/
theorem degTwo_character_orthonormal {m : ℕ} [NeZero m] (hm : 1 ≤ m)
    (t₁ t₂ : Fin ((m - 1) / 2)) :
    (4 : ℂ) / (Nat.card (DihedralGroup m) : ℂ) *
      ∑ s : ZMod m,
        (Real.cos ((s.val : ℝ) * degTwoAngle m t₁) : ℂ) *
          (Real.cos ((s.val : ℝ) * degTwoAngle m t₂) : ℂ) =
      if t₁ = t₂ then 1 else 0 := by
  classical
  have hcard_ne : (Nat.card (DihedralGroup m) : ℂ) ≠ 0 := by
    rw [DihedralGroup.nat_card]
    exact Nat.cast_ne_zero.mpr (by omega)
  have : Invertible (Nat.card (DihedralGroup m) : ℂ) := invertibleOfNonzero hcard_ne
  have horth := Representation.char_orthonormal (k := ℂ) (G := DihedralGroup m)
    (ρ := irrepRep m hm (.degTwo t₁)) (σ := irrepRep m hm (.degTwo t₂))
  have hrhs : (if Nonempty ((irrepRep m hm (.degTwo t₂)).Equiv (irrepRep m hm (.degTwo t₁)))
      then (1 : ℂ) else (0 : ℂ)) = if t₁ = t₂ then 1 else 0 := by
    by_cases h : t₁ = t₂
    · subst h
      have hne : Nonempty ((irrepRep m hm (.degTwo t₁)).Equiv (irrepRep m hm (.degTwo t₁))) :=
        ⟨Representation.Equiv.refl _⟩
      simp only [hne, ↓reduceIte]
    · have hemp := irrepRep_pairwise_not_equiv hm (show (IrrepIdx.degTwo t₂) ≠ .degTwo t₁ by
        intro heq; exact h (IrrepIdx.degTwo.inj heq).symm)
      have hne : ¬ Nonempty ((irrepRep m hm (.degTwo t₂)).Equiv (irrepRep m hm (.degTwo t₁))) :=
        not_nonempty_iff.mpr hemp
      simp only [hne, h, ↓reduceIte]
  rw [hrhs] at horth
  have hsum : ∑ g : DihedralGroup m,
      (irrepRep m hm (.degTwo t₁)).character g *
        (irrepRep m hm (.degTwo t₂)).character g⁻¹ =
      4 * ∑ s : ZMod m,
        (Real.cos ((s.val : ℝ) * degTwoAngle m t₁) : ℂ) *
          (Real.cos ((s.val : ℝ) * degTwoAngle m t₂) : ℂ) := by
    rw [← Equiv.sum_comp DihedralGroup.equivSum.symm, Fintype.sum_sum_type]
    have hsr_zero : ∀ s : ZMod m,
        (irrepRep m hm (.degTwo t₁)).character (DihedralGroup.equivSum.symm (Sum.inr s)) *
          (irrepRep m hm (.degTwo t₂)).character
            (DihedralGroup.equivSum.symm (Sum.inr s))⁻¹ = 0 := by
      intro s
      change (irrepRep m hm (.degTwo t₁)).character (.sr s) * _ = 0
      rw [character_irrepRep_degTwo_sr, zero_mul]
    simp only [hsr_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (irrepRep m hm (.degTwo t₁)).character (.r s) *
        (irrepRep m hm (.degTwo t₂)).character (.r s)⁻¹ = _
    rw [DihedralGroup.inv_r, character_irrepRep_degTwo_r, character_irrepRep_degTwo_r]
    have hcos_neg : Real.cos (((-s).val : ℝ) * degTwoAngle m t₂) =
        Real.cos ((s.val : ℝ) * degTwoAngle m t₂) := by
      have hmat : degTwoMat t₂ (.r (-s)) = (degTwoMat t₂ (.r s))ᵀ := by
        have hmul := degTwoMat_mul hm t₂ (.r s) (.r (-s))
        rw [DihedralGroup.r_mul_r, add_neg_cancel, DihedralGroup.r_zero, degTwoMat_one] at hmul
        have horth' := degTwoMat_transpose_mul_self t₂ (.r s)
        calc degTwoMat t₂ (.r (-s)) = 1 * degTwoMat t₂ (.r (-s)) := (Matrix.one_mul _).symm
          _ = ((degTwoMat t₂ (.r s))ᵀ * degTwoMat t₂ (.r s)) * degTwoMat t₂ (.r (-s)) := by
            rw [horth']
          _ = (degTwoMat t₂ (.r s))ᵀ * (degTwoMat t₂ (.r s) * degTwoMat t₂ (.r (-s))) :=
            Matrix.mul_assoc _ _ _
          _ = (degTwoMat t₂ (.r s))ᵀ := by rw [← hmul, Matrix.mul_one]
      have h00 := congrFun (congrFun hmat 0) 0
      simp only [degTwoMat_r, Matrix.transpose_apply, rotMat_apply_zero_zero] at h00
      exact Complex.ofReal_injective h00
    rw [hcos_neg]
    ring
  rw [hsum] at horth
  rw [div_eq_mul_inv, mul_comm (4 : ℂ), mul_assoc]
  exact horth

end CharactersAndIrreducibility

section CompletenessAndIsotypic

/-- Bijection between `IrrepIdx m` and `Fin (Nat.card (ConjClasses (DihedralGroup m)))` matching
each explicit irreducible representation with its row in the canonical character table. -/
noncomputable def irrepIdxEquivConjIdx {m : ℕ} (hm : 1 ≤ m) :
    IrrepIdx m ≃ Fin (Nat.card (ConjClasses (DihedralGroup m))) := by
  have : NeZero m := ⟨by omega⟩
  have hmem : ∀ i : IrrepIdx m,
      (irrepRep m hm i).character ∈ TauCeti.irreducibleCharacters ℂ (DihedralGroup m) :=
    fun i ↦ TauCeti.character_mem_irreducibleCharacters (irrepRep m hm i)
  let f : IrrepIdx m → Fin (Nat.card (ConjClasses (DihedralGroup m))) :=
    fun i ↦ (TauCeti.exists_irreducibleCharacter_eq ℂ (hmem i)).choose
  have hf_char : ∀ i, TauCeti.irreducibleCharacter ℂ (f i) = (irrepRep m hm i).character :=
    fun i ↦ (TauCeti.exists_irreducibleCharacter_eq ℂ (hmem i)).choose_spec
  have hf_deg : ∀ i, TauCeti.characterDegree ℂ (f i) = irrepDeg i := by
    intro i
    have h1 := congrFun (hf_char i) 1
    rw [TauCeti.irreducibleCharacter_one, Representation.char_one, Module.finrank_fin_fun] at h1
    exact Nat.cast_injective h1
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hce : (irrepRep m hm i).character = (irrepRep m hm j).character := by
      rw [← hf_char i, ← hf_char j, hij]
    have heq := (nonempty_equiv_iff_character_eq (irrepRep m hm i) (irrepRep m hm j)).mpr hce
    exact (irrepRep_pairwise_not_equiv hm hne).false heq.some
  have hf_surj : Function.Surjective f := by
    intro j
    by_contra hj
    have hj_notMem : j ∉ Finset.univ.image f := by
      simpa [Finset.mem_image] using hj
    have hsum_img : ∑ k ∈ Finset.univ.image f, TauCeti.characterDegree ℂ k ^ 2 = 2 * m := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
      simpa only [hf_deg] using sum_irrepDeg_sq hm
    have hsum_all : ∑ k : Fin (Nat.card (ConjClasses (DihedralGroup m))),
        TauCeti.characterDegree ℂ k ^ 2 = 2 * m := by
      rw [TauCeti.sum_characterDegree_sq_eq_card, DihedralGroup.nat_card]
    have hle : ∑ k ∈ insert j (Finset.univ.image f), TauCeti.characterDegree ℂ k ^ 2 ≤
        ∑ k : Fin (Nat.card (ConjClasses (DihedralGroup m))),
          TauCeti.characterDegree ℂ k ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    rw [Finset.sum_insert hj_notMem, hsum_img, hsum_all] at hle
    have hpos : 0 < TauCeti.characterDegree ℂ j := TauCeti.characterDegree_pos ℂ j
    have hsq_pos : 0 < TauCeti.characterDegree ℂ j ^ 2 := Nat.pow_pos hpos
    omega
  exact Equiv.ofBijective f ⟨hf_inj, hf_surj⟩

/-- Character-matching property of `irrepIdxEquivConjIdx`. -/
theorem irreducibleCharacter_irrepIdxEquivConjIdx {m : ℕ} [NeZero m] (hm : 1 ≤ m)
    (i : IrrepIdx m) :
    TauCeti.irreducibleCharacter ℂ (irrepIdxEquivConjIdx hm i) =
      (irrepRep m hm i).character := by
  unfold irrepIdxEquivConjIdx
  dsimp only [Equiv.ofBijective_apply]
  exact (TauCeti.exists_irreducibleCharacter_eq ℂ
    (TauCeti.character_mem_irreducibleCharacters (irrepRep m hm i))).choose_spec

/-- The number of conjugacy classes of `DihedralGroup m` equals `Fintype.card (IrrepIdx m)` for
every `m ≥ 1`. -/
theorem card_conjClasses_dihedral_eq_card_irrepIdx {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (ConjClasses (DihedralGroup m)) = Fintype.card (IrrepIdx m) := by
  have h := Fintype.card_congr (irrepIdxEquivConjIdx hm)
  simpa using h.symm

/-- For `m ≥ 3`, the number of conjugacy classes (and irreducible complex representations) of
`DihedralGroup m` is `2|Z(D_m)| + ⌊(m - 1) / 2⌋`. -/
theorem card_conjClasses_dihedral {m : ℕ} (hm : 3 ≤ m) :
    Nat.card (ConjClasses (DihedralGroup m)) =
      2 * Nat.card (Subgroup.center (DihedralGroup m)) + (m - 1) / 2 := by
  rw [card_conjClasses_dihedral_eq_card_irrepIdx (by omega),
    card_irrepIdx_eq_two_mul_center_add hm]

/-- **Completeness of `irrepRep`**: every finite-dimensional irreducible complex representation of
`DihedralGroup m` (`m ≥ 1`) is isomorphic to `irrepRep m hm i` for a unique `i : IrrepIdx m`. -/
theorem exists_unique_irrep_equiv {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ (DihedralGroup m) V) [σ.IsIrreducible] :
    ∃! i : IrrepIdx m, Nonempty (σ.Equiv (irrepRep m hm i)) := by
  have : NeZero m := ⟨by omega⟩
  have hmem := TauCeti.character_mem_irreducibleCharacters σ
  obtain ⟨j, hj⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ hmem
  let i := (irrepIdxEquivConjIdx hm).symm j
  refine ⟨i, ?_, ?_⟩
  · dsimp only
    rw [nonempty_equiv_iff_character_eq, ← irreducibleCharacter_irrepIdxEquivConjIdx hm i,
      Equiv.apply_symm_apply, hj]
  · intro i' ⟨e'⟩
    by_contra hne
    have h1 : Nonempty (σ.Equiv (irrepRep m hm i)) := by
      rw [nonempty_equiv_iff_character_eq, ← irreducibleCharacter_irrepIdxEquivConjIdx hm i,
        Equiv.apply_symm_apply, hj]
    exact (irrepRep_pairwise_not_equiv hm hne).false (e'.symm.trans h1.some)

/-- Multiplicity `k_i` of the explicit irreducible representation `irrepRep m hm i` inside a
representation `ρ` of `DihedralGroup m`, defined canonically as
`dim_ℂ Hom_{D_m}(irrepRep m hm i, ρ)`. -/
noncomputable def multiplicity {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (DihedralGroup m) V)
    (i : IrrepIdx m) : ℕ :=
  Module.finrank ℂ ((irrepRep m hm i).IntertwiningMap ρ)

theorem multiplicity_def {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (DihedralGroup m) V)
    (i : IrrepIdx m) :
    multiplicity hm ρ i = Module.finrank ℂ ((irrepRep m hm i).IntertwiningMap ρ) := by
  rfl

/-- Multiplicity formula via the character inner product:
`(multiplicity hm ρ i : ℂ) = |D_m|⁻¹ * ∑ g, ρ.character g * χ_i(g⁻¹)`. -/
theorem multiplicity_eq_character_inner {m : ℕ} [NeZero m] (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) (i : IrrepIdx m) :
    (multiplicity hm ρ i : ℂ) =
      (Nat.card (DihedralGroup m) : ℂ)⁻¹ *
        ∑ g : DihedralGroup m, ρ.character g * (irrepRep m hm i).character g⁻¹ := by
  have hcard_ne : (Nat.card (DihedralGroup m) : ℂ) ≠ 0 := by
    rw [DihedralGroup.nat_card]
    exact Nat.cast_ne_zero.mpr (by omega)
  have : Invertible (Nat.card (DihedralGroup m) : ℂ) := invertibleOfNonzero hcard_ne
  rw [multiplicity_def]
  exact (Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (irrepRep m hm i) ρ).symm

/-- Character expansion in terms of explicit irreducible characters: for every finite-dimensional
complex representation `ρ` of `DihedralGroup m`, `χ_ρ(g) = ∑ i, k_i * χ_i(g)`. -/
theorem character_eq_sum_multiplicity {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) (g : DihedralGroup m) :
    ρ.character g =
      ∑ i : IrrepIdx m, (multiplicity hm ρ i : ℂ) * (irrepRep m hm i).character g := by
  have : NeZero m := ⟨by omega⟩
  have hcard_ne : (Nat.card (DihedralGroup m) : ℂ) ≠ 0 := by
    rw [DihedralGroup.nat_card]
    exact Nat.cast_ne_zero.mpr (by omega)
  have : Invertible (Nat.card (DihedralGroup m) : ℂ) := invertibleOfNonzero hcard_ne
  have hcard : Nat.card (IrrepIdx m) = Nat.card (ConjClasses (DihedralGroup m)) :=
    (Nat.card_congr (irrepIdxEquivConjIdx hm)).trans (Nat.card_fin _)
  have hexp := TauCeti.ClassFunction.apply_eq_sum_characterPairing_mul_character
    (ρ := fun i : IrrepIdx m ↦ irrepRep m hm i) (irrepRep_pairwise_not_equiv hm) hcard
    (TauCeti.ClassFunction.ofCharacter ρ) g
  rw [← TauCeti.ClassFunction.ofCharacter_apply ρ g, hexp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [multiplicity_eq_character_inner hm ρ i, TauCeti.ClassFunction.characterPairing_apply]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv (DihedralGroup m))]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [Equiv.inv_apply, inv_inv, TauCeti.ClassFunction.ofCharacter_apply, mul_comm]

/-- Degree-sum identity: `∑ i, irrepDeg i * multiplicity hm ρ i = Module.finrank ℂ V`. -/
theorem sum_irrepDeg_mul_multiplicity {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) :
    ∑ i : IrrepIdx m, irrepDeg i * multiplicity hm ρ i = Module.finrank ℂ V := by
  have h1 := character_eq_sum_multiplicity hm ρ 1
  simp only [Representation.char_one, Module.finrank_fin_fun] at h1
  have hC : ((∑ i : IrrepIdx m, irrepDeg i * multiplicity hm ρ i : ℕ) : ℂ) =
      (Module.finrank ℂ V : ℂ) := by
    push_cast
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  exact Nat.cast_injective hC

/-- Explicit model representation `⨁ i, k_i · ρ_i` on the isotypic direct sum
`⨁ i : IrrepIdx m, Fin (k i) → Fin (irrepDeg i) → ℂ`. -/
noncomputable def modelRep (m : ℕ) (hm : 1 ≤ m) (k : IrrepIdx m → ℕ) :
    Representation ℂ (DihedralGroup m)
      (⨁ i : IrrepIdx m, Fin (k i) → Fin (irrepDeg i) → ℂ) :=
  Representation.directSum fun i ↦ Representation.pi fun _ : Fin (k i) ↦ irrepRep m hm i

/-- Carrier space of `modelRep m hm k`. -/
abbrev ModelSpace (m : ℕ) (k : IrrepIdx m → ℕ) : Type :=
  ⨁ i : IrrepIdx m, Fin (k i) → Fin (irrepDeg i) → ℂ

/-- Index type for the standard orthogonal block basis of `ModelSpace m k`. -/
abbrev BlockIdx (m : ℕ) (k : IrrepIdx m → ℕ) : Type :=
  Σ i : IrrepIdx m, Fin (k i) × Fin (irrepDeg i)

/-- Standard orthogonal block basis of `ModelSpace m k`, indexed by `BlockIdx m k`. -/
noncomputable def modelBasis (m : ℕ) (k : IrrepIdx m → ℕ) :
    Module.Basis (BlockIdx m k) ℂ (ModelSpace m k) :=
  Module.Basis.ofEquivFun
    { toFun := fun x idx ↦ x idx.1 idx.2.1 idx.2.2
      invFun := fun f ↦
        ∑ i : IrrepIdx m,
          DirectSum.of (fun j ↦ Fin (k j) → Fin (irrepDeg j) → ℂ) i (fun a u ↦ f ⟨i, a, u⟩)
      left_inv := fun x ↦ by
        ext i a u
        have hsum : DirectSum.component ℂ (IrrepIdx m)
            (fun j ↦ Fin (k j) → Fin (irrepDeg j) → ℂ) i
            (∑ c : IrrepIdx m,
              DirectSum.of (fun j ↦ Fin (k j) → Fin (irrepDeg j) → ℂ) c (fun a u ↦ x c a u)) =
            fun a u ↦ x i a u := by
          rw [map_sum, Finset.sum_eq_single i]
          · exact DirectSum.of_eq_same i _
          · intro c _ hci
            exact DirectSum.of_eq_of_ne c i _ hci.symm
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        exact congrFun (congrFun hsum a) u
      right_inv := fun f ↦ by
        ext ⟨i, a, u⟩
        have hsum : DirectSum.component ℂ (IrrepIdx m)
            (fun j ↦ Fin (k j) → Fin (irrepDeg j) → ℂ) i
            (∑ c : IrrepIdx m,
              DirectSum.of (fun j ↦ Fin (k j) → Fin (irrepDeg j) → ℂ) c
                (fun a u ↦ f ⟨c, a, u⟩)) = fun a u ↦ f ⟨i, a, u⟩ := by
          rw [map_sum, Finset.sum_eq_single i]
          · exact DirectSum.of_eq_same i _
          · intro c _ hci
            exact DirectSum.of_eq_of_ne c i _ hci.symm
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        exact congrFun (congrFun hsum a) u
      map_add' := fun x y ↦ by ext ⟨i, a, u⟩; simp
      map_smul' := fun c x ↦ by ext ⟨i, a, u⟩; simp [DirectSum.smul_apply] }

@[simp]
theorem modelBasis_repr_apply (m : ℕ) (k : IrrepIdx m → ℕ) (x : ModelSpace m k)
    (idx : BlockIdx m k) :
    (modelBasis m k).repr x idx = x idx.1 idx.2.1 idx.2.2 := by
  rfl

@[simp]
theorem modelBasis_apply (m : ℕ) (k : IrrepIdx m → ℕ) (idx : BlockIdx m k) :
    modelBasis m k idx =
      DirectSum.of (fun i ↦ Fin (k i) → Fin (irrepDeg i) → ℂ) idx.1
        (Pi.single idx.2.1 (Pi.single idx.2.2 (1 : ℂ))) := by
  rcases idx with ⟨j, b, v⟩
  ext i a u
  rw [← modelBasis_repr_apply m k (modelBasis m k ⟨j, b, v⟩) ⟨i, a, u⟩, Module.Basis.repr_self]
  by_cases hi : i = j
  · subst hi
    simp only [DirectSum.of_eq_same, Finsupp.single_apply, Pi.single_apply]
    by_cases ha : a = b
    · subst ha
      by_cases hu : u = v
      · subst hu; simp
      · have hne : (⟨i, (a, v)⟩ : BlockIdx m k) ≠ ⟨i, (a, u)⟩ := by
          intro h; exact hu (by injection h with _ h2; exact (Prod.mk.inj h2).2.symm)
        simp [hu, hne]
    · have hne : (⟨i, (b, v)⟩ : BlockIdx m k) ≠ ⟨i, (a, u)⟩ := by
        intro h; exact ha (by injection h with _ h2; exact (Prod.mk.inj h2).1.symm)
      simp [ha, hne]
  · have hne : (⟨i, (a, u)⟩ : BlockIdx m k) ≠ ⟨j, (b, v)⟩ := by
      intro h; exact hi (by injection h)
    have hof : DirectSum.of (fun l ↦ Fin (k l) → Fin (irrepDeg l) → ℂ) j
        (Pi.single b (Pi.single v (1 : ℂ))) i = 0 :=
      DirectSum.of_eq_of_ne j i _ hi
    rw [hof, Finsupp.single_eq_of_ne hne]
    rfl

/-- Explicit matrix entries of `modelRep m hm k` in the standard block basis `modelBasis m k`:
block-diagonal with `k i` copies of `irrepMat i g` on block `i`. -/
theorem repMatrix_modelRep_apply {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    (g : DihedralGroup m) (p q : BlockIdx m k) :
    repMatrix (modelRep m hm k) (modelBasis m k) g p q =
      if h : p.1 = q.1 then
        if p.2.1 = h ▸ q.2.1 then
          irrepMat p.1 g p.2.2 (h ▸ q.2.2)
        else 0
      else 0 := by
  rw [repMatrix_def, LinearMap.toMatrix_apply, modelBasis_repr_apply, modelBasis_apply]
  change (modelRep m hm k g
    (DirectSum.of (fun i ↦ Fin (k i) → Fin (irrepDeg i) → ℂ) q.1
      (Pi.single q.2.1 (Pi.single q.2.2 1)))) p.1 p.2.1 p.2.2 = _
  rcases p with ⟨i, a, u⟩
  rcases q with ⟨j, b, v⟩
  dsimp only
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceDIte, modelRep, Representation.directSum_apply, DirectSum.lmap_of,
      DirectSum.of_eq_same, Representation.pi_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Pi.single_eq_same, irrepRep_apply, Matrix.mulVec, dotProduct,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hab]
  · simp only [hij, ↓reduceDIte, modelRep, Representation.directSum_apply, DirectSum.lmap_of]
    have hof : DirectSum.of (fun l ↦ Fin (k l) → Fin (irrepDeg l) → ℂ) j
        ((Representation.pi fun _ : Fin (k j) ↦ irrepRep m hm j) g
          (Pi.single b (Pi.single v (1 : ℂ)))) i = 0 :=
      DirectSum.of_eq_of_ne j i _ hij
    rw [hof]
    rfl

/-- The character of `modelRep m hm k` is `∑ i, k i * χ_i`. -/
theorem character_modelRep {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ) (g : DihedralGroup m) :
    (modelRep m hm k).character g =
      ∑ i : IrrepIdx m, (k i : ℂ) * (irrepRep m hm i).character g := by
  rw [character_eq_trace_repMatrix _ (modelBasis m k), Matrix.trace]
  simp only [Matrix.diag_apply, repMatrix_modelRep_apply, ↓reduceDIte, ↓reduceIte]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [character_eq_trace_repMatrix _ (Pi.basisFun ℂ (Fin (irrepDeg i))), repMatrix_irrepRep]
  rfl

/-- Dimension of `ModelSpace m k` is `∑ i, irrepDeg i * k i`. -/
theorem finrank_modelSpace (m : ℕ) (k : IrrepIdx m → ℕ) :
    Module.finrank ℂ (ModelSpace m k) = ∑ i : IrrepIdx m, irrepDeg i * k i := by
  rw [Module.finrank_eq_card_basis (modelBasis m k), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Isotypic decomposition: every finite-dimensional complex representation `ρ` of
`DihedralGroup m` (`m ≥ 1`) is isomorphic to `modelRep m hm (multiplicity hm ρ)`. -/
theorem equiv_modelRep {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) :
    Nonempty (ρ.Equiv (modelRep m hm (multiplicity hm ρ))) := by
  have : NeZero m := ⟨by omega⟩
  rw [nonempty_equiv_iff_character_eq]
  ext g
  rw [character_eq_sum_multiplicity hm ρ g, character_modelRep hm]

/-- The multiplicity of `irrepRep m hm i` inside `modelRep m hm k` is `k i`. -/
@[simp]
theorem multiplicity_modelRep {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ) (i : IrrepIdx m) :
    multiplicity hm (modelRep m hm k) i = k i := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hcard_ne : (Nat.card (DihedralGroup m) : ℂ) ≠ 0 := by
    rw [DihedralGroup.nat_card]
    exact Nat.cast_ne_zero.mpr (by omega)
  have : Invertible (Nat.card (DihedralGroup m) : ℂ) := invertibleOfNonzero hcard_ne
  have hC : (multiplicity hm (modelRep m hm k) i : ℂ) = (k i : ℂ) := by
    rw [multiplicity_eq_character_inner hm]
    simp only [character_modelRep, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j : IrrepIdx m,
        ∑ g : DihedralGroup m,
          (Nat.card (DihedralGroup m) : ℂ)⁻¹ *
            ((k j : ℂ) * (irrepRep m hm j).character g * (irrepRep m hm i).character g⁻¹) =
        if j = i then (k j : ℂ) else 0 := by
      intro j
      have hre : (∑ g : DihedralGroup m,
          (Nat.card (DihedralGroup m) : ℂ)⁻¹ *
            ((k j : ℂ) * (irrepRep m hm j).character g * (irrepRep m hm i).character g⁻¹)) =
          (k j : ℂ) * ((Nat.card (DihedralGroup m) : ℂ)⁻¹ *
            ∑ g : DihedralGroup m,
              (irrepRep m hm j).character g * (irrepRep m hm i).character g⁻¹) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ by ring
      rw [hre, Representation.char_orthonormal]
      by_cases hji : j = i
      · subst hji
        have hne : Nonempty ((irrepRep m hm j).Equiv (irrepRep m hm j)) :=
          ⟨Representation.Equiv.refl _⟩
        simp [hne]
      · have hemp := irrepRep_pairwise_not_equiv hm (Ne.symm hji)
        have hne : ¬ Nonempty ((irrepRep m hm i).Equiv (irrepRep m hm j)) :=
          not_nonempty_iff.mpr hemp
        simp [hji, hne]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    simp
  exact Nat.cast_injective hC

/-- Two finite-dimensional complex representations of `DihedralGroup m` are isomorphic if and only
if they have the same multiplicity tuple. -/
theorem nonempty_equiv_iff_multiplicity_eq {m : ℕ} (hm : 1 ≤ m) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (DihedralGroup m) V) (σ : Representation ℂ (DihedralGroup m) W) :
    Nonempty (ρ.Equiv σ) ↔ multiplicity hm ρ = multiplicity hm σ := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨e⟩
    ext i
    have hchar : ρ.character = σ.character := Representation.char_iso e
    have hC : (multiplicity hm ρ i : ℂ) = (multiplicity hm σ i : ℂ) := by
      rw [multiplicity_eq_character_inner hm ρ i, multiplicity_eq_character_inner hm σ i, hchar]
    exact Nat.cast_injective hC
  · intro hmult
    obtain ⟨e₁⟩ := equiv_modelRep hm ρ
    obtain ⟨e₂⟩ := equiv_modelRep hm σ
    rw [hmult] at e₁
    exact ⟨e₁.trans e₂.symm⟩

end CompletenessAndIsotypic

end Papers.arxiv_2103_01517

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06898.ConeCharacterization
public import Papers.arxiv_2102_06898.EfficientEmbedding
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
public import Papers.arxiv_2102_06898.PositiveCone

/-!
# Mixture Preorder Continuity, Independence, and Archimedean Axioms

This module formalizes the axiom implications, equivalences, and counterexamples in McCarthy,
Mikkola, and Thomas (`arXiv:2102.06898v1`, Footnote `\label{n:aumann}`, Section 3.1, and
Appendix A):
1. Aumann continuity (`Au`) from mixture continuity (`MC → Au`), from strong independence plus
   the pair-domination Archimedean axiom (`SI ∧ Ar → Au`), and the lexicographic unit square
   `UnitSquareLex` showing `SI ∧ ¬ Au` and `¬ MC` (Footnote `\label{n:aumann}`).
2. Lemma `\ref{l:WCon}` (i)–(iii) and Remark `\ref{r:MC}`: `WCon → MC`, `MC ∧ Ind ↛ WCon`,
   `WCon ∧ Ind ↔ MC ∧ SI`, and pairwise equivalence of `WCon`, `HM`, and `MC` under `SI`.
3. Equivalence between pair-domination Archimedeanity (`Ar`) and the von Neumann–Morgenstern
   Archimedean axiom (`IsVNMArchimedean`), together with `Ar → SD → CD`.

## Main declarations

* `isMixtureContinuous_imp_isAumannContinuous`,
  `isMixturePreorder_isArchimedeanDom_imp_isAumannContinuous`, `UnitSquareLex`,
  `unitSquareLex_not_isAumannContinuous`, `unitSquareLex_not_isMixtureContinuous`:
  `MC → Au`, `SI ∧ Ar → Au`, and the lexicographic unit square counterexample
  (Footnote `\label{n:aumann}`).
* `isWeaklyContinuous_imp_isMixtureContinuous`,
  `not_isWeaklyContinuous_of_isMixtureContinuous_isIndep`,
  `isWeaklyContinuous_and_isIndep_iff`, `isWeaklyContinuous_imp_isHersteinMilnor`,
  `isHersteinMilnor_imp_isMixtureContinuous`, `isWeaklyContinuous_iff_isHersteinMilnor`,
  `isHersteinMilnor_iff_isMixtureContinuous`:
  Lemma `\ref{l:WCon}` (i)–(iii) and Remark `\ref{r:MC}`.
* `isArchimedeanDom_iff_isVNMArchimedean`, `isArchimedeanDom_imp_hasSingletonDomination`,
  `hasSingletonDomination_imp_hasCountableDomination`: Section 3.1 Archimedean implications.

## Source correspondence

* `main.tex`:
  * Footnote `\label{n:aumann}` (lines 759–776): `MC → Au`, `SI ∧ Ar → Au`, `UnitSquareLex`,
    `unitSquareLex_not_isAumannContinuous`, `unitSquareLex_not_isMixtureContinuous`.
  * Section 3.1 (lines 1104–1138): `Ar ↔ IsVNMArchimedean`, `Ar → SD → CD`.
  * Appendix A (lines 2319–2564): Lemma `\ref{l:WCon}` and Remark `\ref{r:MC}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval Topology

universe u

/-! ### Footnote `\label{n:aumann}`: Aumann Continuity (`Au`) -/

section Aumann

/-- Mixture continuity implies Aumann continuity (`MC → Au`, Footnote `\label{n:aumann}`). -/
theorem isMixtureContinuous_imp_isAumannContinuous
    {M : Type*} [MixtureSpace M] [Preorder M] (hMC : IsMixtureContinuous M) :
    IsAumannContinuous M := by
  rw [isMixtureContinuous_iff] at hMC
  rw [isAumannContinuous_iff]
  intro x y z hlt
  exact not_lt_of_ge (hMC x y z hlt)

end Aumann

section UnitSquareLex

/-- The lexicographically ordered unit square `[0, 1] × [0, 1]` (Footnote `\label{n:aumann}`). -/
@[ext]
structure UnitSquareLex : Type where
  /-- First coordinate in `[0, 1]`. -/
  fst : unitInterval
  /-- Second coordinate in `[0, 1]`. -/
  snd : unitInterval

noncomputable instance instMixtureSpaceUnitSquareLex : MixtureSpace UnitSquareLex :=
  let mI : MixtureSpace unitInterval :=
    MixtureSpace.ofConvex (convex_Icc (0 : ℝ) 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩
  { nonempty := ⟨⟨0, 0⟩⟩
    mix x y α :=
      ⟨@MixtureSpace.mix unitInterval mI x.fst y.fst α,
        @MixtureSpace.mix unitInterval mI x.snd y.snd α⟩
    mix_symm x y α := UnitSquareLex.ext
      (@MixtureSpace.mix_symm unitInterval mI x.fst y.fst α)
      (@MixtureSpace.mix_symm unitInterval mI x.snd y.snd α)
    mix_self x α := UnitSquareLex.ext
      (@MixtureSpace.mix_self unitInterval mI x.fst α)
      (@MixtureSpace.mix_self unitInterval mI x.snd α)
    mix_left_cancel x y z α hα h := UnitSquareLex.ext
      (@MixtureSpace.mix_left_cancel unitInterval mI x.fst y.fst z.fst α hα
        (congrArg UnitSquareLex.fst h))
      (@MixtureSpace.mix_left_cancel unitInterval mI x.snd y.snd z.snd α hα
        (congrArg UnitSquareLex.snd h))
    mix_assoc x y z α β h := UnitSquareLex.ext
      (@MixtureSpace.mix_assoc unitInterval mI x.fst y.fst z.fst α β h)
      (@MixtureSpace.mix_assoc unitInterval mI x.snd y.snd z.snd α β h) }

@[simp]
theorem unitSquareLex_mix_fst (x y : UnitSquareLex) (α : unitInterval) :
    ((MixtureSpace.mix x y α).fst : ℝ) =
      (α : ℝ) * (x.fst : ℝ) + (1 - (α : ℝ)) * (y.fst : ℝ) := by
  have h := MixtureSpace.ofConvex_mix_val (convex_Icc (0 : ℝ) 1)
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ x.fst y.fst α
  rw [smul_eq_mul, smul_eq_mul] at h
  exact h

@[simp]
theorem unitSquareLex_mix_snd (x y : UnitSquareLex) (α : unitInterval) :
    ((MixtureSpace.mix x y α).snd : ℝ) =
      (α : ℝ) * (x.snd : ℝ) + (1 - (α : ℝ)) * (y.snd : ℝ) := by
  have h := MixtureSpace.ofConvex_mix_val (convex_Icc (0 : ℝ) 1)
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ x.snd y.snd α
  rw [smul_eq_mul, smul_eq_mul] at h
  exact h

instance instPreorderUnitSquareLex : Preorder UnitSquareLex where
  le y x := y.fst < x.fst ∨ (y.fst = x.fst ∧ y.snd ≤ x.snd)
  lt y x := y.fst < x.fst ∨ (y.fst = x.fst ∧ y.snd < x.snd)
  le_refl _ := Or.inr ⟨rfl, le_rfl⟩
  le_trans z y x hzy hyx := by
    rcases hzy with hzy1 | ⟨hzy1, hzy2⟩
    · rcases hyx with hyx1 | ⟨hyx1, _⟩
      · exact Or.inl (hzy1.trans hyx1)
      · exact Or.inl (hyx1 ▸ hzy1)
    · rcases hyx with hyx1 | ⟨hyx1, hyx2⟩
      · exact Or.inl (hzy1 ▸ hyx1)
      · exact Or.inr ⟨hzy1.trans hyx1, hzy2.trans hyx2⟩
  lt_iff_le_not_ge y x := by
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · refine ⟨Or.inl h1, ?_⟩
        rintro (h1' | ⟨h1', _⟩)
        · exact lt_asymm h1 h1'
        · exact h1.ne h1'.symm
      · refine ⟨Or.inr ⟨h1, h2.le⟩, ?_⟩
        rintro (h1' | ⟨_, h2'⟩)
        · exact h1'.ne h1.symm
        · exact not_le_of_gt h2 h2'
    · rintro ⟨h1 | ⟨h1, h2⟩, hnot⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, lt_of_le_not_ge h2 fun hxy ↦ hnot (Or.inr ⟨h1.symm, hxy⟩)⟩

@[simp]
theorem unitSquareLex_le_iff (y x : UnitSquareLex) :
    y ≤ x ↔ y.fst < x.fst ∨ (y.fst = x.fst ∧ y.snd ≤ x.snd) :=
  Iff.rfl

@[simp]
theorem unitSquareLex_lt_iff (y x : UnitSquareLex) :
    y < x ↔ y.fst < x.fst ∨ (y.fst = x.fst ∧ y.snd < x.snd) :=
  Iff.rfl

instance instIsMixturePreorderUnitSquareLex : IsMixturePreorder UnitSquareLex where
  mix_le_mix_iff x y z α h0 _ := by
    simp only [unitSquareLex_le_iff]
    have hα0 : (0 : ℝ) < α := h0
    have hfst_lt : (MixtureSpace.mix x z α).fst < (MixtureSpace.mix y z α).fst ↔
        x.fst < y.fst := by
      change ((MixtureSpace.mix x z α).fst : ℝ) < ((MixtureSpace.mix y z α).fst : ℝ) ↔
        (x.fst : ℝ) < (y.fst : ℝ)
      rw [unitSquareLex_mix_fst, unitSquareLex_mix_fst]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hfst_eq : (MixtureSpace.mix x z α).fst = (MixtureSpace.mix y z α).fst ↔
        x.fst = y.fst := by
      rw [Subtype.ext_iff, Subtype.ext_iff, unitSquareLex_mix_fst, unitSquareLex_mix_fst]
      exact ⟨fun h ↦ mul_left_cancel₀ hα0.ne' (by linarith), fun h ↦ by rw [h]⟩
    have hsnd_le : (MixtureSpace.mix x z α).snd ≤ (MixtureSpace.mix y z α).snd ↔
        x.snd ≤ y.snd := by
      change ((MixtureSpace.mix x z α).snd : ℝ) ≤ ((MixtureSpace.mix y z α).snd : ℝ) ↔
        (x.snd : ℝ) ≤ (y.snd : ℝ)
      rw [unitSquareLex_mix_snd, unitSquareLex_mix_snd]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [hfst_lt, hfst_eq, hsnd_le]

/-- The lexicographic unit square violates Aumann's continuity axiom `Au`
(Footnote `\label{n:aumann}`, `main.tex:768`). -/
theorem unitSquareLex_not_isAumannContinuous : ¬ IsAumannContinuous UnitSquareLex := by
  rw [isAumannContinuous_iff]
  intro hAu
  let x : UnitSquareLex := ⟨1, 0⟩
  let y : UnitSquareLex := ⟨0, 0⟩
  let z : UnitSquareLex := ⟨0, 1⟩
  have hyz : y < z := Or.inr ⟨rfl, show (0 : ℝ) < 1 by norm_num⟩
  refine hAu x y z (fun α hα ↦ Or.inl ?_) hyz
  change (z.fst : ℝ) < ((MixtureSpace.mix x y α).fst : ℝ)
  rw [unitSquareLex_mix_fst]
  have hα0 : (0 : ℝ) < α := hα
  change (0 : ℝ) < (α : ℝ) * 1 + (1 - (α : ℝ)) * 0
  linarith

/-- The lexicographic unit square also violates mixture continuity `MC`
(since `MC → Au`, Footnote `\label{n:aumann}`). -/
theorem unitSquareLex_not_isMixtureContinuous : ¬ IsMixtureContinuous UnitSquareLex :=
  fun hMC ↦ unitSquareLex_not_isAumannContinuous (isMixtureContinuous_imp_isAumannContinuous hMC)

end UnitSquareLex

/-! ### Appendix A: Weak Continuity, Herstein–Milnor, Mixture Continuity, and Independence -/

section AppendixA

/-- Lemma `\ref{l:WCon}` (i): weak continuity implies mixture continuity (`WCon → MC`). -/
theorem isWeaklyContinuous_imp_isMixtureContinuous
    {M : Type*} [MixtureSpace M] [Preorder M] (hW : IsWeaklyContinuous M) :
    IsMixtureContinuous M := by
  rw [isWeaklyContinuous_iff] at hW
  rw [isMixtureContinuous_iff]
  intro x y z hlt
  let S : Set unitInterval :=
    {α : unitInterval | MixtureSpace.mix z z α ≤ MixtureSpace.mix x y α}
  have hclosed : IsClosed S := hW x y z z
  let u : ℕ → unitInterval := fun n ↦
    ⟨1 / ((n : ℝ) + 1), by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hu_mem : ∀ n : ℕ, u n ∈ S := by
    intro n
    change MixtureSpace.mix z z (u n) ≤ MixtureSpace.mix x y (u n)
    rw [MixtureSpace.mix_self]
    have hpos : 0 < u n := by
      change (0 : ℝ) < 1 / ((n : ℝ) + 1)
      positivity
    exact le_of_lt (hlt (u n) hpos)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 (0 : unitInterval)) := by
    rw [tendsto_subtype_rng]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h0_mem : (0 : unitInterval) ∈ S :=
    hclosed.mem_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
  change MixtureSpace.mix z z 0 ≤ MixtureSpace.mix x y 0 at h0_mem
  simpa using h0_mem

private def UnitIntervalKlee : Type u := ULift.{u} unitInterval

private def toUnit (x : UnitIntervalKlee.{u}) : unitInterval := x.down

private def ofUnit (x : unitInterval) : UnitIntervalKlee.{u} := ⟨x⟩

@[instance_reducible]
private noncomputable def unitIntervalMixture : MixtureSpace UnitIntervalKlee.{u} :=
  let mI : MixtureSpace unitInterval :=
    MixtureSpace.ofConvex (convex_Icc (0 : ℝ) 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩
  { nonempty := ⟨ofUnit.{u} 0⟩
    mix x y α := ofUnit.{u} (@MixtureSpace.mix unitInterval mI (toUnit.{u} x) (toUnit.{u} y) α)
    mix_symm x y α := congrArg ofUnit.{u}
      (@MixtureSpace.mix_symm unitInterval mI (toUnit.{u} x) (toUnit.{u} y) α)
    mix_self x α := congrArg ofUnit.{u}
      (@MixtureSpace.mix_self unitInterval mI (toUnit.{u} x) α)
    mix_left_cancel x y z α hα h := by
      have hxy : toUnit.{u} x = toUnit.{u} y :=
        @MixtureSpace.mix_left_cancel unitInterval mI
          (toUnit.{u} x) (toUnit.{u} y) (toUnit.{u} z) α hα (congrArg toUnit.{u} h)
      cases x
      cases y
      congr 1
    mix_assoc x y z α β h := congrArg ofUnit.{u}
      (@MixtureSpace.mix_assoc unitInterval mI
        (toUnit.{u} x) (toUnit.{u} y) (toUnit.{u} z) α β h) }

private theorem unitIntervalMixture_mix_val (x y : UnitIntervalKlee.{u}) (α : unitInterval) :
    ((toUnit.{u} (@MixtureSpace.mix UnitIntervalKlee.{u} unitIntervalMixture.{u} x y α) :
      unitInterval) : ℝ) =
      (α : ℝ) * ((toUnit.{u} x : unitInterval) : ℝ) +
        (1 - (α : ℝ)) * ((toUnit.{u} y : unitInterval) : ℝ) := by
  have h := MixtureSpace.ofConvex_mix_val (convex_Icc (0 : ℝ) 1)
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ (toUnit.{u} x) (toUnit.{u} y) α
  rw [smul_eq_mul, smul_eq_mul] at h
  exact h

@[instance_reducible]
private def kleeWConPreorder : Preorder UnitIntervalKlee.{u} where
  le y x := toUnit.{u} x = 1 ∨ toUnit.{u} y < 1
  lt y x := (toUnit.{u} x = 1 ∨ toUnit.{u} y < 1) ∧ ¬(toUnit.{u} y = 1 ∨ toUnit.{u} x < 1)
  le_refl x := by
    rcases eq_or_lt_of_le (toUnit.{u} x).2.2 with h1 | hlt
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr hlt
  le_trans z y x hzy hyx := by
    rcases hyx with hx | hy
    · exact Or.inl hx
    · rcases hzy with hy' | hz
      · exact False.elim (lt_irrefl (1 : unitInterval) (hy' ▸ hy))
      · exact Or.inr hz
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Lemma `\ref{l:WCon}` (ii): `MC` and `Ind` together do not imply `WCon` (nor `SI` or `HM`). -/
theorem not_isWeaklyContinuous_of_isMixtureContinuous_isIndep :
    ∃ (M : Type u) (_ : MixtureSpace M) (_ : Preorder M),
      IsMixtureContinuous M ∧ IsIndep M ∧ ¬ IsWeaklyContinuous M := by
  let _ : MixtureSpace UnitIntervalKlee.{u} := unitIntervalMixture.{u}
  let _ : Preorder UnitIntervalKlee.{u} := kleeWConPreorder.{u}
  refine ⟨UnitIntervalKlee.{u}, unitIntervalMixture.{u}, kleeWConPreorder.{u}, ?_, ?_, ?_⟩
  · rw [isMixtureContinuous_iff]
    intro x y z hlt
    have h1 := hlt 1 zero_lt_one
    rcases h1 with ⟨_, hnot⟩
    change ¬(toUnit.{u} z = 1 ∨ toUnit.{u} (MixtureSpace.mix x y 1) < 1) at hnot
    push Not at hnot
    have hz_lt : toUnit.{u} z < 1 :=
      lt_of_le_of_ne (show (toUnit.{u} z : unitInterval) ≤ 1 from (toUnit.{u} z).2.2) hnot.1
    exact Or.inr hz_lt
  · rw [isIndep_iff]
    intro x y z α hα0 hα1 hxy
    change toUnit.{u} (MixtureSpace.mix y z α) = 1 ∨ toUnit.{u} (MixtureSpace.mix x z α) < 1
    by_cases hyz : toUnit.{u} y = 1 ∧ toUnit.{u} z = 1
    · rcases hyz with ⟨hy1, hz1⟩
      have hmix1 : toUnit.{u} (MixtureSpace.mix y z α) = 1 := by
        apply Subtype.ext
        rw [unitIntervalMixture_mix_val, hy1, hz1]
        simp
      exact Or.inl hmix1
    · have hmix_lt : toUnit.{u} (MixtureSpace.mix x z α) < 1 := by
        change ((toUnit.{u} (MixtureSpace.mix x z α) : unitInterval) : ℝ) < 1
        rw [unitIntervalMixture_mix_val]
        have hα0' : (0 : ℝ) < α := hα0
        have h1α : (0 : ℝ) < 1 - (α : ℝ) := sub_pos.mpr hα1
        by_cases hz1 : toUnit.{u} z = 1
        · have hy1 : toUnit.{u} y ≠ 1 := fun h ↦ hyz ⟨h, hz1⟩
          have hx_lt : ((toUnit.{u} x : unitInterval) : ℝ) < 1 := by
            rcases hxy with hy1' | hx
            · exact False.elim (hy1 hy1')
            · exact hx
          nlinarith [show ((toUnit.{u} z : unitInterval) : ℝ) ≤ 1 from (toUnit.{u} z).2.2]
        · have hz_lt : ((toUnit.{u} z : unitInterval) : ℝ) < 1 :=
            lt_of_le_of_ne (toUnit.{u} z).2.2 (fun h ↦ hz1 (Subtype.ext h))
          nlinarith [show ((toUnit.{u} x : unitInterval) : ℝ) ≤ 1 from (toUnit.{u} x).2.2]
      exact Or.inr hmix_lt
  · rw [isWeaklyContinuous_iff]
    push Not
    refine ⟨ofUnit.{u} 0, ofUnit.{u} 0, ofUnit.{u} 0, ofUnit.{u} 1, ?_⟩
    intro hclosed
    let S : Set unitInterval :=
      {α : unitInterval |
        @LE.le UnitIntervalKlee.{u} kleeWConPreorder.{u}.toLE
          (MixtureSpace.mix (ofUnit.{u} 0) (ofUnit.{u} 1) α)
          (MixtureSpace.mix (ofUnit.{u} 0) (ofUnit.{u} 0) α)}
    let u : ℕ → unitInterval := fun n ↦
      ⟨1 / ((n : ℝ) + 1), by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have hu_mem : ∀ n : ℕ, u n ∈ S := by
      intro n
      change toUnit.{u} (MixtureSpace.mix (ofUnit.{u} 0) (ofUnit.{u} 0) (u n)) = 1 ∨
        toUnit.{u} (MixtureSpace.mix (ofUnit.{u} 0) (ofUnit.{u} 1) (u n)) < 1
      right
      change ((toUnit.{u} (MixtureSpace.mix (ofUnit.{u} 0) (ofUnit.{u} 1) (u n)) :
        unitInterval) : ℝ) < 1
      rw [unitIntervalMixture_mix_val]
      have h0v : ((toUnit.{u} (ofUnit.{u} 0) : unitInterval) : ℝ) = 0 := rfl
      have h1v : ((toUnit.{u} (ofUnit.{u} 1) : unitInterval) : ℝ) = 1 := rfl
      rw [h0v, h1v]
      have hpos : (0 : ℝ) < ((u n : unitInterval) : ℝ) := by
        change (0 : ℝ) < 1 / ((n : ℝ) + 1)
        positivity
      linarith
    have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 (0 : unitInterval)) := by
      rw [tendsto_subtype_rng]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have h0_mem : (0 : unitInterval) ∈ S :=
      hclosed.mem_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
    change toUnit.{u} (MixtureSpace.mix (ofUnit.{u} 0) (ofUnit.{u} 0) 0) = 1 ∨
      toUnit.{u} (MixtureSpace.mix (ofUnit.{u} 0) (ofUnit.{u} 1) 0) < 1 at h0_mem
    rw [MixtureSpace.mix_self, MixtureSpace.mix_zero] at h0_mem
    rcases h0_mem with h01 | hlt
    · exact zero_ne_one (congrArg Subtype.val h01)
    · exact lt_irrefl (1 : unitInterval) hlt

private theorem midpoint_climb_step {M : Type*} [MixtureSpace M] [Preorder M]
    (hInd : IsIndep M) {x y z : M} {α : unitInterval} (hα0 : 0 < α) (hα1 : α < 1)
    (hle : MixtureSpace.mix x z α ≤ MixtureSpace.mix y z α) :
    ∃ γ : unitInterval, α < γ ∧ γ < 1 ∧
      MixtureSpace.mix x z γ ≤ MixtureSpace.mix y z γ := by
  have h1α_pos : (0 : ℝ) < 1 + (α : ℝ) := by linarith [α.2.1]
  have hα_lt_1α : (α : ℝ) < 1 + (α : ℝ) := by linarith
  have h2α_lt : 2 * (α : ℝ) < 1 + (α : ℝ) := by linarith [show (α : ℝ) < 1 from hα1]
  let δ : unitInterval := ⟨(α : ℝ) / (1 + (α : ℝ)),
    ⟨div_nonneg α.2.1 h1α_pos.le, (div_le_one h1α_pos).mpr hα_lt_1α.le⟩⟩
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let γ : unitInterval := ⟨2 * (α : ℝ) / (1 + (α : ℝ)),
    ⟨div_nonneg (by linarith [α.2.1]) h1α_pos.le, (div_le_one h1α_pos).mpr h2α_lt.le⟩⟩
  have hδ0 : 0 < δ := div_pos hα0 h1α_pos
  have hδ1 : δ < 1 := (div_lt_one h1α_pos).mpr hα_lt_1α
  have hsymδ0 : 0 < unitInterval.symm δ := sub_pos.mpr hδ1
  have hsymδ1 : unitInterval.symm δ < 1 := sub_lt_self (1 : ℝ) hδ0
  have hγ_eq : (γ : ℝ) = (δ : ℝ) + (1 - (δ : ℝ)) * (α : ℝ) := by
    change 2 * (α : ℝ) / (1 + (α : ℝ)) =
      (α : ℝ) / (1 + (α : ℝ)) + (1 - (α : ℝ) / (1 + (α : ℝ))) * (α : ℝ)
    field_simp [h1α_pos.ne']; ring
  have hγ_eq2 : (γ : ℝ) = (δ : ℝ) + (α : ℝ) - (δ : ℝ) * (α : ℝ) := by linarith
  have hhalf_eq : (half : ℝ) * (γ : ℝ) = (δ : ℝ) := by
    change (1 / 2 : ℝ) * (2 * (α : ℝ) / (1 + (α : ℝ))) = (α : ℝ) / (1 + (α : ℝ))
    field_simp [h1α_pos.ne']
  have hsub : (⟨(δ : ℝ) + (1 - (δ : ℝ)) * (α : ℝ),
      add_nonneg δ.2.1 (mul_nonneg (sub_nonneg.mpr δ.2.2) α.2.1),
      by nlinarith [δ.2.1, δ.2.2, α.2.1, α.2.2]⟩ : unitInterval) = γ := Subtype.ext hγ_eq.symm
  have hx_mix : MixtureSpace.mix x z γ = MixtureSpace.mix x (MixtureSpace.mix x z α) δ := by
    rw [MixtureSpace.mix_mix_right, hsub]
  have hy_mix : MixtureSpace.mix y z γ = MixtureSpace.mix y (MixtureSpace.mix y z α) δ := by
    rw [MixtureSpace.mix_mix_right, hsub]
  have hsym_half : unitInterval.symm half = half := by ext; norm_num [half]
  have hxy_mid : MixtureSpace.mix x (MixtureSpace.mix y z α) δ =
      MixtureSpace.mix (MixtureSpace.mix y x half) z γ := by
    rw [MixtureSpace.mix_assoc' x y z hγ_eq2 hhalf_eq, MixtureSpace.mix_symm x y half, hsym_half]
  have hyx_mid : MixtureSpace.mix y (MixtureSpace.mix x z α) δ =
      MixtureSpace.mix (MixtureSpace.mix y x half) z γ :=
    MixtureSpace.mix_assoc' y x z hγ_eq2 hhalf_eq
  have hstep1 : MixtureSpace.mix x (MixtureSpace.mix x z α) δ ≤
      MixtureSpace.mix x (MixtureSpace.mix y z α) δ := by
    rw [MixtureSpace.mix_symm x (MixtureSpace.mix x z α) δ,
      MixtureSpace.mix_symm x (MixtureSpace.mix y z α) δ]
    exact hInd _ _ x (unitInterval.symm δ) hsymδ0 hsymδ1 hle
  have hstep2 : MixtureSpace.mix y (MixtureSpace.mix x z α) δ ≤
      MixtureSpace.mix y (MixtureSpace.mix y z α) δ := by
    rw [MixtureSpace.mix_symm y (MixtureSpace.mix x z α) δ,
      MixtureSpace.mix_symm y (MixtureSpace.mix y z α) δ]
    exact hInd _ _ y (unitInterval.symm δ) hsymδ0 hsymδ1 hle
  refine ⟨γ, ?_, (div_lt_one h1α_pos).mpr h2α_lt, ?_⟩
  · change (α : ℝ) < 2 * (α : ℝ) / (1 + (α : ℝ))
    rw [lt_div_iff₀ h1α_pos]
    nlinarith [show (α : ℝ) < 1 from hα1, show (0 : ℝ) < α from hα0]
  · calc MixtureSpace.mix x z γ
        = MixtureSpace.mix x (MixtureSpace.mix x z α) δ := hx_mix
      _ ≤ MixtureSpace.mix x (MixtureSpace.mix y z α) δ := hstep1
      _ = MixtureSpace.mix (MixtureSpace.mix y x half) z γ := hxy_mid
      _ = MixtureSpace.mix y (MixtureSpace.mix x z α) δ := hyx_mid.symm
      _ ≤ MixtureSpace.mix y (MixtureSpace.mix y z α) δ := hstep2
      _ = MixtureSpace.mix y z γ := hy_mix.symm

/-- Lemma `\ref{l:WCon}` (iii): `WCon ∧ Ind ↔ MC ∧ SI`. -/
theorem isWeaklyContinuous_and_isIndep_iff
    {M : Type*} [MixtureSpace M] [Preorder M] :
    (IsWeaklyContinuous M ∧ IsIndep M) ↔ (IsMixtureContinuous M ∧ IsMixturePreorder M) := by
  constructor
  · rintro ⟨hW, hInd⟩
    refine ⟨isWeaklyContinuous_imp_isMixtureContinuous hW,
      ⟨fun x y z α h0 h1 ↦ ⟨hInd x y z α h0 h1, ?_⟩⟩⟩
    intro hmix
    by_contra hxy
    let S : Set unitInterval :=
      {β : unitInterval | MixtureSpace.mix x z β ≤ MixtureSpace.mix y z β}
    have hS_closed : IsClosed S := hW y z x z
    let T : Set ℝ := Subtype.val '' S
    have hT_closed : IsClosed T :=
      (isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedEmbedding_subtypeVal
        |>.isClosed_iff_image_isClosed.mp hS_closed
    have hT_ne : T.Nonempty := ⟨(α : ℝ), α, hmix, rfl⟩
    have hT_bdd : BddAbove T := ⟨1, fun r ⟨β, _, hβ⟩ ↦ hβ ▸ β.2.2⟩
    rcases hT_closed.csSup_mem hT_ne hT_bdd with ⟨α₀, hα₀_mem, hα₀_eq⟩
    have hα₀0 : 0 < α₀ :=
      lt_of_lt_of_le h0 (show (α : ℝ) ≤ α₀ from hα₀_eq ▸ le_csSup hT_bdd ⟨α, hmix, rfl⟩)
    have hα₀1 : α₀ < 1 := by
      refine lt_of_le_of_ne α₀.2.2 fun h1eq ↦ ?_
      rw [h1eq] at hα₀_mem
      change MixtureSpace.mix x z 1 ≤ MixtureSpace.mix y z 1 at hα₀_mem
      simp only [MixtureSpace.mix_one] at hα₀_mem
      exact hxy hα₀_mem
    obtain ⟨γ, hαγ, _, hγ_mem⟩ := midpoint_climb_step hInd hα₀0 hα₀1 hα₀_mem
    have hγ_le : (γ : ℝ) ≤ sSup T := le_csSup hT_bdd ⟨γ, hγ_mem, rfl⟩
    rw [← hα₀_eq] at hγ_le
    exact (not_lt_of_ge hγ_le) hαγ
  · rintro ⟨hMC, hSI⟩
    refine ⟨?_, isMixturePreorder_imp_isIndep⟩
    let e := EfficientEmbedding.canonicalEfficientEmbedding M
    have halg : IsAlgebraicallyClosed
        (positiveCone e : Set (EfficientEmbedding.EfficientVectorSpace M)) :=
      (isMixtureContinuous_iff_isAlgebraicallyClosed e).mp hMC
    rw [isWeaklyContinuous_iff]
    intro x y z w
    let V := EfficientEmbedding.EfficientVectorSpace M
    let v : V := e y - e w
    let u : V := e x - e z
    let C : Set V := (positiveCone e : Set V)
    let f : ℝ → V := fun t ↦ (1 - t) • v + t • u
    let J : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' C
    have hpre : {α : unitInterval | MixtureSpace.mix z w α ≤ MixtureSpace.mix x y α} =
        Subtype.val ⁻¹' J := by
      ext α
      change MixtureSpace.mix z w α ≤ MixtureSpace.mix x y α ↔ (α : ℝ) ∈ J
      rw [le_iff_sub_mem_positiveCone e, e.map_mix x y α, e.map_mix z w α]
      have hdiff : ((α : ℝ) • e x + (1 - (α : ℝ)) • e y) -
          ((α : ℝ) • e z + (1 - (α : ℝ)) • e w) = f (α : ℝ) := by
        change _ = (1 - (α : ℝ)) • (e y - e w) + (α : ℝ) • (e x - e z)
        simp only [smul_sub]; abel
      rw [hdiff]
      exact ⟨fun h ↦ ⟨α.2, h⟩, fun h ↦ h.2⟩
    rw [hpre]
    refine IsClosed.preimage continuous_subtype_val ?_
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro t ht
    by_cases htI : t ∈ Set.Icc (0 : ℝ) 1
    · have hft : f t ∉ C := fun h ↦ ht ⟨htI, h⟩
      by_cases hJne : J.Nonempty
      · rcases hJne with ⟨t₁, ht₁I, ht₁C⟩
        have ht_ne : t₁ ≠ t := fun heq ↦ hft (heq ▸ ht₁C)
        have hnot_seg : ¬ (∀ β : ℝ, 0 < β → β ≤ 1 → (1 - β) • f t + β • f t₁ ∈ C) :=
          fun hseg ↦ hft (halg (f t) (f t₁) hseg)
        push Not at hnot_seg
        rcases hnot_seg with ⟨β, hβ0, hβ1, hsC⟩
        let s : ℝ := (1 - β) * t + β * t₁
        have hfs : f s = (1 - β) • f t + β • f t₁ := by
          simp only [f, s, smul_add, smul_smul]
          have h1 : 1 - ((1 - β) * t + β * t₁) = (1 - β) * (1 - t) + β * (1 - t₁) := by ring
          rw [h1, add_smul, add_smul]; abel
        have hs_notJ : s ∉ J := fun hsJ ↦ hsC (hfs ▸ hsJ.2)
        have hst_eq : s - t = β * (t₁ - t) := by
          change (1 - β) * t + β * t₁ - t = β * (t₁ - t); ring
        have ht₁s_eq : t₁ - s = (1 - β) * (t₁ - t) := by
          change t₁ - ((1 - β) * t + β * t₁) = (1 - β) * (t₁ - t); ring
        have hst_pos : 0 < |s - t| := by
          rw [hst_eq, abs_mul, abs_of_pos hβ0]
          exact mul_pos hβ0 (abs_pos.mpr (sub_ne_zero.mpr ht_ne))
        refine ⟨|s - t|, hst_pos, fun t₀ ht₀_ball ht₀J ↦ hs_notJ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at ht₀_ball
        have hconvJ : Convex ℝ J := by
          refine (convex_Icc (0 : ℝ) 1).inter ?_
          intro a ha b hb p q hp hq hpq
          change f (p * a + q * b) ∈ C
          have hf_aff : f (p * a + q * b) = p • f a + q • f b := by
            simp only [f, smul_add, smul_smul]
            have h1 : 1 - (p * a + q * b) = p * (1 - a) + q * (1 - b) := by
              calc 1 - (p * a + q * b) = (p + q) - (p * a + q * b) := by rw [hpq]
                _ = p * (1 - a) + q * (1 - b) := by ring
            rw [h1, add_smul, add_smul]; abel
          rw [hf_aff]
          exact (positiveCone e).convex ha hb hp hq hpq
        have hs_seg : s ∈ segment ℝ t₀ t₁ := by
          rw [segment_eq_image']
          have hne01 : t₁ - t₀ ≠ 0 := by
            intro heq
            have ht01 : t₀ = t₁ := (sub_eq_zero.mp heq).symm
            subst ht01
            rw [hst_eq, abs_mul, abs_of_pos hβ0] at ht₀_ball
            have hle1 : β * |t₀ - t| ≤ 1 * |t₀ - t| :=
              mul_le_mul_of_nonneg_right hβ1 (abs_nonneg _)
            linarith
          have hθ_mem : (s - t₀) / (t₁ - t₀) ∈ Set.Icc (0 : ℝ) 1 := by
            rcases lt_or_gt_of_ne ht_ne with hlt | hgt
            · have hs_lt : s < t := by nlinarith
              have ht₁_le_s : t₁ ≤ s := by nlinarith
              have habs_st : |s - t| = t - s := by
                rw [abs_of_neg (sub_neg.mpr hs_lt)]; ring
              have hs_lt_t₀ : s < t₀ := by
                have h1 := (abs_lt.mp (habs_st ▸ ht₀_ball)).1; linarith
              have ht₁_lt_t₀ : t₁ < t₀ := lt_of_le_of_lt ht₁_le_s hs_lt_t₀
              exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hs_lt_t₀.le)
                (sub_neg.mpr ht₁_lt_t₀).le,
                (div_le_one_of_neg (sub_neg.mpr ht₁_lt_t₀)).mpr (by linarith)⟩
            · have hs_gt : t < s := by nlinarith
              have hs_le_t₁ : s ≤ t₁ := by nlinarith
              have habs_st : |s - t| = s - t := abs_of_pos (sub_pos.mpr hs_gt)
              have ht₀_lt_s : t₀ < s := by
                have h2 := (abs_lt.mp (habs_st ▸ ht₀_ball)).2; linarith
              have ht₀_lt_t₁ : t₀ < t₁ := lt_of_lt_of_le ht₀_lt_s hs_le_t₁
              exact ⟨div_nonneg (sub_nonneg.mpr ht₀_lt_s.le) (sub_pos.mpr ht₀_lt_t₁).le,
                (div_le_one (sub_pos.mpr ht₀_lt_t₁)).mpr (by linarith)⟩
          refine ⟨(s - t₀) / (t₁ - t₀), hθ_mem, ?_⟩
          simp only [smul_eq_mul]; field_simp [hne01]; ring
        exact hconvJ.segment_subset ht₀J ⟨ht₁I, ht₁C⟩ hs_seg
      · rw [Set.not_nonempty_iff_eq_empty] at hJne
        exact ⟨1, one_pos, fun t₀ _ ht₀J ↦ by rw [hJne] at ht₀J; exact ht₀J⟩
    · obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl t htI
      exact ⟨ε, hε0, fun t₀ ht₀_ball ht₀J ↦ hball ht₀_ball ht₀J.1⟩

/-- Remark `\ref{r:MC}` (part 1): weak continuity implies Herstein–Milnor continuity
(`WCon → HM`). -/
theorem isWeaklyContinuous_imp_isHersteinMilnor
    {M : Type*} [MixtureSpace M] [Preorder M] (hW : IsWeaklyContinuous M) :
    IsHersteinMilnor M := by
  rw [isWeaklyContinuous_iff] at hW
  rw [isHersteinMilnor_iff]
  intro x y z
  refine ⟨?_, ?_⟩
  · simpa only [MixtureSpace.mix_self] using hW x y z z
  · simpa only [MixtureSpace.mix_self] using hW z z x y

/-- Remark `\ref{r:MC}` (part 2): Herstein–Milnor continuity implies mixture continuity
(`HM → MC`). -/
theorem isHersteinMilnor_imp_isMixtureContinuous
    {M : Type*} [MixtureSpace M] [Preorder M] (hHM : IsHersteinMilnor M) :
    IsMixtureContinuous M := by
  rw [isHersteinMilnor_iff] at hHM
  rw [isMixtureContinuous_iff]
  intro x y z hlt
  have hclosed := (hHM x y z).1
  let u : ℕ → unitInterval := fun n ↦
    ⟨1 / ((n : ℝ) + 1), by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hu_mem : ∀ n : ℕ, u n ∈ {α : unitInterval | z ≤ MixtureSpace.mix x y α} := by
    intro n
    have hpos : 0 < u n := by
      change (0 : ℝ) < 1 / ((n : ℝ) + 1)
      positivity
    exact le_of_lt (hlt (u n) hpos)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 (0 : unitInterval)) := by
    rw [tendsto_subtype_rng]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h0_mem := hclosed.mem_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
  simpa using h0_mem

/-- Remark `\ref{r:MC}` (part 3): for a mixture preorder (`SI`), `WCon` and `HM` are
equivalent. -/
theorem isWeaklyContinuous_iff_isHersteinMilnor
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M] :
    IsWeaklyContinuous M ↔ IsHersteinMilnor M := by
  constructor
  · exact isWeaklyContinuous_imp_isHersteinMilnor
  · intro hHM
    exact (isWeaklyContinuous_and_isIndep_iff.mpr
      ⟨isHersteinMilnor_imp_isMixtureContinuous hHM, inferInstance⟩).1

/-- Remark `\ref{r:MC}` (part 4): for a mixture preorder (`SI`), `HM` and `MC` are equivalent. -/
theorem isHersteinMilnor_iff_isMixtureContinuous
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M] :
    IsHersteinMilnor M ↔ IsMixtureContinuous M :=
  ⟨isHersteinMilnor_imp_isMixtureContinuous, fun hMC ↦
    isWeaklyContinuous_imp_isHersteinMilnor
      ((isWeaklyContinuous_and_isIndep_iff.mpr ⟨hMC, inferInstance⟩).1)⟩

end AppendixA

/-! ### Section 3.1: Archimedean Axiom (`Ar ↔ IsVNMArchimedean`) and `Ar → SD → CD` -/

section ArchimedeanAxioms

/-- For mixture preorders (`SI`), the pair-domination Archimedean axiom `Ar` is equivalent to the
von Neumann–Morgenstern Archimedean axiom (`IsVNMArchimedean`). -/
theorem isArchimedeanDom_iff_isVNMArchimedean
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M] :
    IsArchimedeanDom M ↔ IsVNMArchimedean M := by
  rw [isArchimedeanDom_iff, isVNMArchimedean_iff]
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf0 : 0 < half := by change (0 : ℝ) < 1 / 2; norm_num
  have hhalf1 : half < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  constructor
  · intro hAr x y z hyx hzy
    constructor
    · rcases hAr (x, y) hyx (y, z) (le_of_lt hzy) with ⟨α, hα0, hα1, hle⟩
      change MixtureSpace.mix y y α ≤ MixtureSpace.mix x z α at hle
      rw [MixtureSpace.mix_self] at hle
      let α' : unitInterval := ⟨(1 + (α : ℝ)) / 2, by linarith [α.2.1], by linarith [α.2.2]⟩
      refine ⟨α', by change (0 : ℝ) < (1 + (α : ℝ)) / 2; linarith [α.2.1],
        by change (1 + (α : ℝ)) / 2 < 1; linarith [show (α : ℝ) < 1 from hα1], ?_⟩
      have hmix_eq :
          MixtureSpace.mix x z α' = MixtureSpace.mix x (MixtureSpace.mix x z α) half := by
        rw [MixtureSpace.mix_mix_right]
        congr 1
        apply Subtype.ext
        change (1 + (α : ℝ)) / 2 = (1 / 2 : ℝ) + (1 - (1 / 2 : ℝ)) * (α : ℝ)
        ring
      rw [hmix_eq]
      have hlt1 : y < MixtureSpace.mix x y half := by
        nth_rw 1 [← MixtureSpace.mix_self y half]
        exact (mix_lt_mix_iff_left y x y hhalf0 hhalf1).mp hyx
      have hle2 : MixtureSpace.mix x y half ≤ MixtureSpace.mix x (MixtureSpace.mix x z α) half :=
        (mix_le_mix_iff_right y (MixtureSpace.mix x z α) x hhalf0 hhalf1).mp hle
      exact lt_of_lt_of_le hlt1 hle2
    · rcases hAr (y, z) hzy (x, y) (le_of_lt hyx) with ⟨β, hβ0, hβ1, hle⟩
      change MixtureSpace.mix z x β ≤ MixtureSpace.mix y y β at hle
      rw [MixtureSpace.mix_self, MixtureSpace.mix_symm z x β] at hle
      let δ := unitInterval.symm β
      have hδ0 : 0 < δ := sub_pos.mpr hβ1
      have hδ1 : δ < 1 := sub_lt_self (1 : ℝ) hβ0
      let β' : unitInterval := ⟨(δ : ℝ) / 2, by linarith [δ.2.1], by linarith [δ.2.2]⟩
      refine ⟨β', by change (0 : ℝ) < (δ : ℝ) / 2; linarith [show (0 : ℝ) < δ from hδ0],
        by change (δ : ℝ) / 2 < 1; linarith [show (δ : ℝ) < 1 from hδ1], ?_⟩
      have hmix_eq :
          MixtureSpace.mix x z β' = MixtureSpace.mix (MixtureSpace.mix x z δ) z half := by
        rw [MixtureSpace.mix_mix_left]
        congr 1
        apply Subtype.ext
        change (δ : ℝ) / 2 = (δ : ℝ) * (1 / 2 : ℝ)
        ring
      rw [hmix_eq]
      have hle1 : MixtureSpace.mix (MixtureSpace.mix x z δ) z half ≤ MixtureSpace.mix y z half :=
        (IsMixturePreorder.mix_le_mix_iff
          (MixtureSpace.mix x z δ) y z half hhalf0 hhalf1).mp hle
      have hlt2 : MixtureSpace.mix y z half < y := by
        nth_rw 2 [← MixtureSpace.mix_self y half]
        exact (mix_lt_mix_iff_right z y y hhalf0 hhalf1).mp hzy
      exact lt_of_le_of_lt hle1 hlt2
  · intro hVNM p hp q hq
    rcases p with ⟨x, y⟩
    rcases q with ⟨s, t⟩
    change y < x at hp
    change t ≤ s at hq
    by_cases hst : s ≤ t
    · refine ⟨half, hhalf0, hhalf1, ?_⟩
      change MixtureSpace.mix y s half ≤ MixtureSpace.mix x t half
      have h1 : MixtureSpace.mix y s half ≤ MixtureSpace.mix y t half :=
        (mix_le_mix_iff_right s t y hhalf0 hhalf1).mp hst
      have h2 : MixtureSpace.mix y t half < MixtureSpace.mix x t half :=
        (mix_lt_mix_iff_left y x t hhalf0 hhalf1).mp hp
      exact h1.trans (le_of_lt h2)
    · have hts : t < s := lt_of_le_not_ge hq hst
      let x' := MixtureSpace.mix x s half
      let y' := MixtureSpace.mix y s half
      let z' := MixtureSpace.mix y t half
      have hyx' : y' < x' := (mix_lt_mix_iff_left y x s hhalf0 hhalf1).mp hp
      have hzy' : z' < y' := (mix_lt_mix_iff_right t s y hhalf0 hhalf1).mp hts
      rcases (hVNM x' y' z' hyx' hzy').1 with ⟨α, hα0, hα1, hy'mix⟩
      refine ⟨α, hα0, hα1, ?_⟩
      change MixtureSpace.mix y s α ≤ MixtureSpace.mix x t α
      let e := EfficientEmbedding.canonicalEfficientEmbedding M
      rw [le_iff_sub_mem_positiveCone e]
      have hy'_cone : e (MixtureSpace.mix x' z' α) - e y' ∈ positiveCone e :=
        (le_iff_sub_mem_positiveCone e _ _).mp (le_of_lt hy'mix)
      have hscale : e (MixtureSpace.mix x t α) - e (MixtureSpace.mix y s α) =
          (2 : ℝ) • (e (MixtureSpace.mix x' z' α) - e y') := by
        rw [e.map_mix x t α, e.map_mix y s α, e.map_mix x' z' α]
        simp only [x', y', z', e.map_mix]
        have hh : ((half : unitInterval) : ℝ) = 1 / 2 := rfl
        have h1h : 1 - ((half : unitInterval) : ℝ) = 1 / 2 := by rw [hh]; norm_num
        rw [hh, h1h]
        simp only [sub_smul, smul_add, smul_sub, smul_smul, one_smul]
        have ha1 : (2 : ℝ) * ((α : ℝ) * (1 / 2)) = α := by ring
        have ha2 : (2 : ℝ) * ((1 - (α : ℝ)) * (1 / 2)) = 1 - α := by ring
        have ha3 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [ha1, ha2, ha3, one_smul, one_smul]
        module
      rw [hscale]
      exact (positiveCone e).smul_mem (by norm_num) hy'_cone

/-- Strong independence together with the Archimedean axiom implies Aumann continuity
(`SI ∧ Ar → Au`, Footnote `\label{n:aumann}`). -/
theorem isMixturePreorder_isArchimedeanDom_imp_isAumannContinuous
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]
    (hAr : IsArchimedeanDom M) :
    IsAumannContinuous M := by
  have hVNM : IsVNMArchimedean M := isArchimedeanDom_iff_isVNMArchimedean.mp hAr
  rw [isVNMArchimedean_iff] at hVNM
  rw [isAumannContinuous_iff]
  intro x y z hlt hyz
  have hzx : z < x := by simpa using hlt 1 zero_lt_one
  rcases (hVNM x z y hzx hyz).2 with ⟨β, hβ0, _, hlt_z⟩
  exact (lt_asymm hlt_z) (hlt β hβ0)

/-- `Ar → SD`: for a mixture preorder, `IsArchimedeanDom` implies `HasSingletonDomination`. -/
theorem isArchimedeanDom_imp_hasSingletonDomination
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]
    (hAr : IsArchimedeanDom M) :
    HasSingletonDomination M := by
  rw [isArchimedeanDom_iff] at hAr
  rw [hasSingletonDomination_iff]
  by_cases hne : (StrictPreorderGraph M).Nonempty
  · rcases hne with ⟨p, hp⟩
    exact ⟨p, strictPreorderGraph_subset_preorderGraph hp, hAr p hp⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨x₀⟩ := MixtureSpace.nonempty (M := M)
    refine ⟨(x₀, x₀), le_rfl, fun q hq ↦ ?_⟩
    have hnot_lt : q ∉ StrictPreorderGraph M := by
      rw [hne]
      exact Set.notMem_empty q
    have hq_le : q.1 ≤ q.2 := by
      change ¬ (q.2 < q.1) at hnot_lt
      rw [lt_iff_le_not_ge, not_and_or, not_not] at hnot_lt
      exact hnot_lt.resolve_left (not_not.mpr hq)
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    refine ⟨half, by change (0 : ℝ) < 1 / 2; norm_num, by change (1 / 2 : ℝ) < 1; norm_num, ?_⟩
    change MixtureSpace.mix x₀ q.1 half ≤ MixtureSpace.mix x₀ q.2 half
    exact (mix_le_mix_iff_right q.1 q.2 x₀
      (by change (0 : ℝ) < 1 / 2; norm_num) (by change (1 / 2 : ℝ) < 1; norm_num)).mp hq_le

/-- `SD → CD`: singleton domination implies countable domination. -/
theorem hasSingletonDomination_imp_hasCountableDomination
    {M : Type*} [MixtureSpace M] [Preorder M] (hSD : HasSingletonDomination M) :
    HasCountableDomination M := by
  rw [hasSingletonDomination_iff] at hSD
  rw [hasCountableDomination_iff]
  rcases hSD with ⟨p, hp, hdom⟩
  refine ⟨{p}, Set.singleton_subset_iff.mpr hp, Set.countable_singleton p, fun q hq ↦ ?_⟩
  exact ⟨p, Set.mem_singleton p, hdom q hq⟩

end ArchimedeanAxioms

end Papers.arxiv_2102_06898

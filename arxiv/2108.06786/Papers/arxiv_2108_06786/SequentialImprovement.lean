module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Danilov, Gleb A. Koshevoy,
   "Stable sets of contracts in two-sided markets", arXiv:2108.06786,
   https://arxiv.org/abs/2108.06786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.SetTheory.Ordinal.Basic
public import Papers.arxiv_2108_06786.MarketStability
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Transfinite Gale–Shapley Process, Complete Lattice of Stable Sets, and Comparative Statics

This module formalizes Sections 6 and 7 of Vladimir I. Danilov and Gleb A. Koshevoy,
*"Stable sets of contracts in two-sided markets"*, `arXiv:2108.06786v1`, in Lean with standard
axioms: the transfinite Gale–Shapley sequential improvement dynamics on semi-stable pairs, its
cardinal stabilization and limit stable set $\sigma(Y_0, Z_0)$, minimality of $\sigma(Y_0, Z_0)$
among stable sets dominating $Y_0$, the extremal Gale–Shapley stable sets, the complete lattice
structure on $(\mathbf{ST}, \preceq_G)$, and comparative statics under weakening of the $F$-agent's
choice function $F \le F'$.

## Main declarations

* `Papers.arxiv_2108_06786.transfinitePair`: the transfinite Gale–Shapley sequence
  $P_\alpha = (Y_\alpha, Z_\alpha)$ starting from a semi-stable pair $P_0$.
* `Papers.arxiv_2108_06786.pairTrace`,
  `Papers.arxiv_2108_06786.exists_improvePair_transfinitePair_eq`: cardinal stabilization of
  `transfinitePair` before the ordinal of `Order.succ #(C ⊕ C)`.
* `Papers.arxiv_2108_06786.improvePair_succ_eq_of_snd_eq`: stabilization of the second
  component at a successor step already yields a fixed point of `improvePair`.
* `Papers.arxiv_2108_06786.stabilizeOrd`,
  `Papers.arxiv_2108_06786.steadyPair`,
  `Papers.arxiv_2108_06786.limitStableSet`,
  `Papers.arxiv_2108_06786.limitStable`: the minimal stabilization ordinal, the steady stable
  pair $\Phi_\infty(P_0)$, and the resulting stable set $\sigma(Y_0, Z_0)$.
* `Papers.arxiv_2108_06786.limitStableSet_blairLE_of_fst_blairLE`: minimality of
  $\sigma(Y_0, Z_0)$ among all stable sets $T$ satisfying $Y_0 \preceq_G T$.
* `Papers.arxiv_2108_06786.isLeast_limitStable`,
  `Papers.arxiv_2108_06786.limitStable_bot_le`,
  `Papers.arxiv_2108_06786.le_limitStable_top`: minimal dominating stable set and extremal
  Gale–Shapley stable sets.
* `Papers.arxiv_2108_06786.stableSetSup`,
  `Papers.arxiv_2108_06786.stableSetCompleteLattice`,
  `Papers.arxiv_2108_06786.stableSetCompleteLattice_le_iff`,
  `Papers.arxiv_2108_06786.stableSetCompleteLattice_sSup_spec`: complete lattice structure on
  `StableSet F G` ordered by $\preceq_G$.
* `Papers.arxiv_2108_06786.isSemiStablePair_closureSet_of_le`,
  `Papers.arxiv_2108_06786.comparativeStaticsStableSet`,
  `Papers.arxiv_2108_06786.exists_isStableSet_blairLE_of_le`: comparative statics under
  $F \le F'$, producing a stable set $S'$ for $(F', G)$ with $S \preceq_G S'$ and $S' \preceq_F S$.
* `Papers.arxiv_2108_06786.isIndividuallyRational_of_le_of_isStableSet`,
  `Papers.arxiv_2108_06786.exists_not_isStableSet_of_le`,
  `Papers.arxiv_2108_06786.not_isStableSet_top_example1Worker`: verification that individual
  rationality (`S1`) persists under $F \le F'$, whereas full stability (`S2`) can fail.

## Source correspondence

* Section 6 (`main.tex` lines 485–531, remark at lines 509–510, Theorem `` at lines
  519–526): `transfinitePair`, `transfinitePair_zero`, `transfinitePair_succ`,
  `transfinitePair_limit`, `transfinitePair_mono`, `transfinitePair_eq_of_improvePair_eq`,
  `pairTrace`, `exists_improvePair_transfinitePair_eq`, `improvePair_succ_eq_of_snd_eq`,
  `stabilizeOrd`, `steadyPair`, `limitStableSet`, `limitStable`, `steadyPair_isStablePair`,
  `limitStableSet_isStableSet`, `limitStableSet_eq_fst_apply`, `limitStableSet_eq_snd_apply`,
  `fst_blairLE_limitStableSet`, `limitStableSet_blairLE_snd`,
  `limitStableSet_blairLE_of_fst_blairLE`.
* Section 7 (`main.tex` lines 532–559): `isLeast_limitStable`, `limitStable_bot_le`,
  `le_limitStable_top`, `stableSetSup`, `stableSetCompleteLattice`,
  `stableSetCompleteLattice_le_iff`, `stableSetCompleteLattice_sSup_spec`,
  `isSemiStablePair_closureSet_of_le`, `comparativeStaticsStableSet`,
  `exists_isStableSet_blairLE_of_le`, `isIndividuallyRational_of_le_of_isStableSet`,
  `exists_not_isStableSet_of_le`.

## Formalization Notes

* Section 7 (`main.tex` line 545) remarks that if $S \subseteq C$ is a stable set for $(F, G)$ and
  $F \le F'$, then $S$ remains stable for $(F', G)$. While individual rationality (`S1`) is indeed
  preserved (`isIndividuallyRational_of_le_of_isStableSet`), absence of blocking contracts (`S2`)
  can fail because weakening $F$ to $F'$ enlarges the set of contracts accepted by the $F'$-agent
  (`exists_not_isStableSet_of_le` on a two-contract market over `Bool`, and
  `not_isStableSet_top_example1Worker` on `Example1Contract`). The subsequent comparative-statics
  construction (`main.tex` lines 548–558) does not depend on this remark and holds without
  modification (`isSemiStablePair_closureSet_of_le`, `exists_isStableSet_blairLE_of_le`).
-/

public section

namespace Papers.arxiv_2108_06786

open scoped Cardinal

universe u

/-! ### Transfinite Gale–Shapley Sequential Improvement Process -/

section SequentialImprovement

variable {C : Type u}

/-- Transfinite Gale–Shapley improvement sequence `P_α` starting from a semi-stable pair `P₀`:
`0 ↦ P₀`, `α + 1 ↦ improvePair hF hG (P_α)`, and limit `α ↦ ⋁_{β < α} P_β`. -/
noncomputable def transfinitePair {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) (α : Ordinal.{u}) : SemiStablePair F G :=
  Ordinal.limitRecOn α P₀ (fun _ p ↦ improvePair hF hG p)
    (fun _ _ h ↦ semiStableSup hF hG (fun β : Set.Iio _ ↦ h β.1 β.2))

/-- Value of `transfinitePair` at ordinal `0`. -/
@[simp]
theorem transfinitePair_zero {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : transfinitePair hF hG P₀ 0 = P₀ :=
  Ordinal.limitRecOn_zero _ _ _

/-- Value of `transfinitePair` at a successor ordinal `α + 1`. -/
@[simp]
theorem transfinitePair_succ {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) (α : Ordinal.{u}) :
    transfinitePair hF hG P₀ (α + 1) = improvePair hF hG (transfinitePair hF hG P₀ α) :=
  Ordinal.limitRecOn_add_one _ _ _ _

/-- Value of `transfinitePair` at `Order.succ α`. -/
theorem transfinitePair_orderSucc {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) (α : Ordinal.{u}) :
    transfinitePair hF hG P₀ (Order.succ α) = improvePair hF hG (transfinitePair hF hG P₀ α) :=
  transfinitePair_succ hF hG P₀ α

/-- Value of `transfinitePair` at a limit ordinal `α`. -/
theorem transfinitePair_limit {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    transfinitePair hF hG P₀ α =
      semiStableSup hF hG (fun β : Set.Iio α ↦ transfinitePair hF hG P₀ β.1) :=
  Ordinal.limitRecOn_limit _ _ _ _ hα

/-- The transfinite sequence `transfinitePair hF hG P₀` is monotone in the ordinal index. -/
theorem transfinitePair_mono {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : Monotone (transfinitePair hF hG P₀) := by
  intro β α hβα
  induction α using Ordinal.limitRecOn generalizing β with
  | zero =>
    obtain rfl : β = 0 := le_bot_iff.mp hβα
    exact le_rfl
  | add_one γ ih =>
    rcases lt_or_eq_of_le hβα with hlt | rfl
    · have hβγ : β ≤ γ := Order.le_of_lt_add_one hlt
      exact (ih hβγ).trans (by rw [transfinitePair_succ]; exact le_improvePair hF hG _)
    · exact le_rfl
  | limit α hα _ =>
    rcases lt_or_eq_of_le hβα with hlt | rfl
    · rw [transfinitePair_limit hF hG P₀ hα]
      exact le_semiStableSup hF hG
        (fun γ : Set.Iio α ↦ transfinitePair hF hG P₀ γ.1) ⟨β, hlt⟩
    · exact le_rfl

/-- Once `transfinitePair hF hG P₀` hits a fixed point of `improvePair` at `α₀`, it remains
constant at that value for all ordinals `α ≥ α₀`. -/
theorem transfinitePair_eq_of_improvePair_eq {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P₀ : SemiStablePair F G) {α₀ α : Ordinal.{u}}
    (hfix : improvePair hF hG (transfinitePair hF hG P₀ α₀) = transfinitePair hF hG P₀ α₀)
    (hα : α₀ ≤ α) : transfinitePair hF hG P₀ α = transfinitePair hF hG P₀ α₀ := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    obtain rfl : α₀ = 0 := le_bot_iff.mp hα
    rfl
  | add_one γ ih =>
    rcases lt_or_eq_of_le hα with hlt | rfl
    · have hα₀γ : α₀ ≤ γ := Order.le_of_lt_add_one hlt
      rw [transfinitePair_succ, ih hα₀γ, hfix]
    · rfl
  | limit α hαlim ih =>
    rcases lt_or_eq_of_le hα with hlt | rfl
    · refine le_antisymm ?_ (transfinitePair_mono hF hG P₀ hlt.le)
      rw [transfinitePair_limit hF hG P₀ hαlim]
      refine semiStableSup_le hF hG fun β ↦ ?_
      rcases le_or_gt α₀ β.1 with hle | hltβ
      · exact (ih β.1 β.2 hle).le
      · exact transfinitePair_mono hF hG P₀ hltβ.le
    · rfl

/-- Faithful embedding of `SemiStablePair F G` into `Set (C ⊕ C)` tracking elements added to `Y`
and elements removed from `Z`. -/
def pairTrace {F G : ChoiceFunction C} (P : SemiStablePair F G) : Set (C ⊕ C) :=
  Sum.inl '' P.1.1 ∪ Sum.inr '' P.1.2ᶜ

/-- Unfolding lemma for `pairTrace`. -/
theorem pairTrace_def {F G : ChoiceFunction C} (P : SemiStablePair F G) :
    pairTrace P = Sum.inl '' P.1.1 ∪ Sum.inr '' P.1.2ᶜ := by rfl

@[simp]
private theorem mem_pairTrace_inl {F G : ChoiceFunction C} {P : SemiStablePair F G} {c : C} :
    Sum.inl c ∈ pairTrace P ↔ c ∈ P.1.1 := by
  simp [pairTrace]

@[simp]
private theorem mem_pairTrace_inr {F G : ChoiceFunction C} {P : SemiStablePair F G} {c : C} :
    Sum.inr c ∈ pairTrace P ↔ c ∉ P.1.2 := by
  simp [pairTrace]

/-- The order on `SemiStablePair F G` is characterized by subset inclusion of `pairTrace`. -/
theorem pairTrace_subset_iff {F G : ChoiceFunction C} {P Q : SemiStablePair F G} :
    pairTrace P ⊆ pairTrace Q ↔ P ≤ Q := by
  rw [SemiStablePair.le_def]
  constructor
  · intro h
    refine ⟨fun c hc ↦ ?_, fun c hcQ ↦ ?_⟩
    · exact mem_pairTrace_inl.mp (h (mem_pairTrace_inl.mpr hc))
    · by_contra hcP
      exact (mem_pairTrace_inr.mp (h (mem_pairTrace_inr.mpr hcP))) hcQ
  · rintro ⟨hY, hZ⟩ x hx
    rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact mem_pairTrace_inl.mpr (hY hc)
    · exact mem_pairTrace_inr.mpr fun hcQ ↦ hc (hZ hcQ)

/-- Strict inequality on `SemiStablePair F G` corresponds to strict inclusion of `pairTrace`. -/
theorem pairTrace_ssubset_iff {F G : ChoiceFunction C} {P Q : SemiStablePair F G} :
    pairTrace P ⊂ pairTrace Q ↔ P < Q := by
  rw [Set.ssubset_def, lt_iff_le_not_ge (α := SemiStablePair F G), pairTrace_subset_iff,
    pairTrace_subset_iff]

/-- Cardinal stabilization: the transfinite Gale–Shapley sequence reaches a fixed point of
`improvePair` strictly before `(Order.succ #(C ⊕ C)).ord`. -/
theorem exists_improvePair_transfinitePair_eq {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P₀ : SemiStablePair F G) :
    ∃ α < (Order.succ #(C ⊕ C)).ord,
      improvePair hF hG (transfinitePair hF hG P₀ α) = transfinitePair hF hG P₀ α := by
  classical
  let κ : Ordinal.{u} := (Order.succ #(C ⊕ C)).ord
  by_contra hnot
  push Not at hnot
  have hssub : ∀ β : Set.Iio κ,
      pairTrace (transfinitePair hF hG P₀ β.1) ⊂
        pairTrace (transfinitePair hF hG P₀ (β.1 + 1)) := by
    intro β
    rw [pairTrace_ssubset_iff, transfinitePair_succ]
    exact lt_of_le_of_ne (le_improvePair hF hG _) (Ne.symm (hnot β.1 β.2))
  have hex : ∀ β : Set.Iio κ,
      ∃ w : C ⊕ C, w ∈ pairTrace (transfinitePair hF hG P₀ (β.1 + 1)) ∧
        w ∉ pairTrace (transfinitePair hF hG P₀ β.1) := fun β ↦ Set.exists_of_ssubset (hssub β)
  choose w hw_mem hw_nmem using hex
  have hw_inj : Function.Injective w := by
    intro β₁ β₂ heq
    by_contra hne
    have hlt : β₁.1 < β₂.1 ∨ β₂.1 < β₁.1 := lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h))
    rcases hlt with h12 | h21
    · have hle : β₁.1 + 1 ≤ β₂.1 := Order.add_one_le_of_lt h12
      have hsub := pairTrace_subset_iff.mpr (transfinitePair_mono hF hG P₀ hle)
      exact hw_nmem β₂ (heq ▸ hsub (hw_mem β₁))
    · have hle : β₂.1 + 1 ≤ β₁.1 := Order.add_one_le_of_lt h21
      have hsub := pairTrace_subset_iff.mpr (transfinitePair_mono hF hG P₀ hle)
      exact hw_nmem β₁ (heq.symm ▸ hsub (hw_mem β₂))
  have hcard := Cardinal.lift_mk_le_lift_mk_of_injective hw_inj
  have hmk : #(Set.Iio κ) = Cardinal.lift.{u + 1} (Order.succ #(C ⊕ C)) := by
    rw [Ordinal.cardinalMk_Iio κ, Cardinal.card_ord]
  rw [hmk, Cardinal.lift_lift, Cardinal.lift_le] at hcard
  exact (Order.lt_succ #(C ⊕ C)).not_ge hcard

/-- If one application of `improvePair` leaves the second component unchanged, the resulting pair
is already a stable pair and fixed by `improvePair`. -/
theorem improvePair_eq_self_of_snd_eq {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) {P : SemiStablePair F G}
    (hsnd : (improvePair hF hG P).1.2 = P.1.2) :
    improvePair hF hG (improvePair hF hG P) = improvePair hF hG P := by
  rw [← isStablePair_iff_improvePair_eq_self hF hG (improvePair hF hG P), isStablePair_def]
  have hP' := isSemiStablePair_def.mp (improvePair hF hG P).2
  have hGFZ : F P.1.2 = G (F P.1.2) := by
    refine Set.Subset.antisymm (fun x hxFZ ↦ ?_) (G.apply_subset _)
    by_contra hxGFZ
    have hxZ : x ∈ P.1.2 := F.apply_subset P.1.2 hxFZ
    have hxZ' : x ∈ (improvePair hF hG P).1.2 := hsnd.symm ▸ hxZ
    rw [coe_improvePair, improveRaw_snd_eq_diff] at hxZ'
    exact hxZ'.2 ⟨hxFZ, hxGFZ⟩
  have hFZP' : F (improvePair hF hG P).1.2 ⊆ (improvePair hF hG P).1.1 := by
    rw [hsnd, coe_improvePair, improveRaw_fst]
    exact Set.subset_union_right
  have hGP' : G (improvePair hF hG P).1.1 = F (improvePair hF hG P).1.2 := by
    have hOut := ChoiceFunction.isOutcast_def.mp hG.isOutcast hP'.2 hFZP'
    rw [← hOut, hsnd, ← hGFZ]
  exact ⟨hP'.1, hGP'⟩

/-- If the second component stabilizes at step `Order.succ α` of `transfinitePair`, then
`transfinitePair` has already reached a fixed point of `improvePair` at `Order.succ α`. -/
theorem improvePair_succ_eq_of_snd_eq {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P₀ : SemiStablePair F G) (α : Ordinal.{u})
    (hsnd : (transfinitePair hF hG P₀ (Order.succ α)).1.2 =
      (transfinitePair hF hG P₀ α).1.2) :
    improvePair hF hG (transfinitePair hF hG P₀ (Order.succ α)) =
      transfinitePair hF hG P₀ (Order.succ α) := by
  rw [transfinitePair_orderSucc] at hsnd ⊢
  exact improvePair_eq_self_of_snd_eq hF hG hsnd

/-- Minimal ordinal at which `improvePair` fixes `transfinitePair hF hG P₀`. -/
noncomputable def stabilizeOrd {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} |
    improvePair hF hG (transfinitePair hF hG P₀ α) = transfinitePair hF hG P₀ α}

/-- `stabilizeOrd hF hG P₀` is strictly smaller than `(Order.succ #(C ⊕ C)).ord`. -/
theorem stabilizeOrd_lt {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : stabilizeOrd hF hG P₀ < (Order.succ #(C ⊕ C)).ord := by
  obtain ⟨α, hα, hfix⟩ := exists_improvePair_transfinitePair_eq hF hG P₀
  exact (csInf_le (OrderBot.bddBelow _) hfix).trans_lt hα

/-- At `stabilizeOrd hF hG P₀`, `transfinitePair hF hG P₀` is a fixed point of `improvePair`. -/
theorem improvePair_transfinitePair_stabilizeOrd {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P₀ : SemiStablePair F G) :
    improvePair hF hG (transfinitePair hF hG P₀ (stabilizeOrd hF hG P₀)) =
      transfinitePair hF hG P₀ (stabilizeOrd hF hG P₀) := by
  obtain ⟨α, _, hfix⟩ := exists_improvePair_transfinitePair_eq hF hG P₀
  exact csInf_mem (⟨α, hfix⟩ : {β : Ordinal.{u} |
    improvePair hF hG (transfinitePair hF hG P₀ β) = transfinitePair hF hG P₀ β}.Nonempty)

/-- Any ordinal fixing `transfinitePair hF hG P₀` under `improvePair` bounds `stabilizeOrd`
from above. -/
theorem stabilizeOrd_le {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) {α : Ordinal.{u}}
    (hfix : improvePair hF hG (transfinitePair hF hG P₀ α) = transfinitePair hF hG P₀ α) :
    stabilizeOrd hF hG P₀ ≤ α :=
  csInf_le (OrderBot.bddBelow _) hfix

/-- Steady stable pair $\Phi_\infty(P_0)$ obtained at stabilization of `transfinitePair`. -/
noncomputable def steadyPair {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : SemiStablePair F G :=
  transfinitePair hF hG P₀ (stabilizeOrd hF hG P₀)

/-- For every ordinal `α ≥ stabilizeOrd hF hG P₀`, `transfinitePair hF hG P₀ α` equals
`steadyPair hF hG P₀`. -/
theorem transfinitePair_eq_steadyPair_of_le {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P₀ : SemiStablePair F G) {α : Ordinal.{u}}
    (hα : stabilizeOrd hF hG P₀ ≤ α) :
    transfinitePair hF hG P₀ α = steadyPair hF hG P₀ :=
  transfinitePair_eq_of_improvePair_eq hF hG P₀
    (improvePair_transfinitePair_stabilizeOrd hF hG P₀) hα

/-- Every iterate `transfinitePair hF hG P₀ α` is bounded above by `steadyPair hF hG P₀`. -/
theorem transfinitePair_le_steadyPair {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) (α : Ordinal.{u}) :
    transfinitePair hF hG P₀ α ≤ steadyPair hF hG P₀ := by
  rcases le_total α (stabilizeOrd hF hG P₀) with hle | hge
  · exact transfinitePair_mono hF hG P₀ hle
  · exact (transfinitePair_eq_steadyPair_of_le hF hG P₀ hge).le

/-- The initial semi-stable pair `P₀` is bounded above by `steadyPair hF hG P₀`. -/
theorem le_steadyPair {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : P₀ ≤ steadyPair hF hG P₀ := by
  simpa only [transfinitePair_zero] using transfinitePair_le_steadyPair hF hG P₀ 0

/-- `steadyPair hF hG P₀` is a stable pair for `(F, G)`. -/
theorem steadyPair_isStablePair {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : IsStablePair F G (steadyPair hF hG P₀).1 :=
  (isStablePair_iff_improvePair_eq_self hF hG (steadyPair hF hG P₀)).mpr
    (improvePair_transfinitePair_stabilizeOrd hF hG P₀)

/-- Limit stable set $\sigma(Y_0, Z_0) := G(\Phi_\infty(P_0).1)$ associated with a starting
semi-stable pair $P_0 = (Y_0, Z_0)$. -/
noncomputable def limitStableSet {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : Set C :=
  G (steadyPair hF hG P₀).1.1

/-- Formula for `limitStableSet` via the first component of `steadyPair`. -/
theorem limitStableSet_eq_fst_apply {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) :
    limitStableSet hF hG P₀ = G (steadyPair hF hG P₀).1.1 := by rfl

/-- Formula for `limitStableSet` via the second component of `steadyPair`. -/
theorem limitStableSet_eq_snd_apply {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) :
    limitStableSet hF hG P₀ = F (steadyPair hF hG P₀).1.2 :=
  (isStablePair_def.mp (steadyPair_isStablePair hF hG P₀)).2

/-- `limitStableSet hF hG P₀` is a stable set of contracts for `(F, G)`. -/
theorem limitStableSet_isStableSet {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : IsStableSet F G (limitStableSet hF hG P₀) :=
  (steadyPair_isStablePair hF hG P₀).isStableSet_fst hF hG

/-- Bundled stable set `limitStable hF hG P₀ : StableSet F G`. -/
noncomputable def limitStable {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : StableSet F G :=
  ⟨limitStableSet hF hG P₀, limitStableSet_isStableSet hF hG P₀⟩

/-- Coercion of `limitStable hF hG P₀` to `Set C` equals `limitStableSet hF hG P₀`. -/
@[simp]
theorem coe_limitStable {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : (limitStable hF hG P₀).1 = limitStableSet hF hG P₀ := by rfl

/-- The initial first component precedes the limit stable set for the `G`-agent:
`G.blairLE P₀.1.1 (limitStableSet hF hG P₀)`. -/
theorem fst_blairLE_limitStableSet {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : G.blairLE P₀.1.1 (limitStableSet hF hG P₀) :=
  hG.blairLE_trans (G.blairLE_of_subset ((SemiStablePair.le_def.mp (le_steadyPair hF hG P₀)).1))
    (hG.self_blairLE_apply (steadyPair hF hG P₀).1.1)

/-- The limit stable set is contained in the initial second component `P₀.1.2`. -/
theorem limitStableSet_subset_snd {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : limitStableSet hF hG P₀ ⊆ P₀.1.2 := by
  rw [limitStableSet_eq_snd_apply]
  exact (F.apply_subset (steadyPair hF hG P₀).1.2).trans
    (SemiStablePair.le_def.mp (le_steadyPair hF hG P₀)).2

/-- The limit stable set is at least as good as `P₀.1.2` for the `F`-agent under `F.blairLE`. -/
theorem limitStableSet_blairLE_snd {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) : F.blairLE (limitStableSet hF hG P₀) P₀.1.2 :=
  F.blairLE_of_subset (limitStableSet_subset_snd hF hG P₀)

private theorem subset_snd_of_fst_blairLE {F G : ChoiceFunction C} (hG : G.IsPlott)
    {P : SemiStablePair F G} {T : Set C} (hT : IsStableSet F G T)
    (hPT : G.blairLE P.1.1 T) : T ⊆ P.1.2 := by
  have hP := isSemiStablePair_def.mp P.2
  intro t htT
  by_contra htZ
  have htY : t ∈ P.1.1 :=
    ((hP.1 ▸ Set.mem_univ t : t ∈ P.1.1 ∪ P.1.2)).resolve_right htZ
  have hYcl : P.1.1 ⊆ G.closureSet T := hG.blairLE_iff_subset_closureSet.mp hPT
  have htGT : t ∈ G (G.closureSet T) := by
    rw [hG.apply_closureSet T, hT.apply_right]
    exact htT
  have htGY : t ∈ G P.1.1 :=
    ChoiceFunction.isHereditary_def.mp hG.isHereditary hYcl ⟨htGT, htY⟩
  exact htZ (F.apply_subset P.1.2 (hP.2 htGY))

private theorem improvePair_fst_blairLE_of_fst_blairLE {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) {P : SemiStablePair F G} {T : Set C}
    (hT : IsStableSet F G T) (hPT : G.blairLE P.1.1 T) :
    G.blairLE (improvePair hF hG P).1.1 T := by
  have hTZ : T ⊆ P.1.2 := subset_snd_of_fst_blairLE hG hT hPT
  have hGFZ : G.blairLE (F P.1.2) T :=
    apply_blairLE_of_isStableSet_symm hF hG hT (F.blairLE_of_subset hTZ)
  rw [coe_improvePair, improveRaw_fst]
  exact hG.union_blairLE hPT hGFZ

/-- Minimality of the limit stable set: for any semi-stable pair `P₀` and any stable set `T`
satisfying `G.blairLE P₀.1.1 T`, we have `G.blairLE (limitStableSet hF hG P₀) T`. -/
theorem limitStableSet_blairLE_of_fst_blairLE {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P₀ : SemiStablePair F G) {T : Set C}
    (hT : IsStableSet F G T) (hYT : G.blairLE P₀.1.1 T) :
    G.blairLE (limitStableSet hF hG P₀) T := by
  have hseq : ∀ α : Ordinal.{u}, G.blairLE (transfinitePair hF hG P₀ α).1.1 T := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero => simpa only [transfinitePair_zero] using hYT
    | add_one β ih =>
      rw [transfinitePair_succ]
      exact improvePair_fst_blairLE_of_fst_blairLE hF hG hT ih
    | limit α hα ih =>
      rw [transfinitePair_limit hF hG P₀ hα, semiStableSup_fst]
      exact hG.iUnion_blairLE fun β ↦ ih β.1 β.2
  exact hG.blairLE_trans (G.blairLE_of_subset (G.apply_subset (steadyPair hF hG P₀).1.1))
    (hseq (stabilizeOrd hF hG P₀))

end SequentialImprovement

/-! ### Extremal Stable Sets, Complete Lattice Structure, and Comparative Statics -/

section Consequences

variable {C : Type u}

/-- `limitStable hF hG P₀` is the least element under `stableSetPartialOrder hG` among all
stable sets `T` satisfying `G.blairLE P₀.1.1 T.1`. -/
theorem isLeast_limitStable {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P₀ : SemiStablePair F G) :
    @IsLeast (StableSet F G) (stableSetPartialOrder hG).toLE
      {T : StableSet F G | G.blairLE P₀.1.1 T.1} (limitStable hF hG P₀) :=
  ⟨fst_blairLE_limitStableSet hF hG P₀, fun T hT ↦
    (stableSetPartialOrder_le_def hG _ _).mpr
      (limitStableSet_blairLE_of_fst_blairLE hF hG P₀ T.2 hT)⟩

/-- `limitStable hF hG ⊥` is the least stable set in `stableSetPartialOrder hG` (the worst
stable set for the `G`-agent). -/
theorem limitStable_bot_le {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (T : StableSet F G) : (stableSetPartialOrder hG).le (limitStable hF hG ⊥) T :=
  (stableSetPartialOrder_le_def hG _ _).mpr
    (limitStableSet_blairLE_of_fst_blairLE hF hG ⊥ T.2 (G.empty_blairLE T.1))

/-- Set-level `G`-minimality of `limitStableSet hF hG ⊥` among all stable sets. -/
theorem limitStableSet_bot_blairLE {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    {T : Set C} (hT : IsStableSet F G T) : G.blairLE (limitStableSet hF hG ⊥) T :=
  limitStableSet_blairLE_of_fst_blairLE hF hG ⊥ hT (G.empty_blairLE T)

/-- By polarization, `limitStableSet hF hG ⊥` is the greatest stable set for the `F`-agent under
`F.blairLE`. -/
theorem blairLE_limitStableSet_bot {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    {T : Set C} (hT : IsStableSet F G T) : F.blairLE T (limitStableSet hF hG ⊥) :=
  (blairLE_iff_blairLE_swap_of_isStableSet hF hG hT (limitStableSet_isStableSet hF hG ⊥)).mp
    (limitStableSet_bot_blairLE hF hG hT)

/-- Set-level `G`-maximality of `limitStableSet hG hF ⊥` among all stable sets for `(F, G)`. -/
theorem blairLE_limitStableSet_top {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    {T : Set C} (hT : IsStableSet F G T) : G.blairLE T (limitStableSet hG hF ⊥) :=
  (blairLE_iff_blairLE_swap_of_isStableSet hF hG
    (limitStableSet_isStableSet hG hF ⊥).symm hT).mpr
    (limitStableSet_bot_blairLE hG hF hT.symm)

/-- Set-level `F`-minimality of `limitStableSet hG hF ⊥` among all stable sets for `(F, G)`. -/
theorem limitStableSet_top_blairLE {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    {T : Set C} (hT : IsStableSet F G T) : F.blairLE (limitStableSet hG hF ⊥) T :=
  limitStableSet_bot_blairLE hG hF hT.symm

/-- `⟨(limitStable hG hF ⊥).1, (limitStable hG hF ⊥).2.symm⟩` is the greatest stable set in
`stableSetPartialOrder hG` (the best stable set for the `G`-agent and worst for `F`). -/
theorem le_limitStable_top {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (T : StableSet F G) :
    (stableSetPartialOrder hG).le T
      ⟨(limitStable hG hF ⊥).1, (limitStable hG hF ⊥).2.symm⟩ :=
  (stableSetPartialOrder_le_def hG _ _).mpr (blairLE_limitStableSet_top hF hG T.2)

/-- Least upper bound operation on `StableSet F G` induced by `semiStableSup` on the closure
pairs `(G.closureSet T.1, F.closureSet T.1)` followed by `limitStable`. -/
noncomputable def stableSetSup {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (S : Set (StableSet F G)) : StableSet F G :=
  limitStable hF hG
    (semiStableSup hF hG fun T : S ↦
      ⟨(G.closureSet T.1.1, F.closureSet T.1.1),
        (T.1.2.isStablePair_closureSet hF hG).isSemiStablePair⟩)

/-- Every element `T ∈ S` precedes `stableSetSup hF hG S` under `G.blairLE`. -/
theorem le_stableSetSup {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    {S : Set (StableSet F G)} {T : StableSet F G} (hT : T ∈ S) :
    (stableSetPartialOrder hG).le T (stableSetSup hF hG S) := by
  rw [stableSetPartialOrder_le_def]
  let f : S → SemiStablePair F G := fun U ↦
    ⟨(G.closureSet U.1.1, F.closureSet U.1.1),
      (U.1.2.isStablePair_closureSet hF hG).isSemiStablePair⟩
  let P_S : SemiStablePair F G := semiStableSup hF hG f
  have hT_sub : T.1 ⊆ P_S.1.1 :=
    (G.subset_closureSet T.1).trans
      (SemiStablePair.le_def.mp (le_semiStableSup hF hG f ⟨T, hT⟩)).1
  exact hG.blairLE_trans (G.blairLE_of_subset hT_sub) (fst_blairLE_limitStableSet hF hG P_S)

/-- `stableSetSup hF hG S` precedes every upper bound `U` of `S` under `G.blairLE`. -/
theorem stableSetSup_le {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    {S : Set (StableSet F G)} {U : StableSet F G}
    (hU : ∀ T ∈ S, (stableSetPartialOrder hG).le T U) :
    (stableSetPartialOrder hG).le (stableSetSup hF hG S) U := by
  rw [stableSetPartialOrder_le_def]
  let f : S → SemiStablePair F G := fun T ↦
    ⟨(G.closureSet T.1.1, F.closureSet T.1.1),
      (T.1.2.isStablePair_closureSet hF hG).isSemiStablePair⟩
  let P_S : SemiStablePair F G := semiStableSup hF hG f
  have hP_U : G.blairLE P_S.1.1 U.1 := by
    dsimp only [P_S]
    rw [semiStableSup_fst]
    refine hG.iUnion_blairLE fun T ↦ ?_
    have hTU : G.blairLE T.1.1 U.1 := (stableSetPartialOrder_le_def hG _ _).mp (hU T.1 T.2)
    rw [hG.blairLE_iff_subset_closureSet]
    exact hG.blairLE_iff_closureSet_subset.mp hTU
  exact limitStableSet_blairLE_of_fst_blairLE hF hG P_S U.2 hP_U

/-- On the empty set of stable sets, `stableSetSup hF hG ∅` recovers `limitStable hF hG ⊥`. -/
theorem stableSetSup_empty {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott) :
    stableSetSup hF hG ∅ = limitStable hF hG ⊥ :=
  (stableSetPartialOrder hG).le_antisymm _ _
    (stableSetSup_le hF hG fun _ h ↦ h.elim)
    (limitStable_bot_le hF hG (stableSetSup hF hG ∅))

/-- Complete lattice structure on `StableSet F G` ordered by the Blair partial order `G.blairLE`,
extending `stableSetPartialOrder hG`. -/
@[instance_reducible, expose]
noncomputable def stableSetCompleteLattice {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) : CompleteLattice (StableSet F G) where
  __ := stableSetPartialOrder hG
  sup A B := stableSetSup hF hG {A, B}
  le_sup_left A B := le_stableSetSup hF hG (Set.mem_insert A {B})
  le_sup_right A B := le_stableSetSup hF hG (Set.mem_insert_of_mem A (Set.mem_singleton B))
  sup_le A B _ hA hB := stableSetSup_le hF hG (by rintro T (rfl | rfl) <;> assumption)
  inf A B := stableSetSup hF hG {L : StableSet F G | G.blairLE L.1 A.1 ∧ G.blairLE L.1 B.1}
  inf_le_left A B := stableSetSup_le hF hG fun _ hL ↦ (stableSetPartialOrder_le_def hG _ _).mpr hL.1
  inf_le_right A B :=
    stableSetSup_le hF hG fun _ hL ↦ (stableSetPartialOrder_le_def hG _ _).mpr hL.2
  le_inf _ A B hA hB :=
    le_stableSetSup hF hG (S := {L : StableSet F G | G.blairLE L.1 A.1 ∧ G.blairLE L.1 B.1})
      ⟨(stableSetPartialOrder_le_def hG _ _).mp hA,
        (stableSetPartialOrder_le_def hG _ _).mp hB⟩
  sSup S := stableSetSup hF hG S
  isLUB_sSup _ := ⟨fun _ hT ↦ le_stableSetSup hF hG hT, fun _ hU ↦ stableSetSup_le hF hG hU⟩
  sInf S := stableSetSup hF hG {L : StableSet F G | ∀ T ∈ S, G.blairLE L.1 T.1}
  isGLB_sInf S :=
    ⟨fun _ hT ↦ stableSetSup_le hF hG fun _ hL ↦
        (stableSetPartialOrder_le_def hG _ _).mpr (hL _ hT),
      fun _ hL ↦ le_stableSetSup hF hG
        (S := {L : StableSet F G | ∀ T ∈ S, G.blairLE L.1 T.1})
        fun T hT ↦ (stableSetPartialOrder_le_def hG _ _).mp (hL hT)⟩
  top := ⟨(limitStable hG hF ⊥).1, (limitStable hG hF ⊥).2.symm⟩
  le_top T := le_limitStable_top hF hG T
  bot := limitStable hF hG ⊥
  bot_le T := limitStable_bot_le hF hG T

/-- Characterization of the order relation in `stableSetCompleteLattice hF hG`. -/
theorem stableSetCompleteLattice_le_iff {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (S T : StableSet F G) :
    (stableSetCompleteLattice hF hG).le S T ↔ G.blairLE S.1 T.1 :=
  stableSetPartialOrder_le_def hG S T

/-- The `sSup` operation of `stableSetCompleteLattice hF hG` is `stableSetSup hF hG`. -/
@[simp]
theorem stableSetCompleteLattice_sSup_eq {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (S : Set (StableSet F G)) :
    (stableSetCompleteLattice hF hG).sSup S = stableSetSup hF hG S := by rfl

/-- Specification of `sSup` in `stableSetCompleteLattice hF hG` as the least upper bound of `S`
with respect to `stableSetPartialOrder hG`. -/
theorem stableSetCompleteLattice_sSup_spec {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (S : Set (StableSet F G)) :
    @IsLUB (StableSet F G) (stableSetPartialOrder hG).toLE S
      ((stableSetCompleteLattice hF hG).sSup S) :=
  (stableSetCompleteLattice hF hG).isLUB_sSup S

/-- Specification of `sInf` in `stableSetCompleteLattice hF hG` as the greatest lower bound of `S`
with respect to `stableSetPartialOrder hG`. -/
theorem stableSetCompleteLattice_sInf_spec {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (S : Set (StableSet F G)) :
    @IsGLB (StableSet F G) (stableSetPartialOrder hG).toLE S
      ((stableSetCompleteLattice hF hG).sInf S) :=
  (stableSetCompleteLattice hF hG).isGLB_sInf S

/-- The bottom element of `stableSetCompleteLattice hF hG` is `limitStable hF hG ⊥`. -/
@[simp]
theorem stableSetCompleteLattice_bot_eq {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) :
    (stableSetCompleteLattice hF hG).bot = limitStable hF hG ⊥ := by rfl

/-- The top element of `stableSetCompleteLattice hF hG` has underlying set
`limitStableSet hG hF ⊥`. -/
@[simp]
theorem stableSetCompleteLattice_top_coe {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) :
    ((stableSetCompleteLattice hF hG).top).1 = limitStableSet hG hF ⊥ := by rfl

/-! ### Comparative Statics Under Choice Weakening `F ≤ F'` -/

/-- If `F ≤ F'` and `S` is a stable set for `(F, G)`, then
`(G.closureSet S, F'.closureSet (F.closureSet S))` is a semi-stable pair for `(F', G)`. -/
theorem isSemiStablePair_closureSet_of_le {F F' G : ChoiceFunction C}
    (hF : F.IsPlott) (hF' : F'.IsPlott) (hG : G.IsPlott) (hFF' : F ≤ F')
    {S : Set C} (hS : IsStableSet F G S) :
    IsSemiStablePair F' G (G.closureSet S, F'.closureSet (F.closureSet S)) := by
  rw [isSemiStablePair_def]
  refine ⟨?_, ?_⟩
  · have huniv : F.closureSet S ∪ G.closureSet S = Set.univ :=
      ((isStableSet_iff_closureSet_union_eq_univ hF hG).mp hS).2
    refine Set.univ_subset_iff.mp ?_
    rw [← huniv, Set.union_comm]
    exact Set.union_subset_union_right (G.closureSet S) (F'.subset_closureSet (F.closureSet S))
  · rw [hS.apply_closureSet_right hG, hF'.apply_closureSet (F.closureSet S)]
    exact (hS.apply_closureSet_left hF).symm.subset.trans (ChoiceFunction.le_def.mp hFF' _)

/-- Canonical `(F', G)`-stable set associated with an `(F, G)`-stable set `S` when `F ≤ F'`,
obtained by running the transfinite improvement process for `(F', G)` from
`(G.closureSet S, F'.closureSet (F.closureSet S))`. -/
noncomputable def comparativeStaticsStableSet {F F' G : ChoiceFunction C}
    (hF : F.IsPlott) (hF' : F'.IsPlott) (hG : G.IsPlott) (hFF' : F ≤ F')
    {S : Set C} (hS : IsStableSet F G S) : Set C :=
  limitStableSet hF' hG
    ⟨(G.closureSet S, F'.closureSet (F.closureSet S)),
      isSemiStablePair_closureSet_of_le hF hF' hG hFF' hS⟩

/-- Unfolding lemma for `comparativeStaticsStableSet`. -/
theorem comparativeStaticsStableSet_def {F F' G : ChoiceFunction C}
    (hF : F.IsPlott) (hF' : F'.IsPlott) (hG : G.IsPlott) (hFF' : F ≤ F')
    {S : Set C} (hS : IsStableSet F G S) :
    comparativeStaticsStableSet hF hF' hG hFF' hS =
      limitStableSet hF' hG
        ⟨(G.closureSet S, F'.closureSet (F.closureSet S)),
          isSemiStablePair_closureSet_of_le hF hF' hG hFF' hS⟩ := by rfl

/-- `comparativeStaticsStableSet` is a stable set for `(F', G)`. -/
theorem comparativeStaticsStableSet_isStableSet {F F' G : ChoiceFunction C}
    (hF : F.IsPlott) (hF' : F'.IsPlott) (hG : G.IsPlott) (hFF' : F ≤ F')
    {S : Set C} (hS : IsStableSet F G S) :
    IsStableSet F' G (comparativeStaticsStableSet hF hF' hG hFF' hS) :=
  limitStableSet_isStableSet hF' hG _

/-- Weakening `F` to `F'` weakly improves the `G`-agent's welfare:
`G.blairLE S (comparativeStaticsStableSet hF hF' hG hFF' hS)`. -/
theorem blairLE_comparativeStaticsStableSet {F F' G : ChoiceFunction C}
    (hF : F.IsPlott) (hF' : F'.IsPlott) (hG : G.IsPlott) (hFF' : F ≤ F')
    {S : Set C} (hS : IsStableSet F G S) :
    G.blairLE S (comparativeStaticsStableSet hF hF' hG hFF' hS) := by
  let P₀ : SemiStablePair F' G :=
    ⟨(G.closureSet S, F'.closureSet (F.closureSet S)),
      isSemiStablePair_closureSet_of_le hF hF' hG hFF' hS⟩
  change G.blairLE S (limitStableSet hF' hG P₀)
  exact hG.blairLE_trans (G.blairLE_of_subset (G.subset_closureSet S))
    (fst_blairLE_limitStableSet hF' hG P₀)

/-- Weakening `F` to `F'` weakly worsens the `F`-agent's welfare:
`F.blairLE (comparativeStaticsStableSet hF hF' hG hFF' hS) S`. -/
theorem comparativeStaticsStableSet_blairLE {F F' G : ChoiceFunction C}
    (hF : F.IsPlott) (hF' : F'.IsPlott) (hG : G.IsPlott) (hFF' : F ≤ F')
    {S : Set C} (hS : IsStableSet F G S) :
    F.blairLE (comparativeStaticsStableSet hF hF' hG hFF' hS) S := by
  have hS' : IsStableSet F' G (comparativeStaticsStableSet hF hF' hG hFF' hS) :=
    comparativeStaticsStableSet_isStableSet hF hF' hG hFF' hS
  have hSS' : G.blairLE S (comparativeStaticsStableSet hF hF' hG hFF' hS) :=
    blairLE_comparativeStaticsStableSet hF hF' hG hFF' hS
  have h := apply_blairLE_of_isStableSet hF hG hS hSS'
  rwa [hS'.apply_right] at h

/-- Comparative statics theorem: when `F ≤ F'`, every stable set `S` for `(F, G)` admits a
stable set `S'` for `(F', G)` satisfying `G.blairLE S S'` and `F.blairLE S' S`. -/
theorem exists_isStableSet_blairLE_of_le {F F' G : ChoiceFunction C}
    (hF : F.IsPlott) (hF' : F'.IsPlott) (hG : G.IsPlott) (hFF' : F ≤ F')
    {S : Set C} (hS : IsStableSet F G S) :
    ∃ S' : Set C, IsStableSet F' G S' ∧ G.blairLE S S' ∧ F.blairLE S' S :=
  ⟨comparativeStaticsStableSet hF hF' hG hFF' hS,
    comparativeStaticsStableSet_isStableSet hF hF' hG hFF' hS,
    blairLE_comparativeStaticsStableSet hF hF' hG hFF' hS,
    comparativeStaticsStableSet_blairLE hF hF' hG hFF' hS⟩

/-- Individual rationality (`S1`) is preserved when weakening `F` to `F' ≥ F`. -/
theorem isIndividuallyRational_of_le_of_isStableSet {C' : Type*} {F F' G : ChoiceFunction C'}
    (hFF' : F ≤ F') {S : Set C'} (hS : IsStableSet F G S) :
    IsIndividuallyRational F' G S := by
  rw [isIndividuallyRational_def]
  refine ⟨(F'.apply_subset S).antisymm ?_, hS.apply_right⟩
  exact hS.apply_left.symm.subset.trans (ChoiceFunction.le_def.mp hFF' S)

/-- Counterexample to stability preservation under `F ≤ F'`: on the two-contract set `Bool`,
there exist single-valued Plott functions `F` and `G`, a Plott function `F' ≥ F`, and an
`(F, G)`-stable set `S = {true}` that fails to be stable for `(F', G)` due to blocking by
`false`. -/
theorem exists_not_isStableSet_of_le :
    ∃ (F F' G : ChoiceFunction Bool) (S : Set Bool),
      F.IsPlott ∧ F'.IsPlott ∧ G.IsPlott ∧ F ≤ F' ∧
        IsStableSet F G S ∧ ¬ IsStableSet F' G S := by
  let F : ChoiceFunction Bool := maxChoice (· < ·)
  let F' : ChoiceFunction Bool := ⊤
  let G : ChoiceFunction Bool := maxChoice (fun x y : Bool ↦ y < x)
  have hNoeth_F : IsNoetherianOrder (· < · : Bool → Bool → Prop) :=
    isNoetherianOrder_lt_iff_wellFoundedGT.mpr inferInstance
  have hSTO_G : IsStrictTotalOrder Bool (fun x y : Bool ↦ y < x) :=
    { irrefl := fun _ h ↦ lt_irrefl _ h
      trans := fun _ _ _ hab hbc ↦ lt_trans hbc hab
      trichotomous := fun x y hxy hyx ↦ by
        rcases lt_trichotomy y x with h | h | h
        · exact (hxy h).elim
        · exact h.symm
        · exact (hyx h).elim }
  have hNoeth_G : IsNoetherianOrder (fun x y : Bool ↦ y < x) :=
    isNoetherianOrder_iff_wellFounded_flip.mpr wellFounded_lt
  have hF : F.IsPlott := hNoeth_F.isPlott_maxChoice
  have hF' : F'.IsPlott := ChoiceFunction.isPlott_top
  have hG : G.IsPlott := hNoeth_G.isPlott_maxChoice
  have hFF' : F ≤ F' := le_top
  have hS : IsStableSet F G {true} := by
    rw [isStableSet_def, isIndividuallyRational_def, hasNoBlockingContract_def]
    refine ⟨⟨?_, ?_⟩, fun c hc ↦ ?_⟩
    · ext b; cases b <;> simp [F]
    · ext b; cases b <;> simp [G]
    · cases c with
      | true => exact (hc (Set.mem_singleton true)).elim
      | false =>
        refine Or.inl fun hmem ↦ ?_
        have hun : ({true} : Set Bool) ∪ {false} = {false, true} := by
          ext b; cases b <;> simp
        rw [hun] at hmem
        simp only [F, maxChoice_apply, Set.mem_ofPred_eq] at hmem
        have hlt := hmem.2 true (by simp) (by decide)
        revert hlt
        decide
  have hnotS : ¬ IsStableSet F' G {true} := by
    intro hSt
    rw [isStableSet_def, hasNoBlockingContract_def] at hSt
    rcases hSt.2 false (by simp) with h1 | h2
    · exact h1 (by simp [F'])
    · have hun : ({true} : Set Bool) ∪ {false} = {false, true} := by
        ext b; cases b <;> simp
      rw [hun] at h2
      apply h2
      simp only [G, maxChoice_apply, Set.mem_ofPred_eq]
      refine ⟨by simp, ?_⟩
      rintro x (rfl | rfl) hne
      · exact (hne rfl).elim
      · decide
  exact ⟨F, F', G, {true}, hF, hF', hG, hFF', hS, hnotS⟩

/-- Counterexample on the six-contract `Example1Contract` market: `{.c0_20}` is stable for
`(example1Firm, example1Worker)`, yet weakening `example1Firm` to `⊤` allows `.c10_10` to
block `{.c0_20}`. -/
theorem not_isStableSet_top_example1Worker :
    example1Firm ≤ (⊤ : ChoiceFunction Example1Contract) ∧
      (⊤ : ChoiceFunction Example1Contract).IsPlott ∧
      IsStableSet example1Firm example1Worker {.c0_20} ∧
      ¬ IsStableSet (⊤ : ChoiceFunction Example1Contract) example1Worker {.c0_20} := by
  have h020 : IsStableSet example1Worker example1Firm {.c0_20} :=
    isStableSet_example1_iff.mpr (Or.inl rfl)
  have h1010 : IsStableSet example1Worker example1Firm {.c10_10} :=
    isStableSet_example1_iff.mpr (Or.inr (Or.inl rfl))
  have hc0_firm : Example1Contract.c0_20 ∈ example1Firm {.c0_20, .c10_10} := by
    rw [← example1Firm_closure_interval_counterexample.1, h020.apply_right]
    exact Set.mem_singleton _
  have hc0_notW : Example1Contract.c0_20 ∉ example1Worker {.c10_10, .c0_20} := by
    have hnb := (isStableSet_def.mp h1010).2
    rw [hasNoBlockingContract_def] at hnb
    rcases hnb .c0_20 (by simp) with hW | hF
    · exact hW
    · rw [Set.union_comm] at hF
      exact (hF hc0_firm).elim
  have hW_sub : example1Worker {.c10_10, .c0_20} ⊆ {.c10_10} := by
    intro x hx
    rcases example1Worker.apply_subset {.c10_10, .c0_20} hx with h | h
    · exact h
    · exact (hc0_notW ((Set.mem_singleton_iff.mp h) ▸ hx)).elim
  have hW_eq : example1Worker {.c10_10, .c0_20} = {.c10_10} := by
    rw [← ChoiceFunction.isOutcast_def.mp isPlott_example1Worker.isOutcast hW_sub
      (Set.singleton_subset_iff.mpr (by simp)), h1010.apply_left]
  refine ⟨le_top, ChoiceFunction.isPlott_top, h020.symm, ?_⟩
  intro hSt
  rw [isStableSet_def, hasNoBlockingContract_def] at hSt
  rcases hSt.2 .c10_10 (by simp) with h1 | h2
  · exact h1 (by simp)
  · apply h2
    rw [show ({.c0_20} : Set Example1Contract) ∪ {.c10_10} = {.c10_10, .c0_20} by
      rw [Set.union_comm]; rfl]
    rw [hW_eq]
    exact Set.mem_singleton _

end Consequences

end Papers.arxiv_2108_06786

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravanthi Chede, Anil Shukla, "Extending
   Merge Resolution to a Family of Proof Systems", arXiv:2112.11044,
   https://arxiv.org/abs/2112.11044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11044.EFregeTwoBit
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified Phase-1 / Phase-2 Simulation of `MRes-T` by `eFrege+∀red`

This module formalizes the positive simulation results of Section 5.3 of `arXiv:2112.11044`
(`samplepaper.tex:794-913`) using the two-bit encoding from `EFregeTwoBit`:

- Phase 1 (`phase1_certified`): given a shared-DAG `MRes-T` derivation together with propositional
  consistency certificates `d^u_a → d^u_b → (v^u_a ↔ v^u_b)` of total size `C` (possibly using
  auxiliary extension definitions `auxExts`) at `#`-union steps, derives
  `imps (lineStratHyps Φ i) (liftClauseFormula C_i)` for every line `i` in size
  `C + poly(|π|, |Φ|)`.
- Phase 2 (`phase2_forall_red`): eliminates universal variables right-to-left via `∀red`.
- `theorem_simulation_certified`: sharp certified polynomial simulation of `MRes-T` by
  `eFrege+∀red`.
- `efregeAllRed_simulates_mresT_unbounded` and `efregeAllRed_simulates_mresR_unbounded`:
  unconditional (unbounded-size) simulation of `MRes-T` and `MRes-R` by `eFrege+∀red`.

## Main definitions

- `Papers.arxiv_2112_11044.unionConsFormula`: consistency formula at a `#`-union step.
- `Papers.arxiv_2112_11044.HasConsistencyCert`: propositional consistency certificate bundle.

## Main results

- `Papers.arxiv_2112_11044.phase1_certified`, `Papers.arxiv_2112_11044.phase2_forall_red`:
  certified two-phase simulation.
- `Papers.arxiv_2112_11044.theorem_simulation_certified`: polynomial simulation given
  consistency certificates.
- `Papers.arxiv_2112_11044.efregeAllRed_simulates_mresT_unbounded`,
  `Papers.arxiv_2112_11044.efregeAllRed_simulates_mresR_unbounded`: unconditional simulation.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

universe u v

section CertifiedSimulation

variable {V : Type v} [DecidableEq V]

/-- Consistency formula at a `#`-union step `(a, b)` for universal index `ui`:
`d^u_a → (d^u_b → (v^u_a ↔ v^u_b))`. -/
@[expose] def unionConsFormula (r ui a b : ℕ) : Formula (V ⊕ ℕ) :=
  .imp (dAtom r ui a) (.imp (dAtom r ui b) (propIff (vAtom r ui a) (vAtom r ui b)))

/-- Helper: two-step left subset inclusion `L₁ ⊆ (L₁ ++ L₂) ++ L₃`. -/
private theorem subset_append_left₂ {α : Type*} {L₁ L₂ L₃ : List α} :
    L₁ ⊆ (L₁ ++ L₂) ++ L₃ :=
  List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)

/-- Helper: propositional step for an `ite` node on the `¬x` (left) branch:
from `d_i ↔ (x ∧ d_b) ∨ (¬x ∧ d_a)`, `v_i ↔ (x ∧ v_b) ∨ (¬x ∧ v_a)`, `¬x`, and
`d_i → (u ↔ v_i)`, derive `d_a → (u ↔ v_a)` in constant Frege size. -/
private theorem deriv_ite_left {W : Type*} {Γ : List (Formula W)}
    {x u d_a d_b d_i v_a v_b v_i : Formula W}
    (hd : propIff d_i (.or (.and x d_b) (.and (Proposition.neg x) d_a)) ∈ Γ)
    (hv : propIff v_i (.or (.and x v_b) (.and (Proposition.neg x) v_a)) ∈ Γ)
    (hnx : Proposition.neg x ∈ Γ)
    (hi : .imp d_i (propIff u v_i) ∈ Γ) :
    DerivableInSize Γ (.imp d_a (propIff u v_a)) 160000 := by
  have hbody : DerivableInSize (Γ ++ [d_a]) (propIff u v_a) 8000 := by
    have hdi : DerivableInSize (Γ ++ [d_a]) d_i 11 := by
      have h1 : DerivableInSize (Γ ++ [d_a]) (.and (Proposition.neg x) d_a) 5 :=
        derivAndI (.hyp (List.mem_append_left _ hnx)) (.hyp (by simp))
      exact (derivIffMPR (.hyp (List.mem_append_left _ hd)) (derivOrIR _ h1)).mono (by omega)
    have huvi : DerivableInSize (Γ ++ [d_a]) (propIff u v_i) 13 :=
      ((DerivableInSize.hyp (List.mem_append_left _ hi)).mp hdi).mono (by omega)
    have h1 : DerivableInSize ((Γ ++ [d_a]) ++ [u]) v_a 350 := by
      have hvi : DerivableInSize ((Γ ++ [d_a]) ++ [u]) v_i 17 :=
        (derivIffMP (derivMonoHyp huvi (List.subset_append_left _ _))
          (.hyp (by simp))).mono (by omega)
      have hor : DerivableInSize ((Γ ++ [d_a]) ++ [u])
          (.or (.and x v_b) (.and (Proposition.neg x) v_a)) 21 :=
        (derivIffMP (.hyp (by simp [hv])) hvi).mono (by omega)
      have hL : DerivableInSize (((Γ ++ [d_a]) ++ [u]) ++ [.and x v_b]) v_a 13 := by
        have hhyp : DerivableInSize (((Γ ++ [d_a]) ++ [u]) ++ [.and x v_b]) (.and x v_b) 1 :=
          .hyp (by simp)
        have hx : DerivableInSize (((Γ ++ [d_a]) ++ [u]) ++ [.and x v_b]) x 3 := derivAndEL hhyp
        have hbot : DerivableInSize (((Γ ++ [d_a]) ++ [u]) ++ [.and x v_b]) ⊥ 5 :=
          ((DerivableInSize.hyp (by simp [hnx])).mp hx).mono (by omega)
        exact derivExFalso v_a hbot
      have hR : DerivableInSize (((Γ ++ [d_a]) ++ [u]) ++ [.and (Proposition.neg x) v_a]) v_a 3 :=
        derivAndER (.hyp (by simp) : DerivableInSize _ (.and (Proposition.neg x) v_a) 1)
      exact (derivOrE hor hL hR).mono (by omega)
    have h2 : DerivableInSize ((Γ ++ [d_a]) ++ [v_a]) u 30 := by
      have hand : DerivableInSize ((Γ ++ [d_a]) ++ [v_a]) (.and (Proposition.neg x) v_a) 5 :=
        derivAndI (.hyp (by simp [hnx])) (.hyp (by simp))
      have hvi : DerivableInSize ((Γ ++ [d_a]) ++ [v_a]) v_i 11 :=
        (derivIffMPR (.hyp (by simp [hv])) (derivOrIR (.and x v_b) hand)).mono (by omega)
      exact (derivIffMPR (derivMonoHyp huvi (List.subset_append_left _ _)) hvi).mono (by omega)
    exact (derivIffI h1 h2).mono (by omega)
  exact (derivDeduct hbody).mono (by omega)

/-- Helper: propositional step for an `ite` node on the `x` (right) branch. -/
private theorem deriv_ite_right {W : Type*} {Γ : List (Formula W)}
    {x u d_a d_b d_i v_a v_b v_i : Formula W}
    (hd : propIff d_i (.or (.and x d_b) (.and (Proposition.neg x) d_a)) ∈ Γ)
    (hv : propIff v_i (.or (.and x v_b) (.and (Proposition.neg x) v_a)) ∈ Γ)
    (hx : x ∈ Γ)
    (hi : .imp d_i (propIff u v_i) ∈ Γ) :
    DerivableInSize Γ (.imp d_b (propIff u v_b)) 160000 := by
  have hbody : DerivableInSize (Γ ++ [d_b]) (propIff u v_b) 8000 := by
    have hdi : DerivableInSize (Γ ++ [d_b]) d_i 11 := by
      have h1 : DerivableInSize (Γ ++ [d_b]) (.and x d_b) 5 :=
        derivAndI (.hyp (List.mem_append_left _ hx)) (.hyp (by simp))
      exact (derivIffMPR (.hyp (List.mem_append_left _ hd)) (derivOrIL _ h1)).mono (by omega)
    have huvi : DerivableInSize (Γ ++ [d_b]) (propIff u v_i) 13 :=
      ((DerivableInSize.hyp (List.mem_append_left _ hi)).mp hdi).mono (by omega)
    have h1 : DerivableInSize ((Γ ++ [d_b]) ++ [u]) v_b 350 := by
      have hvi : DerivableInSize ((Γ ++ [d_b]) ++ [u]) v_i 17 :=
        (derivIffMP (derivMonoHyp huvi (List.subset_append_left _ _))
          (.hyp (by simp))).mono (by omega)
      have hor : DerivableInSize ((Γ ++ [d_b]) ++ [u])
          (.or (.and x v_b) (.and (Proposition.neg x) v_a)) 21 :=
        (derivIffMP (.hyp (by simp [hv])) hvi).mono (by omega)
      have hL : DerivableInSize (((Γ ++ [d_b]) ++ [u]) ++ [.and x v_b]) v_b 3 :=
        derivAndER (.hyp (by simp) : DerivableInSize _ (.and x v_b) 1)
      have hR : DerivableInSize
          (((Γ ++ [d_b]) ++ [u]) ++ [.and (Proposition.neg x) v_a]) v_b 13 := by
        have hnx : DerivableInSize (((Γ ++ [d_b]) ++ [u]) ++ [.and (Proposition.neg x) v_a])
            (Proposition.neg x) 3 :=
          derivAndEL (.hyp (by simp) : DerivableInSize _ (.and (Proposition.neg x) v_a) 1)
        have hbot : DerivableInSize (((Γ ++ [d_b]) ++ [u]) ++ [.and (Proposition.neg x) v_a]) ⊥ 5 :=
          (hnx.mp (.hyp (by simp [hx]))).mono (by omega)
        exact derivExFalso v_b hbot
      exact (derivOrE hor hL hR).mono (by omega)
    have h2 : DerivableInSize ((Γ ++ [d_b]) ++ [v_b]) u 30 := by
      have hand : DerivableInSize ((Γ ++ [d_b]) ++ [v_b]) (.and x v_b) 5 :=
        derivAndI (.hyp (by simp [hx])) (.hyp (by simp))
      have hvi : DerivableInSize ((Γ ++ [d_b]) ++ [v_b]) v_i 11 :=
        (derivIffMPR (.hyp (by simp [hv])) (derivOrIL (.and (Proposition.neg x) v_a) hand)).mono
          (by omega)
      exact (derivIffMPR (derivMonoHyp huvi (List.subset_append_left _ _)) hvi).mono (by omega)
    exact (derivIffI h1 h2).mono (by omega)
  exact (derivDeduct hbody).mono (by omega)

/-- Helper: propositional step for a `#`-union node on the left branch `a` (unconditional — needs
no consistency certificate!). -/
private theorem deriv_union_left {W : Type*} {Γ : List (Formula W)}
    {u d_a d_b d_i v_a v_b v_i : Formula W}
    (hd : propIff d_i (.or d_a d_b) ∈ Γ)
    (hv : propIff v_i (.or (.and d_a v_a) (.and (Proposition.neg d_a) v_b)) ∈ Γ)
    (hi : .imp d_i (propIff u v_i) ∈ Γ) :
    DerivableInSize Γ (.imp d_a (propIff u v_a)) 160000 := by
  have hbody : DerivableInSize (Γ ++ [d_a]) (propIff u v_a) 8000 := by
    have hdi : DerivableInSize (Γ ++ [d_a]) d_i 7 :=
      (derivIffMPR (.hyp (by simp [hd]))
        (derivOrIL d_b (.hyp (by simp) : DerivableInSize _ d_a 1))).mono (by omega)
    have huvi : DerivableInSize (Γ ++ [d_a]) (propIff u v_i) 9 :=
      ((DerivableInSize.hyp (by simp [hi])).mp hdi).mono (by omega)
    have h1 : DerivableInSize ((Γ ++ [d_a]) ++ [u]) v_a 350 := by
      have hvi : DerivableInSize ((Γ ++ [d_a]) ++ [u]) v_i 13 :=
        (derivIffMP (derivMonoHyp huvi (List.subset_append_left _ _))
          (.hyp (by simp))).mono (by omega)
      have hor : DerivableInSize ((Γ ++ [d_a]) ++ [u])
          (.or (.and d_a v_a) (.and (Proposition.neg d_a) v_b)) 17 :=
        (derivIffMP (.hyp (by simp [hv])) hvi).mono (by omega)
      have hL : DerivableInSize (((Γ ++ [d_a]) ++ [u]) ++ [.and d_a v_a]) v_a 3 :=
        derivAndER (.hyp (by simp) : DerivableInSize _ (.and d_a v_a) 1)
      have hR : DerivableInSize
          (((Γ ++ [d_a]) ++ [u]) ++ [.and (Proposition.neg d_a) v_b]) v_a 13 := by
        have hnda : DerivableInSize
            (((Γ ++ [d_a]) ++ [u]) ++ [.and (Proposition.neg d_a) v_b]) (Proposition.neg d_a) 3 :=
          derivAndEL (.hyp (by simp) : DerivableInSize _ (.and (Proposition.neg d_a) v_b) 1)
        have hbot : DerivableInSize
            (((Γ ++ [d_a]) ++ [u]) ++ [.and (Proposition.neg d_a) v_b]) ⊥ 5 :=
          (hnda.mp (.hyp (by simp))).mono (by omega)
        exact derivExFalso v_a hbot
      exact (derivOrE hor hL hR).mono (by omega)
    have h2 : DerivableInSize ((Γ ++ [d_a]) ++ [v_a]) u 30 := by
      have hand : DerivableInSize ((Γ ++ [d_a]) ++ [v_a]) (.and d_a v_a) 5 :=
        derivAndI (.hyp (by simp)) (.hyp (by simp))
      have hvi : DerivableInSize ((Γ ++ [d_a]) ++ [v_a]) v_i 11 :=
        (derivIffMPR (.hyp (by simp [hv]))
          (derivOrIL (.and (Proposition.neg d_a) v_b) hand)).mono (by omega)
      exact (derivIffMPR (derivMonoHyp huvi (List.subset_append_left _ _)) hvi).mono (by omega)
    exact (derivIffI h1 h2).mono (by omega)
  exact (derivDeduct hbody).mono (by omega)

/-- Helper: propositional step for a `#`-union node on the right branch `b`, using the consistency
certificate `d_a → d_b → (v_a ↔ v_b)`. -/
private theorem deriv_union_right {W : Type*} {Γ : List (Formula W)}
    {u d_a d_b d_i v_a v_b v_i : Formula W}
    (hd : propIff d_i (.or d_a d_b) ∈ Γ)
    (hv : propIff v_i (.or (.and d_a v_a) (.and (Proposition.neg d_a) v_b)) ∈ Γ)
    (hi : .imp d_i (propIff u v_i) ∈ Γ)
    (hcons : .imp d_a (.imp d_b (propIff v_a v_b)) ∈ Γ) :
    DerivableInSize Γ (.imp d_b (propIff u v_b)) 6600000 := by
  have hbody : DerivableInSize (Γ ++ [d_b]) (propIff u v_b) 330000 := by
    have hdi : DerivableInSize (Γ ++ [d_b]) d_i 7 :=
      (derivIffMPR (.hyp (by simp [hd]))
        (derivOrIR d_a (.hyp (by simp) : DerivableInSize _ d_b 1))).mono (by omega)
    have huvi : DerivableInSize (Γ ++ [d_b]) (propIff u v_i) 9 :=
      ((DerivableInSize.hyp (by simp [hi])).mp hdi).mono (by omega)
    have hPos : DerivableInSize ((Γ ++ [d_b]) ++ [d_a]) (propIff u v_b) 8000 := by
      have hvab : DerivableInSize ((Γ ++ [d_b]) ++ [d_a]) (propIff v_a v_b) 5 :=
        (((DerivableInSize.hyp (by simp [hcons]) :
            DerivableInSize _ (.imp d_a (.imp d_b (propIff v_a v_b))) 1).mp
          (.hyp (by simp))).mp (.hyp (by simp))).mono (by omega)
      have h1 : DerivableInSize (((Γ ++ [d_b]) ++ [d_a]) ++ [u]) v_b 350 := by
        have hvi : DerivableInSize (((Γ ++ [d_b]) ++ [d_a]) ++ [u]) v_i 13 :=
          (derivIffMP (derivMonoHyp huvi subset_append_left₂) (.hyp (by simp))).mono (by omega)
        have hor : DerivableInSize (((Γ ++ [d_b]) ++ [d_a]) ++ [u])
            (.or (.and d_a v_a) (.and (Proposition.neg d_a) v_b)) 17 :=
          (derivIffMP (.hyp (by simp [hv])) hvi).mono (by omega)
        have hL : DerivableInSize ((((Γ ++ [d_b]) ++ [d_a]) ++ [u]) ++ [.and d_a v_a]) v_b 12 := by
          have hva : DerivableInSize
              ((((Γ ++ [d_b]) ++ [d_a]) ++ [u]) ++ [.and d_a v_a]) v_a 3 :=
            derivAndER (.hyp (by simp) : DerivableInSize _ (.and d_a v_a) 1)
          exact (derivIffMP (derivMonoHyp hvab subset_append_left₂) hva).mono (by omega)
        have hR : DerivableInSize
            ((((Γ ++ [d_b]) ++ [d_a]) ++ [u]) ++ [.and (Proposition.neg d_a) v_b]) v_b 3 :=
          derivAndER (.hyp (by simp) : DerivableInSize _ (.and (Proposition.neg d_a) v_b) 1)
        exact (derivOrE hor hL hR).mono (by omega)
      have h2 : DerivableInSize (((Γ ++ [d_b]) ++ [d_a]) ++ [v_b]) u 35 := by
        have hva : DerivableInSize (((Γ ++ [d_b]) ++ [d_a]) ++ [v_b]) v_a 10 :=
          (derivIffMPR (derivMonoHyp hvab (List.subset_append_left _ _))
            (.hyp (by simp))).mono (by omega)
        have hand : DerivableInSize (((Γ ++ [d_b]) ++ [d_a]) ++ [v_b]) (.and d_a v_a) 15 :=
          (derivAndI (.hyp (by simp)) hva).mono (by omega)
        have hvi : DerivableInSize (((Γ ++ [d_b]) ++ [d_a]) ++ [v_b]) v_i 21 :=
          (derivIffMPR (.hyp (by simp [hv]))
            (derivOrIL (.and (Proposition.neg d_a) v_b) hand)).mono (by omega)
        exact (derivIffMPR (derivMonoHyp huvi subset_append_left₂) hvi).mono (by omega)
      exact (derivIffI h1 h2).mono (by omega)
    have hNeg : DerivableInSize ((Γ ++ [d_b]) ++ [Proposition.neg d_a]) (propIff u v_b) 8000 := by
      have h1 : DerivableInSize (((Γ ++ [d_b]) ++ [Proposition.neg d_a]) ++ [u]) v_b 350 := by
        have hvi : DerivableInSize (((Γ ++ [d_b]) ++ [Proposition.neg d_a]) ++ [u]) v_i 13 :=
          (derivIffMP (derivMonoHyp huvi subset_append_left₂) (.hyp (by simp))).mono (by omega)
        have hor : DerivableInSize (((Γ ++ [d_b]) ++ [Proposition.neg d_a]) ++ [u])
            (.or (.and d_a v_a) (.and (Proposition.neg d_a) v_b)) 17 :=
          (derivIffMP (.hyp (by simp [hv])) hvi).mono (by omega)
        have hL : DerivableInSize
            ((((Γ ++ [d_b]) ++ [Proposition.neg d_a]) ++ [u]) ++ [.and d_a v_a]) v_b 13 := by
          have hda : DerivableInSize
              ((((Γ ++ [d_b]) ++ [Proposition.neg d_a]) ++ [u]) ++ [.and d_a v_a]) d_a 3 :=
            derivAndEL (.hyp (by simp) : DerivableInSize _ (.and d_a v_a) 1)
          have hbot : DerivableInSize
              ((((Γ ++ [d_b]) ++ [Proposition.neg d_a]) ++ [u]) ++ [.and d_a v_a]) ⊥ 5 :=
            ((DerivableInSize.hyp (by simp)).mp hda).mono (by omega)
          exact derivExFalso v_b hbot
        have hR : DerivableInSize
            ((((Γ ++ [d_b]) ++ [Proposition.neg d_a]) ++ [u]) ++ [.and (Proposition.neg d_a) v_b])
              v_b 3 :=
          derivAndER (.hyp (by simp) : DerivableInSize _ (.and (Proposition.neg d_a) v_b) 1)
        exact (derivOrE hor hL hR).mono (by omega)
      have h2 : DerivableInSize (((Γ ++ [d_b]) ++ [Proposition.neg d_a]) ++ [v_b]) u 30 := by
        have hand : DerivableInSize (((Γ ++ [d_b]) ++ [Proposition.neg d_a]) ++ [v_b])
            (.and (Proposition.neg d_a) v_b) 5 :=
          derivAndI (.hyp (by simp)) (.hyp (by simp))
        have hvi : DerivableInSize (((Γ ++ [d_b]) ++ [Proposition.neg d_a]) ++ [v_b]) v_i 11 :=
          (derivIffMPR (.hyp (by simp [hv])) (derivOrIR (.and d_a v_a) hand)).mono (by omega)
        exact (derivIffMPR (derivMonoHyp huvi subset_append_left₂) hvi).mono (by omega)
      exact (derivIffI h1 h2).mono (by omega)
    exact (derivCaseSplit hPos hNeg).mono (by omega)
  exact (derivDeduct hbody).mono (by omega)

/-- Phase-2 universal elimination step: given `imps (Δ ++ [d → (u ↔ v)]) ⊥` proved in `L` and
the `∀red` side condition on `u`, derive `imps Δ ⊥` in `EFregeAllRed` with at most
`2 + 10 * (Δ.length + 1) * (400 + 45 * Δ.length)` new lines. -/
private theorem phase2_step {Φ : PCNF V} {exts : List (EFregeAllRed.QExtDef V)}
    {L : List (Formula (V ⊕ ℕ))} (hL : EFregeAllRed.IsProof Φ exts L)
    {Δ : List (Formula (V ⊕ ℕ))} {d v : Formula (V ⊕ ℕ)} {u : V}
    (hmem : imps (Δ ++ [.imp d (propIff (.atom (Sum.inl u)) v)]) ⊥ ∈ L)
    (hside : EFregeAllRed.AllRedSideCond Φ exts u
      (imps (Δ ++ [.imp d (propIff (.atom (Sum.inl u)) v)]) ⊥))
    (hnoU_Δ : ∀ δ ∈ Δ, Sum.inl u ∉ propVars δ)
    (hnoU_d : Sum.inl u ∉ propVars d)
    (hnoU_v : Sum.inl u ∉ propVars v) :
    ∃ L', EFregeAllRed.IsProof Φ exts L' ∧
      imps Δ ⊥ ∈ L' ∧
      L'.length ≤ L.length + 2 + 10 * (Δ.length + 1) * (400 + 45 * Δ.length) := by
  have hsubst_fix : ∀ (b : Bool) (φ : Formula (V ⊕ ℕ)), Sum.inl u ∉ propVars φ →
      substVar (Sum.inl u) (if b then ⊤ else ⊥) φ = φ := by
    intro b φ
    induction φ with
    | atom w =>
      intro hnot
      have hne : w ≠ Sum.inl u := fun h ↦ hnot (by simp [h])
      simp [hne]
    | falsum => intro _; rfl
    | and a c iha ihc =>
      intro hnot
      simp only [propVars_and, Finset.mem_union, not_or] at hnot
      rw [substVar_and]
      exact congrArg₂ Proposition.and (iha hnot.1) (ihc hnot.2)
    | or a c iha ihc =>
      intro hnot
      simp only [propVars_or, Finset.mem_union, not_or] at hnot
      rw [substVar_or]
      exact congrArg₂ Proposition.or (iha hnot.1) (ihc hnot.2)
    | imp a c iha ihc =>
      intro hnot
      simp only [propVars_imp, Finset.mem_union, not_or] at hnot
      rw [substVar_imp]
      exact congrArg₂ Proposition.imp (iha hnot.1) (ihc hnot.2)
  have hsubEq : ∀ b : Bool,
      substVar (Sum.inl u) (if b then ⊤ else ⊥)
        (imps (Δ ++ [.imp d (propIff (.atom (Sum.inl u)) v)]) ⊥) =
      imps (Δ ++ [.imp d (propIff (if b then ⊤ else ⊥) v)]) ⊥ := by
    intro b
    rw [substVar_eq_subst, subst_imps, List.map_append, List.map_singleton]
    have hmapΔ : Δ.map (·.subst fun x ↦ if x = Sum.inl u then (if b then ⊤ else ⊥) else .atom x) =
        Δ := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map]
        exact hsubst_fix b _ (hnoU_Δ _ (List.getElem_mem h2))
    rw [hmapΔ]
    congr 1
    simp only [subst_imp, subst_propIff, subst_atom, ↓reduceIte]
    rw [show d.subst (fun x ↦ if x = Sum.inl u then (if b then ⊤ else ⊥) else .atom x) = d from
          hsubst_fix b d hnoU_d,
        show v.subst (fun x ↦ if x = Sum.inl u then (if b then ⊤ else ⊥) else .atom x) = v from
          hsubst_fix b v hnoU_v]
  let f0 := imps (Δ ++ [.imp d (propIff ⊥ v)]) ⊥
  let f1 := imps (Δ ++ [.imp d (propIff ⊤ v)]) ⊥
  have hL1 : EFregeAllRed.IsProof Φ exts (f0 :: L) := by
    have := hL.allRed false hmem hside
    have heq := hsubEq false
    simp only [Bool.false_eq_true, ↓reduceIte] at heq
    simpa [f0, heq] using this
  have hL2 : EFregeAllRed.IsProof Φ exts (f1 :: f0 :: L) := by
    have := hL1.allRed true (List.mem_cons_of_mem _ hmem) hside
    have heq := hsubEq true
    simp only [↓reduceIte] at heq
    simpa [f1, heq] using this
  let Γbase := (Φ.matrix.map liftClauseFormula ++ exts.map EFregeAllRed.QExtDef.formula) ++
    (f1 :: f0 :: L)
  have hf0 : f0 ∈ Γbase := List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hf1 : f1 ∈ Γbase := List.mem_append_right _ List.mem_cons_self
  have hImpsSplit : ∀ (Γ₀ : List (Formula (V ⊕ ℕ))) (a : Formula (V ⊕ ℕ)),
      imps (Γ₀ ++ [a]) ⊥ = imps Γ₀ (.imp a ⊥) := by
    intro Γ₀ a
    induction Γ₀ with
    | nil => rfl
    | cons x Γ₀ ih => simp [imps_cons, ih]
  have hbot : DerivableInSize (Γbase ++ Δ) ⊥ (400 + 45 * Δ.length) := by
    have hPos : DerivableInSize ((Γbase ++ Δ) ++ [v]) ⊥ (17 + 2 * Δ.length) := by
      have hf1' : DerivableInSize ((Γbase ++ Δ) ++ [v])
          (imps Δ (.imp (.imp d (propIff ⊤ v)) ⊥)) 1 :=
        (hImpsSplit Δ _).symm ▸ (.hyp (by simp [hf1]) : DerivableInSize _ f1 1)
      have hf1Δ : DerivableInSize ((Γbase ++ Δ) ++ [v])
          (.imp (.imp d (propIff ⊤ v)) ⊥) (1 + 2 * Δ.length) :=
        (derivImpsElim hf1' (k := 1) fun δ hδ ↦ .hyp (by simp [hδ])).mono (by omega)
      have hiff : DerivableInSize ((Γbase ++ Δ) ++ [v]) (propIff ⊤ v) 13 :=
        (derivAndI ((DerivableInSize.hyp (by simp)).lift ⊤)
          ((derivTop _).lift v)).mono (by omega)
      exact (hf1Δ.mp (hiff.lift d)).mono (by omega)
    have hNeg : DerivableInSize ((Γbase ++ Δ) ++ [Proposition.neg v]) ⊥ (15 + 2 * Δ.length) := by
      have hf0' : DerivableInSize ((Γbase ++ Δ) ++ [Proposition.neg v])
          (imps Δ (.imp (.imp d (propIff ⊥ v)) ⊥)) 1 :=
        (hImpsSplit Δ _).symm ▸ (.hyp (by simp [hf0]) : DerivableInSize _ f0 1)
      have hf0Δ : DerivableInSize ((Γbase ++ Δ) ++ [Proposition.neg v])
          (.imp (.imp d (propIff ⊥ v)) ⊥) (1 + 2 * Δ.length) :=
        (derivImpsElim hf0' (k := 1) fun δ hδ ↦ .hyp (by simp [hδ])).mono (by omega)
      have hiff : DerivableInSize ((Γbase ++ Δ) ++ [Proposition.neg v]) (propIff ⊥ v) 11 :=
        (derivAndI (derivEfq _ v) (.hyp (by simp))).mono (by omega)
      exact (hf0Δ.mp (hiff.lift d)).mono (by omega)
    have hv : DerivableInSize (Γbase ++ Δ) v (302 + 40 * Δ.length) :=
      (derivByContra hNeg).mono (by omega)
    exact (derivCut1 hv hPos).mono (by omega)
  obtain ⟨M, hM, hMemM, hLenM⟩ := derivDeductList hbot
  obtain ⟨M', hP', hM'len, hSubM⟩ := hL2.appendFrege hM
  refine ⟨M' ++ (f1 :: f0 :: L), hP', hSubM _ hMemM, ?_⟩
  simp only [List.length_append, List.length_cons]
  omega

/-- **Phase 2 (`samplepaper.tex:875-903`)**: Given an `EFregeAllRed` proof over
`auxExts ++ buildTwoBitExts Φ steps` containing `imps (lineStratHyps Φ mIdx) ⊥`, universal
reduction eliminates all universal variables right-to-left and derives `⊥` in `O(r^3)` lines. -/
theorem phase2_forall_red {Φ : PCNF V} (hΦ : Φ.WellFormed) {steps : List (MResStep V)}
    {auxExts : List (EFregeAllRed.QExtDef V)}
    {mIdx : ℕ} (hmIdx : mIdx < steps.length)
    {L : List (Formula (V ⊕ ℕ))}
    (hL : EFregeAllRed.IsProof Φ (auxExts ++ buildTwoBitExts Φ steps) L)
    (hmem : imps (lineStratHyps Φ mIdx) ⊥ ∈ L) :
    ∃ L', EFregeAllRed.IsProof Φ (auxExts ++ buildTwoBitExts Φ steps) L' ∧
      (⊥ : Formula (V ⊕ ℕ)) ∈ L' ∧
      L'.length ≤ L.length + (univList Φ).length *
        (2 + 10 * ((univList Φ).length + 1) * (400 + 45 * (univList Φ).length)) := by
  let U := univList Φ
  let r := U.length
  let exts := auxExts ++ buildTwoBitExts Φ steps
  have hAux : ∀ k (hk : k ≤ r),
      ∃ L', EFregeAllRed.IsProof Φ exts L' ∧
        imps (((List.finRange r).take k).map fun ui ↦ stratHyp r ui.1 mIdx (U[ui.1]'ui.2)) ⊥ ∈ L' ∧
        L'.length ≤ L.length + (r - k) * (2 + 10 * (r + 1) * (400 + 45 * r)) := by
    intro k hk
    suffices ∀ d (hd : d ≤ r),
        ∃ L', EFregeAllRed.IsProof Φ exts L' ∧
          imps (((List.finRange r).take (r - d)).map fun ui ↦
            stratHyp r ui.1 mIdx (U[ui.1]'ui.2)) ⊥ ∈ L' ∧
          L'.length ≤ L.length + d * (2 + 10 * (r + 1) * (400 + 45 * r)) by
      have h := this (r - k) (Nat.sub_le r k)
      have heq : r - (r - k) = k := Nat.sub_sub_self hk
      rw [heq] at h
      exact h
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨L, hL, ?_, by simp⟩
      have htk : (List.finRange r).take (r - 0) = List.finRange r := by
        simp [List.take_of_length_le]
      rw [htk]
      have hEq : ((List.finRange r).map fun ui ↦ stratHyp r ui.1 mIdx (U[ui.1]'ui.2)) =
          lineStratHyps Φ mIdx :=
        List.ext_getElem (by simp [r, U]) (fun j hj1 hj2 ↦ by simp [r, U])
      rwa [hEq]
    | succ d ih =>
      intro hd
      obtain ⟨L₁, hL₁, hmem₁, hlen₁⟩ := ih (Nat.le_of_succ_le hd)
      set k' := r - (d + 1)
      have hk'lt : k' < r := by omega
      have htake : (List.finRange r).take (r - d) =
          (List.finRange r).take k' ++ [⟨k', hk'lt⟩] := by
        have heq : r - d = k' + 1 := by omega
        rw [heq, List.take_succ_eq_append_getElem (by simp; omega)]
        simp [List.getElem_finRange]
      rw [htake, List.map_append, List.map_singleton] at hmem₁
      set Δ := ((List.finRange r).take k').map fun ui ↦ stratHyp r ui.1 mIdx (U[ui.1]'ui.2)
      set u := U[k']'hk'lt
      have huUniv : Φ.isUniversal u := mem_univList_iff.1 (List.getElem_mem hk'lt)
      have hmemExt := (mem_buildTwoBitExts_spec Φ steps).2 ⟨k', hk'lt⟩ mIdx hmIdx
      have hside : EFregeAllRed.AllRedSideCond Φ exts u
          (imps (Δ ++ [stratHyp r k' mIdx u]) ⊥) := by
        refine ⟨huUniv, ?_, ?_⟩
        · intro v hv
          rw [propVars_imps] at hv
          rcases hv with ⟨δ, hδ, hvδ⟩ | hvbot
          · rcases List.mem_append.1 hδ with hδΔ | hδS
            · obtain ⟨ui, hui, rfl⟩ := List.mem_map.1 hδΔ
              have huiLt : ui.1 < k' := by
                obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hui
                have hjlt : j < k' := by
                  have := List.length_take_le k' (List.finRange r); omega
                rw [List.getElem_take, List.getElem_finRange] at hget
                cases hget; exact hjlt
              simp only [propVars_stratHyp, Finset.mem_insert, Finset.mem_singleton,
                reduceCtorEq, false_or, or_false, Sum.inl.injEq] at hvδ
              subst hvδ
              exact ⟨PCNF.mem_prefixVars_iff.2
                (Or.inr (mem_univList_iff.1 (List.getElem_mem ui.2))),
                le_of_lt (univList_ltQ hΦ ui.2 hk'lt huiLt)⟩
            · simp only [List.mem_singleton] at hδS; subst hδS
              simp only [propVars_stratHyp, Finset.mem_insert, Finset.mem_singleton,
                reduceCtorEq, false_or, or_false, Sum.inl.injEq] at hvδ
              subst hvδ
              exact ⟨PCNF.mem_prefixVars_iff.2 (Or.inr huUniv), le_rfl⟩
          · simp at hvbot
        · intro m hm
          rw [propVars_imps] at hm
          rcases hm with ⟨δ, hδ, hmδ⟩ | hmbot
          · rcases List.mem_append.1 hδ with hδΔ | hδS
            · obtain ⟨ui, hui, rfl⟩ := List.mem_map.1 hδΔ
              have huiLt : ui.1 < k' := by
                obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hui
                have hjlt : j < k' := by
                  have := List.length_take_le k' (List.finRange r); omega
                rw [List.getElem_take, List.getElem_finRange] at hget
                cases hget; exact hjlt
              simp only [propVars_stratHyp, Finset.mem_insert, Finset.mem_singleton,
                reduceCtorEq, false_or, Sum.inr.injEq] at hmδ
              have hle : Φ.varIndex (U[ui.1]'ui.2) ≤ Φ.varIndex u :=
                le_of_lt (univList_ltQ hΦ ui.2 hk'lt huiLt)
              have hmUi := (mem_buildTwoBitExts_spec Φ steps).2 ui mIdx hmIdx
              rcases hmδ with rfl | rfl
              · refine ⟨_, List.mem_append_right _ hmUi.1, ?_, ?_⟩
                · rfl
                · exact hle
              · refine ⟨_, List.mem_append_right _ hmUi.2, ?_, ?_⟩
                · rfl
                · exact hle
            · simp only [List.mem_singleton] at hδS; subst hδS
              simp only [propVars_stratHyp, Finset.mem_insert, Finset.mem_singleton,
                reduceCtorEq, false_or, Sum.inr.injEq] at hmδ
              rcases hmδ with rfl | rfl
              · refine ⟨_, List.mem_append_right _ hmemExt.1, ?_, ?_⟩
                · rfl
                · exact le_rfl
              · refine ⟨_, List.mem_append_right _ hmemExt.2, ?_, ?_⟩
                · rfl
                · exact le_rfl
          · simp at hmbot
      have hnoU_Δ : ∀ δ ∈ Δ, Sum.inl u ∉ propVars δ := by
        intro δ hδ hmemU
        obtain ⟨ui, hui, rfl⟩ := List.mem_map.1 hδ
        have huiLt : ui.1 < k' := by
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hui
          have hjlt : j < k' := by
            have := List.length_take_le k' (List.finRange r); omega
          rw [List.getElem_take, List.getElem_finRange] at hget
          cases hget; exact hjlt
        simp only [propVars_stratHyp, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          false_or, or_false, Sum.inl.injEq] at hmemU
        have hlt := univList_ltQ hΦ ui.2 hk'lt huiLt
        have heq : (univList Φ)[k']'hk'lt = (univList Φ)[ui.1]'ui.2 := hmemU
        rw [heq] at hlt
        exact Nat.lt_irrefl _ hlt
      obtain ⟨L₂, hL₂, hmem₂, hlen₂⟩ := phase2_step hL₁ hmem₁ hside hnoU_Δ
        (by simp) (by simp)
      have hΔlen : Δ.length ≤ r := by
        simp only [Δ, List.length_map, List.length_take, List.length_finRange]; omega
      refine ⟨L₂, hL₂, hmem₂, ?_⟩
      have hstepLe : 2 + 10 * (Δ.length + 1) * (400 + 45 * Δ.length) ≤
          2 + 10 * (r + 1) * (400 + 45 * r) := by
        have h1 : Δ.length + 1 ≤ r + 1 := Nat.add_le_add_right hΔlen 1
        have h2 : 400 + 45 * Δ.length ≤ 400 + 45 * r :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 45 hΔlen) 400
        exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 10 h1) h2) 2
      calc L₂.length
          ≤ L₁.length + 2 + 10 * (Δ.length + 1) * (400 + 45 * Δ.length) := hlen₂
        _ ≤ (L.length + d * (2 + 10 * (r + 1) * (400 + 45 * r))) +
              (2 + 10 * (r + 1) * (400 + 45 * r)) := by omega
        _ = L.length + (d + 1) * (2 + 10 * (r + 1) * (400 + 45 * r)) := by ring
  obtain ⟨L', hL', hmem', hlen'⟩ := hAux 0 (Nat.zero_le r)
  simpa using ⟨L', hL', hmem', hlen'⟩

/-- A propositional `eFrege` consistency certificate of size `C` (with optional auxiliary extension
definitions `auxExts`) for a shared-DAG `MRes-T` derivation `lines` of `Φ`: a Frege proof from
`Φ.matrix` and `auxExts ++ buildTwoBitExts Φ steps` deriving `d^u_a → d^u_b → (v^u_a ↔ v^u_b)`
at every `#`-union step. -/
@[expose] def HasConsistencyCert (Φ : PCNF V) (lines : List (MResRLine V (tGraphRepr V)))
    (auxExts : List (EFregeAllRed.QExtDef V)) (C : ℕ) : Prop :=
  let steps := lines.map MResRLine.step
  let U := univList Φ
  let Γ := Φ.matrix.map liftClauseFormula ++
    (auxExts ++ buildTwoBitExts Φ steps).map EFregeAllRed.QExtDef.formula
  EFregeAllRed.ValidQExts Φ (auxExts ++ buildTwoBitExts Φ steps) ∧
  ∃ L : List (Formula (V ⊕ ℕ)),
    Frege.IsProof Γ L ∧ L.length ≤ C ∧
    ∀ i (hi : i < lines.length) a b x,
      (lines[i]'hi).step = .resStep a b x →
      ∀ ui : Fin U.length, Φ.ltQ (U[ui.1]'ui.2) x →
        unionConsFormula U.length ui.1 a b ∈ L

/-- Explicit polynomial bound per line for Phase 1 of the certified two-bit simulation. -/
@[expose] def phase1StepBound (n r : ℕ) : ℕ :=
  10 * (r + 1) * (10 * (2 * n + 1) *
    (20 * (r * 160001 + 4 * n + 3) + 2 + (r * 6600001 + 802 * n + 3)))

/-- Cubic upper bound on `phase1StepBound n r` when `n, r ≤ B` and `1 ≤ B`. -/
theorem phase1StepBound_le_cubic {n r B : ℕ} (hn : n ≤ B) (hr : r ≤ B) (hB : 1 ≤ B) :
    phase1StepBound n r ≤ 6000000000 * B ^ 3 := by
  simp only [phase1StepBound]
  have h1 : r + 1 ≤ 2 * B := by omega
  have h2 : 2 * n + 1 ≤ 3 * B := by omega
  have h3 : 20 * (r * 160001 + 4 * n + 3) + 2 +
      (r * 6600001 + 802 * n + 3) ≤ 10000000 * B := by omega
  calc 10 * (r + 1) * (10 * (2 * n + 1) *
        (20 * (r * 160001 + 4 * n + 3) + 2 + (r * 6600001 + 802 * n + 3)))
      ≤ 10 * (2 * B) * (10 * (3 * B) * (10000000 * B)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 10 h1)
          (Nat.mul_le_mul (Nat.mul_le_mul_left 10 h2) h3)
    _ = 6000000000 * B ^ 3 := by ring

/-- Helper: width of any clause whose variables belong to `Φ.prefixVars` is at most
`2 * Φ.prefixList.length`. -/
private theorem width_le_two_mul_prefix {Φ : PCNF V} {c : Clause V}
    (hc : ∀ l ∈ c, l.1 ∈ Φ.prefixVars) : c.width ≤ 2 * Φ.prefixList.length := by
  have hsub : c.toFinset ⊆ Φ.prefixVars.toFinset ×ˢ ({false, true} : Finset Bool) := by
    intro ⟨w, b⟩ hl
    rw [List.mem_toFinset] at hl
    exact Finset.mem_product.2 ⟨List.mem_toFinset.2 (hc _ hl), by cases b <;> simp⟩
  calc c.width = c.toFinset.card := rfl
    _ ≤ (Φ.prefixVars.toFinset ×ˢ ({false, true} : Finset Bool)).card := Finset.card_le_card hsub
    _ = Φ.prefixVars.toFinset.card * 2 := by rw [Finset.card_product]; simp
    _ ≤ Φ.prefixVars.length * 2 := Nat.mul_le_mul_right 2 (List.toFinset_card_le _)
    _ = 2 * Φ.prefixList.length := by rw [PCNF.prefixVars_length]; ring

/-- Helper: `liftClauseFormula` expanded as `imps`. -/
private theorem liftClauseFormula_eq_imps (c : Clause V) :
    liftClauseFormula c =
      imps (c.dedup.map fun l ↦ l.negFormula.subst fun x ↦ .atom (Sum.inl x)) ⊥ := by
  rw [liftClauseFormula_eq_subst, Clause.toFormula, subst_imps, List.map_map]
  rfl

/-- **Phase 1 (`ind_1_certified`)**: Given a valid `MRes-T` derivation `lines` of `Φ` together with
a propositional consistency certificate of size `C`, propositional `eFrege` derives
`imps (lineStratHyps Φ i) (liftClauseFormula C_i)` for every line `i` in total size at most
`C + lines.length * phase1StepBound Φ.prefixList.length (univList Φ).length`. -/
theorem phase1_certified {Φ : PCNF V} (hΦ : Φ.WellFormed)
    {lines : List (MResRLine V (tGraphRepr V))} (hproof : MResTProof Φ lines)
    {auxExts : List (EFregeAllRed.QExtDef V)} {C : ℕ}
    (hcert : HasConsistencyCert Φ lines auxExts C) :
    let steps := lines.map MResRLine.step
    let Γ := Φ.matrix.map liftClauseFormula ++
      (auxExts ++ buildTwoBitExts Φ steps).map EFregeAllRed.QExtDef.formula
    ∃ L : List (Formula (V ⊕ ℕ)),
      Frege.IsProof Γ L ∧
      (∀ i (hi : i < lines.length),
        imps (lineStratHyps Φ i) (liftClauseFormula (lines[i]'hi).clause) ∈ L) ∧
      L.length ≤ C + lines.length * phase1StepBound Φ.prefixList.length (univList Φ).length := by
  let steps := lines.map MResRLine.step
  let U := univList Φ
  let r := U.length
  let n := Φ.prefixList.length
  let Γ := Φ.matrix.map liftClauseFormula ++
    (auxExts ++ buildTwoBitExts Φ steps).map EFregeAllRed.QExtDef.formula
  obtain ⟨-, L₀, hL₀, hL₀len, hL₀cert⟩ := hcert
  have hstepsLen : steps.length = lines.length := by simp [steps]
  have hstepsGet : ∀ i (hi : i < lines.length), steps[i]'(by omega) = (lines[i]'hi).step :=
    fun i hi ↦ by simp [steps]
  have hExtInΓ : ∀ d ∈ buildTwoBitExts Φ steps, d.formula ∈ Γ := fun d hd ↦
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ hd))
  suffices hInd : ∀ k (hk : k ≤ lines.length),
      ∃ L : List (Formula (V ⊕ ℕ)),
        Frege.IsProof Γ L ∧
        (∀ φ ∈ L₀, φ ∈ L) ∧
        (∀ i (hi : i < k),
          imps (lineStratHyps Φ i)
            (liftClauseFormula (lines[i]'(Nat.lt_of_lt_of_le hi hk)).clause) ∈ L) ∧
        L.length ≤ L₀.length + k * phase1StepBound n r by
    obtain ⟨L, hL, -, hmem, hlen⟩ := hInd lines.length le_rfl
    exact ⟨L, hL, hmem, by dsimp only [n, r, U] at hlen; omega⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨L₀, hL₀, fun _ h ↦ h, fun _ hi ↦ (by cases hi), by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨L, hL, hSub₀, hPrev, hLenL⟩ := ih (Nat.le_of_succ_le hk)
    have hkLt : k < lines.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
    have hv := hproof k hkLt
    let Ck := (lines[k]'hkLt).clause
    let Δk := lineStratHyps Φ k
    let NegCk : List (Formula (V ⊕ ℕ)) :=
      Ck.dedup.map fun l ↦ l.negFormula.subst fun x ↦ .atom (Sum.inl x)
    have hΔkLen : Δk.length = r := lineStratHyps_length Φ k
    have hCkWidth : NegCk.length ≤ 2 * n := by
      have h1 : NegCk.length = Ck.width := by simp [NegCk, Clause.width, List.card_toFinset]
      rw [h1]
      exact width_le_two_mul_prefix fun l hl ↦
        PCNF.mem_prefixVars_iff.2 (Or.inl (hv.2.1 l hl))
    have hStep : DerivableInSize (Γ ++ L) (imps Δk (liftClauseFormula Ck))
        (phase1StepBound n r) := by
      rcases hst : (lines[k]'hkLt).step with c | ⟨a, b, x⟩
      · -- Case 1: Axiom download `c ∈ Φ.matrix`
        rw [mresRLineValid_axiomStep_iff hst] at hv
        obtain ⟨hcMem, hCeq, -⟩ := hv.2.2
        have hcWidth :
            (c.dedup.map fun l ↦
              l.negFormula.subst fun x ↦ (.atom (Sum.inl x) : Formula (V ⊕ ℕ))).length ≤
            2 * n := by
          have h1 :
              (c.dedup.map fun l ↦
                l.negFormula.subst fun x ↦ (.atom (Sum.inl x) : Formula (V ⊕ ℕ))).length =
              c.width := by simp [Clause.width, List.card_toFinset]
          rw [h1]
          exact width_le_two_mul_prefix fun l hl ↦ hΦ.closed_matrix c hcMem l hl
        have hBot : DerivableInSize (((Γ ++ L) ++ Δk) ++ NegCk) ⊥ (1 + 2 * n * 401) := by
          have hcHyp : DerivableInSize (((Γ ++ L) ++ Δk) ++ NegCk)
              (imps (c.dedup.map fun l ↦ l.negFormula.subst fun x ↦ .atom (Sum.inl x)) ⊥) 1 := by
            rw [← liftClauseFormula_eq_imps]
            exact .hyp (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hcMem)))))
          have hEl := derivImpsElim hcHyp (k := 400) fun δ hδ ↦ by
            obtain ⟨l, hlDed, rfl⟩ := List.mem_map.1 hδ
            have hl : l ∈ c := List.mem_dedup.1 hlDed
            rcases PCNF.mem_prefixVars_iff.1 (hΦ.closed_matrix c hcMem l hl) with hlEx | hlUn
            · have hlCk : l ∈ Ck := by
                change l ∈ (lines[k]'hkLt).clause
                rw [hCeq, PCNF.mem_existentialSubclause_iff]
                exact ⟨hl, hlEx⟩
              have hmemNeg : l.negFormula.subst (fun x ↦ .atom (Sum.inl x)) ∈ NegCk :=
                List.mem_map.2 ⟨l, List.mem_dedup.2 hlCk, rfl⟩
              exact (.hyp (List.mem_append_right _ hmemNeg) : DerivableInSize _ _ 1).mono (by omega)
            · obtain ⟨idx, hidx, hUget⟩ := List.mem_iff_getElem.1 (mem_univList_iff.2 hlUn)
              let ui : Fin r := ⟨idx, hidx⟩
              have hmemExt := (mem_buildTwoBitExts_spec Φ steps).2 ui k (by omega)
              have hstNode : stepToTNode Φ ((univList Φ)[ui.1]'ui.2) k (steps[k]'(by omega)) =
                  .leaf (PCNF.falsifyingLit c l.1) := by
                rw [hstepsGet k hkLt, hst, show (univList Φ)[ui.1]'ui.2 = l.1 from hUget]; rfl
              have hStratMem : stratHyp r ui.1 k l.1 ∈ Δk := by
                have h1 : stratHyp r ui.1 k (U[ui.1]'ui.2) ∈ Δk :=
                  List.mem_map.2 ⟨ui, List.mem_finRange _, rfl⟩
                simpa [U, ui, hUget] using h1
              have hStrat : DerivableInSize (((Γ ++ L) ++ Δk) ++ NegCk)
                  (stratHyp r ui.1 k l.1) 1 :=
                .hyp (List.mem_append_left _ (List.mem_append_right _ hStratMem))
              rcases l with ⟨w, pol⟩
              simp only at hUget hstNode hStrat ⊢
              cases pol
              · have hnotT : (w, true) ∉ c := fun ht ↦ hΦ.nonTaut_matrix c hcMem w ⟨ht, hl⟩
                have hfl : PCNF.falsifyingLit c w = some true :=
                  PCNF.falsifyingLit_eq_some_true hnotT hl
                rw [hfl] at hstNode
                have hdExt : propIff (dAtom r ui.1 k) ⊤ ∈ Γ := by
                  have := hExtInΓ _ hmemExt.1
                  simpa [EFregeAllRed.QExtDef.formula_eq_propIff, hstNode,
                    dAtom_eq_atom] using this
                have hvExt : propIff (vAtom r ui.1 k) ⊤ ∈ Γ := by
                  have := hExtInΓ _ hmemExt.2
                  simpa [EFregeAllRed.QExtDef.formula_eq_propIff, hstNode,
                    vAtom_eq_atom] using this
                have hdi : DerivableInSize (((Γ ++ L) ++ Δk) ++ NegCk) (dAtom r ui.1 k) 9 :=
                  (derivIffMPR (.hyp (by simp [hdExt])) (derivTop _)).mono (by omega)
                have hvi : DerivableInSize (((Γ ++ L) ++ Δk) ++ NegCk) (vAtom r ui.1 k) 9 :=
                  (derivIffMPR (.hyp (by simp [hvExt])) (derivTop _)).mono (by omega)
                have hiff : DerivableInSize (((Γ ++ L) ++ Δk) ++ NegCk)
                    (propIff (.atom (Sum.inl w)) (vAtom r ui.1 k)) 11 :=
                  (hStrat.mp hdi).mono (by omega)
                simpa [Literal.negFormula] using (derivIffMPR hiff hvi).mono (by omega)
              · have hfl : PCNF.falsifyingLit c w = some false :=
                  PCNF.falsifyingLit_eq_some_false hl
                rw [hfl] at hstNode
                have hdExt : propIff (dAtom r ui.1 k) ⊤ ∈ Γ := by
                  have := hExtInΓ _ hmemExt.1
                  simpa [EFregeAllRed.QExtDef.formula_eq_propIff, hstNode,
                    dAtom_eq_atom] using this
                have hvExt : propIff (vAtom r ui.1 k) ⊥ ∈ Γ := by
                  have := hExtInΓ _ hmemExt.2
                  simpa [EFregeAllRed.QExtDef.formula_eq_propIff, hstNode,
                    vAtom_eq_atom] using this
                have hdi : DerivableInSize (((Γ ++ L) ++ Δk) ++ NegCk) (dAtom r ui.1 k) 9 :=
                  (derivIffMPR (.hyp (by simp [hdExt])) (derivTop _)).mono (by omega)
                have hiff : DerivableInSize (((Γ ++ L) ++ Δk) ++ NegCk)
                    (propIff (.atom (Sum.inl w)) (vAtom r ui.1 k)) 11 :=
                  (hStrat.mp hdi).mono (by omega)
                have hnegW : DerivableInSize (((Γ ++ L) ++ Δk) ++ NegCk)
                    (Proposition.neg (.atom (Sum.inl w))) 400 := by
                  have hsub : DerivableInSize ((((Γ ++ L) ++ Δk) ++ NegCk) ++ [.atom (Sum.inl w)])
                      ⊥ 19 := by
                    have hvi : DerivableInSize
                        ((((Γ ++ L) ++ Δk) ++ NegCk) ++ [.atom (Sum.inl w)]) (vAtom r ui.1 k) 15 :=
                      (derivIffMP (derivMonoHyp hiff (List.subset_append_left _ _))
                        (.hyp (by simp))).mono (by omega)
                    exact (derivIffMP (.hyp (by simp [hvExt])) hvi).mono (by omega)
                  exact (derivDeduct hsub).mono (by omega)
                exact (show Proposition.neg (.atom (Sum.inl w)) =
                    (Literal.negFormula (w, true)).subst (fun x ↦ .atom (Sum.inl x)) from rfl) ▸
                  hnegW
          exact hEl.mono (by nlinarith)
        have hClause : DerivableInSize ((Γ ++ L) ++ Δk) (liftClauseFormula Ck)
            (10 * (2 * n + 1) * (1 + 2 * n * 401)) := by
          rw [liftClauseFormula_eq_imps]
          exact (derivDeductList hBot).mono (by nlinarith)
        exact (derivDeductList hClause).mono (by
          simp only [phase1StepBound, hΔkLen]
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_left
          omega)
      · -- Case 2: Resolution step `resStep a b x`
        rw [mresRLineValid_resStep_iff hst] at hv
        obtain ⟨ha, hb, hxEx, hxA, hxB, hCeq, -⟩ := hv.2.2
        have haLt : a < lines.length := Nat.lt_trans ha hkLt
        have hbLt : b < lines.length := Nat.lt_trans hb hkLt
        have hPrevA : imps (lineStratHyps Φ a) (liftClauseFormula (lines[a]'haLt).clause) ∈ L :=
          hPrev a ha
        have hPrevB : imps (lineStratHyps Φ b) (liftClauseFormula (lines[b]'hbLt).clause) ∈ L :=
          hPrev b hb
        let vx : Formula (V ⊕ ℕ) := .atom (Sum.inl x)
        let Γctx := ((Γ ++ L) ++ Δk) ++ NegCk
        have hCaW : ((lines[a]'haLt).clause.dedup.map fun l ↦
            l.negFormula.subst fun y ↦ (.atom (Sum.inl y) : Formula (V ⊕ ℕ))).length ≤ 2 * n := by
          have h1 : ((lines[a]'haLt).clause.dedup.map fun l ↦
              l.negFormula.subst fun y ↦ (.atom (Sum.inl y) : Formula (V ⊕ ℕ))).length =
              (lines[a]'haLt).clause.width := by
            simp [Clause.width, List.card_toFinset]
          rw [h1]
          exact width_le_two_mul_prefix fun l hl ↦
            PCNF.mem_prefixVars_iff.2 (Or.inl ((hproof a haLt).2.1 l hl))
        have hCbW : ((lines[b]'hbLt).clause.dedup.map fun l ↦
            l.negFormula.subst fun y ↦ (.atom (Sum.inl y) : Formula (V ⊕ ℕ))).length ≤ 2 * n := by
          have h1 : ((lines[b]'hbLt).clause.dedup.map fun l ↦
              l.negFormula.subst fun y ↦ (.atom (Sum.inl y) : Formula (V ⊕ ℕ))).length =
              (lines[b]'hbLt).clause.width := by
            simp [Clause.width, List.card_toFinset]
          rw [h1]
          exact width_le_two_mul_prefix fun l hl ↦
            PCNF.mem_prefixVars_iff.2 (Or.inl ((hproof b hbLt).2.1 l hl))
        have hSubA : DerivableInSize (Γctx ++ [Proposition.neg vx]) ⊥ (r * 160001 + 4 * n + 3) := by
          have hPrevA' : DerivableInSize (Γctx ++ [Proposition.neg vx])
              (imps (lineStratHyps Φ a) (liftClauseFormula (lines[a]'haLt).clause)) 1 :=
            .hyp (by simp [Γctx, hPrevA])
          have hCa : DerivableInSize (Γctx ++ [Proposition.neg vx])
              (liftClauseFormula (lines[a]'haLt).clause) (1 + r * 160001) := by
            have hEl := derivImpsElim hPrevA' (k := 160000) fun δ hδ ↦ by
              obtain ⟨ui, -, rfl⟩ := List.mem_map.1 hδ
              let u := U[ui.1]'ui.2
              have huUn : Φ.isUniversal u := mem_univList_iff.1 (List.getElem_mem ui.2)
              have hmemExt := (mem_buildTwoBitExts_spec Φ steps).2 ui k (by omega)
              have hStratK : stratHyp r ui.1 k u ∈ Γctx ++ [Proposition.neg vx] :=
                List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                  (List.mem_map.2 ⟨ui, List.mem_finRange _, rfl⟩)))
              rcases hΦ.ltQ_or_gtQ_of_ex_univ hxEx huUn with hlt | hgt
              · have hstNode : stepToTNode Φ u k (steps[k]'(by omega)) = .ite x a b := by
                  rw [hstepsGet k hkLt, hst]; exact stepToTNode_resStep_ite ⟨ha, hb⟩ hlt
                have hdExt : propIff (dAtom r ui.1 k)
                    (.or (.and vx (dAtom r ui.1 b)) (.and (Proposition.neg vx) (dAtom r ui.1 a))) ∈
                    Γctx ++ [Proposition.neg vx] := by
                  have hm := hExtInΓ _ (hstNode ▸ hmemExt.1)
                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hm)))
                have hvExt : propIff (vAtom r ui.1 k)
                    (.or (.and vx (vAtom r ui.1 b)) (.and (Proposition.neg vx) (vAtom r ui.1 a))) ∈
                    Γctx ++ [Proposition.neg vx] := by
                  have hm := hExtInΓ _ (hstNode ▸ hmemExt.2)
                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hm)))
                exact deriv_ite_left hdExt hvExt (by simp) hStratK
              · have hnotlt : ¬ Φ.ltQ x u := Nat.not_lt_of_gt hgt
                have hstNode : stepToTNode Φ u k (steps[k]'(by omega)) = .union a b := by
                  rw [hstepsGet k hkLt, hst]; exact stepToTNode_resStep_union ⟨ha, hb⟩ hnotlt
                have hdExt : propIff (dAtom r ui.1 k) (.or (dAtom r ui.1 a) (dAtom r ui.1 b)) ∈
                    Γctx ++ [Proposition.neg vx] := by
                  have hm := hExtInΓ _ (hstNode ▸ hmemExt.1)
                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hm)))
                have hvExt : propIff (vAtom r ui.1 k)
                    (.or (.and (dAtom r ui.1 a) (vAtom r ui.1 a))
                      (.and (Proposition.neg (dAtom r ui.1 a)) (vAtom r ui.1 b))) ∈
                    Γctx ++ [Proposition.neg vx] := by
                  have hm := hExtInΓ _ (hstNode ▸ hmemExt.2)
                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hm)))
                exact deriv_union_left hdExt hvExt hStratK
            have hlenA : (lineStratHyps Φ a).length = r := lineStratHyps_length Φ a
            exact hEl.mono (by rw [hlenA])
          rw [liftClauseFormula_eq_imps] at hCa
          have hEl2 := derivImpsElim hCa (k := 1) fun δ hδ ↦ by
            obtain ⟨l, hlDed, rfl⟩ := List.mem_map.1 hδ
            have hl : l ∈ (lines[a]'haLt).clause := List.mem_dedup.1 hlDed
            by_cases hlx : l = (x, true)
            · subst hlx
              exact .hyp (List.mem_append_right _ List.mem_cons_self)
            · have hlCk : l ∈ Ck := by
                change l ∈ (lines[k]'hkLt).clause
                rw [hCeq]
                exact Clause.mem_resolvent.2 (Or.inl ⟨hl, hlx⟩)
              exact .hyp (List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.2 ⟨l, List.mem_dedup.2 hlCk, rfl⟩)))
          exact hEl2.mono (by omega)
        have hVx : DerivableInSize Γctx vx (20 * (r * 160001 + 4 * n + 3) + 2) :=
          derivByContra hSubA
        have hSubB : DerivableInSize (Γctx ++ [vx]) ⊥ (r * 6600001 + 4 * n + 3) := by
          have hPrevB' : DerivableInSize (Γctx ++ [vx])
              (imps (lineStratHyps Φ b) (liftClauseFormula (lines[b]'hbLt).clause)) 1 :=
            .hyp (by simp [Γctx, hPrevB])
          have hCb : DerivableInSize (Γctx ++ [vx])
              (liftClauseFormula (lines[b]'hbLt).clause) (1 + r * 6600001) := by
            have hEl := derivImpsElim hPrevB' (k := 6600000) fun δ hδ ↦ by
              obtain ⟨ui, -, rfl⟩ := List.mem_map.1 hδ
              let u := U[ui.1]'ui.2
              have huUn : Φ.isUniversal u := mem_univList_iff.1 (List.getElem_mem ui.2)
              have hmemExt := (mem_buildTwoBitExts_spec Φ steps).2 ui k (by omega)
              have hStratK : stratHyp r ui.1 k u ∈ Γctx ++ [vx] :=
                List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                  (List.mem_map.2 ⟨ui, List.mem_finRange _, rfl⟩)))
              rcases hΦ.ltQ_or_gtQ_of_ex_univ hxEx huUn with hlt | hgt
              · have hstNode : stepToTNode Φ u k (steps[k]'(by omega)) = .ite x a b := by
                  rw [hstepsGet k hkLt, hst]; exact stepToTNode_resStep_ite ⟨ha, hb⟩ hlt
                have hdExt : propIff (dAtom r ui.1 k)
                    (.or (.and vx (dAtom r ui.1 b)) (.and (Proposition.neg vx) (dAtom r ui.1 a))) ∈
                    Γctx ++ [vx] := by
                  have hm := hExtInΓ _ (hstNode ▸ hmemExt.1)
                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hm)))
                have hvExt : propIff (vAtom r ui.1 k)
                    (.or (.and vx (vAtom r ui.1 b)) (.and (Proposition.neg vx) (vAtom r ui.1 a))) ∈
                    Γctx ++ [vx] := by
                  have hm := hExtInΓ _ (hstNode ▸ hmemExt.2)
                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hm)))
                exact (deriv_ite_right hdExt hvExt (by simp) hStratK).mono (by omega)
              · have hnotlt : ¬ Φ.ltQ x u := Nat.not_lt_of_gt hgt
                have hstNode : stepToTNode Φ u k (steps[k]'(by omega)) = .union a b := by
                  rw [hstepsGet k hkLt, hst]; exact stepToTNode_resStep_union ⟨ha, hb⟩ hnotlt
                have hdExt : propIff (dAtom r ui.1 k) (.or (dAtom r ui.1 a) (dAtom r ui.1 b)) ∈
                    Γctx ++ [vx] := by
                  have hm := hExtInΓ _ (hstNode ▸ hmemExt.1)
                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hm)))
                have hvExt : propIff (vAtom r ui.1 k)
                    (.or (.and (dAtom r ui.1 a) (vAtom r ui.1 a))
                      (.and (Proposition.neg (dAtom r ui.1 a)) (vAtom r ui.1 b))) ∈
                    Γctx ++ [vx] := by
                  have hm := hExtInΓ _ (hstNode ▸ hmemExt.2)
                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hm)))
                have hConsMem : unionConsFormula r ui.1 a b ∈ Γctx ++ [vx] :=
                  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ (hSub₀ _ (hL₀cert k hkLt a b x hst ui hgt)))))
                exact deriv_union_right hdExt hvExt hStratK hConsMem
            have hlenB : (lineStratHyps Φ b).length = r := lineStratHyps_length Φ b
            exact hEl.mono (by rw [hlenB])
          rw [liftClauseFormula_eq_imps] at hCb
          have hEl2 := derivImpsElim hCb (k := 1) fun δ hδ ↦ by
            obtain ⟨l, hlDed, rfl⟩ := List.mem_map.1 hδ
            have hl : l ∈ (lines[b]'hbLt).clause := List.mem_dedup.1 hlDed
            by_cases hlx : l = (x, false)
            · subst hlx
              exact .hyp (by simp [Literal.negFormula, vx])
            · have hlCk : l ∈ Ck := by
                change l ∈ (lines[k]'hkLt).clause
                rw [hCeq]
                exact Clause.mem_resolvent.2 (Or.inr ⟨hl, hlx⟩)
              exact .hyp (List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.2 ⟨l, List.mem_dedup.2 hlCk, rfl⟩)))
          exact hEl2.mono (by omega)
        have hBot := derivCut1 hVx hSubB
        have hClause : DerivableInSize ((Γ ++ L) ++ Δk) (liftClauseFormula Ck)
            (10 * (2 * n + 1) *
              (20 * (r * 160001 + 4 * n + 3) + 2 + (r * 6600001 + 4 * n + 3))) := by
          rw [liftClauseFormula_eq_imps]
          exact (derivDeductList hBot).mono (by nlinarith)
        exact (derivDeductList hClause).mono (by
          simp only [phase1StepBound, hΔkLen]
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_left
          omega)
    obtain ⟨M, hM, hMemM, hLenM⟩ := hStep
    obtain ⟨M', hP', hLenM', hSubM'⟩ := hM.cut hL fun _ h ↦ h
    refine ⟨M' ++ L, hP', fun φ hφ ↦ List.mem_append_right _ (hSub₀ φ hφ), fun i hi ↦ ?_, ?_⟩
    · by_cases hik : i = k
      · subst hik; exact hSubM' _ hMemM
      · exact List.mem_append_right _ (hPrev i (by omega))
    · simp only [List.length_append]
      calc M'.length + L.length
          ≤ M.length + (L₀.length + k * phase1StepBound n r) := Nat.add_le_add hLenM' hLenL
        _ ≤ phase1StepBound n r + (L₀.length + k * phase1StepBound n r) :=
            Nat.add_le_add_right hLenM _
        _ = L₀.length + (k + 1) * phase1StepBound n r := by ring

/-- **Certified Simulation Theorem (`theorem_simulation_certified`, sharp repair of Theorem 9,
`samplepaper.tex:804-907`)**: Every valid `MRes-T` refutation `π` of a well-formed QBF `Φ`
equipped with propositional `eFrege` consistency certificates of total size `C` (and auxiliary
extension definitions `auxExts`) at its `#`-union steps translates into a valid `EFregeAllRed`
refutation of `Φ` of size `|auxExts| + C + poly(|π|, |Φ|)`. -/
theorem theorem_simulation_certified {Φ : PCNF V} (hΦ : Φ.WellFormed)
    {lines : List (MResRLine V (tGraphRepr V))} (hπ : MResTRefutation Φ lines)
    {auxExts : List (EFregeAllRed.QExtDef V)} {C : ℕ}
    (hcert : HasConsistencyCert Φ lines auxExts C) :
    EFregeAllRed.RefutableInSize Φ
      (auxExts.length + 2 * (univList Φ).length * lines.length +
       C + lines.length * phase1StepBound Φ.prefixList.length (univList Φ).length +
       (univList Φ).length *
         (2 + 10 * ((univList Φ).length + 1) * (400 + 45 * (univList Φ).length))) := by
  obtain ⟨hproof, hne, hlast⟩ := hπ
  let steps := lines.map MResRLine.step
  have hstepsLen : steps.length = lines.length := by simp [steps]
  have hValid := hcert.1
  obtain ⟨L₁, hL₁, hMem₁, hLen₁⟩ := phase1_certified hΦ hproof hcert
  have hmLt : lines.length - 1 < lines.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  have hLastCl : (lines[lines.length - 1]'hmLt).clause = [] := by
    simpa [List.getLast_eq_getElem hne] using hlast
  have hMemBot : imps (lineStratHyps Φ (lines.length - 1)) ⊥ ∈ L₁ := by
    have h1 := hMem₁ (lines.length - 1) hmLt
    have hcl : liftClauseFormula (lines[lines.length - 1]'hmLt).clause = ⊥ := by
      rw [hLastCl]; rfl
    rwa [hcl] at h1
  obtain ⟨L₂, hL₂, hBot₂, hLen₂⟩ := phase2_forall_red hΦ (auxExts := auxExts)
    (by rw [hstepsLen]; exact hmLt) (EFregeAllRed.IsProof.ofFrege hL₁) hMemBot
  refine ⟨auxExts ++ buildTwoBitExts Φ steps, L₂, hValid, hL₂, hBot₂, ?_⟩
  have hExtLen : (buildTwoBitExts Φ steps).length = 2 * (univList Φ).length * lines.length := by
    rw [buildTwoBitExts_length, hstepsLen]
  simp only [List.length_append]
  omega

/-- **Unconditional (unbounded-size) simulation of `MRes-T` by `eFrege+∀red`**: every valid
`MRes-T` refutation yields a valid `EFregeAllRed` refutation (without size bound, since each
`#`-union consistency formula is a propositional consequence of the two-bit extension axioms). -/
theorem efregeAllRed_simulates_mresT_unbounded {Φ : PCNF V} (hΦ : Φ.WellFormed)
    {lines : List (MResRLine V (tGraphRepr V))} (hπ : MResTRefutation Φ lines) :
    ∃ s : ℕ, EFregeAllRed.RefutableInSize Φ s := by
  obtain ⟨hπT, -, -⟩ := theorem_8 hΦ hπ
  let lines' := mresRToMResT Φ lines
  let steps := lines'.map MResRLine.step
  let U := univList Φ
  let exts := buildTwoBitExts Φ steps
  let Γ := Φ.matrix.map liftClauseFormula ++ exts.map EFregeAllRed.QExtDef.formula
  have hpiv : ∀ i (hi : i < steps.length) a b x,
      steps[i]'hi = .resStep a b x → x ∈ Φ.prefixVars := by
    intro i hi a b x hst
    have hi' : i < lines'.length := by simpa [steps] using hi
    have hv : MResRLineValid Φ (tGraphRepr V) lines' i hi' := hπT.1 i hi'
    have hst' : (lines'[i]'hi').step = .resStep a b x := by simpa [steps] using hst
    rw [mresRLineValid_resStep_iff hst'] at hv
    obtain ⟨_, _, hxEx, _⟩ := hv.2.2
    exact PCNF.mem_prefixVars_iff.2 (Or.inl hxEx)
  have hValid := validQExts_buildTwoBitExts hpiv
  have hEachDeriv : ∀ i (hi : i < lines'.length) a b x,
      (lines'[i]'hi).step = .resStep a b x →
      ∀ ui : Fin U.length, Φ.ltQ (U[ui.1]'ui.2) x →
        ∃ n, DerivableInSize Γ (unionConsFormula U.length ui.1 a b) n := by
    intro i hi a b x hst ui hgt
    have htaut : ∀ σ : V ⊕ ℕ → Bool,
        (imps (exts.map EFregeAllRed.QExtDef.formula)
          (unionConsFormula U.length ui.1 a b)).eval σ = true := by
      intro σ
      by_cases hall : ∀ d ∈ exts, Proposition.eval σ d.formula = true
      · have hImpsT : ∀ (Δ : List (Formula (V ⊕ ℕ))) (ψ : Formula (V ⊕ ℕ)),
            ψ.eval σ = true → (imps Δ ψ).eval σ = true := by
          intro Δ ψ hψ
          induction Δ with
          | nil => exact hψ
          | cons δ Δ ih => simp [imps_cons, ih]
        apply hImpsT
        have hv : MResRLineValid Φ (tGraphRepr V) lines' i hi := hπT.1 i hi
        rw [mresRLineValid_resStep_iff hst] at hv
        obtain ⟨ha, hb, _, _, _, _, hStrat⟩ := hv.2.2
        have hCons := ((hStrat (U[ui.1]'ui.2) (mem_univList_iff.1 (List.getElem_mem ui.2))).2
          hgt).1 (fun y ↦ σ (Sum.inl y))
        have hEa := eval_twoBit_sound hΦ hπT.1 hall a (Nat.lt_trans ha hi) ui
        have hEb := eval_twoBit_sound hΦ hπT.1 hall b (Nat.lt_trans hb hi) ui
        have hLineEq : ∀ k (hk : k < lines'.length),
            ((lines'[k]'hk).strategy (U[ui.1]'ui.2)).eval =
              (lineTGraph Φ steps (U[ui.1]'ui.2) k (by simpa [steps] using hk)).eval := by
          intro k hk
          simp only [lines', mresRToMResT_getElem]
          congr 1
          apply lineTGraph_prefix_eq Φ (U[ui.1]'ui.2)
          intro j hj
          simp [steps, lines']
        rw [show (tGraphRepr V).eval = TGraph.eval from rfl] at hCons
        rw [hLineEq a (Nat.lt_trans ha hi), hLineEq b (Nat.lt_trans hb hi)] at hCons
        simp only [unionConsFormula, eval_dAtom, eval_vAtom, Proposition.eval_imp_bool,
          eval_propIff]
        have haS : a < steps.length := by simpa [steps] using Nat.lt_trans ha hi
        have hbS : b < steps.length := by simpa [steps] using Nat.lt_trans hb hi
        cases hra : (lineTGraph Φ steps (U[ui.1]'ui.2) a haS).eval (fun y ↦ σ (Sum.inl y)) with
        | none =>
          rw [hra] at hEa
          dsimp only at hEa
          simp [U, hEa]
        | some va =>
          rw [hra] at hEa
          dsimp only at hEa
          cases hrb : (lineTGraph Φ steps (U[ui.1]'ui.2) b hbS).eval (fun y ↦ σ (Sum.inl y)) with
          | none =>
            rw [hrb] at hEb
            dsimp only at hEb
            simp [U, hEb]
          | some vb =>
            rw [hrb] at hEb
            dsimp only at hEb
            have hvEq : va = vb := hCons va vb hra hrb
            simp [U, hEa.1, hEa.2, hEb.1, hEb.2, hvEq]
      · push Not at hall
        obtain ⟨d, hd, hfalse⟩ := hall
        have hF : ∀ (Δ : List (Formula (V ⊕ ℕ))) (ψ : Formula (V ⊕ ℕ)),
            (∃ δ ∈ Δ, δ.eval σ = false) → (imps Δ ψ).eval σ = true := by
          intro Δ ψ
          induction Δ with
          | nil => rintro ⟨_, h, _⟩; cases h
          | cons δ Δ ih =>
            rintro ⟨δ', hmem, hfl⟩
            rcases List.mem_cons.1 hmem with rfl | hmem'
            · simp [imps_cons, hfl]
            · simp [imps_cons, ih ⟨δ', hmem', hfl⟩]
        exact hF _ _ ⟨d.formula, List.mem_map_of_mem hd, Bool.eq_false_iff.2 hfalse⟩
    obtain ⟨n, hn⟩ := frege_complete_tautology _ htaut
    exact ⟨_, derivImpsElim (derivMonoHyp hn (List.nil_subset Γ)) (k := 1)
      fun δ hδ ↦ .hyp (List.mem_append_right _ hδ)⟩
  classical
  let goals : List (Formula (V ⊕ ℕ)) :=
    (List.finRange lines'.length).flatMap fun i ↦
      match (lines'[i.1]'i.2).step with
      | .axiomStep _ => []
      | .resStep a b x =>
        (List.finRange U.length).filterMap fun ui ↦
          if Φ.ltQ (U[ui.1]'ui.2) x then some (unionConsFormula U.length ui.1 a b) else none
  have hAllGoals : ∀ g ∈ goals, ∃ n, DerivableInSize Γ g n := by
    intro g hg
    simp only [goals, List.mem_flatMap, List.mem_finRange, true_and] at hg
    obtain ⟨i, hi⟩ := hg
    rcases hst : (lines'[i.1]'i.2).step with c | ⟨a, b, x⟩
    · simp [hst] at hi
    · simp only [hst, List.mem_filterMap, List.mem_finRange, true_and] at hi
      obtain ⟨ui, hui⟩ := hi
      by_cases hgt : Φ.ltQ (U[ui.1]'ui.2) x
      · simp only [hgt, ↓reduceIte, Option.some.injEq] at hui
        subst hui
        exact hEachDeriv i.1 i.2 a b x hst ui hgt
      · simp [hgt] at hui
  have hCombine : ∀ gs : List (Formula (V ⊕ ℕ)), (∀ g ∈ gs, ∃ n, DerivableInSize Γ g n) →
      ∃ L, Frege.IsProof Γ L ∧ ∀ g ∈ gs, g ∈ L := by
    intro gs
    induction gs with
    | nil => intro _; exact ⟨[], .nil, fun _ h ↦ (by cases h)⟩
    | cons g gs ih =>
      intro hall
      obtain ⟨n, L₁, hL₁, hg₁, -⟩ := hall g List.mem_cons_self
      obtain ⟨L₂, hL₂, hgs⟩ := ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
      refine ⟨L₁ ++ L₂, hL₂.append hL₁, fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact List.mem_append_left _ hg₁
      · exact List.mem_append_right _ (hgs x hx')
  obtain ⟨Lcert, hLcert, hCertMem⟩ := hCombine goals hAllGoals
  have hcert : HasConsistencyCert Φ lines' [] Lcert.length := by
    refine ⟨hValid, Lcert, hLcert, le_rfl, fun i hi a b x hst ui hgt ↦ hCertMem _ ?_⟩
    simp only [goals, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨⟨i, hi⟩, by
      simp only [hst, List.mem_filterMap, List.mem_finRange, true_and]
      exact ⟨ui, by simp only [U, hgt, ↓reduceIte]⟩⟩
  exact ⟨_, theorem_simulation_certified hΦ hπT hcert⟩

/-- Unconditional simulation of any `MRes-R` refutation by `eFrege+∀red` (combining Theorem 2
with unbounded `MRes-T` simulation). -/
theorem efregeAllRed_simulates_mresR_unbounded {R : StrategyRepr.{u, v} V} {Φ : PCNF V}
    (hΦ : Φ.WellFormed) {lines : List (MResRLine V R)} (hπ : MResRRefutation Φ R lines) :
    ∃ s : ℕ, EFregeAllRed.RefutableInSize Φ s :=
  efregeAllRed_simulates_mresT_unbounded hΦ (theorem_8 hΦ hπ).1

end CertifiedSimulation

end Papers.arxiv_2112_11044

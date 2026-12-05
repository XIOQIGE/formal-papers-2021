module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Broda, António Machiavelo, Nelma
   Moreira, Rogério Reis, "On the Uniform Distribution of Regular Expressions",
   arXiv:2103.13175v1, https://arxiv.org/abs/2103.13175v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13175.GlushkovAutomaton

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Recurrences for Glushkov Transitions over `R`

This module formalizes the combinatorial recurrences of Section 4.2
(`main.tex:971-1103`, `arXiv:2103.13175`):

* Absorbing-pattern values `firstCount = lastCount = k`, `followCount = followStarCount = k^2`
  (`main.tex:998, 1096-1098`).
* Structural reversal involution `revRE`, proving the symmetry `lastSum k n = firstSum k n`
  (`S_k(z) = F_k(z)`, `main.tex:1007`).
* Sums `rEpsCount`, `rNonEpsCount`, `firstSum`, `followSum`, `followStarSum`, and
  `transSum = firstSum + followSum` over `rFinset k n` and `rPFinset k n`.
* Exact combinatorial recurrences matching `main.tex:973-1092` and exponential upper bounds
  ensuring positive radii of convergence for the analytic generating functions in
  `Transitions.lean`.

## Main definitions

* `revRE` — concatenation-reversing involution on `RegularExpression α`.
* `rEpsCount`, `rNonEpsCount`, `rPEpsCount`, `rPNonEpsCount` — nullable / non-nullable counts.
* `firstSum`, `firstPSum`, `lastSum`, `lastPSum`, `followSum`, `followPSum`, `followStarSum`,
  `followStarPSum`, `transSum` — summed Glushkov counts across `rFinset k n` and `rPFinset k n`.

## Main results

* `counts_of_isAbsorbingPattern` — exact Glushkov counts on absorbing patterns `Σ*`.
* `lastSum_eq_firstSum` — reversal symmetry `S_k = F_k`.
* `rEpsCount_succ_succ`, `firstSum_succ_succ`, `followSum_succ_succ`, `followStarSum_succ_succ` —
  exact combinatorial recurrences for `R_{ε,k}`, `F_k`, `E_k`, and `E^\star_k`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_13175

/-! ### Per-Expression Quadratic Bounds and Absorbing-Pattern Values -/

/-- Linear upper bound `firstCount r ≤ alphaSize r`. -/
public theorem firstCount_le_alphaSize {α : Type*} (r : RegularExpression α) :
    firstCount r ≤ alphaSize r := by
  rw [← glushkovFirst_card]
  calc (glushkovFirst r).card ≤ Fintype.card (Fin (alphaSize r)) := Finset.card_le_univ _
    _ = alphaSize r := Fintype.card_fin _

/-- Quadratic upper bound `followCount r ≤ (alphaSize r)^2`. -/
public theorem followCount_le_sq_alphaSize {α : Type*} (r : RegularExpression α) :
    followCount r ≤ (alphaSize r) ^ 2 := by
  rw [← glushkovFollow_card]
  calc (glushkovFollow r).card ≤ Fintype.card (Fin (alphaSize r) × Fin (alphaSize r)) :=
        Finset.card_le_univ _
    _ = (alphaSize r) ^ 2 := by simp [sq]

/-- Quadratic upper bound `followStarCount r ≤ (alphaSize r)^2`. -/
public theorem followStarCount_le_sq_alphaSize {α : Type*} (r : RegularExpression α) :
    followStarCount r ≤ (alphaSize r) ^ 2 := by
  rw [← glushkovFollowStar_card]
  calc (glushkovFollowStar r).card ≤ Fintype.card (Fin (alphaSize r) × Fin (alphaSize r)) :=
        Finset.card_le_univ _
    _ = (alphaSize r) ^ 2 := by simp [sq]

private lemma counts_of_unionLeaves {α : Type*} [DecidableEq α] {r : RegularExpression α}
    {S : Finset α} (h : unionLeaves? r = some S) :
    firstCount r = S.card ∧ lastCount r = S.card ∧
      followCount r = 0 ∧ followStarCount r = S.card ^ 2 := by
  induction r generalizing S with
  | zero | epsilon | comp _ _ | star _ => simp at h
  | char a =>
      simp only [unionLeaves?_char, Option.some.injEq] at h
      subst h
      simp
  | plus r s ihr ihs =>
      rw [RegularExpression.plus_def] at h ⊢
      rw [unionLeaves?_plus] at h
      cases hr : unionLeaves? r with
      | none => simp [hr] at h
      | some s₁ =>
          cases hs : unionLeaves? s with
          | none => simp [hr, hs] at h
          | some s₂ =>
              simp only [hr, hs] at h
              by_cases hdisj : Disjoint s₁ s₂
              · simp only [hdisj, ↓reduceIte, Option.some.injEq] at h
                subst h
                obtain ⟨hf1, hl1, he1, hes1⟩ := ihr hr
                obtain ⟨hf2, hl2, he2, hes2⟩ := ihs hs
                have hcard := Finset.card_union_of_disjoint hdisj
                refine ⟨by simp [hf1, hf2, hcard], by simp [hl1, hl2, hcard],
                  by simp [he1, he2], ?_⟩
                simp only [followStarCount_plus, hes1, hes2, hl1, hf2, hl2, hf1, hcard]
                ring
              · simp [hdisj] at h

/-- On every absorbing pattern `r = (σ_{i_1} + ⋯ + σ_{i_k})*`, `r.matchEpsilon = true`,
`firstCount r = k`, `lastCount r = k`, and `followCount r = followStarCount r = k^2`
(`main.tex:998, 1096-1098`). -/
public theorem counts_of_isAbsorbingPattern {k : ℕ} {r : RegularExpression (Fin k)}
    (hr : isAbsorbingPattern r = true) :
    r.matchEpsilon = true ∧ firstCount r = k ∧ lastCount r = k ∧
      followCount r = k ^ 2 ∧ followStarCount r = k ^ 2 := by
  cases r with
  | zero | epsilon | char _ | plus _ _ | comp _ _ => simp at hr
  | star s =>
      rw [isAbsorbingPattern_star, isSigmaUnion_eq_true] at hr
      obtain ⟨hf, hl, _, hes⟩ := counts_of_unionLeaves hr
      have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
      rw [hcard] at hf hl hes
      simp only [firstCount_star, lastCount_star, followCount_star, followStarCount_star]
      exact ⟨rfl, hf, hl, hes, hes⟩

/-! ### Reversal Involution and Symmetry (`S_k = F_k`) -/

/-- Structural reversal involution on `RegularExpression α`, swapping concatenation order while
preserving unions and Kleene stars. -/
public def revRE {α : Type*} : RegularExpression α → RegularExpression α
  | .zero => .zero
  | .epsilon => .epsilon
  | .char a => .char a
  | .plus r s => .plus (revRE r) (revRE s)
  | .comp r s => .comp (revRE s) (revRE r)
  | .star r => .star (revRE r)

private lemma revRE_involutive {α : Type*} (r : RegularExpression α) : revRE (revRE r) = r := by
  induction r with
  | zero | epsilon | char _ => rfl
  | plus _ _ ih1 ih2 | comp _ _ ih1 ih2 => simp only [revRE, ih1, ih2]
  | star _ ih => simp only [revRE, ih]

private lemma treeSize_revRE {α : Type*} (r : RegularExpression α) :
    treeSize (revRE r) = treeSize r := by
  induction r with
  | zero | epsilon | char _ => rfl
  | plus _ _ ih1 ih2 =>
      simp only [revRE, RegularExpression.plus_def, treeSize_plus, ih1, ih2]
  | comp _ _ ih1 ih2 =>
      simp only [revRE, RegularExpression.comp_def, treeSize_comp, ih1, ih2]; omega
  | star _ ih => simp only [revRE, treeSize_star, ih]

private lemma unionLeaves?_revRE {α : Type*} [DecidableEq α] (r : RegularExpression α) :
    unionLeaves? (revRE r) = unionLeaves? r := by
  induction r with
  | zero | epsilon | char _ | comp _ _ | star _ => simp [revRE]
  | plus _ _ ih1 ih2 =>
      simp only [revRE, RegularExpression.plus_def, unionLeaves?_plus, ih1, ih2]

private lemma isAbsorbingPattern_revRE {α : Type*} [Fintype α] [DecidableEq α]
    (r : RegularExpression α) : isAbsorbingPattern (revRE r) = isAbsorbingPattern r := by
  cases r with
  | zero | epsilon | char _ => rfl
  | plus _ _ => simp [revRE]
  | comp _ _ => simp [revRE]
  | star s =>
      simp only [revRE, isAbsorbingPattern_star]
      cases h1 : isSigmaUnion (revRE s) <;> cases h2 : isSigmaUnion s
      · rfl
      · rw [isSigmaUnion_eq_true, ← unionLeaves?_revRE] at h2
        have h1' : isSigmaUnion (revRE s) = true := (isSigmaUnion_eq_true _).mpr h2
        rw [h1] at h1'; cases h1'
      · rw [isSigmaUnion_eq_true, unionLeaves?_revRE] at h1
        have h2' : isSigmaUnion s = true := (isSigmaUnion_eq_true _).mpr h1
        rw [h2] at h2'; cases h2'
      · rfl

private lemma inR_revRE {α : Type*} [Fintype α] [DecidableEq α] (r : RegularExpression α) :
    inR (revRE r) = inR r := by
  induction r with
  | zero | epsilon | char _ => rfl
  | plus _ _ ih1 ih2 =>
      simp only [revRE, RegularExpression.plus_def, inR_plus, ih1, ih2, isAbsorbingPattern_revRE]
  | comp _ _ ih1 ih2 =>
      simp only [revRE, RegularExpression.comp_def, inR_comp, ih1, ih2, Bool.and_comm]
  | star _ ih => simp only [revRE, inR_star, ih]

private lemma matchEpsilon_revRE {α : Type*} (r : RegularExpression α) :
    (revRE r).matchEpsilon = r.matchEpsilon := by
  induction r with
  | zero | epsilon | char _ => rfl
  | plus _ _ ih1 ih2 =>
      change ((revRE _).matchEpsilon || (revRE _).matchEpsilon) = _
      rw [ih1, ih2]; rfl
  | comp _ _ ih1 ih2 =>
      change ((revRE _).matchEpsilon && (revRE _).matchEpsilon) = _
      rw [ih1, ih2, Bool.and_comm]; rfl
  | star _ _ => rfl

private lemma lastCount_revRE {α : Type*} (r : RegularExpression α) :
    lastCount (revRE r) = firstCount r := by
  induction r with
  | zero | epsilon | char _ => simp [revRE]
  | plus _ _ ih1 ih2 =>
      simp only [revRE, RegularExpression.plus_def, lastCount_plus, firstCount_plus, ih1, ih2]
  | comp r s ih1 ih2 =>
      simp only [revRE, RegularExpression.comp_def, lastCount_comp, firstCount_comp,
        matchEpsilon_revRE, ih1, ih2]
      split_ifs <;> omega
  | star _ ih => simp only [revRE, lastCount_star, firstCount_star, ih]

/-! ### Sums Over `rFinset` and `rPFinset` and Exact Combinatorial Recurrences -/

/-- Number `[z^n] R_{ε,k}(z)` of nullable expressions in `R` of size `n` (`main.tex:971`). -/
public def rEpsCount (k n : ℕ) : ℕ :=
  ((rFinset k n).filter (fun r ↦ r.matchEpsilon = true)).card

/-- Number `[z^n] R_{\bar{ε},k}(z)` of non-nullable expressions in `R` of size `n`. -/
public def rNonEpsCount (k n : ℕ) : ℕ :=
  ((rFinset k n).filter (fun r ↦ r.matchEpsilon = false)).card

/-- Number `[z^n] R_{P,ε,k}(z)` of nullable expressions in `R_P` of size `n`. -/
public def rPEpsCount (k n : ℕ) : ℕ :=
  ((rPFinset k n).filter (fun r ↦ r.matchEpsilon = true)).card

/-- Number `[z^n] R_{P,\bar{ε},k}(z)` of non-nullable expressions in `R_P` of size `n`. -/
public def rPNonEpsCount (k n : ℕ) : ℕ :=
  ((rPFinset k n).filter (fun r ↦ r.matchEpsilon = false)).card

/-- Total `First`-set size `[z^n] F_k(z)` across `rFinset k n` (`main.tex:998`). -/
public def firstSum (k n : ℕ) : ℕ := ∑ r ∈ rFinset k n, firstCount r

/-- Total `First`-set size `[z^n] F_{P,k}(z)` across `rPFinset k n` (`main.tex:1002`). -/
public def firstPSum (k n : ℕ) : ℕ := ∑ r ∈ rPFinset k n, firstCount r

/-- Total `Last`-set size `[z^n] S_k(z)` across `rFinset k n` (`main.tex:1006-1007`). -/
public def lastSum (k n : ℕ) : ℕ := ∑ r ∈ rFinset k n, lastCount r

/-- Total `Last`-set size across `rPFinset k n`. -/
public def lastPSum (k n : ℕ) : ℕ := ∑ r ∈ rPFinset k n, lastCount r

/-- Total `Follow`-set size `[z^n] E_k(z)` across `rFinset k n` (`main.tex:1050`). -/
public def followSum (k n : ℕ) : ℕ := ∑ r ∈ rFinset k n, followCount r

/-- Total `Follow`-set size `[z^n] E_{P,k}(z)` across `rPFinset k n` (`main.tex:1091`). -/
public def followPSum (k n : ℕ) : ℕ := ∑ r ∈ rPFinset k n, followCount r

/-- Total `Follow*`-set size `[z^n] E^\star_k(z)` across `rFinset k n` (`main.tex:1050`). -/
public def followStarSum (k n : ℕ) : ℕ := ∑ r ∈ rFinset k n, followStarCount r

/-- Total `Follow*`-set size `[z^n] E^\star_{P,k}(z)` across `rPFinset k n` (`main.tex:1092`). -/
public def followStarPSum (k n : ℕ) : ℕ := ∑ r ∈ rPFinset k n, followStarCount r

/-- Total Glushkov transition count `[z^n] T_k(z)` across `rFinset k n` (`main.tex:1100-1103`). -/
public def transSum (k n : ℕ) : ℕ := ∑ r ∈ rFinset k n, transCount r

/-- `transSum k n = firstSum k n + followSum k n` (`T_k = F_k + E_k`). -/
public theorem transSum_eq_firstSum_add_followSum (k n : ℕ) :
    transSum k n = firstSum k n + followSum k n := by
  simp only [transSum, transCount_eq, firstSum, followSum, Finset.sum_add_distrib]

/-- Symmetry `lastSum k n = firstSum k n` (`S_k(z) = F_k(z)`, `main.tex:1007`). -/
public theorem lastSum_eq_firstSum (k n : ℕ) : lastSum k n = firstSum k n := by
  rw [lastSum, firstSum]
  refine Finset.sum_bij (fun r _ ↦ revRE r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_rFinset_iff] at hr ⊢
    exact ⟨inR_revRE r ▸ hr.1, treeSize_revRE r ▸ hr.2⟩
  · intro _ _ _ _ h
    have := congr_arg revRE h
    rwa [revRE_involutive, revRE_involutive] at this
  · intro r hr
    refine ⟨revRE r, ?_, revRE_involutive r⟩
    rw [mem_rFinset_iff] at hr ⊢
    exact ⟨inR_revRE r ▸ hr.1, treeSize_revRE r ▸ hr.2⟩
  · intro r _
    exact (by rw [revRE_involutive] : lastCount r = lastCount (revRE (revRE r))).trans
      (lastCount_revRE (revRE r))

/-- Symmetry `lastPSum k n = firstPSum k n` (`S_{P,k}(z) = F_{P,k}(z)`). -/
public theorem lastPSum_eq_firstPSum (k n : ℕ) : lastPSum k n = firstPSum k n := by
  rw [lastPSum, firstPSum]
  refine Finset.sum_bij (fun r _ ↦ revRE r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_rPFinset_iff, inRP_eq_true] at hr ⊢
    exact ⟨⟨inR_revRE r ▸ hr.1.1, isAbsorbingPattern_revRE r ▸ hr.1.2⟩, treeSize_revRE r ▸ hr.2⟩
  · intro _ _ _ _ h
    have := congr_arg revRE h
    rwa [revRE_involutive, revRE_involutive] at this
  · intro r hr
    refine ⟨revRE r, ?_, revRE_involutive r⟩
    rw [mem_rPFinset_iff, inRP_eq_true] at hr ⊢
    exact ⟨⟨inR_revRE r ▸ hr.1.1, isAbsorbingPattern_revRE r ▸ hr.1.2⟩, treeSize_revRE r ▸ hr.2⟩
  · intro r _
    exact (by rw [revRE_involutive] : lastCount r = lastCount (revRE (revRE r))).trans
      (lastCount_revRE (revRE r))

/-- Partition `rEpsCount k n + rNonEpsCount k n = rCount k n`. -/
public theorem rEpsCount_add_rNonEpsCount (k n : ℕ) :
    rEpsCount k n + rNonEpsCount k n = rCount k n := by
  rw [rEpsCount, rNonEpsCount, rCount_eq_card, ← Finset.card_union_of_disjoint]
  · congr 1; ext r; cases h : r.matchEpsilon <;> simp [h]
  · rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2

/-- Partition `rPEpsCount k n + rPNonEpsCount k n = rPCount k n`. -/
public theorem rPEpsCount_add_rPNonEpsCount (k n : ℕ) :
    rPEpsCount k n + rPNonEpsCount k n = rPCount k n := by
  rw [rPEpsCount, rPNonEpsCount, rPCount_eq_card, ← Finset.card_union_of_disjoint]
  · congr 1; ext r; cases h : r.matchEpsilon <;> simp [h]
  · rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2

/-- `R_{P,\bar{ε},k} = R_{\bar{ε},k}` (`main.tex:975`): no absorbing pattern is non-nullable. -/
public theorem rPNonEpsCount_eq_rNonEpsCount (k n : ℕ) :
    rPNonEpsCount k n = rNonEpsCount k n := by
  rw [rPNonEpsCount, rNonEpsCount]
  congr 1; ext r
  simp only [Finset.mem_filter, mem_rPFinset_iff, mem_rFinset_iff, inRP_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨⟨h1, ?_⟩, h2⟩, h3⟩
    by_contra habs
    have habs' : isAbsorbingPattern r = true := by cases h : isAbsorbingPattern r <;> simp_all
    have heps := (counts_of_isAbsorbingPattern habs').1
    rw [heps] at h3; cases h3

/-- `rPEpsCount k n + (if n = 2k then C_k else 0) = rEpsCount k n` (`main.tex:976`). -/
public theorem rPEpsCount_add_absorbing {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    rPEpsCount k n + (if n = 2 * k then C_k k else 0) = rEpsCount k n := by
  have h := sum_rFinset_eq_rPFinset_add_absorbing hk n
    (fun r ↦ if r.matchEpsilon then 1 else 0) 1
    (fun r hr ↦ by simp [(counts_of_isAbsorbingPattern hr).1])
  simp only [Finset.sum_boole, Nat.cast_id, one_mul] at h
  exact h.symm

/-- `firstPSum k n + (if n = 2k then k * C_k else 0) = firstSum k n` (`main.tex:1002`). -/
public theorem firstPSum_add_absorbing {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    firstPSum k n + (if n = 2 * k then k * C_k k else 0) = firstSum k n :=
  (sum_rFinset_eq_rPFinset_add_absorbing hk n firstCount k
    (fun _ hr ↦ (counts_of_isAbsorbingPattern hr).2.1)).symm

/-- `followPSum k n + (if n = 2k then k^2 * C_k else 0) = followSum k n` (`main.tex:1091`). -/
public theorem followPSum_add_absorbing {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    followPSum k n + (if n = 2 * k then k ^ 2 * C_k k else 0) = followSum k n :=
  (sum_rFinset_eq_rPFinset_add_absorbing hk n followCount (k ^ 2)
    (fun _ hr ↦ (counts_of_isAbsorbingPattern hr).2.2.2.1)).symm

/-- `followStarPSum k n + (if n = 2k then k^2 * C_k else 0) = followStarSum k n`
(`main.tex:1092`). -/
public theorem followStarPSum_add_absorbing {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    followStarPSum k n + (if n = 2 * k then k ^ 2 * C_k k else 0) = followStarSum k n :=
  (sum_rFinset_eq_rPFinset_add_absorbing hk n followStarCount (k ^ 2)
    (fun _ hr ↦ (counts_of_isAbsorbingPattern hr).2.2.2.2)).symm

/-! ### Base Values and Exact Combinatorial Recurrences -/

private lemma sum_range_symm_nat (n : ℕ) (a b : ℕ → ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) * b (n - i) =
      ∑ i ∈ Finset.range n, b (i + 1) * a (n - i) := by
  refine Finset.sum_bij (fun i _ ↦ n - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi; rw [Finset.mem_range] at hi
    rw [show n - 1 - i + 1 = n - i by omega, show n - (n - 1 - i) = i + 1 by omega, mul_comm]

public theorem rEpsCount_zero (k : ℕ) : rEpsCount k 0 = 0 := by simp [rEpsCount]

public theorem rEpsCount_one (k : ℕ) : rEpsCount k 1 = 1 := by
  have heq : (rFinset k 1).filter (fun r ↦ r.matchEpsilon = true) = {.epsilon} := by
    ext r
    rw [rFinset_one]
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl | ⟨a, rfl⟩, heps⟩
      · rfl
      · simp [RegularExpression.matchEpsilon] at heps
    · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
  rw [rEpsCount, heq, Finset.card_singleton]

public theorem rNonEpsCount_one (k : ℕ) : rNonEpsCount k 1 = k := by
  have h1 := rEpsCount_add_rNonEpsCount k 1
  rw [rEpsCount_one, rCount_one] at h1
  omega

public theorem firstSum_zero (k : ℕ) : firstSum k 0 = 0 := by simp [firstSum]

public theorem firstSum_one (k : ℕ) : firstSum k 1 = k := by
  rw [firstSum, rFinset_one, Finset.sum_union (by simp [Finset.disjoint_singleton_left]),
    Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
  simp

public theorem followSum_zero (k : ℕ) : followSum k 0 = 0 := by simp [followSum]

public theorem followSum_one (k : ℕ) : followSum k 1 = 0 := by
  rw [followSum, rFinset_one, Finset.sum_union (by simp [Finset.disjoint_singleton_left]),
    Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
  simp

public theorem followStarSum_zero (k : ℕ) : followStarSum k 0 = 0 := by simp [followStarSum]

public theorem followStarSum_one (k : ℕ) : followStarSum k 1 = k := by
  rw [followStarSum, rFinset_one, Finset.sum_union (by simp [Finset.disjoint_singleton_left]),
    Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
  simp

/-- Exact combinatorial recurrence for `rEpsCount` (`main.tex:973`). -/
public theorem rEpsCount_succ_succ (k n : ℕ) :
    rEpsCount k (n + 2) =
      rCount k (n + 1) +
      (∑ i ∈ Finset.range n,
        (rPEpsCount k (i + 1) * rPCount k (n - i) +
          rPNonEpsCount k (i + 1) * rPEpsCount k (n - i))) +
      (∑ i ∈ Finset.range n, rEpsCount k (i + 1) * rEpsCount k (n - i)) := by
  have h := sum_rFinset_succ_succ k n (fun r ↦ if r.matchEpsilon then 1 else 0)
  have hlhs : ∑ r ∈ rFinset k (n + 2), (if r.matchEpsilon then 1 else 0) =
      rEpsCount k (n + 2) := by simp [rEpsCount]
  have hstar : ∑ r ∈ rFinset k (n + 1),
      (if (RegularExpression.star r).matchEpsilon then 1 else 0) = rCount k (n + 1) := by
    change ∑ r ∈ rFinset k (n + 1), (if true then 1 else 0) = rCount k (n + 1)
    simp [rCount_eq_card]
  have hplus : ∀ i, ∑ p ∈ rPFinset k (i + 1) ×ˢ rPFinset k (n - i),
      (if (RegularExpression.plus p.1 p.2).matchEpsilon then 1 else 0) =
      rPEpsCount k (i + 1) * rPCount k (n - i) +
        rPNonEpsCount k (i + 1) * rPEpsCount k (n - i) := by
    intro i
    rw [Finset.sum_product]
    have hsplit : ∀ r₁ : RegularExpression (Fin k),
        ∑ r₂ ∈ rPFinset k (n - i),
          (if (RegularExpression.plus r₁ r₂).matchEpsilon then 1 else 0) =
        (if r₁.matchEpsilon then rPCount k (n - i) else rPEpsCount k (n - i)) := by
      intro r₁
      cases hr₁ : r₁.matchEpsilon
      · have hme : ∀ r₂, (r₁ + r₂).matchEpsilon = r₂.matchEpsilon := fun r₂ ↦ by
          change (r₁.matchEpsilon || r₂.matchEpsilon) = r₂.matchEpsilon; simp [hr₁]
        simp [RegularExpression.plus_def, hme, rPEpsCount]
      · have hme : ∀ r₂, (r₁ + r₂).matchEpsilon = true := fun r₂ ↦ by
          change (r₁.matchEpsilon || r₂.matchEpsilon) = true; simp [hr₁]
        simp [RegularExpression.plus_def, hme, rPCount_eq_card]
    simp_rw [hsplit]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul]
    have hne : (rPFinset k (i + 1)).filter (fun x ↦ ¬x.matchEpsilon = true) =
        (rPFinset k (i + 1)).filter (fun x ↦ x.matchEpsilon = false) := by ext x; simp
    rw [hne]; rfl
  have hcomp : ∀ i, ∑ p ∈ rFinset k (i + 1) ×ˢ rFinset k (n - i),
      (if (RegularExpression.comp p.1 p.2).matchEpsilon then 1 else 0) =
      rEpsCount k (i + 1) * rEpsCount k (n - i) := by
    intro i
    rw [Finset.sum_product]
    have hsplit : ∀ r₁ : RegularExpression (Fin k),
        ∑ r₂ ∈ rFinset k (n - i),
          (if (RegularExpression.comp r₁ r₂).matchEpsilon then 1 else 0) =
        (if r₁.matchEpsilon then rEpsCount k (n - i) else 0) := by
      intro r₁
      cases hr₁ : r₁.matchEpsilon
      · have hme : ∀ r₂, (r₁ * r₂).matchEpsilon = false := fun r₂ ↦ by
          change (r₁.matchEpsilon && r₂.matchEpsilon) = false; simp [hr₁]
        simp [RegularExpression.comp_def, hme]
      · have hme : ∀ r₂, (r₁ * r₂).matchEpsilon = r₂.matchEpsilon := fun r₂ ↦ by
          change (r₁.matchEpsilon && r₂.matchEpsilon) = r₂.matchEpsilon; simp [hr₁]
        simp [RegularExpression.comp_def, hme, rEpsCount]
    simp_rw [hsplit]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Nat.nsmul_eq_mul]
    rfl
  rw [hlhs, hstar] at h
  simp_rw [hplus, hcomp] at h
  exact h

/-- Exact combinatorial recurrence for `firstSum` (`main.tex:1001`). -/
public theorem firstSum_succ_succ (k n : ℕ) :
    firstSum k (n + 2) =
      firstSum k (n + 1) +
      2 * (∑ i ∈ Finset.range n, firstPSum k (i + 1) * rPCount k (n - i)) +
      (∑ i ∈ Finset.range n, firstSum k (i + 1) * rCount k (n - i)) +
      (∑ i ∈ Finset.range n, firstSum k (i + 1) * rEpsCount k (n - i)) := by
  have h := sum_rFinset_succ_succ k n firstCount
  have hplus : ∀ i, ∑ p ∈ rPFinset k (i + 1) ×ˢ rPFinset k (n - i), firstCount (.plus p.1 p.2) =
      firstPSum k (i + 1) * rPCount k (n - i) + rPCount k (i + 1) * firstPSum k (n - i) := by
    intro i
    rw [Finset.sum_product]
    simp_rw [RegularExpression.plus_def, firstCount_plus, Finset.sum_add_distrib, Finset.sum_const,
      Nat.nsmul_eq_mul, ← Finset.mul_sum]
    simp [firstPSum, rPCount_eq_card, mul_comm]
  have hcomp : ∀ i, ∑ p ∈ rFinset k (i + 1) ×ˢ rFinset k (n - i), firstCount (.comp p.1 p.2) =
      firstSum k (i + 1) * rCount k (n - i) + rEpsCount k (i + 1) * firstSum k (n - i) := by
    intro i
    rw [Finset.sum_product]
    have hstep : ∀ r₁ : RegularExpression (Fin k),
        ∑ r₂ ∈ rFinset k (n - i), firstCount (.comp r₁ r₂) =
        firstCount r₁ * rCount k (n - i) +
          (if r₁.matchEpsilon then firstSum k (n - i) else 0) := by
      intro r₁
      cases hr₁ : r₁.matchEpsilon <;>
        simp [RegularExpression.comp_def, firstCount_comp, hr₁, Finset.sum_add_distrib,
          rCount_eq_card, firstSum, mul_comm]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, Nat.nsmul_eq_mul]
    rfl
  change firstSum k (n + 2) = _ at h
  simp_rw [firstCount_star, hplus, hcomp] at h
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_range_symm_nat n (fun m ↦ rPCount k m) (fun m ↦ firstPSum k m),
    sum_range_symm_nat n (fun m ↦ rEpsCount k m) (fun m ↦ firstSum k m)]
  change (firstSum k (n + 1) + _) + _ = _
  ring

/-- Exact combinatorial recurrence for `followSum` (`main.tex:1074`). -/
public theorem followSum_succ_succ (k n : ℕ) :
    followSum k (n + 2) =
      followStarSum k (n + 1) +
      2 * (∑ i ∈ Finset.range n, followPSum k (i + 1) * rPCount k (n - i)) +
      2 * (∑ i ∈ Finset.range n, followSum k (i + 1) * rCount k (n - i)) +
      (∑ i ∈ Finset.range n, firstSum k (i + 1) * firstSum k (n - i)) := by
  have h := sum_rFinset_succ_succ k n followCount
  have hplus : ∀ i, ∑ p ∈ rPFinset k (i + 1) ×ˢ rPFinset k (n - i), followCount (.plus p.1 p.2) =
      followPSum k (i + 1) * rPCount k (n - i) + rPCount k (i + 1) * followPSum k (n - i) := by
    intro i
    rw [Finset.sum_product]
    simp_rw [RegularExpression.plus_def, followCount_plus, Finset.sum_add_distrib, Finset.sum_const,
      Nat.nsmul_eq_mul, ← Finset.mul_sum]
    simp [followPSum, rPCount_eq_card, mul_comm]
  have hcomp : ∀ i, ∑ p ∈ rFinset k (i + 1) ×ˢ rFinset k (n - i), followCount (.comp p.1 p.2) =
      followSum k (i + 1) * rCount k (n - i) + rCount k (i + 1) * followSum k (n - i) +
        firstSum k (i + 1) * firstSum k (n - i) := by
    intro i
    rw [Finset.sum_product]
    simp_rw [RegularExpression.comp_def, followCount_comp, Finset.sum_add_distrib, Finset.sum_const,
      Nat.nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have hL : ∑ x ∈ rFinset k (i + 1), lastCount x = firstSum k (i + 1) := lastSum_eq_firstSum k _
    rw [hL]
    simp only [followSum, rCount_eq_card, firstSum]
    ring
  change followSum k (n + 2) = _ at h
  simp_rw [followCount_star, hplus, hcomp] at h
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_range_symm_nat n (fun m ↦ rPCount k m) (fun m ↦ followPSum k m),
    sum_range_symm_nat n (fun m ↦ rCount k m) (fun m ↦ followSum k m)]
  change (followStarSum k (n + 1) + _) + _ = _
  ring

/-- Exact combinatorial recurrence for `followStarSum` (`main.tex:1088-1090`). -/
public theorem followStarSum_succ_succ (k n : ℕ) :
    followStarSum k (n + 2) =
      followStarSum k (n + 1) +
      2 * (∑ i ∈ Finset.range n, followStarPSum k (i + 1) * rPCount k (n - i)) +
      2 * (∑ i ∈ Finset.range n, firstPSum k (i + 1) * firstPSum k (n - i)) +
      2 * (∑ i ∈ Finset.range n, followStarSum k (i + 1) * rEpsCount k (n - i)) +
      2 * (∑ i ∈ Finset.range n, followSum k (i + 1) * rNonEpsCount k (n - i)) +
      2 * (∑ i ∈ Finset.range n, firstSum k (i + 1) * firstSum k (n - i)) := by
  have h := sum_rFinset_succ_succ k n followStarCount
  have hplus : ∀ i, ∑ p ∈ rPFinset k (i + 1) ×ˢ rPFinset k (n - i),
      followStarCount (.plus p.1 p.2) =
      followStarPSum k (i + 1) * rPCount k (n - i) +
        rPCount k (i + 1) * followStarPSum k (n - i) +
        2 * (firstPSum k (i + 1) * firstPSum k (n - i)) := by
    intro i
    rw [Finset.sum_product]
    simp_rw [RegularExpression.plus_def, followStarCount_plus, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have hmul : ∑ x ∈ rPFinset k (i + 1), (∑ y ∈ rPFinset k (n - i), lastCount y) * firstCount x =
        lastPSum k (n - i) * firstPSum k (i + 1) := by rw [← Finset.mul_sum]; rfl
    have hL : ∑ x ∈ rPFinset k (i + 1), lastCount x = firstPSum k (i + 1) :=
      lastPSum_eq_firstPSum k _
    rw [hmul, hL, lastPSum_eq_firstPSum]
    simp only [followStarPSum, rPCount_eq_card, firstPSum]
    ring
  have hcomp : ∀ i, ∑ p ∈ rFinset k (i + 1) ×ˢ rFinset k (n - i),
      followStarCount (.comp p.1 p.2) =
      followStarSum k (i + 1) * rEpsCount k (n - i) +
        followSum k (i + 1) * rNonEpsCount k (n - i) +
        rEpsCount k (i + 1) * followStarSum k (n - i) +
        rNonEpsCount k (i + 1) * followSum k (n - i) +
        2 * (firstSum k (i + 1) * firstSum k (n - i)) := by
    intro i
    rw [Finset.sum_product]
    simp_rw [RegularExpression.comp_def, followStarCount_comp, Finset.sum_add_distrib]
    have h1 : ∑ r₁ ∈ rFinset k (i + 1), ∑ r₂ ∈ rFinset k (n - i),
        (if r₂.matchEpsilon then followStarCount r₁ else followCount r₁) =
        followStarSum k (i + 1) * rEpsCount k (n - i) +
          followSum k (i + 1) * rNonEpsCount k (n - i) := by
      have hinner : ∀ r₁ : RegularExpression (Fin k),
          ∑ r₂ ∈ rFinset k (n - i),
            (if r₂.matchEpsilon then followStarCount r₁ else followCount r₁) =
          followStarCount r₁ * rEpsCount k (n - i) +
            followCount r₁ * rNonEpsCount k (n - i) := by
        intro r₁
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul]
        have hne : (rFinset k (n - i)).filter (fun x ↦ ¬x.matchEpsilon = true) =
            (rFinset k (n - i)).filter (fun x ↦ x.matchEpsilon = false) := by ext x; simp
        rw [hne, mul_comm _ (followStarCount r₁), mul_comm _ (followCount r₁)]; rfl
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
    have h2 : ∑ r₁ ∈ rFinset k (i + 1), ∑ r₂ ∈ rFinset k (n - i),
        (if r₁.matchEpsilon then followStarCount r₂ else followCount r₂) =
        rEpsCount k (i + 1) * followStarSum k (n - i) +
          rNonEpsCount k (i + 1) * followSum k (n - i) := by
      have hinner : ∀ r₁ : RegularExpression (Fin k),
          ∑ r₂ ∈ rFinset k (n - i),
            (if r₁.matchEpsilon then followStarCount r₂ else followCount r₂) =
          (if r₁.matchEpsilon then followStarSum k (n - i) else followSum k (n - i)) := by
        intro r₁; cases r₁.matchEpsilon <;> simp [followStarSum, followSum]
      simp_rw [hinner]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul]
      have hne : (rFinset k (i + 1)).filter (fun x ↦ ¬x.matchEpsilon = true) =
          (rFinset k (i + 1)).filter (fun x ↦ x.matchEpsilon = false) := by ext x; simp
      rw [hne]; rfl
    have h3 : ∑ r₁ ∈ rFinset k (i + 1), ∑ r₂ ∈ rFinset k (n - i),
        lastCount r₁ * firstCount r₂ = firstSum k (i + 1) * firstSum k (n - i) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      change lastSum k (i + 1) * firstSum k (n - i) = _
      rw [lastSum_eq_firstSum]
    have h4 : ∑ r₁ ∈ rFinset k (i + 1), ∑ r₂ ∈ rFinset k (n - i),
        lastCount r₂ * firstCount r₁ = firstSum k (i + 1) * firstSum k (n - i) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      change lastSum k (n - i) * firstSum k (i + 1) = _
      rw [lastSum_eq_firstSum, mul_comm]
    rw [h1, h2, h3, h4]; ring
  change followStarSum k (n + 2) = _ at h
  simp_rw [followStarCount_star, hplus, hcomp] at h
  rw [h]
  repeat rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_symm_nat n (fun m ↦ rPCount k m) (fun m ↦ followStarPSum k m),
    sum_range_symm_nat n (fun m ↦ rEpsCount k m) (fun m ↦ followStarSum k m),
    sum_range_symm_nat n (fun m ↦ rNonEpsCount k m) (fun m ↦ followSum k m)]
  change (followStarSum k (n + 1) + _) + _ = _
  ring

/-! ### Exponential Growth Bounds for Radius of Convergence -/

private lemma sq_le_four_pow (n : ℕ) : n ^ 2 ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
      cases m with
      | zero => norm_num
      | succ m =>
          have hsq : (m + 2) ^ 2 ≤ 4 * (m + 1) ^ 2 := by
            have : 4 * (m + 1) ^ 2 = (m + 2) ^ 2 + 3 * m ^ 2 + 4 * m := by ring
            omega
          calc (m + 2) ^ 2 ≤ 4 * (m + 1) ^ 2 := hsq
            _ ≤ 4 * 4 ^ (m + 1) := Nat.mul_le_mul_left 4 ih
            _ = 4 ^ (m + 2) := (pow_succ' 4 (m + 1)).symm

/-- `rEpsCount k n ≤ (8 * k + 12)^n`. -/
public theorem rEpsCount_le_pow (k n : ℕ) : rEpsCount k n ≤ (8 * k + 12) ^ n := by
  calc rEpsCount k n ≤ rCount k n := by
        rw [rEpsCount, rCount_eq_card]; exact Finset.card_filter_le _ _
    _ ≤ bCount k n := rCount_le_bCount k n
    _ ≤ (8 * k + 12) ^ n := bCount_le_pow k n

/-- `firstSum k n ≤ (32 * k + 48)^n`. -/
public theorem firstSum_le_pow (k n : ℕ) : firstSum k n ≤ (32 * k + 48) ^ n := by
  have h1 : firstSum k n ≤ n * rCount k n := by
    calc firstSum k n = ∑ r ∈ rFinset k n, firstCount r := rfl
      _ ≤ ∑ _r ∈ rFinset k n, n := Finset.sum_le_sum fun r hr ↦ by
            have hsz := (mem_rFinset_iff k n r).mp hr |>.2
            exact le_trans (firstCount_le_alphaSize r) (le_trans (alphaSize_le_treeSize r) hsz.le)
      _ = rCount k n * n := by rw [Finset.sum_const, Nat.nsmul_eq_mul, rCount_eq_card]
      _ = n * rCount k n := mul_comm _ _
  have hn4 : n ≤ 4 ^ n := le_trans (Nat.le_self_pow (by norm_num) n) (sq_le_four_pow n)
  calc firstSum k n ≤ n * rCount k n := h1
    _ ≤ 4 ^ n * (8 * k + 12) ^ n :=
        Nat.mul_le_mul hn4 (le_trans (rCount_le_bCount k n) (bCount_le_pow k n))
    _ = (32 * k + 48) ^ n := by rw [← mul_pow]; congr 1; ring

/-- `followSum k n ≤ (32 * k + 48)^n`. -/
public theorem followSum_le_pow (k n : ℕ) : followSum k n ≤ (32 * k + 48) ^ n := by
  have h1 : followSum k n ≤ n ^ 2 * rCount k n := by
    calc followSum k n = ∑ r ∈ rFinset k n, followCount r := rfl
      _ ≤ ∑ _r ∈ rFinset k n, n ^ 2 := Finset.sum_le_sum fun r hr ↦ by
            have hsz := (mem_rFinset_iff k n r).mp hr |>.2
            have ha := le_trans (alphaSize_le_treeSize r) hsz.le
            exact le_trans (followCount_le_sq_alphaSize r) (Nat.pow_le_pow_left ha 2)
      _ = rCount k n * n ^ 2 := by rw [Finset.sum_const, Nat.nsmul_eq_mul, rCount_eq_card]
      _ = n ^ 2 * rCount k n := mul_comm _ _
  calc followSum k n ≤ n ^ 2 * rCount k n := h1
    _ ≤ 4 ^ n * (8 * k + 12) ^ n :=
        Nat.mul_le_mul (sq_le_four_pow n) (le_trans (rCount_le_bCount k n) (bCount_le_pow k n))
    _ = (32 * k + 48) ^ n := by rw [← mul_pow]; congr 1; ring

/-- `followStarSum k n ≤ (32 * k + 48)^n`. -/
public theorem followStarSum_le_pow (k n : ℕ) : followStarSum k n ≤ (32 * k + 48) ^ n := by
  have h1 : followStarSum k n ≤ n ^ 2 * rCount k n := by
    calc followStarSum k n = ∑ r ∈ rFinset k n, followStarCount r := rfl
      _ ≤ ∑ _r ∈ rFinset k n, n ^ 2 := Finset.sum_le_sum fun r hr ↦ by
            have hsz := (mem_rFinset_iff k n r).mp hr |>.2
            have ha := le_trans (alphaSize_le_treeSize r) hsz.le
            exact le_trans (followStarCount_le_sq_alphaSize r) (Nat.pow_le_pow_left ha 2)
      _ = rCount k n * n ^ 2 := by rw [Finset.sum_const, Nat.nsmul_eq_mul, rCount_eq_card]
      _ = n ^ 2 * rCount k n := mul_comm _ _
  calc followStarSum k n ≤ n ^ 2 * rCount k n := h1
    _ ≤ 4 ^ n * (8 * k + 12) ^ n :=
        Nat.mul_le_mul (sq_le_four_pow n) (le_trans (rCount_le_bCount k n) (bCount_le_pow k n))
    _ = (32 * k + 48) ^ n := by rw [← mul_pow]; congr 1; ring

end Papers.arxiv_2103_13175

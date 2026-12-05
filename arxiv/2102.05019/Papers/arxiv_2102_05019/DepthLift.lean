module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Mika Göös, Russell
   Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, Avi Wigderson, "On the Power and
   Limitations of Branch and Cut", arXiv:2102.05019, https://arxiv.org/abs/2102.05019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05019.GeometricCrux
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantic Cutting Planes Depth Lifting (`XOR₄`)

This module formalizes Section 5.1 (`DepthLift.tex`) of `arXiv:2102.05019`:

## Main results

* `proverWinsIn_iff_resRefutableInDepth`: exact equivalence between Prover–Adversary game depth
  and Resolution depth (`def:prover-adversary`, `DepthLift.tex:16-26`).
* `scpDepth_xor4_lift_ge`: Semantic Cutting Planes depth of `F ∘ XOR₄^n` is at least half the
  Resolution depth of `F` (`thm:cp-depth-lifting`, `DepthLift.tex:10-12`).
-/

public section

namespace Papers.arxiv_2102_05019

open Cslib Cslib.Logic.PL Finset

/-! ### Prover–Adversary Game Characterization of Resolution Depth -/

private theorem resDerives_of_proverWinsFrom {n : ℕ} {φ : CNF (Fin n)} :
    ∀ (S : ProverStrategy n) (ρ : PartialAssign n),
      S.WinsFrom φ ρ →
      ∃ (c : Clause (Fin n)) (d : ℕ),
        d ≤ S.depth ∧ (∀ l ∈ c, ρ l.1 = some (!l.2)) ∧ ResDerivesInDepth φ c d := by
  intro S
  induction S with
  | stop =>
    intro ρ hwin
    obtain ⟨c, hc, hfals⟩ := hwin
    exact ⟨c, 0, le_rfl, hfals, .mem hc⟩
  | query i l r ihl ihr =>
    intro ρ ⟨hnone, hwl, hwr⟩
    obtain ⟨c₁, d₁, hd₁, hf₁, hder₁⟩ := ihl _ hwl
    obtain ⟨c₂, d₂, hd₂, hf₂, hder₂⟩ := ihr _ hwr
    by_cases h1 : (i, true) ∈ c₁
    · by_cases h2 : (i, false) ∈ c₂
      · refine ⟨c₁.resolvent c₂ i, max d₁ d₂ + 1, ?_, ?_, .resolvent i hder₁ hder₂ h1 h2⟩
        · simp only [ProverStrategy.depth_query]; omega
        · intro lit hlit
          rcases Clause.mem_resolvent.1 hlit with ⟨hlit₁, hne⟩ | ⟨hlit₂, hne⟩
          · have hupd := hf₁ lit hlit₁
            by_cases hvi : lit.1 = i
            · exfalso
              have hval : some false = some (!lit.2) := by
                simpa [Function.update, hvi] using hupd
              have hb : lit.2 = true := by
                cases h : lit.2 <;> simp_all
              exact hne (Prod.ext hvi hb)
            · simpa [Function.update, hvi] using hupd
          · have hupd := hf₂ lit hlit₂
            by_cases hvi : lit.1 = i
            · exfalso
              have hval : some true = some (!lit.2) := by
                simpa [Function.update, hvi] using hupd
              have hb : lit.2 = false := by
                cases h : lit.2 <;> simp_all
              exact hne (Prod.ext hvi hb)
            · simpa [Function.update, hvi] using hupd
      · refine ⟨c₂, d₂, by simp only [ProverStrategy.depth_query]; omega,
          fun lit hlit => ?_, hder₂⟩
        have hupd := hf₂ lit hlit
        by_cases hvi : lit.1 = i
        · exfalso
          have hval : some true = some (!lit.2) := by simpa [Function.update, hvi] using hupd
          have hb : lit.2 = false := by cases h : lit.2 <;> simp_all
          have hlit_eq : lit = (i, false) := Prod.ext hvi hb
          exact h2 (hlit_eq ▸ hlit)
        · simpa [Function.update, hvi] using hupd
    · refine ⟨c₁, d₁, by simp only [ProverStrategy.depth_query]; omega,
        fun lit hlit => ?_, hder₁⟩
      have hupd := hf₁ lit hlit
      by_cases hvi : lit.1 = i
      · exfalso
        have hval : some false = some (!lit.2) := by simpa [Function.update, hvi] using hupd
        have hb : lit.2 = true := by cases h : lit.2 <;> simp_all
        have hlit_eq : lit = (i, true) := Prod.ext hvi hb
        exact h1 (hlit_eq ▸ hlit)
      · simpa [Function.update, hvi] using hupd

private theorem proverWinsFrom_of_resDerives {n : ℕ} {φ : CNF (Fin n)} {c : Clause (Fin n)}
    {d : ℕ} (h : ResDerivesInDepth φ c d) :
    ∀ ρ : PartialAssign n, (∀ l ∈ c, ρ l.1 = some (!l.2)) →
      ∃ S : ProverStrategy n, S.depth ≤ d ∧ S.WinsFrom φ ρ := by
  induction h with
  | @mem c hc =>
    intro ρ hf
    exact ⟨.stop, le_rfl, c, hc, hf⟩
  | @weaken c c' d _ hsub ih =>
    intro ρ hf
    obtain ⟨S, hd, hwin⟩ := ih ρ fun l hl => hf l (hsub l hl)
    exact ⟨S, hd.trans (Nat.le_succ _), hwin⟩
  | @resolvent c₁ c₂ d₁ d₂ v _ _ hv₁ hv₂ ih₁ ih₂ =>
    intro ρ hf
    cases hv : ρ v with
    | some b =>
      cases b with
      | false =>
        obtain ⟨S₁, hd₁, hwin₁⟩ := ih₁ ρ fun l hl => by
          by_cases hlv : l = (v, true)
          · subst hlv; simpa using hv
          · exact hf l (Clause.mem_resolvent.2 (Or.inl ⟨hl, hlv⟩))
        exact ⟨S₁, by omega, hwin₁⟩
      | true =>
        obtain ⟨S₂, hd₂, hwin₂⟩ := ih₂ ρ fun l hl => by
          by_cases hlv : l = (v, false)
          · subst hlv; simpa using hv
          · exact hf l (Clause.mem_resolvent.2 (Or.inr ⟨hl, hlv⟩))
        exact ⟨S₂, by omega, hwin₂⟩
    | none =>
      obtain ⟨S₁, hd₁, hwin₁⟩ := ih₁ (Function.update ρ v (some false)) fun l hl => by
        by_cases hlv : l = (v, true)
        · subst hlv; simp
        · have hne : l.1 ≠ v := by
            intro heq
            have h1 := hf l (Clause.mem_resolvent.2 (Or.inl ⟨hl, hlv⟩))
            rw [heq, hv] at h1
            simp at h1
          simpa [Function.update, hne] using hf l (Clause.mem_resolvent.2 (Or.inl ⟨hl, hlv⟩))
      obtain ⟨S₂, hd₂, hwin₂⟩ := ih₂ (Function.update ρ v (some true)) fun l hl => by
        by_cases hlv : l = (v, false)
        · subst hlv; simp
        · have hne : l.1 ≠ v := by
            intro heq
            have h1 := hf l (Clause.mem_resolvent.2 (Or.inr ⟨hl, hlv⟩))
            rw [heq, hv] at h1
            simp at h1
          simpa [Function.update, hne] using hf l (Clause.mem_resolvent.2 (Or.inr ⟨hl, hlv⟩))
      exact ⟨.query v S₁ S₂, by simp only [ProverStrategy.depth_query]; omega,
        ⟨hv, hwin₁, hwin₂⟩⟩

/-- **Prover–Adversary characterization of Resolution depth (`def:prover-adversary`,
`DepthLift.tex:16-26`)**: Prover has a winning strategy of depth at most `d` on `φ` if and only if
`φ` has a Resolution refutation of depth at most `d`. -/
theorem proverWinsIn_iff_resRefutableInDepth {n d : ℕ} (φ : CNF (Fin n)) :
    ProverWinsIn φ d ↔ ResRefutableInDepth φ d := by
  constructor
  · rintro ⟨S, hSd, hwin⟩
    obtain ⟨c, d', hd', hf, hder⟩ := resDerives_of_proverWinsFrom S (fun _ => none) hwin
    have hc : c = [] := by
      cases c with
      | nil => rfl
      | cons l _ =>
        have h1 := hf l List.mem_cons_self
        simp at h1
    subst hc
    exact ⟨d', hd'.trans hSd, hder⟩
  · rintro ⟨d', hd', hder⟩
    obtain ⟨S, hSd, hwin⟩ := proverWinsFrom_of_resDerives hder (fun _ => none) (by simp)
    exact ⟨S, hSd.trans hd', hwin⟩

/-! ### Greedy Boolean Extension Inside a Good Halfspace -/

/-- If `midpointVec ρ ∈ H`, then `ρ` extends to a total `{0, 1}` assignment `σ` with
`boolVec σ ∈ H`. -/
private theorem exists_boolVec_mem_of_midpoint {n : ℕ} (H : RealHalfspace n) (ρ : PartialAssign n)
    (hgood : H.mem (RealHalfspace.midpointVec ρ)) :
    ∃ σ : Fin n → Bool, (∀ i b, ρ i = some b → σ i = b) ∧ H.mem (boolVec σ) := by
  let σ : Fin n → Bool := fun i =>
    match ρ i with
    | some b => b
    | none => decide (0 ≤ H.w i)
  refine ⟨σ, fun i b hi => by simp [σ, hi], ?_⟩
  rw [RealHalfspace.mem_iff] at hgood ⊢
  refine hgood.trans (Finset.sum_le_sum fun i _ => ?_)
  cases h : ρ i with
  | some b => cases b <;> simp [σ, h]
  | none =>
    simp only [σ, h, RealHalfspace.midpointVec_eq_match, boolVec_eq_ite]
    by_cases hw : 0 ≤ H.w i
    · simp only [hw, decide_true, ↓reduceIte]; linarith
    · push Not at hw
      simp only [not_le.2 hw, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith

/-! ### Theorem `thm:cp-depth-lifting`: Lifting Resolution Depth via `XOR₄` -/

/-- The 4 lifted coordinates belonging to block `i : Fin n`. -/
private def blockCoords {n : ℕ} (i : Fin n) : Finset (Fin (n * 4)) :=
  Finset.univ.image fun j : Fin 4 => finProdFinEquiv (i, j)

private theorem mem_blockCoords {n : ℕ} {i : Fin n} {v : Fin (n * 4)} :
    v ∈ blockCoords i ↔ (finProdFinEquiv.symm v).1 = i := by
  simp only [blockCoords, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; simp
  · intro h
    refine ⟨(finProdFinEquiv.symm v).2, ?_⟩
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem card_blockCoords {n : ℕ} (i : Fin n) : (blockCoords i).card = 4 := by
  rw [blockCoords, Finset.card_image_of_injective _ (fun _ _ h => by
    have := finProdFinEquiv.injective h
    exact (Prod.mk.inj this).2), Finset.card_univ, Fintype.card_fin]

/-- A partial assignment `ρ` on `n * 4` lifted variables is *block-closed* (`DepthLift.tex:43`)
if in every block `i : Fin n`, either all 4 bits are fixed or all 4 bits are free. -/
private def IsBlockClosed {n : ℕ} (ρ : PartialAssign (n * 4)) : Prop :=
  ∀ i : Fin n, (∀ j : Fin 4, (ρ (finProdFinEquiv (i, j))).isSome) ∨
    (∀ j : Fin 4, ρ (finProdFinEquiv (i, j)) = none)

private theorem parityOn_fin4 (f : Fin 4 → Bool) :
    parityOn Finset.univ f = (f 0 ^^ f 1 ^^ f 2 ^^ f 3) := by
  rw [parityOn, Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have h : ∀ a b c d : Bool,
      decide (((if a = true then 1 else 0) + ((if b = true then 1 else 0) +
        ((if c = true then 1 else 0) + if d = true then 1 else 0))) % 2 = 1) =
      (a ^^ b ^^ c ^^ d) := by decide
  exact h (f 0) (f 1) (f 2) (f 3)

private theorem decide_add_mod_two (a b : ℕ) :
    decide ((a + b) % 2 = 1) = (decide (a % 2 = 1) ^^ decide (b % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

private theorem parityOn_union_disjoint {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (h : Disjoint s t) (f : ι → Bool) :
    parityOn (s ∪ t) f = (parityOn s f ^^ parityOn t f) := by
  simp only [parityOn, Finset.filter_union]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]
  exact decide_add_mod_two _ _

private theorem xor4Partial_eq_none_iff {n : ℕ} {ρ : PartialAssign (n * 4)}
    (hbc : IsBlockClosed ρ) (i : Fin n) :
    xor4Partial ρ i = none ↔ ∀ j : Fin 4, ρ (finProdFinEquiv (i, j)) = none := by
  rcases hbc i with hall | hnone
  · constructor
    · intro h
      have h0 := Option.isSome_iff_exists.1 (hall 0)
      have h1 := Option.isSome_iff_exists.1 (hall 1)
      have h2 := Option.isSome_iff_exists.1 (hall 2)
      have h3 := Option.isSome_iff_exists.1 (hall 3)
      obtain ⟨b0, hb0⟩ := h0; obtain ⟨b1, hb1⟩ := h1
      obtain ⟨b2, hb2⟩ := h2; obtain ⟨b3, hb3⟩ := h3
      simp [xor4Partial_eq_match, hb0, hb1, hb2, hb3] at h
    · intro h
      have := hall 0
      simp [h 0] at this
  · simp [xor4Partial_eq_match, hnone 0, hnone]

private theorem xor4Partial_eq_some_of_fixed {n : ℕ} {ρ : PartialAssign (n * 4)} {i : Fin n}
    (hfix : ∀ j : Fin 4, (ρ (finProdFinEquiv (i, j))).isSome) :
    xor4Partial ρ i = some (parityOn Finset.univ fun j : Fin 4 =>
      (ρ (finProdFinEquiv (i, j))).getD false) := by
  obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.1 (hfix 0)
  obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.1 (hfix 1)
  obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.1 (hfix 2)
  obtain ⟨b3, hb3⟩ := Option.isSome_iff_exists.1 (hfix 3)
  rw [parityOn_fin4]
  simp [xor4Partial_eq_match, hb0, hb1, hb2, hb3]

private theorem eval_xor4Clause_eq_true_iff {n : ℕ} (c : Clause (Fin n))
    (σ : Fin (n * 4) → Bool) :
    (xor4Clause c).eval σ = true ↔
      c.eval (xor4Map fun p => σ (finProdFinEquiv p)) = true := by
  classical
  let vars : Finset (Fin n) := (c.map Prod.fst).toFinset
  let block : Finset (Fin (n * 4)) :=
    vars.biUnion fun i => Finset.univ.image fun j : Fin 4 => finProdFinEquiv (i, j)
  let bad : Finset (Finset (Fin (n * 4))) :=
    block.powerset.filter fun A =>
      c.eval (fun i => parityOn Finset.univ fun j : Fin 4 =>
        decide (finProdFinEquiv (i, j) ∈ A)) = false
  have hdef : xor4Clause c = bad.toList.map fun A =>
      Clause.exclude block fun v => decide (v ∈ A) := rfl
  rw [hdef, CNF.eval_eq_true_iff]
  simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Clause.eval_exclude_eq_true_iff]
  let Aσ : Finset (Fin (n * 4)) := block.filter fun v => σ v = true
  have hAσ_sub : Aσ ⊆ block := Finset.filter_subset _ _
  have hAσ_agree : ∀ v ∈ block, decide (v ∈ Aσ) = σ v := fun v hv => by
    simp [Aσ, hv]
  have heval_Aσ : c.eval (fun i => parityOn Finset.univ fun j : Fin 4 =>
      decide (finProdFinEquiv (i, j) ∈ Aσ)) =
      c.eval (xor4Map fun p => σ (finProdFinEquiv p)) := by
    have hlit : ∀ l ∈ c,
        (parityOn Finset.univ fun j : Fin 4 => decide (finProdFinEquiv (l.1, j) ∈ Aσ)) =
        xor4Map (fun p => σ (finProdFinEquiv p)) l.1 := by
      intro l hl
      have hlvars : l.1 ∈ vars := List.mem_toFinset.2 (List.mem_map_of_mem hl)
      exact parityOn_congr fun j _ => hAσ_agree _
        (Finset.mem_biUnion.2 ⟨l.1, hlvars, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩)
    cases h1 : c.eval (fun i => parityOn Finset.univ fun j : Fin 4 =>
        decide (finProdFinEquiv (i, j) ∈ Aσ)) <;>
    cases h2 : c.eval (xor4Map fun p => σ (finProdFinEquiv p))
    · rfl
    · obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff _ _).1 h2
      rw [← hlit l hl] at hlt
      have htrue := (Clause.eval_eq_true_iff
        (fun i => parityOn Finset.univ fun j : Fin 4 => decide (finProdFinEquiv (i, j) ∈ Aσ))
        c).2 ⟨l, hl, hlt⟩
      rw [h1] at htrue
      exact Bool.noConfusion htrue
    · obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff _ _).1 h1
      rw [hlit l hl] at hlt
      have htrue := (Clause.eval_eq_true_iff
        (xor4Map fun p => σ (finProdFinEquiv p)) c).2 ⟨l, hl, hlt⟩
      rw [h2] at htrue
      exact Bool.noConfusion htrue
    · rfl
  constructor
  · intro hall
    by_contra hfalse
    have hfeq : c.eval (xor4Map fun p => σ (finProdFinEquiv p)) = false :=
      Bool.eq_false_iff.2 hfalse
    have hAσ_bad : Aσ ∈ bad := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hAσ_sub, by
      rw [heval_Aσ, hfeq]⟩
    obtain ⟨v, hv, hne⟩ := hall Aσ hAσ_bad
    exact hne (hAσ_agree v hv).symm
  · intro htrue A hAbad
    by_contra hmatch
    push Not at hmatch
    have hAsub : A ⊆ block := Finset.mem_powerset.1 (Finset.mem_filter.1 hAbad).1
    have hAeq : A = Aσ := by
      ext v
      by_cases hv : v ∈ block
      · have hm := hmatch v hv
        simp only [Aσ, Finset.mem_filter, hv, true_and]
        cases h : σ v <;> simp_all
      · exact ⟨fun h => absurd (hAsub h) hv, fun h => absurd (hAσ_sub h) hv⟩
    have hf := (Finset.mem_filter.1 hAbad).2
    rw [hAeq, heval_Aσ, htrue] at hf
    exact Bool.noConfusion hf

/-- Closing a single block `i` that has at least 2 free coordinates in `ρ` to achieve a desired
block parity `b`, while preserving `H.mem (midpointVec _)`. -/
private theorem close_block_consistent {n : ℕ} (H : RealHalfspace (n * 4))
    (ρ : PartialAssign (n * 4)) (hgood : H.mem (RealHalfspace.midpointVec ρ))
    (i : Fin n) (hfree2 : 2 ≤ (blockCoords i ∩ freeSet ρ).card) (b : Bool) :
    ∃ ρ' : PartialAssign (n * 4),
      (∀ v, v ∉ blockCoords i → ρ' v = ρ v) ∧
      (∀ j : Fin 4, (ρ' (finProdFinEquiv (i, j))).isSome) ∧
      xor4Partial ρ' i = some b ∧
      H.mem (RealHalfspace.midpointVec ρ') := by
  classical
  set I := blockCoords i ∩ freeSet ρ
  have hdisj : Disjoint I (fixSet ρ) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hnone := mem_freeSet.1 (Finset.mem_inter.1 hv1).2
    have hsome := mem_fixSet.1 hv2
    simp [hnone] at hsome
  set I_fix := blockCoords i ∩ fixSet ρ
  let p_fix : Bool := parityOn I_fix fun v => (ρ v).getD false
  obtain ⟨τ, hfixτ, hparτ, hgood'⟩ :=
    exists_consistent_extension H ρ hgood hdisj hfree2 (xor b p_fix)
  refine ⟨extendPartial ρ τ, ?_, ?_, ?_, hgood'⟩
  · intro v hv
    have hvnotI : v ∉ I := fun h => hv (Finset.mem_inter.1 h).1
    have hvnotτ : τ v = none := by
      have : v ∉ fixSet τ := hfixτ ▸ hvnotI
      cases h : τ v
      · rfl
      · exact absurd (by simp [mem_fixSet, h]) this
    cases h : ρ v <;> simp [h, hvnotτ]
  · intro j
    set v := finProdFinEquiv (i, j)
    cases h : ρ v with
    | some b' => simp [h]
    | none =>
      have hvI : v ∈ I := Finset.mem_inter.2
        ⟨mem_blockCoords.2 (by simp [v]), mem_freeSet.2 h⟩
      have hvτ : v ∈ fixSet τ := hfixτ.symm ▸ hvI
      simpa [extendPartial_eq_or, h] using mem_fixSet.1 hvτ
  · have hfix_all : ∀ j : Fin 4, (extendPartial ρ τ (finProdFinEquiv (i, j))).isSome := by
      intro j
      set v := finProdFinEquiv (i, j)
      cases h : ρ v with
      | some b' => simp [h]
      | none =>
        have hvI : v ∈ I := Finset.mem_inter.2
          ⟨mem_blockCoords.2 (by simp [v]), mem_freeSet.2 h⟩
        simpa [extendPartial_eq_or, h] using mem_fixSet.1 (hfixτ.symm ▸ hvI)
    rw [xor4Partial_eq_some_of_fixed hfix_all]
    congr 1
    -- Compute parity over `blockCoords i = I ∪ I_fix`.
    have hpart_disj : Disjoint I I_fix := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hnone := mem_freeSet.1 (Finset.mem_inter.1 hv1).2
      have hsome := mem_fixSet.1 (Finset.mem_inter.1 hv2).2
      simp [hnone] at hsome
    have hpart_union : I ∪ I_fix = blockCoords i := by
      ext v
      simp only [I, I_fix, Finset.mem_union, Finset.mem_inter, mem_freeSet, mem_fixSet]
      cases ρ v <;> simp
    have hpar_img : (parityOn Finset.univ fun j : Fin 4 =>
        (extendPartial ρ τ (finProdFinEquiv (i, j))).getD false) =
        parityOn (blockCoords i) fun v => (extendPartial ρ τ v).getD false := by
      simp only [parityOn, blockCoords]
      congr 2
      have hinj : Function.Injective (fun j : Fin 4 => finProdFinEquiv (i, j)) :=
        fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2
      rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    have hpar_union : (parityOn (blockCoords i) fun v => (extendPartial ρ τ v).getD false) =
        xor (parityOn I fun v => (extendPartial ρ τ v).getD false)
            (parityOn I_fix fun v => (extendPartial ρ τ v).getD false) :=
      hpart_union ▸ parityOn_union_disjoint hpart_disj _
    have hpar_I : (parityOn I fun v => (extendPartial ρ τ v).getD false) =
        parityOn I fun v => (τ v).getD false :=
      parityOn_congr fun v hv => by
        simp [mem_freeSet.1 (Finset.mem_inter.1 hv).2]
    have hpar_Ifix : (parityOn I_fix fun v => (extendPartial ρ τ v).getD false) = p_fix :=
      parityOn_congr fun v hv => by
        obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (mem_fixSet.1 (Finset.mem_inter.1 hv).2)
        simp [hb']
    rw [hpar_img, hpar_union, hpar_I, hpar_Ifix, hparτ]
    cases b <;> cases p_fix <;> rfl

/-- Core inductive lemma for `thm:cp-depth-lifting`: from any node `u` of an `sCP` refutation DAG
of `xor4Lift φ` and any block-closed partial assignment `ρ` keeping `D.label u` good, Prover wins
the Prover–Adversary game on `φ` from `xor4Partial ρ` in at most `2 * D.nodeDepth u` rounds. -/
private theorem proverWinsFrom_of_scpDAG_xor4Lift {n : ℕ} {φ : CNF (Fin n)}
    (D : SCPDAG (xor4Lift φ)) :
    ∀ (d : ℕ) (u : Fin D.numNodes) (ρ : PartialAssign (n * 4)),
      D.nodeDepth u ≤ d →
      IsBlockClosed ρ →
      (D.label u).mem (RealHalfspace.midpointVec ρ) →
      ∃ S : ProverStrategy n, S.depth ≤ 2 * d ∧ S.WinsFrom φ (xor4Partial ρ) := by
  intro d
  induction d with
  | zero =>
    intro u ρ hdepth hbc hgood
    have hleaf : D.children u = none := by
      cases hc : D.children u with
      | none => rfl
      | some vw =>
        have := D.nodeDepth_internal hc
        omega
    obtain ⟨cl, hcl_mem, hcl_fals⟩ := D.leaf_sound u hleaf
    rw [mem_xor4Lift_iff] at hcl_mem
    obtain ⟨c, hcφ, hcl_in⟩ := hcl_mem
    refine ⟨.stop, le_rfl, c, hcφ, ?_⟩
    by_contra hnotfals
    push Not at hnotfals
    obtain ⟨l, hl, hne⟩ := hnotfals
    cases hval : xor4Partial ρ l.1 with
    | some b =>
      have hb : b = l.2 := by
        cases b <;> cases h2 : l.2 <;> simp_all
      obtain ⟨σ, hσext, hσmem⟩ := exists_boolVec_mem_of_midpoint (D.label u) ρ hgood
      have hxor : xor4Map (fun p => σ (finProdFinEquiv p)) l.1 = l.2 := by
        rcases hbc l.1 with hfix | hnone
        · have heq := xor4Partial_eq_some_of_fixed hfix
          rw [hval] at heq
          have hb' := Option.some.inj heq
          rw [← hb, hb', xor4Map_eq_parityOn]
          exact parityOn_congr fun j _ => by
            obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (hfix j)
            rw [hσext _ _ hb', hb']; rfl
        · have := (xor4Partial_eq_none_iff hbc l.1).2 hnone
          rw [hval] at this
          simp at this
      have hceval : c.eval (xor4Map fun p => σ (finProdFinEquiv p)) = true :=
        (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, hxor⟩
      have hcl_true : cl.eval σ = true :=
        ((CNF.eval_eq_true_iff _ _).1 ((eval_xor4Clause_eq_true_iff c σ).2 hceval)) cl hcl_in
      have hcl_false := hcl_fals σ hσmem
      simp [hcl_true] at hcl_false
    | none =>
      have hnone_all := (xor4Partial_eq_none_iff hbc l.1).1 hval
      have hfree4 : 2 ≤ (blockCoords l.1 ∩ freeSet ρ).card := by
        have heq : blockCoords l.1 ∩ freeSet ρ = blockCoords l.1 := by
          rw [Finset.inter_eq_left]
          intro v hv
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
          exact mem_freeSet.2 (hnone_all j)
        rw [heq, card_blockCoords]
        omega
      obtain ⟨ρ', -, hfix', hxor', hgood'⟩ :=
        close_block_consistent (D.label u) ρ hgood l.1 hfree4 l.2
      obtain ⟨σ, hσext, hσmem⟩ := exists_boolVec_mem_of_midpoint (D.label u) ρ' hgood'
      have hxor_σ : xor4Map (fun p => σ (finProdFinEquiv p)) l.1 = l.2 := by
        have heq := xor4Partial_eq_some_of_fixed hfix'
        rw [hxor'] at heq
        have hb' := Option.some.inj heq
        rw [hb', xor4Map_eq_parityOn]
        exact parityOn_congr fun j _ => by
          obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (hfix' j)
          rw [hσext _ _ hb', hb']; rfl
      have hceval : c.eval (xor4Map fun p => σ (finProdFinEquiv p)) = true :=
        (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, hxor_σ⟩
      have hcl_true : cl.eval σ = true :=
        ((CNF.eval_eq_true_iff _ _).1 ((eval_xor4Clause_eq_true_iff c σ).2 hceval)) cl hcl_in
      have hcl_false := hcl_fals σ hσmem
      simp [hcl_true] at hcl_false
  | succ d ih =>
    intro u ρ hdepth hbc hgood
    cases hc : D.children u with
    | none =>
      have h0 : D.nodeDepth u = 0 := D.nodeDepth_leaf hc
      -- Leaf case: depth 0 strategy already works.
      obtain ⟨S, hSd, hwin⟩ := ih u ρ (by omega) hbc hgood
      exact ⟨S, by omega, hwin⟩
    | some vw =>
      rcases vw with ⟨v, w⟩
      have hdu := D.nodeDepth_internal hc
      have hdv : D.nodeDepth v ≤ d := by omega
      have hdw : D.nodeDepth w ≤ d := by omega
      obtain ⟨τ, hdisj, hτcard, hmem_child⟩ := crux_bool_restrict (D.label u) (D.label v)
        (D.label w) ρ hgood (fun σ _ hσ => D.internal_sound u v w hc σ hσ)
      -- Choose the good child `u'` (`v` or `w`).
      obtain ⟨u', hdu', hgood_child⟩ :
          ∃ u' : Fin D.numNodes, D.nodeDepth u' ≤ d ∧
            (D.label u').mem (RealHalfspace.midpointVec (extendPartial ρ τ)) := by
        rcases hmem_child with hv | hw
        · exact ⟨v, hdv, hv⟩
        · exact ⟨w, hdw, hw⟩
      set ρ₁ := extendPartial ρ τ
      -- Blocks touched by `τ` (all previously free since `fixSet τ` is disjoint from `fixSet ρ`).
      set B : Finset (Fin n) := (fixSet τ).image fun x => (finProdFinEquiv.symm x).1
      have hBcard : B.card ≤ 2 := Finset.card_image_le.trans hτcard
      have hB_free_in_ρ : ∀ i ∈ B, xor4Partial ρ i = none := by
        intro i hi
        obtain ⟨x, hxτ, rfl⟩ := Finset.mem_image.1 hi
        have hxnotρ : x ∉ fixSet ρ := Finset.disjoint_left.1 hdisj hxτ
        have hxnone : ρ x = none := by
          cases h : ρ x
          · rfl
          · exact absurd (by simp [mem_fixSet, h]) hxnotρ
        rw [xor4Partial_eq_none_iff hbc]
        rcases hbc (finProdFinEquiv.symm x).1 with hall | hnone
        · exfalso
          have := hall (finProdFinEquiv.symm x).2
          rw [Prod.mk.eta, Equiv.apply_symm_apply, hxnone] at this
          simp at this
        · exact hnone
      have hB_free2 : ∀ i ∈ B, 2 ≤ (blockCoords i ∩ freeSet ρ₁).card := by
        intro i hi
        have hnone_ρ := (xor4Partial_eq_none_iff hbc i).1 (hB_free_in_ρ i hi)
        have hdiff : blockCoords i \ fixSet τ ⊆ blockCoords i ∩ freeSet ρ₁ := by
          intro x hx
          have hxblk := (Finset.mem_sdiff.1 hx).1
          have hxnotτ := (Finset.mem_sdiff.1 hx).2
          have hxnoneτ : τ x = none := by
            cases h : τ x
            · rfl
            · exact absurd (by simp [mem_fixSet, h]) hxnotτ
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hxblk
          exact Finset.mem_inter.2
            ⟨hxblk, mem_freeSet.2 (by simp [ρ₁, hnone_ρ j, hxnoneτ])⟩
        have h1 : (blockCoords i).card - (fixSet τ).card ≤ (blockCoords i \ fixSet τ).card :=
          Finset.le_card_sdiff _ _
        have h2 := Finset.card_le_card hdiff
        rw [card_blockCoords] at h1
        omega
      have hout_eq : ∀ i, i ∉ B → ∀ j : Fin 4,
          ρ₁ (finProdFinEquiv (i, j)) = ρ (finProdFinEquiv (i, j)) := by
        intro i hi j
        have hnotτ : finProdFinEquiv (i, j) ∉ fixSet τ := fun h =>
          hi (Finset.mem_image.2 ⟨_, h, by simp⟩)
        have hnoneτ : τ (finProdFinEquiv (i, j)) = none := by
          cases h : τ (finProdFinEquiv (i, j))
          · rfl
          · exact absurd (by simp [mem_fixSet, h]) hnotτ
        cases h : ρ (finProdFinEquiv (i, j)) <;> simp [ρ₁, h, hnoneτ]
      -- Case split on `B.card ≤ 2` (`0`, `1`, or `2` blocks to query and close).
      by_cases hB0 : B = ∅
      · have hρ₁_eq : ρ₁ = ρ := by
          funext x
          have hx := hout_eq (finProdFinEquiv.symm x).1 (by simp [hB0]) (finProdFinEquiv.symm x).2
          rwa [Prod.mk.eta, Equiv.apply_symm_apply] at hx
        rw [hρ₁_eq] at hgood_child
        obtain ⟨S, hSd, hwin⟩ := ih u' ρ hdu' hbc hgood_child
        exact ⟨S, by omega, hwin⟩
      · obtain ⟨i₁, hi₁B⟩ := Finset.nonempty_iff_ne_empty.2 hB0
        have hi₁_none : xor4Partial ρ i₁ = none := hB_free_in_ρ i₁ hi₁B
        -- Helper: given a choice `b₁` for block `i₁`, finish closing `B.erase i₁` (size ≤ 1).
        have hstep1 : ∀ b₁ : Bool, ∃ S₁ : ProverStrategy n,
            S₁.depth ≤ 2 * d + 1 ∧
            S₁.WinsFrom φ (Function.update (xor4Partial ρ) i₁ (some b₁)) := by
          intro b₁
          obtain ⟨ρ₂, hρ₂_out, hρ₂_fix, hρ₂_xor, hρ₂_good⟩ :=
            close_block_consistent (D.label u') ρ₁ hgood_child i₁ (hB_free2 i₁ hi₁B) b₁
          by_cases hB1 : B.erase i₁ = ∅
          · have hbc₂ : IsBlockClosed ρ₂ := by
              intro i
              by_cases hi : i = i₁
              · subst hi; exact Or.inl hρ₂_fix
              · have hiB : i ∉ B := fun h => by
                  have : i ∈ B.erase i₁ := Finset.mem_erase.2 ⟨hi, h⟩
                  simp [hB1] at this
                have heq : ∀ j : Fin 4, ρ₂ (finProdFinEquiv (i, j)) = ρ (finProdFinEquiv (i, j)) :=
                  fun j => (hρ₂_out _ (by simp [mem_blockCoords, hi])).trans (hout_eq i hiB j)
                simpa [heq] using hbc i
            have hxor₂ : xor4Partial ρ₂ = Function.update (xor4Partial ρ) i₁ (some b₁) := by
              funext i
              by_cases hi : i = i₁
              · subst hi; simp [hρ₂_xor]
              · have hiB : i ∉ B := fun h => by
                  have : i ∈ B.erase i₁ := Finset.mem_erase.2 ⟨hi, h⟩
                  simp [hB1] at this
                have heq : ∀ j : Fin 4, ρ₂ (finProdFinEquiv (i, j)) = ρ (finProdFinEquiv (i, j)) :=
                  fun j => (hρ₂_out _ (by simp [mem_blockCoords, hi])).trans (hout_eq i hiB j)
                simp only [Function.update, hi, ↓reduceDIte, xor4Partial_eq_match, heq]
            obtain ⟨S, hSd, hwin⟩ := ih u' ρ₂ hdu' hbc₂ hρ₂_good
            rw [hxor₂] at hwin
            exact ⟨S, by omega, hwin⟩
          · obtain ⟨i₂, hi₂⟩ := Finset.nonempty_iff_ne_empty.2 hB1
            have hi₂ne : i₂ ≠ i₁ := (Finset.mem_erase.1 hi₂).1
            have hi₂B : i₂ ∈ B := (Finset.mem_erase.1 hi₂).2
            have hB2_empty : (B.erase i₁).erase i₂ = ∅ := by
              rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hi₂,
                Finset.card_erase_of_mem hi₁B]
              omega
            have hi₂_free2 : 2 ≤ (blockCoords i₂ ∩ freeSet ρ₂).card := by
              have heq : blockCoords i₂ ∩ freeSet ρ₂ = blockCoords i₂ ∩ freeSet ρ₁ := by
                ext x
                simp only [Finset.mem_inter, mem_freeSet]
                refine and_congr_right fun hx => ?_
                have hxnot1 : x ∉ blockCoords i₁ := by
                  rw [mem_blockCoords] at hx ⊢
                  rw [hx]
                  exact hi₂ne
                rw [hρ₂_out x hxnot1]
              rw [heq]
              exact hB_free2 i₂ hi₂B
            have hstep2 : ∀ b₂ : Bool, ∃ S₂ : ProverStrategy n,
                S₂.depth ≤ 2 * d ∧
                S₂.WinsFrom φ (Function.update
                  (Function.update (xor4Partial ρ) i₁ (some b₁)) i₂ (some b₂)) := by
              intro b₂
              obtain ⟨ρ₃, hρ₃_out, hρ₃_fix, hρ₃_xor, hρ₃_good⟩ :=
                close_block_consistent (D.label u') ρ₂ hρ₂_good i₂ hi₂_free2 b₂
              have hbc₃ : IsBlockClosed ρ₃ := by
                intro i
                by_cases h2 : i = i₂
                · subst h2; exact Or.inl hρ₃_fix
                · by_cases h1 : i = i₁
                  · subst h1
                    refine Or.inl fun j => ?_
                    rw [hρ₃_out _ (by simp [mem_blockCoords, h2])]
                    exact hρ₂_fix j
                  · have hiB : i ∉ B := fun h => by
                      have : i ∈ (B.erase i₁).erase i₂ :=
                        Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, h⟩⟩
                      simp [hB2_empty] at this
                    have heq : ∀ j : Fin 4,
                        ρ₃ (finProdFinEquiv (i, j)) = ρ (finProdFinEquiv (i, j)) := fun j =>
                      (hρ₃_out _ (by simp [mem_blockCoords, h2])).trans
                        ((hρ₂_out _ (by simp [mem_blockCoords, h1])).trans (hout_eq i hiB j))
                    simpa [heq] using hbc i
              have hxor₃ : xor4Partial ρ₃ =
                  Function.update (Function.update (xor4Partial ρ) i₁ (some b₁)) i₂ (some b₂) := by
                funext i
                by_cases h2 : i = i₂
                · subst h2; simp [hρ₃_xor]
                · by_cases h1 : i = i₁
                  · subst h1
                    have heq : ∀ j : Fin 4,
                        ρ₃ (finProdFinEquiv (i, j)) = ρ₂ (finProdFinEquiv (i, j)) := fun j =>
                      hρ₃_out _ (by simp [mem_blockCoords, h2])
                    simp only [Function.update, h2, ↓reduceDIte]
                    rw [show xor4Partial ρ₃ i = xor4Partial ρ₂ i by
                          simp only [xor4Partial_eq_match, heq],
                      hρ₂_xor]
                  · have hiB : i ∉ B := fun h => by
                      have : i ∈ (B.erase i₁).erase i₂ :=
                        Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, h⟩⟩
                      simp [hB2_empty] at this
                    have heq : ∀ j : Fin 4,
                        ρ₃ (finProdFinEquiv (i, j)) = ρ (finProdFinEquiv (i, j)) := fun j =>
                      (hρ₃_out _ (by simp [mem_blockCoords, h2])).trans
                        ((hρ₂_out _ (by simp [mem_blockCoords, h1])).trans (hout_eq i hiB j))
                    simp only [Function.update, h2, h1, ↓reduceDIte, xor4Partial_eq_match, heq]
              obtain ⟨S, hSd, hwin⟩ := ih u' ρ₃ hdu' hbc₃ hρ₃_good
              rw [hxor₃] at hwin
              exact ⟨S, hSd, hwin⟩
            obtain ⟨S_f, hSf_d, hSf_w⟩ := hstep2 false
            obtain ⟨S_t, hSt_d, hSt_w⟩ := hstep2 true
            have hi₂_none : Function.update (xor4Partial ρ) i₁ (some b₁) i₂ = none := by
              simp [Function.update, hi₂ne, hB_free_in_ρ i₂ hi₂B]
            exact ⟨.query i₂ S_f S_t, by simp only [ProverStrategy.depth_query]; omega,
              ⟨hi₂_none, hSf_w, hSt_w⟩⟩
        obtain ⟨S_f, hSf_d, hSf_w⟩ := hstep1 false
        obtain ⟨S_t, hSt_d, hSt_w⟩ := hstep1 true
        exact ⟨.query i₁ S_f S_t, by simp only [ProverStrategy.depth_query]; omega,
          ⟨hi₁_none, hSf_w, hSt_w⟩⟩

/-- **Theorem `thm:cp-depth-lifting` (`DepthLift.tex:10-12`)**: for every CNF formula `φ`, if
`xor4Lift φ` has a Semantic Cutting Planes refutation of depth at most `d`, then `φ` has a
Resolution refutation of depth at most `2 * d` (i.e., `depth_sCP(φ ∘ XOR₄^n) ≥ depth_Res(φ) / 2`).
-/
theorem scpDepth_xor4_lift_ge {n d : ℕ} (φ : CNF (Fin n)) (h : SCPRefutableInDepth (xor4Lift φ) d) :
    ResRefutableInDepth φ (2 * d) := by
  obtain ⟨D, hDd⟩ := h
  have hbc0 : IsBlockClosed (fun _ : Fin (n * 4) => none) := fun _ => Or.inr fun _ => rfl
  have hgood0 : (D.label D.root).mem (RealHalfspace.midpointVec fun _ => none) :=
    D.root_univ _
  obtain ⟨S, hSd, hwin⟩ :=
    proverWinsFrom_of_scpDAG_xor4Lift D d D.root (fun _ => none) hDd hbc0 hgood0
  have hxor0 : xor4Partial (fun _ : Fin (n * 4) => none) = fun _ => none := by
    funext i; simp [xor4Partial_eq_match]
  rw [hxor0] at hwin
  exact (proverWinsIn_iff_resRefutableInDepth φ).1 ⟨S, hSd, hwin⟩

end Papers.arxiv_2102_05019

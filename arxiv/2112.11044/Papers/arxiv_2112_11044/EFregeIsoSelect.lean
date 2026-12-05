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

public import Papers.arxiv_2112_11044.EFregeSimulation
import Mathlib.Tactic.Linarith

/-!
# Unconditional Polynomial Simulation of Select-Isomorphic `MRes-T`

This module proves an unconditional polynomial-size `eFrege+∀red` simulation for the fragment of
`MRes-T` in which every `#`-union step `(a, b)` either has a trivial (`*`) operand or is witnessed
by a finite shared-DAG isomorphism chain (`TNodeIsoChain`). This recovers the polynomial simulation
of original Merge Resolution (`MRes`, where merge maps only merge isomorphic or trivial operands)
without any unproven complexity-theoretic assumptions.

## Main definitions

- `Papers.arxiv_2112_11044.TNodeIsoChain`: explicit finite bottom-up shared-DAG isomorphism
  witness between pairs of nodes in a `T`-graph proof.

## Main results

- `Papers.arxiv_2112_11044.efregeAllRed_simulates_isoSelect_mresT`: unconditional polynomial-size
  simulation of select-isomorphic `MRes-T` refutations by `eFrege+∀red`.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

universe u v

section IsoSelectSimulation

variable {V : Type v} [DecidableEq V]

/-- Explicit bottom-up shared-DAG isomorphism chain (newest pair first) witnessing that every pair
`(p, q)` in the chain computes the same partial strategy in the shared `T`-DAG for universal `u`. -/
inductive TNodeIsoChain (Φ : PCNF V) (steps : List (MResStep V)) (u : V) :
    List (ℕ × ℕ) → Prop where
  /-- Empty isomorphism chain. -/
  | nil : TNodeIsoChain Φ steps u []
  /-- Reflexive pair `(p, p)` for any valid line index `p`. -/
  | refl {p : ℕ} {rest : List (ℕ × ℕ)} :
      TNodeIsoChain Φ steps u rest → p < steps.length →
      TNodeIsoChain Φ steps u ((p, p) :: rest)
  /-- Identical leaf nodes `.leaf c` at indices `p` and `q`. -/
  | leaf {p q : ℕ} {c : Option Bool} {rest : List (ℕ × ℕ)} :
      TNodeIsoChain Φ steps u rest → (hp : p < steps.length) → (hq : q < steps.length) →
      stepToTNode Φ u p (steps[p]'hp) = .leaf c →
      stepToTNode Φ u q (steps[q]'hq) = .leaf c →
      TNodeIsoChain Φ steps u ((p, q) :: rest)
  /-- Isomorphic `ite` nodes branching on the same variable `x` with isomorphic children in
  `rest`. -/
  | ite {p q : ℕ} {x : V} {p₁ p₂ q₁ q₂ : ℕ} {rest : List (ℕ × ℕ)} :
      TNodeIsoChain Φ steps u rest → (hp : p < steps.length) → (hq : q < steps.length) →
      stepToTNode Φ u p (steps[p]'hp) = .ite x p₁ p₂ →
      stepToTNode Φ u q (steps[q]'hq) = .ite x q₁ q₂ →
      (p₁, q₁) ∈ rest → (p₂, q₂) ∈ rest →
      TNodeIsoChain Φ steps u ((p, q) :: rest)
  /-- Isomorphic `#`-union nodes with isomorphic children in `rest`. -/
  | union {p q p₁ p₂ q₁ q₂ : ℕ} {rest : List (ℕ × ℕ)} :
      TNodeIsoChain Φ steps u rest → (hp : p < steps.length) → (hq : q < steps.length) →
      stepToTNode Φ u p (steps[p]'hp) = .union p₁ p₂ →
      stepToTNode Φ u q (steps[q]'hq) = .union q₁ q₂ →
      (p₁, q₁) ∈ rest → (p₂, q₂) ∈ rest →
      TNodeIsoChain Φ steps u ((p, q) :: rest)

/-- Fixed universal Frege size bound for all single-step isomorphism and trivial-leaf schemas. -/
private abbrev IsoStepBounds (K : ℕ) : Prop :=
  (∀ {W : Type v} {Γ : List (Formula W)} (z : Formula W),
    DerivableInSize Γ (propIff z z) K) ∧
  (∀ {W : Type v} {Γ : List (Formula W)} (da db va vb : Formula W),
    propIff da ⊥ ∈ Γ → DerivableInSize Γ (.imp da (.imp db (propIff va vb))) K) ∧
  (∀ {W : Type v} {Γ : List (Formula W)} (da db va vb : Formula W),
    propIff db ⊥ ∈ Γ → DerivableInSize Γ (.imp da (.imp db (propIff va vb))) K) ∧
  (∀ {W : Type v} {Γ : List (Formula W)} (da db va vb : Formula W),
    propIff va vb ∈ Γ → DerivableInSize Γ (.imp da (.imp db (propIff va vb))) K) ∧
  (∀ {W : Type v} {Γ : List (Formula W)} (z₁ z₂ c : Formula W),
    propIff z₁ c ∈ Γ → propIff z₂ c ∈ Γ → DerivableInSize Γ (propIff z₁ z₂) K) ∧
  (∀ {W : Type v} {Γ : List (Formula W)} (z₁ z₂ x a₁ b₁ a₂ b₂ : Formula W),
    propIff z₁ (.or (.and x b₁) (.and (Proposition.neg x) a₁)) ∈ Γ →
    propIff z₂ (.or (.and x b₂) (.and (Proposition.neg x) a₂)) ∈ Γ →
    propIff a₁ a₂ ∈ Γ → propIff b₁ b₂ ∈ Γ →
    DerivableInSize Γ (propIff z₁ z₂) K) ∧
  (∀ {W : Type v} {Γ : List (Formula W)} (z₁ z₂ a₁ b₁ a₂ b₂ : Formula W),
    propIff z₁ (.or a₁ b₁) ∈ Γ → propIff z₂ (.or a₂ b₂) ∈ Γ →
    propIff a₁ a₂ ∈ Γ → propIff b₁ b₂ ∈ Γ →
    DerivableInSize Γ (propIff z₁ z₂) K) ∧
  (∀ {W : Type v} {Γ : List (Formula W)} (v₁ v₂ s₁ a₁ b₁ s₂ a₂ b₂ : Formula W),
    propIff v₁ (.or (.and s₁ a₁) (.and (Proposition.neg s₁) b₁)) ∈ Γ →
    propIff v₂ (.or (.and s₂ a₂) (.and (Proposition.neg s₂) b₂)) ∈ Γ →
    propIff s₁ s₂ ∈ Γ → propIff a₁ a₂ ∈ Γ → propIff b₁ b₂ ∈ Γ →
    DerivableInSize Γ (propIff v₁ v₂) K)

private theorem exists_iso_step_bounds : ∃ K : ℕ, IsoStepBounds.{v} K := by
  let a : Fin 8 → Formula (Fin 8) := fun i ↦ .atom i
  let vec8 : ∀ {W : Type v}, Formula W → Formula W → Formula W → Formula W →
      Formula W → Formula W → Formula W → Formula W → Fin 8 → Formula W :=
    fun x0 x1 x2 x3 x4 x5 x6 x7 i ↦
      match i with
      | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
      | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7
  have htRefl : ∃ n, DerivableInSize ([] : List (Formula (Fin 8))) (propIff (a 0) (a 0)) n :=
    frege_complete_tautology _ fun σ ↦ by simp [a]
  have htBotL : ∃ n, DerivableInSize ([] : List (Formula (Fin 8)))
      (.imp (propIff (a 0) ⊥) (.imp (a 0) (.imp (a 1) (propIff (a 2) (a 3))))) n :=
    frege_complete_tautology _ fun σ ↦ by
      have h : ∀ x0 x1 x2 x3 : Bool,
          (!(decide (x0 = false)) || (!x0 || (!x1 || decide (x2 = x3)))) = true := by decide
      simp only [a, Proposition.eval_imp_bool, eval_propIff]
      exact h (σ 0) (σ 1) (σ 2) (σ 3)
  have htBotR : ∃ n, DerivableInSize ([] : List (Formula (Fin 8)))
      (.imp (propIff (a 1) ⊥) (.imp (a 0) (.imp (a 1) (propIff (a 2) (a 3))))) n :=
    frege_complete_tautology _ fun σ ↦ by
      have h : ∀ x0 x1 x2 x3 : Bool,
          (!(decide (x1 = false)) || (!x0 || (!x1 || decide (x2 = x3)))) = true := by decide
      simp only [a, Proposition.eval_imp_bool, eval_propIff]
      exact h (σ 0) (σ 1) (σ 2) (σ 3)
  have htWeaken : ∃ n, DerivableInSize ([] : List (Formula (Fin 8)))
      (.imp (propIff (a 2) (a 3)) (.imp (a 0) (.imp (a 1) (propIff (a 2) (a 3))))) n :=
    frege_complete_tautology _ fun σ ↦ by
      have h : ∀ x0 x1 x2 x3 : Bool,
          (!(decide (x2 = x3)) || (!x0 || (!x1 || decide (x2 = x3)))) = true := by decide
      simp only [a, Proposition.eval_imp_bool, eval_propIff]
      exact h (σ 0) (σ 1) (σ 2) (σ 3)
  have htSameC : ∃ n, DerivableInSize ([] : List (Formula (Fin 8)))
      (imps [propIff (a 0) (a 2), propIff (a 1) (a 2)] (propIff (a 0) (a 1))) n :=
    frege_complete_tautology _ fun σ ↦ by
      have h : ∀ x0 x1 x2 : Bool,
          (!(decide (x0 = x2)) || (!(decide (x1 = x2)) || decide (x0 = x1))) = true := by decide
      simp only [a, imps, List.foldr, Proposition.eval_imp_bool, eval_propIff]
      exact h (σ 0) (σ 1) (σ 2)
  have htIte : ∃ n, DerivableInSize ([] : List (Formula (Fin 8)))
      (imps [propIff (a 0) (.or (.and (a 2) (a 4)) (.and (Proposition.neg (a 2)) (a 3))),
             propIff (a 1) (.or (.and (a 2) (a 6)) (.and (Proposition.neg (a 2)) (a 5))),
             propIff (a 3) (a 5), propIff (a 4) (a 6)] (propIff (a 0) (a 1))) n :=
    frege_complete_tautology _ fun σ ↦ by
      have h : ∀ x0 x1 x2 x3 x4 x5 x6 : Bool,
          (!(decide (x0 = ((x2 && x4) || (!x2 && x3)))) ||
           (!(decide (x1 = ((x2 && x6) || (!x2 && x5)))) ||
            (!(decide (x3 = x5)) || (!(decide (x4 = x6)) || decide (x0 = x1))))) = true := by
        decide
      simp only [a, imps, List.foldr, eval_propIff, Proposition.eval_imp_bool,
        Proposition.eval_or_bool, Proposition.eval_and_bool,
        show Proposition.eval σ ⊥ = false from rfl, Bool.or_false]
      exact h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6)
  have htOr : ∃ n, DerivableInSize ([] : List (Formula (Fin 8)))
      (imps [propIff (a 0) (.or (a 2) (a 3)), propIff (a 1) (.or (a 4) (a 5)),
             propIff (a 2) (a 4), propIff (a 3) (a 5)] (propIff (a 0) (a 1))) n :=
    frege_complete_tautology _ fun σ ↦ by
      have h : ∀ x0 x1 x2 x3 x4 x5 : Bool,
          (!(decide (x0 = (x2 || x3))) ||
           (!(decide (x1 = (x4 || x5))) ||
            (!(decide (x2 = x4)) || (!(decide (x3 = x5)) || decide (x0 = x1))))) = true := by
        decide
      simp only [a, imps, List.foldr, Proposition.eval_imp_bool, eval_propIff,
        Proposition.eval_or_bool]
      exact h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5)
  have htMux2 : ∃ n, DerivableInSize ([] : List (Formula (Fin 8)))
      (imps [propIff (a 0) (.or (.and (a 2) (a 3)) (.and (Proposition.neg (a 2)) (a 4))),
             propIff (a 1) (.or (.and (a 5) (a 6)) (.and (Proposition.neg (a 5)) (a 7))),
             propIff (a 2) (a 5), propIff (a 3) (a 6), propIff (a 4) (a 7)]
        (propIff (a 0) (a 1))) n :=
    frege_complete_tautology _ fun σ ↦ by
      have h : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool,
          (!(decide (x0 = ((x2 && x3) || (!x2 && x4)))) ||
           (!(decide (x1 = ((x5 && x6) || (!x5 && x7)))) ||
            (!(decide (x2 = x5)) || (!(decide (x3 = x6)) ||
              (!(decide (x4 = x7)) || decide (x0 = x1)))))) = true := by
        decide
      simp only [a, imps, List.foldr, eval_propIff, Proposition.eval_imp_bool,
        Proposition.eval_or_bool, Proposition.eval_and_bool,
        show Proposition.eval σ ⊥ = false from rfl, Bool.or_false]
      exact h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7)
  obtain ⟨n1, h1⟩ := htRefl; obtain ⟨n2, h2⟩ := htBotL; obtain ⟨n3, h3⟩ := htBotR
  obtain ⟨n4, h4⟩ := htWeaken; obtain ⟨n5, h5⟩ := htSameC; obtain ⟨n6, h6⟩ := htIte
  obtain ⟨n7, h7⟩ := htOr; obtain ⟨n8, h8⟩ := htMux2
  let K := n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + 20
  have instImps : ∀ {W : Type v} {Γ : List (Formula W)} {Δ : List (Formula (Fin 8))}
      {ψ : Formula (Fin 8)} {m : ℕ},
      DerivableInSize [] (imps Δ ψ) m → m + Δ.length * 2 ≤ K →
      ∀ (f : Fin 8 → Formula W), (∀ δ ∈ Δ, δ.subst f ∈ Γ) →
        DerivableInSize Γ (ψ.subst f) K := by
    intro W Γ Δ ψ m hd hle f hmem
    have hs := derivMonoHyp (derivSubst hd f) (List.nil_subset Γ)
    rw [subst_imps] at hs
    have hEl := derivImpsElim hs (k := 1) fun γ hγ ↦ by
      obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hγ
      exact .hyp (hmem δ hδ)
    exact hEl.mono (by simp only [List.length_map]; omega)
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W Γ z
    exact instImps (Δ := []) h1 (by simp [K]; omega) (vec8 z ⊥ ⊥ ⊥ ⊥ ⊥ ⊥ ⊥)
      (fun _ h ↦ by cases h)
  · intro W Γ da db va vb h
    exact instImps (Δ := [propIff (a 0) ⊥]) h2 (by simp [K]; omega)
      (vec8 da db va vb ⊥ ⊥ ⊥ ⊥) (by
        intro δ hδ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ; subst hδ; exact h)
  · intro W Γ da db va vb h
    exact instImps (Δ := [propIff (a 1) ⊥]) h3 (by simp [K]; omega)
      (vec8 da db va vb ⊥ ⊥ ⊥ ⊥) (by
        intro δ hδ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ; subst hδ; exact h)
  · intro W Γ da db va vb h
    exact instImps (Δ := [propIff (a 2) (a 3)]) h4 (by simp [K]; omega)
      (vec8 da db va vb ⊥ ⊥ ⊥ ⊥) (by
        intro δ hδ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ; subst hδ; exact h)
  · intro W Γ z₁ z₂ c h1' h2'
    exact instImps h5 (by simp [K]; omega) (vec8 z₁ z₂ c ⊥ ⊥ ⊥ ⊥ ⊥) (by
      intro δ hδ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl
      · exact h1'
      · exact h2')
  · intro W Γ z₁ z₂ x a₁ b₁ a₂ b₂ h1' h2' h3' h4'
    exact instImps h6 (by simp [K]; omega) (vec8 z₁ z₂ x a₁ b₁ a₂ b₂ ⊥) (by
      intro δ hδ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl | rfl
      · exact h1'
      · exact h2'
      · exact h3'
      · exact h4')
  · intro W Γ z₁ z₂ a₁ b₁ a₂ b₂ h1' h2' h3' h4'
    exact instImps h7 (by simp [K]; omega) (vec8 z₁ z₂ a₁ b₁ a₂ b₂ ⊥ ⊥) (by
      intro δ hδ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl | rfl
      · exact h1'
      · exact h2'
      · exact h3'
      · exact h4')
  · intro W Γ v₁ v₂ s₁ a₁ b₁ s₂ a₂ b₂ h1' h2' h3' h4' h5'
    exact instImps h8 (by simp [K]; omega) (vec8 v₁ v₂ s₁ a₁ b₁ s₂ a₂ b₂) (by
      intro δ hδ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl | rfl | rfl
      · exact h1'
      · exact h2'
      · exact h3'
      · exact h4'
      · exact h5')

/-- **Unconditional Polynomial-Size Simulation of Select-Isomorphic `MRes-T`** (recovering the
Chew–Slivovsky polynomial simulation of original `MRes`): if every `#`-union step `(a, b)` in an
`MRes-T` refutation either has a trivial `*` operand or is witnessed by a `TNodeIsoChain` of length
at most `B_iso`, then `eFrege+∀red` refutes `Φ` unconditionally in size polynomial in
`(|Φ.prefixList|, |lines|, B_iso)` with zero auxiliary extensions beyond `buildTwoBitExts`. -/
theorem efregeAllRed_simulates_isoSelect_mresT :
    ∃ K_iso : ℕ, ∀ {Φ : PCNF V} (_hΦ : Φ.WellFormed)
      {lines : List (MResRLine V (tGraphRepr V))} (_hπ : MResTRefutation Φ lines)
      (B_iso : ℕ),
      let steps := (mresRToMResT Φ lines).map MResRLine.step
      (∀ (i : ℕ) (hi : i < steps.length) (a b : ℕ) (x : V),
        steps[i]'hi = .resStep a b x →
        ∀ (ui : Fin (univList Φ).length),
          let u := (univList Φ)[ui.1]'ui.2
          Φ.ltQ u x →
          (∃ ha : a < steps.length, stepToTNode Φ u a (steps[a]'ha) = .leaf none) ∨
          (∃ hb : b < steps.length, stepToTNode Φ u b (steps[b]'hb) = .leaf none) ∨
          (∃ chain : List (ℕ × ℕ),
            TNodeIsoChain Φ steps u chain ∧ (a, b) ∈ chain ∧ chain.length ≤ B_iso)) →
      EFregeAllRed.RefutableInSize Φ
        (2 * (univList Φ).length * lines.length +
         lines.length * (univList Φ).length * (K_iso * (2 * B_iso + 1)) +
         lines.length * phase1StepBound Φ.prefixList.length (univList Φ).length +
         (univList Φ).length *
           (2 + 10 * ((univList Φ).length + 1) * (400 + 45 * (univList Φ).length))) := by
  obtain ⟨K, hRefl, hBotL, hBotR, hWeak, hSameC, hIte, hOr, hMux2⟩ := exists_iso_step_bounds.{v}
  refine ⟨K, fun {Φ} hΦ {lines} hπ B_iso hIso ↦ ?_⟩
  obtain ⟨hπT, hLenT, -⟩ := theorem_8 hΦ hπ
  let lines' := mresRToMResT Φ lines
  let steps := lines'.map MResRLine.step
  let U := univList Φ
  let r := U.length
  let m := lines'.length
  have hstepsLen : steps.length = m := by simp [steps, m]
  have hpiv : ∀ i (hi : i < steps.length) a b x,
      steps[i]'hi = .resStep a b x → x ∈ Φ.prefixVars := by
    intro i hi a b x hst
    have hi' : i < m := by simpa [steps] using hi
    have hv := hπT.1 i hi'
    have hst' : (lines'[i]'hi').step = .resStep a b x := by simpa [steps] using hst
    rw [mresRLineValid_resStep_iff hst'] at hv
    exact PCNF.mem_prefixVars_iff.2 (Or.inl hv.2.2.2.2.1)
  have hValidBase := validQExts_buildTwoBitExts hpiv
  let Γ := Φ.matrix.map liftClauseFormula ++
    (buildTwoBitExts Φ steps).map EFregeAllRed.QExtDef.formula
  have hExtMem : ∀ (ui : Fin r) (p : ℕ) (hp : p < steps.length),
      propIff (dAtom r ui.1 p)
        (tNodeTwoBitRHS r ui.1 (stepToTNode Φ (U[ui.1]'ui.2) p (steps[p]'hp))).1 ∈ Γ ∧
      propIff (vAtom r ui.1 p)
        (tNodeTwoBitRHS r ui.1 (stepToTNode Φ (U[ui.1]'ui.2) p (steps[p]'hp))).2 ∈ Γ := by
    intro ui p hp
    have hm := (mem_buildTwoBitExts_spec Φ steps).2 ui p hp
    exact ⟨List.mem_append_right _ (List.mem_map_of_mem hm.1),
      List.mem_append_right _ (List.mem_map_of_mem hm.2)⟩
  have hChainProof : ∀ (ui : Fin r) (chain : List (ℕ × ℕ)),
      TNodeIsoChain Φ steps (U[ui.1]'ui.2) chain →
      ∃ L : List (Formula (V ⊕ ℕ)),
        Frege.IsProof Γ L ∧ L.length ≤ 2 * K * chain.length ∧
        ∀ pq ∈ chain,
          propIff (dAtom r ui.1 pq.1) (dAtom r ui.1 pq.2) ∈ L ∧
          propIff (vAtom r ui.1 pq.1) (vAtom r ui.1 pq.2) ∈ L := by
    intro ui chain hc
    induction hc with
    | nil => exact ⟨[], .nil, by simp, fun _ h ↦ by cases h⟩
    | @refl p rest _ _ ih =>
      obtain ⟨L, hL, hLen, hMem⟩ := ih
      obtain ⟨Ld, hLd, hmd, hld⟩ := hRefl (Γ := Γ) (dAtom r ui.1 p)
      obtain ⟨Lv, hLv, hmv, hlv⟩ := hRefl (Γ := Γ) (vAtom r ui.1 p)
      refine ⟨Ld ++ (Lv ++ L), (hL.append hLv).append hLd, ?_, fun pq hpq ↦ ?_⟩
      · simp only [List.length_append, List.length_cons]; nlinarith
      · rcases List.mem_cons.1 hpq with rfl | hmem
        · exact ⟨List.mem_append_left _ hmd,
            List.mem_append_right _ (List.mem_append_left _ hmv)⟩
        · exact ⟨List.mem_append_right _ (List.mem_append_right _ (hMem pq hmem).1),
            List.mem_append_right _ (List.mem_append_right _ (hMem pq hmem).2)⟩
    | @leaf p q c rest _ hp hq hnp hnq ih =>
      obtain ⟨L, hL, hLen, hMem⟩ := ih
      have hep := hExtMem ui p hp
      have heq := hExtMem ui q hq
      rw [hnp] at hep; rw [hnq] at heq
      obtain ⟨Ld, hLd, hmd, hld⟩ := hSameC _ _ _ hep.1 heq.1
      obtain ⟨Lv, hLv, hmv, hlv⟩ := hSameC _ _ _ hep.2 heq.2
      refine ⟨Ld ++ (Lv ++ L), (hL.append hLv).append hLd, ?_, fun pq hpq ↦ ?_⟩
      · simp only [List.length_append, List.length_cons]; nlinarith
      · rcases List.mem_cons.1 hpq with rfl | hmem
        · exact ⟨List.mem_append_left _ hmd,
            List.mem_append_right _ (List.mem_append_left _ hmv)⟩
        · exact ⟨List.mem_append_right _ (List.mem_append_right _ (hMem pq hmem).1),
            List.mem_append_right _ (List.mem_append_right _ (hMem pq hmem).2)⟩
    | @ite p q x p₁ p₂ q₁ q₂ rest _ hp hq hnp hnq h1 h2 ih =>
      obtain ⟨L, hL, hLen, hMem⟩ := ih
      have hep := hExtMem ui p hp
      have heq := hExtMem ui q hq
      rw [hnp] at hep; rw [hnq] at heq
      obtain ⟨Lv, hLv, hmv, hlv⟩ := hIte (Γ := Γ ++ L) _ _ _ _ _ _ _
        (List.mem_append_left _ hep.2) (List.mem_append_left _ heq.2)
        (List.mem_append_right _ (hMem _ h1).2) (List.mem_append_right _ (hMem _ h2).2)
      obtain ⟨Lv', hLv', hlv', hsubV⟩ := hLv.cut hL fun _ h ↦ h
      obtain ⟨Ld, hLd, hmd, hld⟩ := hIte (Γ := Γ ++ (Lv' ++ L)) _ _ _ _ _ _ _
        (List.mem_append_left _ hep.1) (List.mem_append_left _ heq.1)
        (List.mem_append_right _ (List.mem_append_right _ (hMem _ h1).1))
        (List.mem_append_right _ (List.mem_append_right _ (hMem _ h2).1))
      obtain ⟨Ld', hLd', hld', hsubD⟩ := hLd.cut hLv' fun _ h ↦ h
      refine ⟨Ld' ++ (Lv' ++ L), hLd', ?_, fun pq hpq ↦ ?_⟩
      · simp only [List.length_append, List.length_cons]; nlinarith
      · rcases List.mem_cons.1 hpq with rfl | hmem
        · exact ⟨hsubD _ hmd, List.mem_append_right _ (hsubV _ hmv)⟩
        · exact ⟨List.mem_append_right _ (List.mem_append_right _ (hMem pq hmem).1),
            List.mem_append_right _ (List.mem_append_right _ (hMem pq hmem).2)⟩
    | @union p q p₁ p₂ q₁ q₂ rest _ hp hq hnp hnq h1 h2 ih =>
      obtain ⟨L, hL, hLen, hMem⟩ := ih
      have hep := hExtMem ui p hp
      have heq := hExtMem ui q hq
      rw [hnp] at hep; rw [hnq] at heq
      obtain ⟨Lv, hLv, hmv, hlv⟩ := hMux2 (Γ := Γ ++ L) _ _ _ _ _ _ _ _
        (List.mem_append_left _ hep.2) (List.mem_append_left _ heq.2)
        (List.mem_append_right _ (hMem _ h1).1) (List.mem_append_right _ (hMem _ h1).2)
        (List.mem_append_right _ (hMem _ h2).2)
      obtain ⟨Lv', hLv', hlv', hsubV⟩ := hLv.cut hL fun _ h ↦ h
      obtain ⟨Ld, hLd, hmd, hld⟩ := hOr (Γ := Γ ++ (Lv' ++ L)) _ _ _ _ _ _
        (List.mem_append_left _ hep.1) (List.mem_append_left _ heq.1)
        (List.mem_append_right _ (List.mem_append_right _ (hMem _ h1).1))
        (List.mem_append_right _ (List.mem_append_right _ (hMem _ h2).1))
      obtain ⟨Ld', hLd', hld', hsubD⟩ := hLd.cut hLv' fun _ h ↦ h
      refine ⟨Ld' ++ (Lv' ++ L), hLd', ?_, fun pq hpq ↦ ?_⟩
      · simp only [List.length_append, List.length_cons]; nlinarith
      · rcases List.mem_cons.1 hpq with rfl | hmem
        · exact ⟨hsubD _ hmd, List.mem_append_right _ (hsubV _ hmv)⟩
        · exact ⟨List.mem_append_right _ (List.mem_append_right _ (hMem pq hmem).1),
            List.mem_append_right _ (List.mem_append_right _ (hMem pq hmem).2)⟩
  have hStepDeriv : ∀ (i : Fin m) (ui : Fin r) (a b : ℕ) (x : V),
      (lines'[i.1]'i.2).step = .resStep a b x → Φ.ltQ (U[ui.1]'ui.2) x →
      DerivableInSize Γ (unionConsFormula r ui.1 a b) (K * (2 * B_iso + 1)) := by
    intro i ui a b x hst hgt
    have hiS : i.1 < steps.length := by rw [hstepsLen]; exact i.2
    have hstS : steps[i.1]'hiS = .resStep a b x := by simpa [steps] using hst
    rcases hIso i.1 hiS a b x hstS ui hgt with ⟨ha, hna⟩ | ⟨hb, hnb⟩ | ⟨chain, hc, hab, hclen⟩
    · have hea := (hExtMem ui a ha).1
      rw [hna] at hea
      exact (hBotL _ _ _ _ hea).mono (by nlinarith)
    · have heb := (hExtMem ui b hb).1
      rw [hnb] at heb
      exact (hBotR _ _ _ _ heb).mono (by nlinarith)
    · obtain ⟨Lc, hLc, hLcLen, hLcMem⟩ := hChainProof ui chain hc
      obtain ⟨Lw, hLw, hmw, hlw⟩ :=
        hWeak (Γ := Γ ++ Lc) (dAtom r ui.1 a) (dAtom r ui.1 b) (vAtom r ui.1 a) (vAtom r ui.1 b)
          (List.mem_append_right _ (hLcMem (a, b) hab).2)
      obtain ⟨Lw', hLw', hlw', hsub⟩ := hLw.cut hLc fun _ h ↦ h
      refine ⟨Lw' ++ Lc, hLw', hsub _ hmw, ?_⟩
      simp only [List.length_append]
      nlinarith
  let pairs : List (Fin m × Fin r) :=
    (List.finRange m).flatMap fun i ↦ (List.finRange r).map fun ui ↦ (i, ui)
  have hpairsLen : pairs.length = m * r := by
    simp [pairs, List.length_flatMap, List.map_const', List.sum_replicate, nsmul_eq_mul]
  have hFold : ∀ ps : List (Fin m × Fin r),
      ∃ Lcert : List (Formula (V ⊕ ℕ)),
        Frege.IsProof Γ Lcert ∧
        Lcert.length ≤ ps.length * (K * (2 * B_iso + 1)) ∧
        ∀ p ∈ ps, ∀ a b x, (lines'[p.1.1]'p.1.2).step = .resStep a b x →
          Φ.ltQ (U[p.2.1]'p.2.2) x → unionConsFormula r p.2.1 a b ∈ Lcert := by
    intro ps
    induction ps with
    | nil => exact ⟨[], .nil, by simp, fun _ h ↦ by cases h⟩
    | cons p ps ih =>
      obtain ⟨Lc, hLc, hLcLen, hMem⟩ := ih
      rcases hst : (lines'[p.1.1]'p.1.2).step with c | ⟨a, b, x⟩
      · refine ⟨Lc, hLc, by simp only [List.length_cons]; nlinarith,
          fun q hq a' b' x' hst' hgt' ↦ ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq'
        · rw [hst] at hst'; cases hst'
        · exact hMem q hq' a' b' x' hst' hgt'
      · by_cases hgt : Φ.ltQ (U[p.2.1]'p.2.2) x
        · obtain ⟨Ln, hLn, hmn, hln⟩ := hStepDeriv p.1 p.2 a b x hst hgt
          refine ⟨Ln ++ Lc, hLc.append hLn,
            by simp only [List.length_append, List.length_cons]; nlinarith,
            fun q hq a' b' x' hst' hgt' ↦ ?_⟩
          rcases List.mem_cons.1 hq with rfl | hq'
          · rw [hst] at hst'; cases hst'; exact List.mem_append_left _ hmn
          · exact List.mem_append_right _ (hMem q hq' a' b' x' hst' hgt')
        · refine ⟨Lc, hLc, by simp only [List.length_cons]; nlinarith,
            fun q hq a' b' x' hst' hgt' ↦ ?_⟩
          rcases List.mem_cons.1 hq with rfl | hq'
          · rw [hst] at hst'; cases hst'; exact absurd hgt' hgt
          · exact hMem q hq' a' b' x' hst' hgt'
  obtain ⟨Lcert, hLcert, hLcertLen, hCertMem⟩ := hFold pairs
  have hcert : HasConsistencyCert Φ lines' [] (m * r * (K * (2 * B_iso + 1))) := by
    refine ⟨hValidBase, Lcert, hLcert, by rw [hpairsLen] at hLcertLen; exact hLcertLen,
      fun i hi a b x hst ui hgt ↦ hCertMem (⟨i, hi⟩, ui) (by simp [pairs]) a b x hst hgt⟩
  have hRef := theorem_simulation_certified hΦ hπT hcert
  dsimp only [m, r, U, lines'] at hRef
  simpa only [List.length_nil, Nat.zero_add, hLenT] using hRef

/-- Non-vacuity witness: `TNodeIsoChain` is inhabited on distinct isomorphic `ite` nodes. -/
example :
    let Φ : PCNF (Fin 2) :=
      { prefixList := [(0, true), (1, false)]
        matrix := [[(0, true), (1, false)], [(0, false), (1, true)]] }
    let steps : List (MResStep (Fin 2)) :=
      [.axiomStep [(0, true), (1, false)],
       .axiomStep [(0, false), (1, true)],
       .resStep 0 1 0,
       .resStep 0 1 0]
    TNodeIsoChain Φ steps 1 [(2, 3), (1, 1), (0, 0)] := by
  intro Φ steps
  have h0 : TNodeIsoChain Φ steps 1 [(0, 0)] := .refl .nil (by decide)
  have h1 : TNodeIsoChain Φ steps 1 [(1, 1), (0, 0)] := .refl h0 (by decide)
  have hlt : Φ.ltQ 0 1 := by
    simp [Φ, PCNF.ltQ_iff_varIndex, PCNF.varIndex_eq_idxOf, PCNF.prefixVars_eq_map]
  exact .ite (x := 0) (p₁ := 0) (p₂ := 1) (q₁ := 0) (q₂ := 1)
    h1 (by decide) (by decide)
    (by simpa [steps] using stepToTNode_resStep_ite (Φ := Φ) (u := 1) (i := 2) (by decide) hlt)
    (by simpa [steps] using stepToTNode_resStep_ite (Φ := Φ) (u := 1) (i := 3) (by decide) hlt)
    (by decide) (by decide)

end IsoSelectSimulation

end Papers.arxiv_2112_11044

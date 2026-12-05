module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Hideki Fukushima-Kimura, Akira Sakai,
   Hisayoshi Toyokawa, Yuki Ueda, "Stability of energy landscape for Ising models",
   arXiv:2105.00449, https://arxiv.org/abs/2105.00449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00449.GroundStateStability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Compiled-Source Discrepancies Verification

Verification of the compiled-source erratum in Proposition `prop:unif_W+D` on nonempty edgeless
graphs, exact validity characterization, and verification that the deterministic and probabilistic
stability bounds of Theorem `thmop` remain valid on edgeless graphs, proved under standard Lean
axioms.

## Main declarations
- `Papers.«arxiv-2105.00449».edgeless_fin_one_counterexample`: explicit counterexample to
  Proposition `prop:unif_W+D` on `⊥ : SimpleGraph (Fin 1)` ($1 > 1 / 2$).
- `Papers.«arxiv-2105.00449».edgeless_fin_two_counterexample`: explicit counterexample to
  Proposition `prop:unif_W+D` on `⊥ : SimpleGraph (Fin 2)` ($2 > 1$).
- `Papers.«arxiv-2105.00449».prop_unif_W_add_D_holds_iff`: exact characterization showing
  Proposition `prop:unif_W+D` holds for all spin configurations iff `1 ≤ G.maxDegree ∨ IsEmpty V`.
- `Papers.«arxiv-2105.00449».bot_thmop_deterministic_sanity`: verification of
  `isingEnergy_bot_groundState_sub_le` on `⊥ : SimpleGraph (Fin 2)` with concrete parameters
  `h = (3, 1)`, `δ = 1 / 2`, `ε = 1 / 2`, together with
  `prob_groundState_gap_le_of_orderPreservation` on the canonical Gaussian product space
  `Measure.pi`.

## Source correspondence
From `Paper_Stability.tex` (`arXiv:2105.00449`):
- Section 3.2.2 (`sec:SA`, lines 468–487): counterexamples (`edgeless_fin_one_counterexample`,
  `edgeless_fin_two_counterexample`) and sharp iff characterization
  (`prop_unif_W_add_D_holds_iff`) for Proposition `prop:unif_W+D`.
- Section 3.2.2 (`sec:SA`, lines 491–508): validation of Theorem `thmop` on edgeless graphs
  (`bot_thmop_deterministic_sanity`).

## Formalization Notes
- Proposition 3.6 (`Paper_Stability.tex`, lines 468–473; proof lines 475–487) is
  false for every nonempty edgeless graph ($G = \bot$, $\deg G = 0$, $|V| \ge 1$) because the
  estimate at lines 483–484 multiplies $|D_{\sigma,\tau}| > |V|/2$ by $-(\deg G - 1) = +1 > 0$
  in the wrong direction. Theorem 3.7 remains true on edgeless graphs via
  `isingEnergy_bot_groundState_sub_le` and `prob_groundState_gap_le_of_orderPreservation`.
-/

public section

namespace Papers.arxiv_2105_00449

open Finset MeasureTheory ProbabilityTheory SimpleGraph TauCeti

private lemma maxDegree_bot_eq_zero {V : Type*} [Fintype V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).maxDegree = 0 := by
  rw [SimpleGraph.maxDegree]
  rcases isEmpty_or_nonempty V with _ | _
  · simp [Finset.univ_eq_empty]
  · simp [Finset.image_const Finset.univ_nonempty]

private lemma card_linkDiffSet_bot {V : Type*} [Fintype (⊥ : SimpleGraph V).edgeSet]
    (σ τ : V → Bool) :
    (linkDiffSet (⊥ : SimpleGraph V) σ τ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro b _
  obtain ⟨e, he⟩ := b
  induction e using Sym2.ind with
  | _ x y => simp at he

private lemma card_spinDiffSet_const_true_false {V : Type*} [Fintype V] :
    (spinDiffSet (fun _ : V ↦ true) (fun _ : V ↦ false)).card = Fintype.card V := by
  have huniv : spinDiffSet (fun _ : V ↦ true) (fun _ : V ↦ false) = Finset.univ := by
    ext x
    simp
  rw [huniv, Finset.card_univ]

/-- Explicit counterexample on the edgeless 1-vertex graph `⊥ : SimpleGraph (Fin 1)` to the
uniform overlap bound $|W_{\sigma,\tau}| + |D_{\sigma,\tau}| \le \frac{(\deg G + 1)|V|}{2}$:
for $\sigma \equiv \mathrm{true}$ and $\tau \equiv \mathrm{false}$,
$|W_{\sigma,\tau}| + |D_{\sigma,\tau}| = 1 > \frac{1}{2} = \frac{(\deg G + 1)|V|}{2}$. -/
theorem edgeless_fin_one_counterexample :
    let G : SimpleGraph (Fin 1) := ⊥
    let σ : Fin 1 → Bool := fun _ ↦ true
    let τ : Fin 1 → Bool := fun _ ↦ false
    ((linkDiffSet G σ τ).card : ℝ) + (spinDiffSet σ τ).card = 1 ∧
      ((G.maxDegree : ℝ) + 1) * (Fintype.card (Fin 1) : ℝ) / 2 = 1 / 2 ∧
      ¬ (((linkDiffSet G σ τ).card : ℝ) + (spinDiffSet σ τ).card ≤
        ((G.maxDegree : ℝ) + 1) * (Fintype.card (Fin 1) : ℝ) / 2) := by
  dsimp only
  have hW : (linkDiffSet (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ true) (fun _ ↦ false)).card = 0 :=
    card_linkDiffSet_bot _ _
  have hD : (spinDiffSet (fun _ : Fin 1 ↦ true) (fun _ ↦ false)).card = 1 := by
    rw [card_spinDiffSet_const_true_false, Fintype.card_fin]
  have hdeg : (⊥ : SimpleGraph (Fin 1)).maxDegree = 0 := maxDegree_bot_eq_zero
  have hsum :
      ((linkDiffSet (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ true) (fun _ ↦ false)).card : ℝ) +
          (spinDiffSet (fun _ : Fin 1 ↦ true) (fun _ ↦ false)).card =
        1 := by
    rw [hW, hD]
    norm_num
  have hbound :
      (((⊥ : SimpleGraph (Fin 1)).maxDegree : ℝ) + 1) * (Fintype.card (Fin 1) : ℝ) / 2 =
        1 / 2 := by
    rw [hdeg, Fintype.card_fin]
    norm_num
  refine ⟨hsum, hbound, ?_⟩
  rw [hsum, hbound]
  norm_num

/-- Explicit counterexample on the edgeless 2-vertex graph `⊥ : SimpleGraph (Fin 2)` to the
uniform overlap bound $|W_{\sigma,\tau}| + |D_{\sigma,\tau}| \le \frac{(\deg G + 1)|V|}{2}$:
for $\sigma \equiv \mathrm{true}$ and $\tau \equiv \mathrm{false}$,
$|W_{\sigma,\tau}| + |D_{\sigma,\tau}| = 2 > 1 = \frac{(\deg G + 1)|V|}{2}$. -/
theorem edgeless_fin_two_counterexample :
    let G : SimpleGraph (Fin 2) := ⊥
    let σ : Fin 2 → Bool := fun _ ↦ true
    let τ : Fin 2 → Bool := fun _ ↦ false
    ((linkDiffSet G σ τ).card : ℝ) + (spinDiffSet σ τ).card = 2 ∧
      ((G.maxDegree : ℝ) + 1) * (Fintype.card (Fin 2) : ℝ) / 2 = 1 ∧
      ¬ (((linkDiffSet G σ τ).card : ℝ) + (spinDiffSet σ τ).card ≤
        ((G.maxDegree : ℝ) + 1) * (Fintype.card (Fin 2) : ℝ) / 2) := by
  dsimp only
  have hW : (linkDiffSet (⊥ : SimpleGraph (Fin 2)) (fun _ ↦ true) (fun _ ↦ false)).card = 0 :=
    card_linkDiffSet_bot _ _
  have hD : (spinDiffSet (fun _ : Fin 2 ↦ true) (fun _ ↦ false)).card = 2 := by
    rw [card_spinDiffSet_const_true_false, Fintype.card_fin]
  have hdeg : (⊥ : SimpleGraph (Fin 2)).maxDegree = 0 := maxDegree_bot_eq_zero
  have hsum :
      ((linkDiffSet (⊥ : SimpleGraph (Fin 2)) (fun _ ↦ true) (fun _ ↦ false)).card : ℝ) +
          (spinDiffSet (fun _ : Fin 2 ↦ true) (fun _ ↦ false)).card =
        2 := by
    rw [hW, hD]
    norm_num
  have hbound :
      (((⊥ : SimpleGraph (Fin 2)).maxDegree : ℝ) + 1) * (Fintype.card (Fin 2) : ℝ) / 2 = 1 := by
    rw [hdeg, Fintype.card_fin]
    norm_num
  refine ⟨hsum, hbound, ?_⟩
  rw [hsum, hbound]
  norm_num

/-- Exact validity characterization of the uniform overlap bound:
$|W_{\sigma,\tau}| + |D_{\sigma,\tau}| \le \frac{(\deg G + 1)|V|}{2}$ holds for all spin
configurations $\sigma, \tau$ on a finite simple graph $G$ if and only if $1 \le \deg G$ or $V$
is empty. -/
theorem prop_unif_W_add_D_holds_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] :
    (∀ σ τ : V → Bool,
        ((linkDiffSet G σ τ).card : ℝ) + (spinDiffSet σ τ).card ≤
          ((G.maxDegree : ℝ) + 1) * (Fintype.card V : ℝ) / 2) ↔
      1 ≤ G.maxDegree ∨ IsEmpty V := by
  constructor
  · intro h
    rw [or_iff_not_imp_right]
    intro hne
    have hV : Nonempty V := not_isEmpty_iff.mp hne
    by_contra hdeg
    have hdeg0 : G.maxDegree = 0 := Nat.lt_one_iff.mp (not_le.mp hdeg)
    have hinst := h (fun _ ↦ true) (fun _ ↦ false)
    rw [card_spinDiffSet_const_true_false, hdeg0] at hinst
    have hW_nonneg : 0 ≤ ((linkDiffSet G (fun _ ↦ true) (fun _ ↦ false)).card : ℝ) :=
      Nat.cast_nonneg _
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos
    norm_num at hinst
    linarith
  · intro h σ τ
    exact card_linkDiffSet_add_spinDiffSet_le G h σ τ

/-- Verification that ground-state stability remains valid on the edgeless graph
`⊥ : SimpleGraph (Fin 2)` even though the uniform overlap bound fails there: checks
`isingEnergy_bot_groundState_sub_le` on concrete parameters $h = (3, 1)$, $\delta = 1 / 2$,
$\varepsilon = 1 / 2$, together with `prob_groundState_gap_le_of_orderPreservation` on the
canonical Gaussian product space `Measure.pi`. -/
theorem bot_thmop_deterministic_sanity :
    let B : SimpleGraph (Fin 2) := ⊥
    let h₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
    let h₀' : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 / 2 else 3 / 2
    let σ₀ : Fin 2 → Bool := fun _ ↦ true
    let τ₀ : Fin 2 → Bool := fun _ ↦ true
    (¬ ∀ σ τ : Fin 2 → Bool,
        ((linkDiffSet B σ τ).card : ℝ) + (spinDiffSet σ τ).card ≤
          ((B.maxDegree : ℝ) + 1) * (Fintype.card (Fin 2) : ℝ) / 2) ∧
      IsPerturbedWithin B (1 / 2) 0 0 h₀ h₀' ∧
      IsGroundState (isingEnergy B 0 h₀) σ₀ ∧
      IsGroundState (isingEnergy B 0 h₀') τ₀ ∧
      (Fintype.card (Fin 2) : ℝ) * (1 / 2 : ℝ) / (1 / 2 : ℝ) ≤
        Real.sqrt (couplingsEnergy B 0 h₀) ∧
      isingEnergy B 0 h₀ τ₀ - isingEnergy B 0 h₀ σ₀ ≤
        (1 / 2 : ℝ) * totalMargin (isingEnergy B 0 h₀) ∧
      (∀ (δ ε : ℝ), 0 ≤ δ → 0 < ε →
        let P : Measure ((B.edgeSet ⊕ Fin 2) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
        let J : B.edgeSet → ((B.edgeSet ⊕ Fin 2) → ℝ) → ℝ := fun b ω ↦ ω (Sum.inl b)
        let h : Fin 2 → ((B.edgeSet ⊕ Fin 2) → ℝ) → ℝ := fun x ω ↦ ω (Sum.inr x)
        let J' : B.edgeSet → ((B.edgeSet ⊕ Fin 2) → ℝ) → ℝ := fun b ω ↦ J b ω + δ
        let h' : Fin 2 → ((B.edgeSet ⊕ Fin 2) → ℝ) → ℝ := fun x ω ↦ h x ω + δ
        ∃ (σG σG' : ((B.edgeSet ⊕ Fin 2) → ℝ) → Fin 2 → Bool),
          (∀ ω, IsGroundState (isingEnergy B (fun b ↦ J b ω) (fun x ↦ h x ω)) (σG ω)) ∧
          (∀ ω, IsGroundState (isingEnergy B (fun b ↦ J' b ω) (fun x ↦ h' x ω)) (σG' ω)) ∧
          1 - regularizedGamma ((graphSizeParam B : ℝ) / 2)
              (((δ * (Fintype.card (Fin 2) : ℝ) * ((B.maxDegree : ℝ) + 1) / ε) ^ 2) / 2) ≤
            P.real {ω |
              0 ≤ isingEnergy B (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
                  isingEnergy B (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
                isingEnergy B (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
                  isingEnergy B (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
                  ε * totalMargin (isingEnergy B (fun b ↦ J b ω) (fun x ↦ h x ω))}) := by
  classical
  dsimp only
  let B : SimpleGraph (Fin 2) := ⊥
  let h₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
  let h₀' : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 / 2 else 3 / 2
  let σ₀ : Fin 2 → Bool := fun _ ↦ true
  let τ₀ : Fin 2 → Bool := fun _ ↦ true
  have hfail :
      ¬ ∀ σ τ : Fin 2 → Bool,
        ((linkDiffSet B σ τ).card : ℝ) + (spinDiffSet σ τ).card ≤
          ((B.maxDegree : ℝ) + 1) * (Fintype.card (Fin 2) : ℝ) / 2 := by
    intro h
    exact edgeless_fin_two_counterexample.2.2 (h _ _)
  have hpert : IsPerturbedWithin B (1 / 2) 0 0 h₀ h₀' := by
    rw [isPerturbedWithin_iff]
    refine ⟨fun b ↦ ?_, fun x ↦ ?_⟩
    · norm_num
    · fin_cases x <;> norm_num [h₀, h₀']
  have hE0 : ∀ (σ : Fin 2 → Bool),
      ∑ b : B.edgeSet, (0 : B.edgeSet → ℝ) b * edgeSpinProd σ b.1 = 0 := fun _ ↦
    Finset.sum_eq_zero fun b _ ↦ by simp
  have hgs₀ : IsGroundState (isingEnergy B 0 h₀) σ₀ := by
    rw [isGroundState_iff]
    intro τ
    rw [isingEnergy_def, isingEnergy_def, hE0 σ₀, hE0 τ, neg_zero, zero_sub, zero_sub,
      neg_le_neg_iff, Fin.sum_univ_two, Fin.sum_univ_two]
    cases τ 0 <;> cases τ 1 <;> norm_num [h₀, σ₀]
  have hgs₀' : IsGroundState (isingEnergy B 0 h₀') τ₀ := by
    rw [isGroundState_iff]
    intro τ
    rw [isingEnergy_def, isingEnergy_def, hE0 τ₀, hE0 τ, neg_zero, zero_sub, zero_sub,
      neg_le_neg_iff, Fin.sum_univ_two, Fin.sum_univ_two]
    cases τ 0 <;> cases τ 1 <;> norm_num [h₀', τ₀]
  have hcond : (Fintype.card (Fin 2) : ℝ) * (1 / 2 : ℝ) / (1 / 2 : ℝ) ≤
      Real.sqrt (couplingsEnergy B 0 h₀) := by
    have hv : couplingsEnergy B 0 h₀ = 10 := by
      rw [couplingsEnergy_def]
      have hE0_sq : ∑ b : B.edgeSet, (0 : B.edgeSet → ℝ) b ^ 2 = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [hE0_sq, zero_add, Fin.sum_univ_two]
      norm_num [h₀]
    rw [hv]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hsq : (2 : ℝ) * (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [hsq]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hdet :
      isingEnergy B 0 h₀ τ₀ - isingEnergy B 0 h₀ σ₀ ≤
        (1 / 2 : ℝ) * totalMargin (isingEnergy B 0 h₀) :=
    isingEnergy_bot_groundState_sub_le B rfl (by norm_num) (by norm_num) hpert hgs₀ hgs₀' hcond
  refine ⟨hfail, hpert, hgs₀, hgs₀', hcond, hdet, ?_⟩
  intro δ ε hδ hε
  let P : Measure ((B.edgeSet ⊕ Fin 2) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let J : B.edgeSet → ((B.edgeSet ⊕ Fin 2) → ℝ) → ℝ := fun b ω ↦ ω (Sum.inl b)
  let h : Fin 2 → ((B.edgeSet ⊕ Fin 2) → ℝ) → ℝ := fun x ω ↦ ω (Sum.inr x)
  let J' : B.edgeSet → ((B.edgeSet ⊕ Fin 2) → ℝ) → ℝ := fun b ω ↦ J b ω + δ
  let h' : Fin 2 → ((B.edgeSet ⊕ Fin 2) → ℝ) → ℝ := fun x ω ↦ h x ω + δ
  let σG : ((B.edgeSet ⊕ Fin 2) → ℝ) → Fin 2 → Bool := fun ω ↦
    Classical.choose (exists_isGroundState (isingEnergy B (fun b ↦ J b ω) (fun x ↦ h x ω)))
  let σG' : ((B.edgeSet ⊕ Fin 2) → ℝ) → Fin 2 → Bool := fun ω ↦
    Classical.choose (exists_isGroundState (isingEnergy B (fun b ↦ J' b ω) (fun x ↦ h' x ω)))
  have hσG : ∀ ω, IsGroundState (isingEnergy B (fun b ↦ J b ω) (fun x ↦ h x ω)) (σG ω) :=
    fun ω ↦ Classical.choose_spec
      (exists_isGroundState (isingEnergy B (fun b ↦ J b ω) (fun x ↦ h x ω)))
  have hσG' : ∀ ω, IsGroundState (isingEnergy B (fun b ↦ J' b ω) (fun x ↦ h' x ω)) (σG' ω) :=
    fun ω ↦ Classical.choose_spec
      (exists_isGroundState (isingEnergy B (fun b ↦ J' b ω) (fun x ↦ h' x ω)))
  have hindep : iIndepFun (Sum.elim J h) P := by
    have hcoord : iIndepFun (fun i (ω : (B.edgeSet ⊕ Fin 2) → ℝ) ↦ ω i) P :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hfun : (fun i (ω : (B.edgeSet ⊕ Fin 2) → ℝ) ↦ ω i) = Sum.elim J h := by
      funext i ω
      cases i <;> rfl
    rwa [hfun] at hcoord
  have hJ_law : ∀ b, HasLaw (J b) (gaussianReal 0 1) P := fun b ↦
    ⟨(measurable_pi_apply (Sum.inl b)).aemeasurable, (measurePreserving_eval _ _).map_eq⟩
  have hh_law : ∀ x, HasLaw (h x) (gaussianReal 0 1) P := fun x ↦
    ⟨(measurable_pi_apply (Sum.inr x)).aemeasurable, (measurePreserving_eval _ _).map_eq⟩
  have hpert_prob : ∀ ω, IsPerturbedWithin B δ (fun b ↦ J b ω) (fun b ↦ J' b ω)
      (fun x ↦ h x ω) (fun x ↦ h' x ω) := by
    intro ω
    rw [isPerturbedWithin_iff]
    refine ⟨fun b ↦ ?_, fun x ↦ ?_⟩
    · simp [J', sub_add_cancel_left, abs_neg, abs_of_nonneg hδ]
    · simp [h', sub_add_cancel_left, abs_neg, abs_of_nonneg hδ]
  exact ⟨σG, σG', hσG, hσG',
    prob_groundState_gap_le_of_orderPreservation B hindep hJ_law hh_law hδ hε hpert_prob hσG hσG'⟩

end Papers.arxiv_2105_00449

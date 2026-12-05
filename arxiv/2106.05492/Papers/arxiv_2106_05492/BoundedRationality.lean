module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Zhao, Alexander R. Trott, Caiming
   Xiong, Stephan Zheng, "Learning to Play General-Sum Games Against Multiple Boundedly Rational
   Agents", arXiv:2106.05492, https://arxiv.org/abs/2106.05492. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2106_05492.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Bounded Rationality Generalization (Proposition 1) and Stackelberg Fragility

This module formalizes **Proposition 1** (`prop:generalization`, `main.tex:1041-1055`, proof at
`main.tex:1546-1579`), the **Appendix Stackelberg Fragility Proposition** (`main.tex:1521-1524`),
and **Samuelson's game** (`main.tex:1527-1544`) from `arXiv:2106.05492`.

## Formalization Notes (Repairs and Counterexamples)

1. **Proposition 1 (`prop:generalization`, `main.tex:1048`)**: The literal paper formula
   `ε_i = max { ‖u_i‖_∞ / (1 - γ_m), γ_s, 2 γ_p }` omits the factor of `2` on `γ_s` (a utility
   perturbation `‖u_i - ũ_i‖_∞ ≤ γ_s` perturbs both `ū_i(σ)` and `ū_i(a_i, σ_{-i})`, yielding
   regret up to `2 γ_s`, proved by `prop_generalization_subjective_literal_false`), and takes a
   `max` rather than a sum when an agent simultaneously violates multiple assumptions (proved by
   `prop_generalization_combined_literal_false`). Moreover, the reverse inclusion claimed in the
   proof (`main.tex:1562`) fails on mixed strategies (`exists_approxCCE_not_perturbedCCE`). We
   prove the sharp repaired bounds for each violation individually and for arbitrary combinations:
   `2 γ_s + γ_p + min (2 (B_i + γ_s)) (2 γ_m / (1 - γ_m) * (B_i + γ_s))`
   (`boundedlyRational_subset_approxCce`).
2. **Appendix Stackelberg Proposition (`main.tex:1521-1524`)**: By upper hemicontinuity of the
   finite follower best-response correspondence (`eventually_followerBestResponse_subset`),
   `BR(x_0^{(t)}) ⊆ BR(x_0)` for all sufficiently large `t`, so the literal difference
   `min_{BR(x_0)} ū_0 - max_{BR(x_0^{(t)})} ū_0` is eventually nonpositive in *every* finite
   Stackelberg game (`appendix_prop_stackelberg_literal_false`). Replacing `min_{BR(x_0)}` by
   `max_{BR(x_0)}` (strong Stackelberg equilibrium) yields the true fragility result for every
   fixed `x_0 ∈ P(A_0)` whenever `|A_0| ≥ 2` (`appendix_prop_stackelberg_repaired`).

## Main results

* `Papers.«arxiv-2106.05492».subjectiveRationality_subset_approxCce`: subjective rationality with
  perturbation `γ_s` implies `2 γ_s`-CCE.
* `Papers.«arxiv-2106.05492».proceduralRationality_subset_approxCce`: procedural rationality with
  slack `γ_p` implies `γ_p`-CCE (and `2 γ_p`-CCE for `γ_p ≥ 0`).
* `Papers.«arxiv-2106.05492».nonMyopic_subset_approxCce`,
  `Papers.«arxiv-2106.05492».nonMyopic_subset_approxCce_paper_bound`: non-myopic agents with
  discount factor `γ_m ∈ [0, 1)` lie in `min(2 B_i, 2 γ_m / (1 - γ_m) B_i)`-CCE and hence in
  `(B_i / (1 - γ_m))`-CCE.
* `Papers.«arxiv-2106.05492».boundedlyRational_subset_approxCce`: repaired Proposition 1 for
  arbitrary combinations of assumptions 1–3 violations.
* `Papers.«arxiv-2106.05492».prop_generalization_subjective_literal_false`,
  `Papers.«arxiv-2106.05492».prop_generalization_combined_literal_false`,
  `Papers.«arxiv-2106.05492».exists_approxCCE_not_perturbedCCE`: counterexamples to the literal
  Proposition 1 bound and proof reverse inclusion.
* `Papers.«arxiv-2106.05492».appendix_prop_stackelberg_literal_false`,
  `Papers.«arxiv-2106.05492».appendix_prop_stackelberg_repaired`: disproof of the literal
  `min - max` Stackelberg statement and proof of the repaired `max - max` fragility proposition.
* `Papers.«arxiv-2106.05492».samuelsonGame_unique_pureNash`,
  `Papers.«arxiv-2106.05492».samuelsonGame_eps_br_robust`: exact analysis of Samuelson's game.
-/

public section

namespace Papers.arxiv_2106_05492

open Cslib.GameTheory Filter Finset Function Topology

/-! ### Discounted future-stream geometric series bounds -/

section DiscountedSeries

/-- Summability of a `γ_m`-discounted bounded real sequence `t ↦ γ_m^(t + 1) * f t`. -/
theorem summable_discounted_stream {γm B : ℝ} (hγ0 : 0 ≤ γm) (hγ1 : γm < 1)
    {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ B) :
    Summable fun t : ℕ ↦ γm ^ (t + 1) * f t := by
  have hgeom : Summable fun t : ℕ ↦ (γm * B) * γm ^ t :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left (γm * B)
  refine Summable.of_norm_bounded hgeom fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ0, pow_succ']
  have h1 : γm * γm ^ t * |f t| ≤ γm * γm ^ t * B :=
    mul_le_mul_of_nonneg_left (hf t) (mul_nonneg hγ0 (pow_nonneg hγ0 t))
  linarith

/-- Absolute value bound `|∑' t, γ_m^(t + 1) * f t| ≤ γ_m / (1 - γ_m) * B`. -/
theorem abs_tsum_discounted_stream_le {γm B : ℝ} (hγ0 : 0 ≤ γm) (hγ1 : γm < 1)
    {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ B) :
    |∑' t : ℕ, γm ^ (t + 1) * f t| ≤ γm / (1 - γm) * B := by
  have hgeom : Summable fun t : ℕ ↦ (γm * B) * γm ^ t :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left (γm * B)
  have hsumm : Summable fun t : ℕ ↦ ‖γm ^ (t + 1) * f t‖ :=
    (summable_discounted_stream hγ0 hγ1 hf).norm
  have hnorm_le : ∀ t, ‖γm ^ (t + 1) * f t‖ ≤ (γm * B) * γm ^ t := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ0, pow_succ']
    have h1 : γm * γm ^ t * |f t| ≤ γm * γm ^ t * B :=
      mul_le_mul_of_nonneg_left (hf t) (mul_nonneg hγ0 (pow_nonneg hγ0 t))
    linarith
  calc |∑' t : ℕ, γm ^ (t + 1) * f t|
      = ‖∑' t : ℕ, γm ^ (t + 1) * f t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' t : ℕ, ‖γm ^ (t + 1) * f t‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' t : ℕ, (γm * B) * γm ^ t := hsumm.tsum_le_tsum hnorm_le hgeom
    _ = (γm * B) * ∑' t : ℕ, γm ^ t := tsum_mul_left
    _ = (γm * B) * (1 - γm)⁻¹ := by rw [tsum_geometric_of_lt_one hγ0 hγ1]
    _ = γm / (1 - γm) * B := by ring

/-- Algebraic comparison showing `min (2 B) (2 γ_m / (1 - γ_m) * B) ≤ B / (1 - γ_m)` for all
`γ_m < 1` and `B ≥ 0`. -/
theorem min_two_mul_le_div_one_sub {γm B : ℝ} (hγ1 : γm < 1) (hB : 0 ≤ B) :
    min (2 * B) (2 * γm / (1 - γm) * B) ≤ B / (1 - γm) := by
  have hpos : 0 < 1 - γm := by linarith
  rcases le_total γm (1 / 2) with h | h
  · refine min_le_of_right_le ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
    nlinarith
  · refine min_le_of_left_le ?_
    rw [le_div_iff₀ hpos]
    nlinarith

end DiscountedSeries

/-! ### Proposition 1 (`prop:generalization`): sharp repaired theorems -/

section PropositionGeneralization

variable {ι : Type*} {A : ι → Type*} [DecidableEq ι]

/-- Helper transferring expected-utility differences under an `ℓ_∞` payoff perturbation `γ_s`. -/
private lemma expectedUtility_sub_le_of_abs_sub {G G' : GeneralSumGame ι A} {γs : ℝ}
    (hpert : ∀ i a, |G.utility i a - G'.utility i a| ≤ γs)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) (aᵢ : A i) :
    (deviationUtility G σ i aᵢ - expectedUtility G σ i) ≤
      (deviationUtility G' σ i aᵢ - expectedUtility G' σ i) + 2 * γs := by
  have hdev : deviationUtility G σ i aᵢ ≤ deviationUtility G' σ i aᵢ + γs := by
    rw [deviationUtility_eq_expectedPayoff, deviationUtility_eq_expectedPayoff,
      ← expectedPayoff_const σ γs, ← expectedPayoff_add]
    exact expectedPayoff_mono σ fun a ↦ by
      have hab := (abs_le.mp (hpert i (update a i aᵢ))).2
      linarith
  have hexp : expectedUtility G' σ i ≤ expectedUtility G σ i + γs := by
    rw [expectedUtility_eq_expectedPayoff, expectedUtility_eq_expectedPayoff,
      ← expectedPayoff_const σ γs, ← expectedPayoff_add]
    exact expectedPayoff_mono σ fun a ↦ by
      have hab := (abs_le.mp (hpert i a)).1
      linarith
  linarith

/-- **Subjective rationality inclusion (repaired factor `2 γ_s`)**: every CCE under a perturbed
utility function `ũ` with `‖u_i - ũ_i‖_∞ ≤ γ_s` is a `(2 γ_s)`-CCE of `G`. -/
theorem subjectiveRationality_subset_approxCce {G : GeneralSumGame ι A} {γs : ℝ}
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} (h : IsSubjectiveRationalityCCE G γs σ) :
    IsEpsCCE G (fun _ ↦ 2 * γs) σ := by
  rcases h with ⟨G', hpert, hCCE⟩
  rw [isEpsCCE_iff_forall_deviationUtility_le]
  intro i aᵢ
  have hreg' := (isCCE_iff_forall_deviationUtility_le.mp hCCE) i aᵢ
  have htr := expectedUtility_sub_le_of_abs_sub hpert σ i aᵢ
  linarith

/-- **Procedural rationality inclusion**: every `γ_p`-suboptimal equilibrium is a `γ_p`-CCE, and
for `γ_p ≥ 0` also a `(2 γ_p)`-CCE. -/
theorem proceduralRationality_subset_approxCce {G : GeneralSumGame ι A} {γp : ℝ} (hγp : 0 ≤ γp)
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} (h : IsProceduralRationalityCCE G γp σ) :
    IsEpsCCE G (fun _ ↦ γp) σ ∧ IsEpsCCE G (fun _ ↦ 2 * γp) σ :=
  ⟨h, isEpsCCE_mono (fun _ ↦ by linarith) h⟩

/-- **Non-myopic agents inclusion (sharp bound)**: if `|u_i| ≤ B i` and `γ_m ∈ [0, 1)`, every
non-myopic equilibrium lies in `CCE_ε` with `ε_i = min (2 B_i) (2 γ_m / (1 - γ_m) * B_i)`. -/
theorem nonMyopic_subset_approxCce {G : GeneralSumGame ι A} {B : ι → ℝ} {γm : ℝ}
    (hγ0 : 0 ≤ γm) (hγ1 : γm < 1) (hu : ∀ i a, |G.utility i a| ≤ B i)
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} (h : IsNonMyopicCCE G B γm σ) :
    IsEpsCCE G (fun i ↦ min (2 * B i) (2 * γm / (1 - γm) * B i)) σ := by
  rw [isEpsCCE_iff_forall_deviationUtility_le]
  intro i aᵢ
  obtain ⟨fStay, fDev, hStay, hDev, hineq⟩ := h i aᵢ
  have htail1 : |∑' t : ℕ, γm ^ (t + 1) * fStay t| ≤ γm / (1 - γm) * B i :=
    abs_tsum_discounted_stream_le hγ0 hγ1 hStay
  have htail2 : |∑' t : ℕ, γm ^ (t + 1) * fDev t| ≤ γm / (1 - γm) * B i :=
    abs_tsum_discounted_stream_le hγ0 hγ1 hDev
  have hring : 2 * γm / (1 - γm) * B i = 2 * (γm / (1 - γm) * B i) := by ring
  have hbd_tail : deviationUtility G σ i aᵢ ≤ expectedUtility G σ i + 2 * γm / (1 - γm) * B i := by
    have h1 := (abs_le.mp htail1).2
    have h2 := (abs_le.mp htail2).1
    linarith
  have hbd_trivial : deviationUtility G σ i aᵢ ≤ expectedUtility G σ i + 2 * B i := by
    have hd : |deviationUtility G σ i aᵢ| ≤ B i := by
      rw [deviationUtility_eq_expectedPayoff]
      exact abs_expectedPayoff_le σ fun a ↦ hu i (update a i aᵢ)
    have he : |expectedUtility G σ i| ≤ B i := by
      rw [expectedUtility_eq_expectedPayoff]
      exact abs_expectedPayoff_le σ fun a ↦ hu i a
    linarith [(abs_le.mp hd).2, (abs_le.mp he).1]
  exact le_min hbd_trivial hbd_tail |> le_trans <| by
    simp only [add_min]; exact le_rfl

/-- **Non-myopic agents inclusion (paper bound `B_i / (1 - γ_m)`)**: corollary of
`nonMyopic_subset_approxCce` and `min_two_mul_le_div_one_sub`. -/
theorem nonMyopic_subset_approxCce_paper_bound {G : GeneralSumGame ι A} {B : ι → ℝ} {γm : ℝ}
    (hγ0 : 0 ≤ γm) (hγ1 : γm < 1) (hB : ∀ i, 0 ≤ B i)
    (hu : ∀ i a, |G.utility i a| ≤ B i)
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} (h : IsNonMyopicCCE G B γm σ) :
    IsEpsCCE G (fun i ↦ B i / (1 - γm)) σ :=
  isEpsCCE_mono (fun i ↦ min_two_mul_le_div_one_sub hγ1 (hB i))
    (nonMyopic_subset_approxCce hγ0 hγ1 hu h)

/-- **Repaired Proposition 1 (`prop:generalization`, `main.tex:1041-1055`)**:
Any joint distribution `σ` arising from agents violating any combination of assumptions 1–3
(subjective rationality `γ_s`, procedural rationality `γ_p`, and non-myopia `γ_m ∈ [0, 1)`) lies
in `CCE_ε` with additive error
`ε_i = 2 γ_s + γ_p + min (2 (B_i + γ_s)) (2 γ_m / (1 - γ_m) * (B_i + γ_s))`,
and hence also with `ε_i = 2 γ_s + γ_p + (B_i + γ_s) / (1 - γ_m)`. -/
theorem boundedlyRational_subset_approxCce {G : GeneralSumGame ι A} {B : ι → ℝ} {γs γp γm : ℝ}
    (hγs : 0 ≤ γs) (hγp : 0 ≤ γp) (hγ0 : 0 ≤ γm) (hγ1 : γm < 1) (hB : ∀ i, 0 ≤ B i)
    (hu : ∀ i a, |G.utility i a| ≤ B i)
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} (h : IsBoundedlyRationalCCE G B γs γp γm σ) :
    IsEpsCCE G
      (fun i ↦ 2 * γs + γp + min (2 * (B i + γs)) (2 * γm / (1 - γm) * (B i + γs))) σ ∧
    IsEpsCCE G (fun i ↦ 2 * γs + γp + (B i + γs) / (1 - γm)) σ := by
  have hsharp : IsEpsCCE G
      (fun i ↦ 2 * γs + γp + min (2 * (B i + γs)) (2 * γm / (1 - γm) * (B i + γs))) σ := by
    rcases h with ⟨G', hpert, hbr⟩
    rw [isEpsCCE_iff_forall_deviationUtility_le]
    intro i aᵢ
    obtain ⟨fStay, fDev, hStay, hDev, hineq⟩ := hbr i aᵢ
    have htail1 : |∑' t : ℕ, γm ^ (t + 1) * fStay t| ≤ γm / (1 - γm) * (B i + γs) :=
      abs_tsum_discounted_stream_le hγ0 hγ1 hStay
    have htail2 : |∑' t : ℕ, γm ^ (t + 1) * fDev t| ≤ γm / (1 - γm) * (B i + γs) :=
      abs_tsum_discounted_stream_le hγ0 hγ1 hDev
    have htr := expectedUtility_sub_le_of_abs_sub hpert σ i aᵢ
    have hring : 2 * γm / (1 - γm) * (B i + γs) = 2 * (γm / (1 - γm) * (B i + γs)) := by ring
    have h1 : deviationUtility G' σ i aᵢ - expectedUtility G' σ i ≤
        γp + 2 * γm / (1 - γm) * (B i + γs) := by
      linarith [(abs_le.mp htail1).2, (abs_le.mp htail2).1]
    have hu' : ∀ a, |G'.utility i a| ≤ B i + γs := fun a ↦ by
      have ha := hu i a
      have hp := hpert i a
      calc |G'.utility i a| = |G.utility i a - (G.utility i a - G'.utility i a)| := by ring_nf
        _ ≤ |G.utility i a| + |G.utility i a - G'.utility i a| := abs_sub _ _
        _ ≤ B i + γs := add_le_add ha hp
    have h2 : deviationUtility G' σ i aᵢ - expectedUtility G' σ i ≤ 2 * (B i + γs) := by
      have hd : |deviationUtility G' σ i aᵢ| ≤ B i + γs := by
        rw [deviationUtility_eq_expectedPayoff]
        exact abs_expectedPayoff_le σ fun a ↦ hu' (update a i aᵢ)
      have he : |expectedUtility G' σ i| ≤ B i + γs := by
        rw [expectedUtility_eq_expectedPayoff]
        exact abs_expectedPayoff_le σ hu'
      linarith [(abs_le.mp hd).2, (abs_le.mp he).1]
    rcases le_total (2 * (B i + γs)) (2 * γm / (1 - γm) * (B i + γs)) with hm | hm
    · rw [min_eq_left hm]; linarith
    · rw [min_eq_right hm]; linarith
  refine ⟨hsharp, isEpsCCE_mono (fun i ↦ ?_) hsharp⟩
  linarith [min_two_mul_le_div_one_sub hγ1 (add_nonneg (hB i) hγs)]

/-- **Robustness monotonicity (Equations (1) & (12))**: if a test uncertainty set `X'` is
contained in `X_ε(x₀) = CCE_ε`, then any lower bound `v` achieved by the ego agent over `CCE_ε`
automatically holds against every behavior in `X'`. -/
theorem robustObjective_lowerBound_of_subset {A₀ : Type*} [Fintype A₀]
    (G : LeaderFollowerGame A₀ ι A) (x₀ : A₀ → ℝ) (ε : ι → ℝ)
    {X' : Set (Convexity.StdSimplex ℝ (∀ i, A i))}
    (hsub : X' ⊆ G.epsCceUncertaintySet ε x₀) {v : ℝ}
    (hbound : ∀ σ ∈ G.epsCceUncertaintySet ε x₀, v ≤ G.leaderExpectedUtility x₀ σ) :
    ∀ σ ∈ X', v ≤ G.leaderExpectedUtility x₀ σ :=
  fun σ hσ ↦ hbound σ (hsub hσ)

end PropositionGeneralization

/-! ### Counterexamples to literal Proposition 1 and proof line 1562 -/

section PropositionGeneralizationCounterexamples

/-- **Counterexample to the literal subjective-rationality bound `ε_i = γ_s` in Proposition 1
(`main.tex:1048`)**: for every `γ_s > 0`, there is a non-degenerate `2`-player, `2`-action game `G`
and a distribution `σ` satisfying `IsSubjectiveRationalityCCE G γ_s σ` that fails to be a `γ_s`-CCE
(its unilateral regret is `2 γ_s`). -/
theorem prop_generalization_subjective_literal_false {γs : ℝ} (hγs : 0 < γs) :
    ∃ (G : GeneralSumGame (Fin 2) (fun _ ↦ Bool))
      (σ : Convexity.StdSimplex ℝ (Fin 2 → Bool)),
      IsSubjectiveRationalityCCE G γs σ ∧ ¬ IsEpsCCE G (fun _ ↦ γs) σ := by
  let G : GeneralSumGame (Fin 2) (fun _ ↦ Bool) :=
    { utility := fun i a ↦ if a i then γs else -γs }
  let G' : GeneralSumGame (Fin 2) (fun _ ↦ Bool) :=
    { utility := fun _ _ ↦ 0 }
  let σ : Convexity.StdSimplex ℝ (Fin 2 → Bool) := Convexity.StdSimplex.single (fun _ ↦ false)
  refine ⟨G, σ, ⟨G', ?_, ?_⟩, ?_⟩
  · intro i a
    dsimp only [G, G']
    cases a i <;> simp [abs_of_pos hγs]
  · rw [isCCE_iff_forall_deviationUtility_le]
    intro i aᵢ
    simp [G', σ, deviationUtility_eq_expectedPayoff, expectedUtility_eq_expectedPayoff]
  · intro h
    have h0 := (isEpsCCE_iff_forall_deviationUtility_le.mp h) 0 true
    simp [G, σ, deviationUtility_eq_expectedPayoff, expectedUtility_eq_expectedPayoff] at h0
    linarith

/-- **Counterexample to the literal combined bound
`ε_i = max { ‖u_i‖_∞ / (1 - γ_m), γ_s, 2 γ_p }` in Proposition 1 (`main.tex:1048`)**:
on a non-degenerate `2`-player, `2`-action game with `‖u_i‖_∞ = 3 / 2`, `γ_s = 1`, `γ_p = 1`, and
`γ_m = 1 / 100 ∈ (0, 1)`, the literal bound evaluates to `2`, whereas a combined boundedly rational
equilibrium has unilateral regret `3 > 2`. -/
theorem prop_generalization_combined_literal_false :
    ∃ (G : GeneralSumGame (Fin 2) (fun _ ↦ Bool))
      (σ : Convexity.StdSimplex ℝ (Fin 2 → Bool)),
      (∀ i a, |G.utility i a| ≤ 3 / 2) ∧
      IsBoundedlyRationalCCE G (fun _ ↦ 3 / 2) 1 1 (1 / 100) σ ∧
      ¬ IsEpsCCE G (fun _ ↦ max (max ((3 / 2 : ℝ) / (1 - 1 / 100)) 1) (2 * 1)) σ := by
  let G : GeneralSumGame (Fin 2) (fun _ ↦ Bool) :=
    { utility := fun i a ↦ if a i then 3 / 2 else -(3 / 2) }
  let G' : GeneralSumGame (Fin 2) (fun _ ↦ Bool) :=
    { utility := fun i a ↦ if a i then 1 / 2 else -(1 / 2) }
  let σ : Convexity.StdSimplex ℝ (Fin 2 → Bool) := Convexity.StdSimplex.single (fun _ ↦ false)
  refine ⟨G, σ, ?_, ?_, ?_⟩
  · intro i a
    dsimp only [G]
    cases a i <;> norm_num
  · refine ⟨G', ?_, fun i aᵢ ↦ ⟨fun _ ↦ 0, fun _ ↦ 0, ?_, ?_, ?_⟩⟩
    · intro i a
      dsimp only [G, G']
      cases a i <;> norm_num
    · intro t; norm_num
    · intro t; norm_num
    · simp only [mul_zero, tsum_zero, add_zero, deviationUtility_eq_expectedPayoff,
        expectedUtility_eq_expectedPayoff, σ, expectedPayoff_single]
      dsimp only [G']
      cases aᵢ <;> simp
      norm_num
  · intro h
    have h0 := (isEpsCCE_iff_forall_deviationUtility_le.mp h) 0 true
    simp only [deviationUtility_eq_expectedPayoff, expectedUtility_eq_expectedPayoff, σ,
      expectedPayoff_single] at h0
    dsimp only [G] at h0
    simp only [update_self, ↓reduceIte, Bool.false_eq_true] at h0
    have hmax : max (max ((3 / 2 : ℝ) / (1 - 1 / 100)) 1) (2 * 1) = 2 := by norm_num
    rw [hmax] at h0
    linarith

/-- **Counterexample to the reverse inclusion claimed in the proof of Proposition 1
(`main.tex:1562`)**: the uniform distribution `(1/2, 1/2)` in the game `u(false) = 0, u(true) = 1`
is a `(1/2)`-CCE yet is not an exact CCE under any perturbed game `G'` satisfying
`‖u - u'‖_∞ ≤ 1/4`. -/
theorem exists_approxCCE_not_perturbedCCE :
    ∃ (G : GeneralSumGame Unit (fun _ ↦ Bool))
      (σ : Convexity.StdSimplex ℝ (Unit → Bool)),
      IsEpsCCE G (fun _ ↦ 1 / 2) σ ∧ ¬ IsSubjectiveRationalityCCE G (1 / 4) σ := by
  let G : GeneralSumGame Unit (fun _ ↦ Bool) :=
    { utility := fun _ a ↦ if a () then 1 else 0 }
  let σ : Convexity.StdSimplex ℝ (Unit → Bool) :=
    Convexity.StdSimplex.duple (fun _ ↦ false) (fun _ ↦ true)
      (s := (1 / 2 : ℝ)) (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hduple : ∀ f : (Unit → Bool) → ℝ,
      expectedPayoff σ f = (1 / 2 : ℝ) * f (fun _ ↦ false) + (1 / 2 : ℝ) * f (fun _ ↦ true) := by
    intro f
    simp only [expectedPayoff_eq_sum, σ, Convexity.StdSimplex.duple]
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    simp [Finsupp.sum_single_index]
  refine ⟨G, σ, ?_, ?_⟩
  · rw [isEpsCCE_iff_forall_deviationUtility_le]
    intro _ aᵢ
    rw [deviationUtility_eq_expectedPayoff, expectedUtility_eq_expectedPayoff, hduple, hduple]
    dsimp only [G]
    cases aᵢ <;> simp
  · rintro ⟨G', hpert, hCCE⟩
    have hF := (isCCE_iff_forall_deviationUtility_le.mp hCCE) () false
    have hT := (isCCE_iff_forall_deviationUtility_le.mp hCCE) () true
    rw [deviationUtility_eq_expectedPayoff, expectedUtility_eq_expectedPayoff, hduple, hduple]
      at hF hT
    have hupF : ∀ a : Unit → Bool, update a () false = fun _ ↦ false := fun a ↦ by
      funext u; cases u; simp
    have hupT : ∀ a : Unit → Bool, update a () true = fun _ ↦ true := fun a ↦ by
      funext u; cases u; simp
    simp only [hupF, hupT] at hF hT
    have hp0 := abs_le.mp (hpert () (fun _ ↦ false))
    have hp1 := abs_le.mp (hpert () (fun _ ↦ true))
    dsimp only [G] at hp0 hp1
    simp only [Bool.false_eq_true, ↓reduceIte] at hp0 hp1
    linarith

end PropositionGeneralizationCounterexamples

/-! ### Appendix Stackelberg Fragility Proposition (`main.tex:1521-1524`) and Samuelson's Game -/

section StackelbergFragility

/-- **Upper hemicontinuity of the finite follower best-response correspondence**: if `x t → x₀`
pointwise on finite `A₀` and `A₁` is finite, then for all sufficiently large `t`, every best
response to `x t` is already a best response to `x₀`. -/
theorem eventually_followerBestResponse_subset {A₀ A₁ : Type*} [Fintype A₀] [Finite A₁]
    (G : StackelbergGame A₀ A₁) (x₀ : A₀ → ℝ) (x : ℕ → A₀ → ℝ)
    (hlim : ∀ a₀, Tendsto (fun t ↦ x t a₀) atTop (𝓝 (x₀ a₀))) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ a₁ : A₁,
      G.IsFollowerBestResponse (x t) a₁ → G.IsFollowerBestResponse x₀ a₁ := by
  have := Fintype.ofFinite A₁
  have hpay_tendsto : ∀ a₁ : A₁,
      Tendsto (fun t ↦ G.followerPayoff (x t) a₁) atTop (𝓝 (G.followerPayoff x₀ a₁)) := by
    intro a₁
    simp only [StackelbergGame.followerPayoff_eq_sum]
    classical
    have hsum : ∀ s : Finset A₀,
        Tendsto (fun t ↦ ∑ a₀ ∈ s, x t a₀ * G.followerUtility a₀ a₁) atTop
          (𝓝 (∑ a₀ ∈ s, x₀ a₀ * G.followerUtility a₀ a₁)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simpa [Finset.sum_insert ha] using ((hlim a).mul_const (G.followerUtility a a₁)).add ih
    exact hsum Finset.univ
  have hpair : ∀ a₁ a₁' : A₁,
      G.followerPayoff x₀ a₁ < G.followerPayoff x₀ a₁' →
        ∃ N : ℕ, ∀ t ≥ N, G.followerPayoff (x t) a₁ < G.followerPayoff (x t) a₁' := by
    intro a₁ a₁' hlt
    have hdiff : Tendsto (fun t ↦ G.followerPayoff (x t) a₁' - G.followerPayoff (x t) a₁)
        atTop (𝓝 (G.followerPayoff x₀ a₁' - G.followerPayoff x₀ a₁)) :=
      (hpay_tendsto a₁').sub (hpay_tendsto a₁)
    have hpos : 0 < G.followerPayoff x₀ a₁' - G.followerPayoff x₀ a₁ := sub_pos.mpr hlt
    have hev := (tendsto_order.mp hdiff).1 0 hpos
    rcases eventually_atTop.mp hev with ⟨N, hN⟩
    exact ⟨N, fun t ht ↦ sub_pos.mp (hN t ht)⟩
  classical
  let badPairs : Finset (A₁ × A₁) :=
    Finset.univ.filter fun p ↦ G.followerPayoff x₀ p.1 < G.followerPayoff x₀ p.2
  have hex : ∀ p ∈ badPairs, ∃ N : ℕ,
      ∀ t ≥ N, G.followerPayoff (x t) p.1 < G.followerPayoff (x t) p.2 := fun p hp ↦
    hpair p.1 p.2 (Finset.mem_filter.mp hp).2
  let Npair : A₁ × A₁ → ℕ := fun p ↦ if hp : p ∈ badPairs then (hex p hp).choose else 0
  refine ⟨badPairs.sup Npair, fun t ht a₁ hbr a₁' ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hmem : (a₁, a₁') ∈ badPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
  have htle : Npair (a₁, a₁') ≤ t := (Finset.le_sup hmem).trans ht
  have hNspec := (hex (a₁, a₁') hmem).choose_spec t (by simpa [Npair, hmem] using htle)
  exact (not_le_of_gt hNspec) (hbr a₁')

/-- Existence of a pure follower best response in any finite nonempty Stackelberg game. -/
theorem exists_followerBestResponse {A₀ A₁ : Type*} [Fintype A₀] [Finite A₁] [Nonempty A₁]
    (G : StackelbergGame A₀ A₁) (x₀ : A₀ → ℝ) :
    ∃ a₁ : A₁, G.IsFollowerBestResponse x₀ a₁ := by
  have := Fintype.ofFinite A₁
  obtain ⟨a₁, _, hmax⟩ := Finset.exists_max_image Finset.univ (G.followerPayoff x₀)
    Finset.univ_nonempty
  exact ⟨a₁, fun a₁' ↦ hmax a₁' (Finset.mem_univ a₁')⟩

/-- **Disproof of the literal Appendix Stackelberg Proposition (`main.tex:1521-1524`)**:
in *every* finite single-follower Stackelberg game and *every* convergent sequence `x t → x₀`,
for every sufficiently large `t` there is a best response `a₁ ∈ BR(x t)` that also belongs to
`BR(x₀)`. Hence `min_{BR(x₀)} ū_0 - max_{BR(x t)} ū_0 ≤ 0` eventually, so it can never remain
bounded below by any constant `c > 0` for all `t`. -/
theorem appendix_prop_stackelberg_literal_false {A₀ A₁ : Type*} [Fintype A₀] [Finite A₁]
    [Nonempty A₁] (G : StackelbergGame A₀ A₁) (x₀ : A₀ → ℝ) (x : ℕ → A₀ → ℝ)
    (hlim : ∀ a₀, Tendsto (fun t ↦ x t a₀) atTop (𝓝 (x₀ a₀))) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, ∀ a₁ : A₁, G.IsFollowerBestResponse x₀ a₁ →
      ∀ b₁ : A₁, G.IsFollowerBestResponse (x t) b₁ →
        c ≤ G.leaderPayoff x₀ a₁ - G.leaderPayoff x₀ b₁ := by
  rintro ⟨c, hc, hgap⟩
  obtain ⟨N, hN⟩ := eventually_followerBestResponse_subset G x₀ x hlim
  obtain ⟨b₁, hb₁⟩ := exists_followerBestResponse G (x N)
  have hb₁₀ : G.IsFollowerBestResponse x₀ b₁ := hN N le_rfl b₁ hb₁
  have hle := hgap N b₁ hb₁₀ b₁ hb₁
  linarith

/-- **Repaired Appendix Stackelberg Fragility Proposition (`main.tex:1521-1524`, replacing
`min_{BR(x_0)}` with `max_{BR(x_0)}`)**:
For every finite leader action set `A₀` with `2 ≤ |A₀|` and every fixed leader mixed strategy
`x₀ ∈ P(A₀)`, there exists a `2`-action follower Stackelberg game with payoffs in `[0, 1]` and a
sequence of leader mixed strategies `x t ∈ P(A₀)` with `‖x₀ - x t‖_∞ ≤ 1 / (t + 2) → 0` such that
for all `t`, `false ∈ BR(x₀)` achieves leader payoff `1` while `BR(x t) = {true}` achieves leader
payoff `0` (so `max_{BR(x₀)} ū_0 - max_{BR(x t)} ū_0 = 1 > 0`). -/
theorem appendix_prop_stackelberg_repaired {A₀ : Type*} [Fintype A₀]
    (hcard : 2 ≤ Fintype.card A₀) {x₀ : A₀ → ℝ} (hx₀ : IsMixedStrategy x₀) :
    ∃ (G : StackelbergGame A₀ Bool) (x : ℕ → A₀ → ℝ),
      (∀ a₀ a₁, 0 ≤ G.leaderUtility a₀ a₁ ∧ G.leaderUtility a₀ a₁ ≤ 1) ∧
      (∀ a₀ a₁, 0 ≤ G.followerUtility a₀ a₁ ∧ G.followerUtility a₀ a₁ ≤ 1) ∧
      (∀ t, IsMixedStrategy (x t)) ∧
      (∀ t a₀, |x₀ a₀ - x t a₀| ≤ 1 / ((t : ℝ) + 2)) ∧
      (∀ a₀, Tendsto (fun t ↦ x t a₀) atTop (𝓝 (x₀ a₀))) ∧
      G.IsFollowerBestResponse x₀ false ∧
      G.leaderPayoff x₀ false = 1 ∧
      ∀ t a₁, G.IsFollowerBestResponse (x t) a₁ → G.leaderPayoff x₀ a₁ = 0 := by
  classical
  have hex_lt : ∃ aStar : A₀, x₀ aStar < 1 := by
    by_contra hall
    push Not at hall
    have hsum : (2 : ℝ) ≤ ∑ a₀ : A₀, x₀ a₀ := by
      calc (2 : ℝ) ≤ (Fintype.card A₀ : ℝ) := by exact_mod_cast hcard
        _ = ∑ _a₀ : A₀, (1 : ℝ) := by simp
        _ ≤ ∑ a₀ : A₀, x₀ a₀ := Finset.sum_le_sum fun a₀ _ ↦ hall a₀
    linarith [hx₀.sum_eq_one]
  obtain ⟨aStar, haStar_lt⟩ := hex_lt
  have haStar_nn : 0 ≤ x₀ aStar := hx₀.nonneg aStar
  let G : StackelbergGame A₀ Bool :=
    { leaderUtility := fun _ a₁ ↦ if a₁ then 0 else 1
      followerUtility := fun a₀ a₁ ↦
        if a₁ then (if a₀ = aStar then 1 else 0) else x₀ aStar }
  let δ : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 2)
  let x : ℕ → A₀ → ℝ := fun t a₀ ↦
    (1 - δ t) * x₀ a₀ + δ t * (if a₀ = aStar then 1 else 0)
  have hδ_pos : ∀ t, 0 < δ t := fun t ↦ by positivity
  have hδ_lt_one : ∀ t, δ t < 1 := fun t ↦ by
    dsimp only [δ]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have hx_mix : ∀ t, IsMixedStrategy (x t) := fun t ↦ by
    rw [isMixedStrategy_iff]
    refine ⟨fun a₀ ↦ ?_, ?_⟩
    · dsimp only [x]
      have h1 : 0 ≤ (1 - δ t) * x₀ a₀ :=
        mul_nonneg (by linarith [hδ_lt_one t]) (hx₀.nonneg a₀)
      have h2 : 0 ≤ δ t * (if a₀ = aStar then 1 else 0) := by
        split_ifs <;> positivity
      linarith
    · dsimp only [x]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx₀.sum_eq_one]
      simp
  have hx_dist : ∀ t a₀, |x₀ a₀ - x t a₀| ≤ 1 / ((t : ℝ) + 2) := fun t a₀ ↦ by
    have hdiff : x₀ a₀ - x t a₀ = δ t * (x₀ a₀ - (if a₀ = aStar then 1 else 0)) := by
      dsimp only [x]; ring
    rw [hdiff, abs_mul, abs_of_pos (hδ_pos t)]
    have hxle : x₀ a₀ ≤ 1 := by
      calc x₀ a₀ ≤ ∑ b : A₀, x₀ b :=
            Finset.single_le_sum (fun b _ ↦ hx₀.nonneg b) (Finset.mem_univ a₀)
        _ = 1 := hx₀.sum_eq_one
    have habs : |x₀ a₀ - (if a₀ = aStar then 1 else 0)| ≤ 1 := by
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hx₀.nonneg a₀]
    calc δ t * |x₀ a₀ - (if a₀ = aStar then 1 else 0)| ≤ δ t * 1 :=
          mul_le_mul_of_nonneg_left habs (hδ_pos t).le
      _ = 1 / ((t : ℝ) + 2) := mul_one _
  have hx_lim : ∀ a₀, Tendsto (fun t ↦ x t a₀) atTop (𝓝 (x₀ a₀)) := fun a₀ ↦ by
    have hδ_zero : Tendsto δ atTop (𝓝 0) := by
      have hcomp : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [δ, one_div] using hcomp
    have h1 : Tendsto (fun t ↦ (1 - δ t) * x₀ a₀ + δ t * (if a₀ = aStar then 1 else 0)) atTop
        (𝓝 ((1 - 0) * x₀ a₀ + 0 * (if a₀ = aStar then 1 else 0))) :=
      ((tendsto_const_nhds.sub hδ_zero).mul_const _).add (hδ_zero.mul_const _)
    simpa [x] using h1
  refine ⟨G, x, ?_, ?_, hx_mix, hx_dist, hx_lim, ?_, ?_, ?_⟩
  · intro a₀ a₁; dsimp only [G]; cases a₁ <;> norm_num
  · intro a₀ a₁
    dsimp only [G]
    cases a₁
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨haStar_nn, haStar_lt.le⟩
    · simp only [↓reduceIte]
      split_ifs <;> norm_num
  · intro a₁'
    simp only [StackelbergGame.followerPayoff_eq_sum, G, Bool.false_eq_true, ↓reduceIte,
      ← Finset.sum_mul, hx₀.sum_eq_one, one_mul]
    cases a₁'
    · simp [← Finset.sum_mul, hx₀.sum_eq_one]
    · simp
  · simp [StackelbergGame.leaderPayoff_eq_sum, G, hx₀.sum_eq_one]
  · intro t a₁ hbr
    have hstrict : G.followerPayoff (x t) false < G.followerPayoff (x t) true := by
      have hf : G.followerPayoff (x t) false = x₀ aStar := by
        simp [StackelbergGame.followerPayoff_eq_sum, G, ← Finset.sum_mul, (hx_mix t).sum_eq_one]
      have ht_eq : G.followerPayoff (x t) true = x t aStar := by
        simp [StackelbergGame.followerPayoff_eq_sum, G]
      rw [hf, ht_eq]
      dsimp only [x]
      simp only [↓reduceIte, mul_one]
      nlinarith [hδ_pos t, haStar_lt]
    cases a₁
    · exfalso
      exact (not_le_of_gt hstrict) (hbr true)
    · simp [StackelbergGame.leaderPayoff_eq_sum, G]

/-! ### Analysis of Samuelson's Game (`main.tex:1527-1544`) -/

/-- `(T, L)` (i.e., `(false, false)`) is the unique pure Nash equilibrium of Samuelson's game. -/
theorem samuelsonGame_unique_pureNash :
    ∀ a₀ a₁ : Bool,
      ((∀ a₀', samuelsonGame.leaderUtility a₀' a₁ ≤ samuelsonGame.leaderUtility a₀ a₁) ∧
       (∀ a₁', samuelsonGame.followerUtility a₀ a₁' ≤ samuelsonGame.followerUtility a₀ a₁)) ↔
        a₀ = false ∧ a₁ = false := by
  obtain ⟨hl00, hl01, hl10, hl11⟩ := samuelsonGame_leaderUtility
  obtain ⟨hf00, hf01, hf10, hf11⟩ := samuelsonGame_followerUtility
  intro a₀ a₁
  cases a₀ <;> cases a₁
  · constructor
    · intro _; exact ⟨rfl, rfl⟩
    · intro _
      refine ⟨fun a₀' ↦ by cases a₀' <;> linarith, fun a₁' ↦ by cases a₁' <;> linarith⟩
  · constructor
    · rintro ⟨_, h2⟩; have := h2 false; linarith
    · rintro ⟨_, h⟩; cases h
  · constructor
    · rintro ⟨h1, _⟩; have := h1 false; linarith
    · rintro ⟨h, _⟩; cases h
  · constructor
    · rintro ⟨_, h2⟩; have := h2 false; linarith
    · rintro ⟨h, _⟩; cases h

/-- Against exact best responses (`ε = 0`), pure `T` (`false`) yields leader payoff `100` while
pure `B` (`true`) yields `99`. -/
theorem samuelsonGame_exact_br :
    (∀ a₁, samuelsonGame.IsFollowerBestResponse (Pi.single false 1) a₁ →
      samuelsonGame.leaderPayoff (Pi.single false 1) a₁ = 100) ∧
    (∀ a₁, samuelsonGame.IsFollowerBestResponse (Pi.single true 1) a₁ →
      samuelsonGame.leaderPayoff (Pi.single true 1) a₁ = 99) := by
  obtain ⟨hl00, _, hl10, _⟩ := samuelsonGame_leaderUtility
  obtain ⟨hf00, hf01, hf10, hf11⟩ := samuelsonGame_followerUtility
  refine ⟨fun a₁ hbr ↦ ?_, fun a₁ hbr ↦ ?_⟩
  · cases a₁
    · rw [StackelbergGame.leaderPayoff_single, hl00]
    · have h := hbr false
      rw [StackelbergGame.followerPayoff_single, StackelbergGame.followerPayoff_single] at h
      linarith
  · cases a₁
    · rw [StackelbergGame.leaderPayoff_single, hl10]
    · have h := hbr false
      rw [StackelbergGame.followerPayoff_single, StackelbergGame.followerPayoff_single] at h
      linarith

/-- Against `ε`-best responses with `ε ≥ 1` (`main.tex:1543`), pure `B` (`true`) guarantees leader
payoff `99` against every `ε`-best response, whereas `R` (`true`) is an `ε`-best response to pure
`T` (`false`) yielding only payoff `50 < 99`. -/
theorem samuelsonGame_eps_br_robust {ε : ℝ} (hε : 1 ≤ ε) :
    (∀ a₁, samuelsonGame.IsFollowerEpsBestResponse ε (Pi.single true 1) a₁ →
      samuelsonGame.leaderPayoff (Pi.single true 1) a₁ = 99) ∧
    (samuelsonGame.IsFollowerEpsBestResponse ε (Pi.single false 1) true ∧
      samuelsonGame.leaderPayoff (Pi.single false 1) true = 50) := by
  obtain ⟨_, hl01, hl10, hl11⟩ := samuelsonGame_leaderUtility
  obtain ⟨hf00, hf01, _, _⟩ := samuelsonGame_followerUtility
  refine ⟨fun a₁ _ ↦ ?_, ?_, ?_⟩
  · rw [StackelbergGame.leaderPayoff_single]
    cases a₁ <;> assumption
  · intro a₁'
    rw [StackelbergGame.followerPayoff_single, StackelbergGame.followerPayoff_single]
    cases a₁' <;> linarith
  · rw [StackelbergGame.leaderPayoff_single, hl01]

end StackelbergFragility

end Papers.arxiv_2106_05492

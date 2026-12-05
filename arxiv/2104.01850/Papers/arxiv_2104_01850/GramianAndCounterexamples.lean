module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Papers.arxiv_2104_01850.LongHorizonGreedy

/-!
# Continuous-Time Controllability Gramian Metric and Algorithm Counterexamples

This module formalizes the Section V continuous-time controllability Gramian objective and
explicit `Fin 3` witnesses for Algorithms 1 and 3 of Guo, Karaca, Azhdari, Kamgarpour, and
Ferrari-Trecate (`arXiv:2104.01850`) under standard Lean axioms:

1. **Continuous-time controllability Gramian metric $F_\epsilon(S)$ (Section V)**:
   `controllabilityGramian` defines
   $W_T(S) = \int_0^T e^{\tau A} B(S) B(S)^{\mathsf{T}} e^{\tau A^{\mathsf{T}}}\,d\tau$
   via `Matrix.weightedControllabilityGramian (-A) (actuatorMatrix S) (fun _ ↦ 1) 0 T`, verified
   by `controllabilityGramian_eq_integral`, with `posDef_controllabilityGramian_add_smul_one` and
   `approxControllabilityEnergy_pos`.
2. **Full-hypothesis `Fin 3` Algorithm 1 counterexamples (`alg:ALG_fg`)**:
   * `fgWrongInit_fails_fact1_fin3`: strongly connected 3-cycle `0 → 1 → 2 → 0` (`cycle3Matrix`),
     $K = 2$, $S^0 = \emptyset$; `forwardGreedyWrongInit` fails `DilationFeasible` and
     `IsStructurallyControllable`, whereas `forwardGreedy` succeeds.
   * `fgWrongInit_fails_prop1_fin3`: non-SC 3-chain `0 → 1 → 2` (`chain3Matrix`), $K = 2$,
     $k = 1$, $n_{\mathcal{T}} = 1$; `initialSetConstruction` returns $S^0 = \{0\}$ and
     `forwardGreedyWrongInit` fails `DilationFeasible` and `IsFeasibleP1`.
   * `fgWrongInit_fails_prop1_uncontrollable_fin3`: `0 ↔ 1, 1 → 2` (`twoCycleTail3Matrix`),
     $K = 2$, $k = 1$, $n_{\mathcal{T}} = 1$; `forwardGreedyWrongInit` fails both
     `DilationFeasible` and `IsStructurallyControllable`.
3. **Algorithm 3 literal $\mathcal{R}^t$ stall witness (`alg:ALG_lfg`)**:
   `lhfgLiteral_stalls_witness` constructs a monotone non-increasing $f$ on `chain3Matrix` ($K = 2$,
   $S^0 = \{0\}$, $d_{\mathrm{h}} = 1$) where `longHorizonGreedyLiteral` stalls at $\{0\}$.

## Main declarations

* `controllabilityGramian`, `controllabilityGramian_def`, `controllabilityGramian_eq_integral`,
  `posDef_controllabilityGramian_add_smul_one`, `approxControllabilityEnergy`,
  `approxControllabilityEnergy_def`, `approxControllabilityEnergy_pos`.
* `cycle3Matrix`, `cycle3Matrix_def`, `fgWrongInit_fails_fact1_fin3`.
* `chain3Matrix`, `chain3Matrix_def`, `fgWrongInit_fails_prop1_fin3`.
* `twoCycleTail3Matrix`, `twoCycleTail3Matrix_def`, `fgWrongInit_fails_prop1_uncontrollable_fin3`.
* `lhfgLiteral_stalls_witness`.

## Source correspondence

* `root.tex`:
  * Section V (`root.tex` line 477): `controllabilityGramian`, `controllabilityGramian_eq_integral`,
    `posDef_controllabilityGramian_add_smul_one`, `approxControllabilityEnergy`,
    `approxControllabilityEnergy_pos`.
  * Algorithm 1 (``, `root.tex` line 277) & Fact 1:
    `fgWrongInit_fails_fact1_fin3`.
  * Algorithm 2 (``) & Proposition 1 (``):
    `fgWrongInit_fails_prop1_fin3`, `fgWrongInit_fails_prop1_uncontrollable_fin3`.
  * Algorithm 3 (``, `root.tex` line 367): `lhfgLiteral_stalls_witness`.

## Formalization notes

* Passing `-A` to `Matrix.weightedControllabilityGramian` cancels its internal `-s` exponent to
  match $\int_0^T e^{\tau A} B(S) B(S)^{\mathsf{T}} e^{\tau A^{\mathsf{T}}}\,d\tau$
  (`controllabilityGramian_eq_integral`).
* On `0 → 1 → 2` ($k = 1$), $S^0 = \{0\}$ already attains structural controllability while failing
  $|S| = K = 2$ (`fgWrongInit_fails_prop1_fin3`); `fgWrongInit_fails_prop1_uncontrollable_fin3`
  shows structural controllability can also fail on `0 ↔ 1, 1 → 2`.
-/

public section

open Finset Function Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_01850

/-! ### Continuous-time controllability Gramian metric $F_\epsilon(S)$ (Section V) -/

section ContinuousGramianObjective
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Continuous-time controllability Gramian
$W_T(S) = \int_0^T e^{\tau A} B(S) B(S)^{\mathsf{T}} e^{\tau A^{\mathsf{T}}}\,d\tau$ on `[0, T]`,
expressed via `Matrix.weightedControllabilityGramian` at `-A` with constant unit weight `1`. -/
noncomputable def controllabilityGramian (A : Matrix V V ℝ) (S : Finset V) (T : ℝ) :
    Matrix V V ℝ :=
  Matrix.weightedControllabilityGramian (-A) (actuatorMatrix S) (fun _ ↦ 1) 0 T

/-- Definitional unfolding of `controllabilityGramian`. -/
lemma controllabilityGramian_def (A : Matrix V V ℝ) (S : Finset V) (T : ℝ) :
    controllabilityGramian A S T =
      Matrix.weightedControllabilityGramian (-A) (actuatorMatrix S) (fun _ ↦ 1) 0 T := by
  unfold controllabilityGramian; rfl

/-- Exact integral formula for `controllabilityGramian` matching Section V of the paper. -/
theorem controllabilityGramian_eq_integral (A : Matrix V V ℝ) (S : Finset V) (T : ℝ) :
    controllabilityGramian A S T =
      ∫ τ in (0 : ℝ)..T,
        NormedSpace.exp (τ • A) * actuatorMatrix S * (actuatorMatrix S)ᵀ *
          NormedSpace.exp (τ • Aᵀ) := by
  rw [controllabilityGramian_def, Matrix.weightedControllabilityGramian_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [one_smul, Matrix.transpose_neg, smul_neg, neg_smul, neg_neg]

/-- For any `0 ≤ T` and `0 < ε`, the regularized Gramian $W_T(S) + \epsilon I$ is positive
definite. -/
theorem posDef_controllabilityGramian_add_smul_one (A : Matrix V V ℝ) (S : Finset V)
    {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    (controllabilityGramian A S T + ε • (1 : Matrix V V ℝ)).PosDef := by
  have hpsd : (controllabilityGramian A S T).PosSemidef := by
    rw [controllabilityGramian_def]
    exact Matrix.posSemidef_weightedControllabilityGramian (-A) (actuatorMatrix S)
      hT continuousOn_const (fun _ _ ↦ zero_le_one)
  obtain ⟨hherm, hquad⟩ := Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨hherm.add (Matrix.isHermitian_one.smul (star_trivial ε)), fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.one_mulVec, star_trivial, smul_eq_mul]
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact add_pos_of_nonneg_of_pos (by simpa [star_trivial] using hquad x) (mul_pos hε hxx)

/-- Approximate controllability energy objective
$F_\epsilon(S) = \mathrm{tr}((W_T(S) + \epsilon I)^{-1})$ from Section V. -/
noncomputable def approxControllabilityEnergy (A : Matrix V V ℝ) (S : Finset V)
    (T ε : ℝ) : ℝ :=
  ((controllabilityGramian A S T + ε • (1 : Matrix V V ℝ))⁻¹).trace

/-- Definitional unfolding of `approxControllabilityEnergy`. -/
lemma approxControllabilityEnergy_def (A : Matrix V V ℝ) (S : Finset V) (T ε : ℝ) :
    approxControllabilityEnergy A S T ε =
      ((controllabilityGramian A S T + ε • (1 : Matrix V V ℝ))⁻¹).trace := by
  unfold approxControllabilityEnergy; rfl

/-- Whenever $V$ is nonempty, $T \ge 0$, and $\epsilon > 0$, the regularized energy metric
$F_\epsilon(S) = \mathrm{tr}((W_T(S) + \epsilon I)^{-1})$ is strictly positive. -/
theorem approxControllabilityEnergy_pos [Nonempty V] (A : Matrix V V ℝ) (S : Finset V)
    {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    0 < approxControllabilityEnergy A S T ε := by
  rw [approxControllabilityEnergy_def]
  exact (posDef_controllabilityGramian_add_smul_one A S hT hε).inv.trace_pos

end ContinuousGramianObjective

/-! ### Full-hypothesis `Fin 3` witnesses for Algorithms 1 and 3 -/

section Fin3Witnesses

private theorem isDilationFree_of_fn {V : Type*} [Fintype V]
    {D : Digraph V} {S : Finset V} (f : V → V ⊕ V) (hinj : Injective f)
    (hf : ∀ u : V, match f u with | .inl w => D.Adj w u | .inr s => s ∈ S ∧ s = u) :
    IsDilationFree D S := by
  classical
  rw [isDilationFree_iff_card]; intro U
  have hsub : U.image f ⊆ (stateInNeighbors D U).image Sum.inl ∪ (S ∩ U).image Sum.inr := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have hfu := hf u; rcases h : f u with w | s <;> rw [h] at hfu
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨w, (mem_stateInNeighbors D U w).mpr ⟨u, hu, hfu⟩, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨s, Finset.mem_inter.mpr ⟨hfu.1, hfu.2 ▸ hu⟩, rfl⟩)
  have hdisj : Disjoint ((stateInNeighbors D U).image Sum.inl) ((S ∩ U).image Sum.inr) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, -, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, -, h⟩
    cases h
  calc U.card = (U.image f).card := (Finset.card_image_of_injective U hinj).symm
    _ ≤ ((stateInNeighbors D U).image Sum.inl ∪ (S ∩ U).image Sum.inr).card :=
        Finset.card_le_card hsub
    _ = (stateInNeighbors D U).card + (S ∩ U).card := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]

/-- State matrix of the strongly connected 3-cycle `0 → 1 → 2 → 0` on `Fin 3`. -/
def cycle3Matrix : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- Definitional unfolding of `cycle3Matrix`. -/
lemma cycle3Matrix_def :
    cycle3Matrix = (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold cycle3Matrix; rfl

private lemma stateDigraph_cycle3Matrix_adj (u v : Fin 3) :
    (stateDigraph cycle3Matrix).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  fin_cases u <;> fin_cases v <;> simp [cycle3Matrix_def]

/-- **Full-hypothesis Fact 1 counterexample (`Fin 3`, Algorithm 1)**: on the strongly connected
3-cycle `0 → 1 → 2 → 0` (`cycle3Matrix`) with $K = 2$ and $S^0 = \emptyset \in
\tilde{\mathcal{C}}_2$, every hypothesis of Fact 1 holds, yet `forwardGreedyWrongInit` returns
$\emptyset$ (failing `DilationFeasible` and `IsStructurallyControllable`) for every objective `f`,
whereas `forwardGreedy` succeeds. -/
theorem fgWrongInit_fails_fact1_fin3 (f : Finset (Fin 3) → ℝ) :
    let A := cycle3Matrix
    let D := stateDigraph A
    let S₀ : Finset (Fin 3) := ∅
    let S_wrong := forwardGreedyWrongInit D f 2 S₀ (2 - S₀.card)
    let S_fixed := forwardGreedy D f 2 S₀ (2 - S₀.card)
    @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
    ExtensibleDilationFeasible D 2 S₀ ∧
    ¬ DilationFeasible D 2 S_wrong ∧
    ¬ IsStructurallyControllable A (actuatorMatrix S_wrong) ∧
    DilationFeasible D 2 S_fixed ∧
    IsStructurallyControllable A (actuatorMatrix S_fixed) := by
  let A := cycle3Matrix; let D := stateDigraph A
  have h01 : D.Adj 0 1 := (stateDigraph_cycle3Matrix_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h12 : D.Adj 1 2 := (stateDigraph_cycle3Matrix_adj 1 2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h20 : D.Adj 2 0 := (stateDigraph_cycle3Matrix_adj 2 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hsc : @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ := by
    rw [← Digraph.isStronglyConnected_iff_quiver,
      Digraph.isStronglyConnected_iff_forall_reflTransGen]
    intro u v; fin_cases u <;> fin_cases v
    exacts [.refl, .single h01, (Relation.ReflTransGen.single h01).tail h12,
      (Relation.ReflTransGen.single h12).tail h20, .refl, .single h12,
      .single h20, (Relation.ReflTransGen.single h20).tail h01, .refl]
  have hdf0 : IsDilationFree D ∅ := by
    refine isDilationFree_of_fn (fun j : Fin 3 ↦ match j with
      | 0 => .inl 2 | 1 => .inl 0 | 2 => .inl 1) (by decide) fun u ↦ ?_
    fin_cases u; exacts [h20, h01, h12]
  have hext0 : ExtensibleDilationFeasible D 2 ∅ := by
    rw [extensibleDilationFeasible_def]
    exact ⟨{0, 1}, (dilationFeasible_def D 2 {0, 1}).mpr
      ⟨by decide, hdf0.mono (Finset.empty_subset _)⟩, Finset.empty_subset _⟩
  have hwrong : forwardGreedyWrongInit D f 2 ∅ (2 - (∅ : Finset (Fin 3)).card) = ∅ :=
    forwardGreedyWrongInit_eq_self D f 2 ∅ _
  have hnot_df : ¬ DilationFeasible D 2 (forwardGreedyWrongInit D f 2 ∅
      (2 - (∅ : Finset (Fin 3)).card)) := by
    rw [hwrong, dilationFeasible_def]; intro h; simp at h
  have hnot_sc : ¬ IsStructurallyControllable A (actuatorMatrix
      (forwardGreedyWrongInit D f 2 ∅ (2 - (∅ : Finset (Fin 3)).card))) := by
    rw [hwrong]; intro h; obtain ⟨s, hs, _⟩ := isAccessible_of_isStructurallyControllable h 0
    simp at hs
  obtain ⟨hfix_df, hfix_sc⟩ := fact1_stronglyConnected_fg f hsc hext0
  exact ⟨hsc, hext0, hnot_df, hnot_sc, hfix_df, hfix_sc (by decide)⟩

/-- State matrix of the non-strongly-connected directed 3-chain `0 → 1 → 2` on `Fin 3`. -/
def chain3Matrix : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 1, 0]

/-- Definitional unfolding of `chain3Matrix`. -/
lemma chain3Matrix_def :
    chain3Matrix = (!![0, 0, 0; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold chain3Matrix; rfl

private lemma stateDigraph_chain3Matrix_adj (u v : Fin 3) :
    (stateDigraph chain3Matrix).Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> simp [chain3Matrix_def]

private lemma chain3_le_of_reflTransGen {u v : Fin 3}
    (h : Relation.ReflTransGen (stateDigraph chain3Matrix).Adj u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih =>
    rcases (stateDigraph_chain3Matrix_adj b c).mp hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ih.trans (by decide)

private lemma chain3_sourceSCCs :
    let D := stateDigraph chain3Matrix
    sourceSCCs D = {D.toSCC 0} ∧ (D.toSCC 0).finset = {0} := by
  let D := stateDigraph chain3Matrix
  have hscc_eq : ∀ u v : Fin 3, D.toSCC u = D.toSCC v ↔ u = v := fun u v ↦
    ⟨fun h ↦ let huv := Digraph.toSCC_eq_iff.mp h
      le_antisymm (chain3_le_of_reflTransGen huv.1) (chain3_le_of_reflTransGen huv.2),
     fun h ↦ h ▸ rfl⟩
  have hsrc : ∀ C : D.SCC, IsSourceSCC D C ↔ C = D.toSCC 0 := by
    intro C; refine ⟨fun hC ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := D.toSCC_surjective C; fin_cases v
      · rfl
      · have hm := (isSourceSCC_iff_forall_adj.mp hC) 0 1 (Digraph.SCC.mem_carrier.mpr rfl)
          ((stateDigraph_chain3Matrix_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
        exact ((by decide : (0 : Fin 3) ≠ 1)
          ((hscc_eq 0 1).mp (Digraph.SCC.mem_carrier.mp hm))).elim
      · have hm := (isSourceSCC_iff_forall_adj.mp hC) 1 2 (Digraph.SCC.mem_carrier.mpr rfl)
          ((stateDigraph_chain3Matrix_adj 1 2).mpr (Or.inr ⟨rfl, rfl⟩))
        exact ((by decide : (1 : Fin 3) ≠ 2)
          ((hscc_eq 1 2).mp (Digraph.SCC.mem_carrier.mp hm))).elim
    · rw [h, isSourceSCC_iff_forall_adj]; intro u v hv huv
      have hv0 : v = 0 := (hscc_eq v 0).mp (Digraph.SCC.mem_carrier.mp hv); subst hv0
      rcases (stateDigraph_chain3Matrix_adj u 0).mp huv with ⟨_, h0⟩ | ⟨_, h0⟩ <;> cases h0
  refine ⟨?_, ?_⟩
  · ext C; rw [mem_sourceSCCs, Finset.mem_singleton]; exact hsrc C
  · ext v; rw [Digraph.SCC.mem_finset, Finset.mem_singleton]; exact hscc_eq v 0

private lemma chain3_isDilationFree_zero :
    IsDilationFree (stateDigraph chain3Matrix) ({0} : Finset (Fin 3)) := by
  refine isDilationFree_of_fn (fun j : Fin 3 ↦ match j with
    | 0 => .inr 0 | 1 => .inl 0 | 2 => .inl 1) (by decide) fun u ↦ ?_
  fin_cases u; exacts [⟨by decide, rfl⟩,
    (stateDigraph_chain3Matrix_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩),
    (stateDigraph_chain3Matrix_adj 1 2).mpr (Or.inr ⟨rfl, rfl⟩)]

private lemma chain3_extensible_two (S : Finset (Fin 3)) (hsub : S ⊆ {0, 1}) :
    ExtensibleDilationFeasible (stateDigraph chain3Matrix) 2 S := by
  rw [extensibleDilationFeasible_def]
  exact ⟨{0, 1}, (dilationFeasible_def _ 2 {0, 1}).mpr
    ⟨by decide, chain3_isDilationFree_zero.mono (by decide)⟩, hsub⟩

private lemma chain3_extensible_zero_two :
    ExtensibleDilationFeasible (stateDigraph chain3Matrix) 2 ({0, 2} : Finset (Fin 3)) := by
  rw [extensibleDilationFeasible_def]
  refine ⟨{0, 2}, (dilationFeasible_def _ 2 {0, 2}).mpr ⟨by decide, ?_⟩, Subset.rfl⟩
  refine isDilationFree_of_fn (fun j : Fin 3 ↦ match j with
    | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 2) (by decide) fun u ↦ ?_
  fin_cases u; exacts [⟨by decide, rfl⟩,
    (stateDigraph_chain3Matrix_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩), ⟨by decide, rfl⟩]

/-- **Full-hypothesis Proposition 1 counterexample (`Fin 3`, Algorithm 1)**: on the
non-strongly-connected 3-chain `0 → 1 → 2` (`chain3Matrix`) with $K = 2$, $k = 1$, and
$n_{\mathcal{T}} = 1$, all hypotheses of Proposition 1 hold and `initialSetConstruction` outputs
$S^0 = \{0\}$, yet `forwardGreedyWrongInit` stalls at $\{0\}$ (failing `DilationFeasible` and
`IsFeasibleP1`) whereas `forwardGreedy` succeeds. -/
theorem fgWrongInit_fails_prop1_fin3 (f : Finset (Fin 3) → ℝ) :
    let A := chain3Matrix
    let D := stateDigraph A
    let S₀ := initialSetConstruction D f 2
    let S_wrong := forwardGreedyWrongInit D f 2 S₀ (2 - S₀.card)
    let S_fixed := forwardGreedy D f 2 S₀ (2 - S₀.card)
    ¬ @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
    2 < Fintype.card (Fin 3) ∧
    minActuatorCount D = 1 ∧
    sourceSCCCount D = 1 ∧
    minActuatorCount D + sourceSCCCount D ≤ 2 ∧
    S₀ = ({0} : Finset (Fin 3)) ∧
    S₀.card = 1 ∧
    ¬ DilationFeasible D 2 S_wrong ∧
    ¬ IsFeasibleP1 A 2 S_wrong ∧
    DilationFeasible D 2 S_fixed ∧
    IsStructurallyControllable A (actuatorMatrix S_fixed) := by
  let A := chain3Matrix; let D := stateDigraph A
  have hnot_sc : ¬ @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ := fun hsc ↦
    (by decide : ¬ ((2 : Fin 3) ≤ 0)) (chain3_le_of_reflTransGen
      ((Digraph.isStronglyConnected_iff_quiver.mpr hsc).reflTransGen 2 0))
  have hk_le : minActuatorCount D ≤ 1 :=
    minActuatorCount_le ((dilationFeasible_def D 1 {0}).mpr ⟨by decide, chain3_isDilationFree_zero⟩)
  have hk_eq : minActuatorCount D = 1 := by
    obtain ⟨W, hW⟩ := exists_dilationFeasible_minActuatorCount D
    rw [dilationFeasible_def] at hW; by_contra hne
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (hW.1.trans (by omega))
    have hcard0 := (isDilationFree_iff_card D ∅).mp (hW0 ▸ hW.2) {0}
    have hin0 : stateInNeighbors D {0} = ∅ := by
      ext w; simp only [mem_stateInNeighbors, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_exists, not_and]
      rintro u rfl hadj
      rcases (stateDigraph_chain3Matrix_adj w 0).mp hadj with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    rw [hin0, Finset.empty_inter, Finset.card_empty] at hcard0; simp at hcard0
  have hnT_eq : sourceSCCCount D = 1 := by
    rw [sourceSCCCount_def, chain3_sourceSCCs.1, Finset.card_singleton]
  have hKge : minActuatorCount D + sourceSCCCount D ≤ 2 := by omega
  have hKn : 2 < Fintype.card (Fin 3) := by decide
  have hext0 : ExtensibleDilationFeasible D 2 {0} := chain3_extensible_two {0} (by decide)
  have hS₀ : initialSetConstruction D f 2 = {0} := by
    rw [initialSetConstruction_def, chain3_sourceSCCs.1, Finset.toList_singleton,
      List.foldl_cons, List.foldl_nil]
    have hcand : @Finset.filter (Fin 3) (fun v ↦ ExtensibleDilationFeasible D 2 (insert v ∅))
        (Classical.decPred _) (D.toSCC 0).finset = {0} := by
      rw [chain3_sourceSCCs.2]; ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ⟨hv, hv ▸ hext0⟩⟩
    dsimp only; rw [hcand, argMinFinset_singleton]; dsimp only; decide
  have hwrong : forwardGreedyWrongInit D f 2 (initialSetConstruction D f 2)
      (2 - (initialSetConstruction D f 2).card) = {0} := by
    rw [forwardGreedyWrongInit_eq_self, hS₀]
  have hnot_df : ¬ DilationFeasible D 2 (forwardGreedyWrongInit D f 2
      (initialSetConstruction D f 2) (2 - (initialSetConstruction D f 2).card)) := by
    rw [hwrong, dilationFeasible_def]; intro h; simp at h
  have hnot_p1 : ¬ IsFeasibleP1 A 2 (forwardGreedyWrongInit D f 2
      (initialSetConstruction D f 2) (2 - (initialSetConstruction D f 2).card)) := by
    rw [hwrong, isFeasibleP1_def]; intro h; simp at h
  obtain ⟨-, hfix_df, hfix_sc⟩ := proposition1_arbitrary_graphs (A := A) f hKn hKge
  exact ⟨hnot_sc, hKn, hk_eq, hnT_eq, hKge, hS₀, by rw [hS₀]; decide,
    hnot_df, hnot_p1, hfix_df, hfix_sc⟩

/-- State matrix of the 2-cycle with downstream tail `0 ↔ 1, 1 → 2` on `Fin 3`. -/
def twoCycleTail3Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, 0, 0; 0, 1, 0]

/-- Definitional unfolding of `twoCycleTail3Matrix`. -/
lemma twoCycleTail3Matrix_def :
    twoCycleTail3Matrix = (!![0, 1, 0; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold twoCycleTail3Matrix; rfl

private lemma stateDigraph_twoCycleTail3Matrix_adj (u v : Fin 3) :
    (stateDigraph twoCycleTail3Matrix).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> simp [twoCycleTail3Matrix_def]

/-- **Uncontrollable Proposition 1 counterexample (`Fin 3`, Algorithm 1)**: on `0 ↔ 1, 1 → 2`
(`twoCycleTail3Matrix`) with $K = 2$, $k = 1$, $n_{\mathcal{T}} = 1$, and cost preferring node `1`,
`initialSetConstruction` returns $S^0 = \{1\}$ and `forwardGreedyWrongInit` stays at $\{1\}$,
failing both `DilationFeasible` and `IsStructurallyControllable` while `forwardGreedy` succeeds. -/
theorem fgWrongInit_fails_prop1_uncontrollable_fin3 :
    let A := twoCycleTail3Matrix
    let D := stateDigraph A
    let f : Finset (Fin 3) → ℝ := fun S ↦ if (1 : Fin 3) ∈ S then 0 else 1
    let S₀ := initialSetConstruction D f 2
    let S_wrong := forwardGreedyWrongInit D f 2 S₀ (2 - S₀.card)
    let S_fixed := forwardGreedy D f 2 S₀ (2 - S₀.card)
    ¬ @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
    2 < Fintype.card (Fin 3) ∧
    minActuatorCount D = 1 ∧
    sourceSCCCount D = 1 ∧
    minActuatorCount D + sourceSCCCount D ≤ 2 ∧
    S₀ = ({1} : Finset (Fin 3)) ∧
    S₀.card = 1 ∧
    ¬ DilationFeasible D 2 S_wrong ∧
    ¬ IsStructurallyControllable A (actuatorMatrix S_wrong) ∧
    DilationFeasible D 2 S_fixed ∧
    IsStructurallyControllable A (actuatorMatrix S_fixed) := by
  let A := twoCycleTail3Matrix
  let D := stateDigraph A
  let f : Finset (Fin 3) → ℝ := fun S ↦ if (1 : Fin 3) ∈ S then 0 else 1
  have h01 : D.Adj 0 1 := (stateDigraph_twoCycleTail3Matrix_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h10 : D.Adj 1 0 :=
    (stateDigraph_twoCycleTail3Matrix_adj 1 0).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h12 : D.Adj 1 2 :=
    (stateDigraph_twoCycleTail3Matrix_adj 1 2).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hnot_reach2 : ∀ v : Fin 3, Relation.ReflTransGen D.Adj 2 v → v = 2 := by
    intro v hv; induction hv with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih; rcases (stateDigraph_twoCycleTail3Matrix_adj 2 c).mp hbc with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hnot_sc : ¬ @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ := fun hsc ↦
    by cases hnot_reach2 0 ((Digraph.isStronglyConnected_iff_quiver.mpr hsc).reflTransGen 2 0)
  have hdf0 : IsDilationFree D {0} := by
    refine isDilationFree_of_fn (fun j : Fin 3 ↦ match j with
      | 0 => .inr 0 | 1 => .inl 0 | 2 => .inl 1) (by decide) fun u ↦ ?_
    fin_cases u; exacts [⟨by decide, rfl⟩, h01, h12]
  have hk_eq : minActuatorCount D = 1 := by
    have hle : minActuatorCount D ≤ 1 :=
      minActuatorCount_le ((dilationFeasible_def D 1 {0}).mpr ⟨by decide, hdf0⟩)
    obtain ⟨W, hW⟩ := exists_dilationFeasible_minActuatorCount D
    rw [dilationFeasible_def] at hW; by_contra hne
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (hW.1.trans (by omega))
    have hcard_univ := (isDilationFree_iff_card D ∅).mp (hW0 ▸ hW.2) Finset.univ
    have hsub : stateInNeighbors D Finset.univ ⊆ {0, 1} := by
      intro w hw; obtain ⟨u, -, hadj⟩ := (mem_stateInNeighbors D Finset.univ w).mp hw
      rcases (stateDigraph_twoCycleTail3Matrix_adj w u).mp hadj with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hle2 := (Finset.card_le_card hsub).trans (by decide : ({0, 1} : Finset (Fin 3)).card ≤ 2)
    rw [Finset.empty_inter, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hcard_univ
    omega
  have hcar01 : (D.toSCC 0).carrier = ({0, 1} : Set (Fin 3)) ∧ IsSourceSCC D (D.toSCC 0) := by
    refine isSourceSCC_of_closed_adj ?_ ?_ (by simp : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)))
    · rintro u (rfl | rfl) w (rfl | rfl); exacts [.refl, .single h01, .single h10, .refl]
    · rintro u w (rfl | rfl) hadj
      · rcases (stateDigraph_twoCycleTail3Matrix_adj u 0).mp hadj with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
        exacts [(by cases h), Or.inr rfl, (by cases h)]
      · rcases (stateDigraph_twoCycleTail3Matrix_adj u 1).mp hadj with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        exacts [Or.inl rfl, (by cases h), (by cases h)]
  have hsrcs : sourceSCCs D = {D.toSCC 0} := by
    ext C; rw [mem_sourceSCCs, Finset.mem_singleton]
    refine ⟨fun hC ↦ ?_, fun h ↦ h ▸ hcar01.2⟩
    obtain ⟨v, rfl⟩ := D.toSCC_surjective C; fin_cases v
    · rfl
    · exact Digraph.toSCC_eq_iff.mpr ⟨.single h10, .single h01⟩
    · have hmem := hC.mem_carrier_of_adj (Digraph.SCC.mem_carrier.mpr rfl) h12
      cases hnot_reach2 1 (Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hmem)).2
  have hfin0 : (D.toSCC 0).finset = {0, 1} := by
    ext v; rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier, hcar01.1]; simp
  have hnT_eq : sourceSCCCount D = 1 := by
    rw [sourceSCCCount_def, hsrcs, Finset.card_singleton]
  have hKge : minActuatorCount D + sourceSCCCount D ≤ 2 := by omega
  have hKn : 2 < Fintype.card (Fin 3) := by decide
  have hS₀ : initialSetConstruction D f 2 = {1} := by
    rw [initialSetConstruction_def, hsrcs, Finset.toList_singleton, List.foldl_cons, List.foldl_nil]
    have hcand : @Finset.filter (Fin 3) (fun v ↦ ExtensibleDilationFeasible D 2 (insert v ∅))
        (Classical.decPred _) (D.toSCC 0).finset = {0, 1} := by
      rw [hfin0]; ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ⟨hv, by
        rw [extensibleDilationFeasible_def]
        exact ⟨{0, 1}, (dilationFeasible_def D 2 {0, 1}).mpr ⟨by decide, hdf0.mono (by decide)⟩,
          Finset.insert_subset (by simpa using hv) (Finset.empty_subset _)⟩⟩⟩
    obtain ⟨vstar, hvstar, harg, hmin⟩ := argMinFinset_spec (g := fun v ↦ f (insert v ∅))
      (by decide : ({0, 1} : Finset (Fin 3)).Nonempty)
    have hv1 : vstar = 1 := by
      rcases Finset.mem_insert.mp hvstar with rfl | hv
      · have hle := hmin 1 (by decide); simp [f] at hle; linarith
      · exact Finset.mem_singleton.mp hv
    dsimp only; rw [hcand, harg, hv1]; dsimp only; decide
  have hwrong : forwardGreedyWrongInit D f 2 (initialSetConstruction D f 2)
      (2 - (initialSetConstruction D f 2).card) = {1} := by
    rw [forwardGreedyWrongInit_eq_self, hS₀]
  have hnot_df : ¬ DilationFeasible D 2 (forwardGreedyWrongInit D f 2
      (initialSetConstruction D f 2) (2 - (initialSetConstruction D f 2).card)) := by
    rw [hwrong, dilationFeasible_def]; intro h; simp at h
  have hnot_ctrl : ¬ IsStructurallyControllable A (actuatorMatrix (forwardGreedyWrongInit D f 2
      (initialSetConstruction D f 2) (2 - (initialSetConstruction D f 2).card))) := by
    rw [hwrong, isStructurallyControllable_actuatorMatrix_iff]; intro ⟨_, hdf1⟩
    have hcard02 := (isDilationFree_iff_card D {1}).mp hdf1 {0, 2}
    have hsub : stateInNeighbors D {0, 2} ⊆ {1} := by
      intro w hw; obtain ⟨u, hu, hadj⟩ := (mem_stateInNeighbors D {0, 2} w).mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rcases (stateDigraph_twoCycleTail3Matrix_adj w 0).mp hadj with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
        exacts [(by cases h), Finset.mem_singleton_self 1, (by cases h)]
      · rcases (stateDigraph_twoCycleTail3Matrix_adj w 2).mp hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
        exacts [(by cases h), (by cases h), Finset.mem_singleton_self 1]
    have hle1 := (Finset.card_le_card hsub).trans (by decide : ({1} : Finset (Fin 3)).card ≤ 1)
    rw [show ({1} : Finset (Fin 3)) ∩ {0, 2} = ∅ by decide, Finset.card_empty] at hcard02
    have h2 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
    omega
  obtain ⟨-, hfix_df, hfix_sc⟩ := proposition1_arbitrary_graphs (A := A) f hKn hKge
  exact ⟨hnot_sc, hKn, hk_eq, hnT_eq, hKge, hS₀, by rw [hS₀]; decide,
    hnot_df, hnot_ctrl, hfix_df, hfix_sc⟩

/-- **Algorithm 3 literal $\mathcal{R}^t$ stall witness (`root.tex` line 367)**: on the directed
3-chain `0 → 1 → 2` (`chain3Matrix`) with $K = 2$, $S^0 = \{0\}$, $d_{\mathrm{h}} = 1$, and a
monotone non-increasing objective $f$, $S^0 \in \tilde{\mathcal{C}}_2$ holds, yet
`longHorizonGreedyLiteral` stalls at $\{0\} \notin \mathcal{C}_2$ because $0 \in \mathcal{R}^1$
attains the minimum lookahead score, whereas `longHorizonGreedy` satisfies Proposition 2. -/
theorem lhfgLiteral_stalls_witness :
    let D := stateDigraph chain3Matrix
    let f : Finset (Fin 3) → ℝ := fun S ↦
      -(∑ v ∈ S, if v = 0 then (10 : ℝ) else if v = 1 then 5 else 1)
    let S₀ : Finset (Fin 3) := {0}
    let S_lit := longHorizonGreedyLiteral D f 2 S₀ 1
    let S_lf := longHorizonGreedy D f 2 S₀ 1
    let S_fg := forwardGreedy D f 2 S₀ 1
    ExtensibleDilationFeasible D 2 S₀ ∧
    (∀ S₁ S₂ : Finset (Fin 3), S₁ ⊆ S₂ → f S₂ ≤ f S₁) ∧
    S_lit = S₀ ∧
    ¬ DilationFeasible D 2 S_lit ∧
    DilationFeasible D 2 S_lf ∧
    f S_lf ≤ f S_fg := by
  let D := stateDigraph chain3Matrix
  let f : Finset (Fin 3) → ℝ := fun S ↦
    -(∑ v ∈ S, if v = 0 then (10 : ℝ) else if v = 1 then 5 else 1)
  let S₀ : Finset (Fin 3) := {0}
  have hext0 : ExtensibleDilationFeasible D 2 S₀ := chain3_extensible_two S₀ (by decide)
  have hmono : ∀ S₁ S₂ : Finset (Fin 3), S₁ ⊆ S₂ → f S₂ ≤ f S₁ := fun S₁ S₂ hsub ↦ by
    dsimp only [f]; rw [neg_le_neg_iff]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ by split_ifs <;> norm_num
  have hf01 : f {0, 1} = -15 := by dsimp only [f]; rw [Finset.sum_pair (by decide)]; norm_num
  have hf02 : f {0, 2} = -11 := by dsimp only [f]; rw [Finset.sum_pair (by decide)]; norm_num
  have hcand_all : ∀ v : Fin 3, ExtensibleDilationFeasible D 2 (insert v S₀) := by
    intro v; match v with
    | 0 => rw [show insert (0 : Fin 3) S₀ = S₀ by decide]; exact hext0
    | 1 => rw [show insert (1 : Fin 3) S₀ =
      {0, 1} by decide]; exact chain3_extensible_two _ (by decide)
    | 2 => rw [show insert (2 : Fin 3) S₀ = {0, 2} by decide]; exact chain3_extensible_zero_two
  have hlit_cand : lhfgLiteralCandidates D 2 S₀ = Finset.univ := by
    ext v; rw [mem_lhfgLiteralCandidates]; exact iff_of_true (hcand_all v) (Finset.mem_univ v)
  have hfg_cand : fgCandidates D 2 S₀ = {1, 2} := by
    ext v; rw [mem_fgCandidates]; refine ⟨fun ⟨hv, _⟩ ↦ ?_, fun hv ↦ ⟨?_, hcand_all v⟩⟩ <;>
      (fin_cases v <;> simp_all [S₀])
  have hfg0 : forwardGreedy D f 2 S₀ 1 = {0, 1} := by
    rw [forwardGreedy_succ, forwardGreedy_zero, fgStep_def,
      ite_eq_left_iff.mpr (fun h ↦ (h (by decide : S₀.card < 2)).elim), hfg_cand]
    obtain ⟨u, hu, harg, hmin⟩ := argMinFinset_spec (g := fun v ↦ f (insert v S₀))
      (by decide : ({1, 2} : Finset (Fin 3)).Nonempty)
    have hu1 : u = 1 := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rfl
      · rw [Finset.mem_singleton.mp hu] at hmin
        have hle := hmin 1 (by decide)
        rw [show insert (1 : Fin 3) S₀ = {0, 1} by decide,
          show insert (2 : Fin 3) S₀ = {0, 2} by decide, hf01, hf02] at hle; linarith
    rw [harg, hu1]; dsimp only; decide
  let g : Fin 3 → ℝ := fun v ↦ f (forwardGreedy D f 2 (insert v S₀) 1)
  have hg0 : g 0 = -15 := by
    dsimp only [g]; rw [show insert (0 : Fin 3) S₀ = S₀ by decide, hfg0, hf01]
  have hg1 : g 1 = -15 := by
    dsimp only [g]; rw [show insert (1 : Fin 3) S₀ = {0, 1} by decide, forwardGreedy_succ,
      forwardGreedy_zero, fgStep_of_card_ge D f (by decide), hf01]
  have hg2 : g 2 = -11 := by
    dsimp only [g]; rw [show insert (2 : Fin 3) S₀ = {0, 2} by decide, forwardGreedy_succ,
      forwardGreedy_zero, fgStep_of_card_ge D f (by decide), hf02]
  have harg0 : argMinFinset g (lhfgLiteralCandidates D 2 S₀) = some 0 := by
    rw [hlit_cand, argMinFinset_def]
    have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
    have hinf : (Finset.univ : Finset (Fin 3)).inf' hne g = -15 := by
      refine le_antisymm (hg0 ▸ Finset.inf'_le g (Finset.mem_univ 0))
        (Finset.le_inf' hne g fun v _ ↦ by
        fin_cases v
        · change -15 ≤ g 0; linarith [hg0]
        · change -15 ≤ g 1; linarith [hg1]
        · change -15 ≤ g 2; linarith [hg2])
    split_ifs
    have h0mem : (0 : Fin 3) ∈ @Finset.filter (Fin 3) (fun v ↦
        g v = (Finset.univ : Finset (Fin 3)).inf' hne g) (Classical.decPred _) Finset.univ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hg0.trans hinf.symm⟩
    exact congrArg some (le_antisymm (Finset.min'_le _ 0 h0mem) (Fin.zero_le _))
  have hlit_eq : longHorizonGreedyLiteral D f 2 S₀ 1 = S₀ :=
    longHorizonGreedyLiteral_eq_self_of_step (lhfgLiteralStep_eq_self_of_argMin_mem
      (by decide : S₀.card < 2) harg0 (Finset.mem_singleton_self 0))
  have hnot_df : ¬ DilationFeasible D 2 (longHorizonGreedyLiteral D f 2 S₀ 1) := by
    rw [hlit_eq, dilationFeasible_def]; intro h; simp [S₀] at h
  have hprop2 := proposition2_lhfg_le_fg D f hext0
  simp only [show 2 - S₀.card = 1 by decide] at hprop2
  exact ⟨hext0, hmono, hlit_eq, hnot_df, hprop2.1, hprop2.2.2⟩

end Fin3Witnesses

end Papers.arxiv_2104_01850

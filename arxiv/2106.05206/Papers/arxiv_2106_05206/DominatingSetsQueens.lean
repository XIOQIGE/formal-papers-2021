module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Deyo and Veit Elser, "Avoiding Traps in
   Nonconvex Problems", arXiv:2106.05206 (v2), https://arxiv.org/abs/2106.05206. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Chessboard.QueenDomination
public import Papers.arxiv_2106_05206.DominatingSetsProjA
public import Papers.arxiv_2106_05206.DouglasRachford
public import Papers.arxiv_2106_05206.MetricTuning

/-!
# Douglas–Rachford, Metric Tuning, and Queens' Graph Benchmarks for Dominating Sets

Formalization of Section 4 (`Experiments with dominating sets`, lines 231–241, 247, 251, and
285–314) of Sean Deyo and Veit Elser, *Avoiding Traps in Nonconvex Problems* (`arXiv:2106.05206v2`),
connecting `domProjA` and `domProjB` to relaxed Douglas–Rachford ($\beta = 1 / 2$) and two-type
adiabatic metric tuning (`\eqref{update1}`), and establishing exact domination-number and
Douglas–Rachford fixed-point theorems on `queenGraph (squareBoard 8)` ($\gamma(\mathcal{Q}_8) = 5$)
and `queenGraph (squareBoard 12)` ($\gamma(\mathcal{Q}_{12}) = 6$).

## Main declarations

- **Douglas–Rachford fixed-point connection**:
  `Papers.arxiv_2106_05206.domDouglasRachford`,
  `Papers.arxiv_2106_05206.domProjA_mem_inter_of_isFixedPt_genDouglasRachford`,
  `Papers.arxiv_2106_05206.isDominatingSet_of_isFixedPt_genDouglasRachford_half`,
  `Papers.arxiv_2106_05206.isFixedPt_genDouglasRachford_domEncodeSet`.
- **Two-type metric tuning bridge**: `Papers.arxiv_2106_05206.domEtaVec`,
  `Papers.arxiv_2106_05206.domVertRmsError`, `Papers.arxiv_2106_05206.domBlockDim`,
  `Papers.arxiv_2106_05206.domPartitionedEquiv`,
  `Papers.arxiv_2106_05206.domEdgeRmsError`, `Papers.arxiv_2106_05206.domEtaUpdate`,
  `Papers.arxiv_2106_05206.metricUpdateRel_domPartitionedEquiv`,
  `Papers.arxiv_2106_05206.domEtaUpdate_pos`,
  `Papers.arxiv_2106_05206.domEtaUpdate_lt_iff`.
- **Order-8 and order-12 queens' graph benchmarks**:
  `Papers.arxiv_2106_05206.exists_inEdge_queenGraph_squareBoard`,
  `Papers.arxiv_2106_05206.isMetricProj_domProjA_queenGraph_eight`,
  `Papers.arxiv_2106_05206.isMetricProj_domProjA_queenGraph_twelve`,
  `Papers.arxiv_2106_05206.five_le_card_of_isDominatingSet_queenGraphFin_eight`,
  `Papers.arxiv_2106_05206.dominationNumber_queenGraphFin_eight`,
  `Papers.arxiv_2106_05206.dominationNumber_queenGraph_squareBoard_eight`,
  `Papers.arxiv_2106_05206.nonempty_domSetA_inter_domSetB_queenGraph_eight`,
  `Papers.arxiv_2106_05206.domSetA_inter_domSetB_queenGraph_eight_eq_empty_of_lt`,
  `Papers.arxiv_2106_05206.card_eq_five_of_isFixedPt_queenGraph_eight`,
  `Papers.arxiv_2106_05206.nonempty_domSetA_inter_domSetB_queenGraph_twelve`,
  `Papers.arxiv_2106_05206.domSetA_inter_domSetB_queenGraph_twelve_eq_empty_of_lt`,
  `Papers.arxiv_2106_05206.card_eq_six_of_isFixedPt_queenGraph_twelve`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.05206v2`):

- Section 4, lines 231–241 & 285–314 (`\eqref{update1}`, $\beta = 0.5$, ``,
  ``, ``): `domDouglasRachford`,
  `isDominatingSet_of_isFixedPt_genDouglasRachford_half`, `domPartitionedEquiv`, `domEtaUpdate`,
  `metricUpdateRel_domPartitionedEquiv`, `exists_inEdge_queenGraph_squareBoard`,
  `five_le_card_of_isDominatingSet_queenGraphFin_eight`,
  `dominationNumber_queenGraphFin_eight`, `dominationNumber_queenGraph_squareBoard_eight`,
  `nonempty_domSetA_inter_domSetB_queenGraph_eight`,
  `domSetA_inter_domSetB_queenGraph_eight_eq_empty_of_lt`,
  `card_eq_five_of_isFixedPt_queenGraph_eight`,
  `nonempty_domSetA_inter_domSetB_queenGraph_twelve`,
  `domSetA_inter_domSetB_queenGraph_twelve_eq_empty_of_lt`,
  `card_eq_six_of_isFixedPt_queenGraph_twelve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_05206

open Combinatorics.Chessboard Finset Function Set SimpleGraph

/-! ### Relaxed Douglas–Rachford and Two-Type Metric Tuning Bridge -/

section DouglasRachfordAndTuning

noncomputable section

variable {V : Type*} [Fintype V]

section DRConnection

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Generalized (relaxed) Douglas–Rachford operator specialized to `domProjA` and `domProjB`. -/
def domDouglasRachford (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (β η : ℝ) (k : ℕ)
    (z : DomStateSpace G) : DomStateSpace G :=
  genDouglasRachford β (domProjA G hIso η k) (domProjB G η) z
theorem domDouglasRachford_def (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (β η : ℝ) (k : ℕ) :
    domDouglasRachford G hIso β η k =
      genDouglasRachford β (domProjA G hIso η k) (domProjB G η) := by rfl
@[simp, grind =] theorem domDouglasRachford_apply (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (β η : ℝ)
    (k : ℕ) (z : DomStateSpace G) :
    domDouglasRachford G hIso β η k z =
      genDouglasRachford β (domProjA G hIso η k) (domProjB G η) z := by rfl

/-- For $0 < \eta$ and $\beta \ne 0$, every fixed point $z$ of
`genDouglasRachford β (domProjA G hIso η k) (domProjB G η)` satisfies
`domProjA G hIso η k z ∈ domSetA G η k ∩ domSetB G η`. -/
theorem domProjA_mem_inter_of_isFixedPt_genDouglasRachford
    (hIso : ∀ i : V, ∃ j : V, G.Adj j i) {β η : ℝ} (hβ : β ≠ 0) (hη : 0 < η) {k : ℕ}
    {z : DomStateSpace G}
    (hfix : IsFixedPt (genDouglasRachford β (domProjA G hIso η k) (domProjB G η)) z) :
    domProjA G hIso η k z ∈ domSetA G η k ∩ domSetB G η :=
  mem_inter_of_isFixedPt_genDouglasRachford_of_isMetricProj hβ
    (isMetricProj_domProjA G hIso hη k) (isMetricProj_domProjB G hη) hfix

/-- Fixed-point dominating-set extraction at $\beta = 1 / 2$: for $0 < \eta$, any fixed point $z$
of `genDouglasRachford (1 / 2) (domProjA G hIso η k) (domProjB G η)` projects into
`domSetA G η k ∩ domSetB G η` and extracts via `(domFeasibleEquiv G hη k).symm` the dominating set
`domOptVertSet G hIso η k z` of size at most $k$. -/
theorem isDominatingSet_of_isFixedPt_genDouglasRachford_half
    (hIso : ∀ i : V, ∃ j : V, G.Adj j i) {η : ℝ} (hη : 0 < η) {k : ℕ} {z : DomStateSpace G}
    (hfix : IsFixedPt (genDouglasRachford (1 / 2) (domProjA G hIso η k) (domProjB G η)) z) :
    let hmem : domProjA G hIso η k z ∈ domSetA G η k ∩ domSetB G η :=
      domProjA_mem_inter_of_isFixedPt_genDouglasRachford G hIso (by norm_num) hη hfix
    let S := ((domFeasibleEquiv G hη k).symm ⟨domProjA G hIso η k z, hmem⟩).1
    S = domOptVertSet G hIso η k z ∧ G.IsDominatingSet (S : Set V) ∧ S.card ≤ k := by
  intro hmem S
  have hS_eq : S = domOptVertSet G hIso η k z := by
    dsimp only [S]
    rw [domFeasibleEquiv_symm_apply_coe, domDecodeSet_domProjA G hIso hη.ne' k z]
  exact ⟨hS_eq, ((domFeasibleEquiv G hη k).symm ⟨domProjA G hIso η k z, hmem⟩).2.1,
    ((domFeasibleEquiv G hη k).symm ⟨domProjA G hIso η k z, hmem⟩).2.2⟩

/-- Every dominating set $S$ with $S.\mathrm{card} \le k$ encodes to a fixed point of
`genDouglasRachford β (domProjA G hIso η k) (domProjB G η)` with zero constraint error. -/
theorem isFixedPt_genDouglasRachford_domEncodeSet
    (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (β : ℝ) {η : ℝ} (hη : 0 < η) {k : ℕ}
    {S : Finset V} (hdom : G.IsDominatingSet (S : Set V)) (hcard : S.card ≤ k) :
    IsFixedPt (genDouglasRachford β (domProjA G hIso η k) (domProjB G η)) (domEncodeSet G η S) ∧
      constraintError (domProjA G hIso η k) (domProjB G η) (domEncodeSet G η S) = 0 := by
  have hmem : domEncodeSet G η S ∈ domSetA G η k ∩ domSetB G η :=
    ⟨(domEncodeSet_mem_domSetA_iff G hη k S).mpr ⟨hdom, hcard⟩,
      domEncodeSet_mem_domSetB G hη.ne' S⟩
  exact ⟨genDouglasRachford_eq_self_of_mem_inter β
      (isMetricProj_domProjA G hIso hη k) (isMetricProj_domProjB G hη) hmem,
    constraintError_eq_zero_of_mem_inter
      (isMetricProj_domProjA G hIso hη k) (isMetricProj_domProjB G hη) hmem⟩

end DRConnection

section MetricTuningBridge

/-- Two-type metric parameter vector `![1, η]` ($\eta_0 = 1$ on edges, $\eta_1 = \eta$ on vertices).
-/
def domEtaVec (η : ℝ) : Fin 2 → ℝ := ![1, η]

@[simp, grind =] theorem domEtaVec_zero (η : ℝ) : domEtaVec η 0 = 1 := by rfl
@[simp, grind =] theorem domEtaVec_one (η : ℝ) : domEtaVec η 1 = η := by rfl

/-- Normalized RMS vertex discrepancy
$\epsilon_1 = \frac{1}{\eta} \sqrt{\|d_{\mathrm{vert}}\|^2 / |V|}$. -/
def domVertRmsError (G : SimpleGraph V) (η : ℝ) (d : DomStateSpace G) : ℝ :=
  (1 / η) * √(‖domVertCoord d‖ ^ 2 / (Fintype.card V : ℝ))
theorem domVertRmsError_def (G : SimpleGraph V) (η : ℝ) (d : DomStateSpace G) :
    domVertRmsError G η d = (1 / η) * √(‖domVertCoord d‖ ^ 2 / (Fintype.card V : ℝ)) := by rfl

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Two-type block dimension profile `![2 * G.edgeFinset.card, Fintype.card V]` on `Fin 2`. -/
def domBlockDim : Fin 2 → ℕ := ![2 * G.edgeFinset.card, Fintype.card V]

@[simp, grind =] theorem domBlockDim_zero : domBlockDim G 0 = 2 * G.edgeFinset.card := by rfl
@[simp, grind =] theorem domBlockDim_one : domBlockDim G 1 = Fintype.card V := by rfl

/-- Linear isometry equivalence identifying `DomStateSpace G` with
`PartitionedSpace (domBlockDim G)` (`PartitionedSpace ![2 * G.edgeFinset.card, Fintype.card V]`). -/
def domPartitionedEquiv : DomStateSpace G ≃ₗᵢ[ℝ] PartitionedSpace (domBlockDim G) := by
  let eEdge : DomDirectedEdge G ≃ Fin (2 * G.edgeFinset.card) :=
    Fintype.equivFinOfCardEq (card_domDirectedEdge G)
  let eVert : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine
    { toFun := fun z ↦ WithLp.toLp 2 (fun t : Fin 2 ↦ match t with
        | ⟨0, _⟩ => WithLp.toLp 2 (fun a ↦ domEdgeCoord z (eEdge.symm a))
        | ⟨1, _⟩ => WithLp.toLp 2 (fun b ↦ domVertCoord z (eVert.symm b)))
      invFun := fun p ↦ domMkState
        (WithLp.toLp 2 (fun e ↦ (p 0) (eEdge e))) (WithLp.toLp 2 (fun v ↦ (p 1) (eVert v)))
      left_inv := fun z ↦ domStateSpace_ext
        (fun e ↦ by simp [eEdge.symm_apply_apply]) (fun v ↦ by simp [eVert.symm_apply_apply])
      right_inv := fun p ↦ by
        ext t k; fin_cases t
        · exact congrArg (fun a ↦ (p 0) a) (eEdge.apply_symm_apply k)
        · exact congrArg (fun b ↦ (p 1) b) (eVert.apply_symm_apply k)
      map_add' := fun _ _ ↦ by ext t k; fin_cases t <;> rfl
      map_smul' := fun _ _ ↦ by ext t k; fin_cases t <;> rfl
      norm_map' := fun z ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [norm_partitionedSpace_sq, Fin.sum_univ_two, norm_domStateSpace_sq,
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact congrArg₂ (· + ·) (Equiv.sum_comp eEdge.symm fun e ↦ ‖domEdgeCoord z e‖ ^ 2)
          (Equiv.sum_comp eVert.symm fun v ↦ ‖domVertCoord z v‖ ^ 2) }

/-- Block `0` of `domPartitionedEquiv G z` has norm `‖domEdgeCoord z‖`. -/
@[simp, grind =] theorem norm_domPartitionedEquiv_zero (z : DomStateSpace G) :
    ‖domPartitionedEquiv G z 0‖ = ‖domEdgeCoord z‖ := by
  let eEdge : DomDirectedEdge G ≃ Fin (2 * G.edgeFinset.card) :=
    Fintype.equivFinOfCardEq (card_domDirectedEdge G)
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp eEdge.symm fun e ↦ ‖domEdgeCoord z e‖ ^ 2

/-- Block `1` of `domPartitionedEquiv G z` has norm `‖domVertCoord z‖`. -/
@[simp, grind =] theorem norm_domPartitionedEquiv_one (z : DomStateSpace G) :
    ‖domPartitionedEquiv G z 1‖ = ‖domVertCoord z‖ := by
  let eVert : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp eVert.symm fun v ↦ ‖domVertCoord z v‖ ^ 2

/-- Normalized RMS edge discrepancy $\epsilon_0 = \sqrt{\|d_{\mathrm{edge}}\|^2 / (2 |E|)}$ at
unit edge weight $\eta_0 = 1$. -/
def domEdgeRmsError (d : DomStateSpace G) : ℝ :=
  √(‖domEdgeCoord d‖ ^ 2 / (2 * G.edgeFinset.card : ℝ))
theorem domEdgeRmsError_def (d : DomStateSpace G) :
    domEdgeRmsError G d = √(‖domEdgeCoord d‖ ^ 2 / (2 * G.edgeFinset.card : ℝ)) := by rfl

/-- On block `0` (directed edges), `typeRmsError` under `domPartitionedEquiv G` agrees with
`domEdgeRmsError G d`. -/
@[simp, grind =] theorem typeRmsError_domPartitionedEquiv_zero (η : ℝ) (d : DomStateSpace G) :
    typeRmsError (domEtaVec η) (domPartitionedEquiv G d) 0 = domEdgeRmsError G d := by
  rw [typeRmsError_apply, domEtaVec_zero, norm_domPartitionedEquiv_zero, domBlockDim_zero,
    Nat.cast_mul, Nat.cast_ofNat, one_div, inv_one, one_mul, domEdgeRmsError_def]

/-- On block `1` (vertices), `typeRmsError` under `domPartitionedEquiv G` agrees with
`domVertRmsError G η d`. -/
@[simp, grind =] theorem typeRmsError_domPartitionedEquiv_one (η : ℝ) (d : DomStateSpace G) :
    typeRmsError (domEtaVec η) (domPartitionedEquiv G d) 1 = domVertRmsError G η d := by
  rw [typeRmsError_apply, domEtaVec_one, norm_domPartitionedEquiv_one, domBlockDim_one,
    domVertRmsError_def]

/-- Scalar reference-type adiabatic update
$\eta \mapsto \eta (1 + \alpha (\epsilon_1 / \epsilon_0 - 1))$ governing the vertex metric weight
$\eta$ relative to unit edge weight $\eta_0 = 1$. -/
def domEtaUpdate (α η : ℝ) (d : DomStateSpace G) : ℝ :=
  η * (1 + α * (domVertRmsError G η d / domEdgeRmsError G d - 1))
theorem domEtaUpdate_def (α η : ℝ) (d : DomStateSpace G) :
    domEtaUpdate G α η d =
      η * (1 + α * (domVertRmsError G η d / domEdgeRmsError G d - 1)) := by rfl

/-- Exact bridge between `metricUpdateRel 0 α` on `PartitionedSpace (domBlockDim G)` and the
scalar vertex-weight update `domEtaUpdate`. -/
theorem metricUpdateRel_domPartitionedEquiv (α η : ℝ) (d : DomStateSpace G) :
    metricUpdateRel 0 α (typeRmsError (domEtaVec η) (domPartitionedEquiv G d)) (domEtaVec η) =
      domEtaVec (domEtaUpdate G α η d) := by
  ext t; fin_cases t
  · change metricUpdateRel 0 α _ (domEtaVec η) 0 = domEtaVec _ 0
    rw [metricUpdateRel_apply_self, domEtaVec_zero]
  · change metricUpdateRel 0 α _ (domEtaVec η) 1 = domEtaVec _ 1
    rw [metricUpdateRel_apply_of_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      typeRmsError_domPartitionedEquiv_one, typeRmsError_domPartitionedEquiv_zero,
      domEtaVec_one, domEtaVec_one, domEtaUpdate_def]

/-- Positivity preservation of `domEtaUpdate` for $0 < \eta$, $0 \le \alpha < 1$, and
`0 < domEdgeRmsError G d`. -/
theorem domEtaUpdate_pos {α η : ℝ} {d : DomStateSpace G} (hη : 0 < η) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hε₀ : 0 < domEdgeRmsError G d) : 0 < domEtaUpdate G α η d := by
  have hrel := metricUpdateRel_pos (i₀ := (0 : Fin 2)) (i := (1 : Fin 2))
    (ε := typeRmsError (domEtaVec η) (domPartitionedEquiv G d)) (η := domEtaVec η)
    (by simpa using hη) hα₀ hα₁ (typeRmsError_nonneg (by simpa using hη)) (by simpa using hε₀)
  rwa [congrFun (metricUpdateRel_domPartitionedEquiv G α η d) 1, domEtaVec_one] at hrel

/-- Directional equilibration of `domEtaUpdate`: for $0 < \eta$, $0 < \alpha$, and positive edge
RMS error, `domEtaUpdate G α η d < η ↔ domVertRmsError G η d < domEdgeRmsError G d`. -/
theorem domEtaUpdate_lt_iff {α η : ℝ} {d : DomStateSpace G} (hη : 0 < η) (hα : 0 < α)
    (hε₀ : 0 < domEdgeRmsError G d) :
    domEtaUpdate G α η d < η ↔ domVertRmsError G η d < domEdgeRmsError G d := by
  have hiff := metricUpdateRel_lt_iff (i₀ := (0 : Fin 2)) (i := (1 : Fin 2))
    (ε := typeRmsError (domEtaVec η) (domPartitionedEquiv G d)) (η := domEtaVec η)
    (by decide : (1 : Fin 2) ≠ 0) (by simpa using hη) hα (by simpa using hε₀)
  rwa [congrFun (metricUpdateRel_domPartitionedEquiv G α η d) 1, domEtaVec_one, domEtaVec_one,
    typeRmsError_domPartitionedEquiv_one, typeRmsError_domPartitionedEquiv_zero] at hiff

end MetricTuningBridge

end

end DouglasRachfordAndTuning

/-! ### Order-8 and Order-12 Queens' Graph Benchmarks -/

section QueensBenchmarks

private def queenAtk8 (q u : Nat) : Bool :=
  let qr := q / 8
  let qc := q % 8
  let ur := u / 8
  let uc := u % 8
  (qr == ur) || (qc == uc) || (qr + uc == ur + qc) || (qr + qc == ur + uc)

private def fullMask8 : Nat := (1 <<< 64) - 1

private def clearMask8 (q : Nat) : Nat :=
  match q / 8 with
  | 0 => match q % 8 with
    | 0 => 9132982212281170944 | 1 => 18265964424562341888 | 2 => 18157242369452994816
    | 3 => 17868022140156371712 | 4 => 17289301301819852544 | 5 => 16131857434713493248
    | 6 => 13816689320757501696 | 7 => 9114576973767589632 | _ => 0
  | 1 => match q % 8 with
    | 0 => 13753693056576258300 | 1 => 9060642039442964728 | 2 => 18121284078869217521
    | 3 => 17867881673771909347 | 4 => 17289299649299415239 | 5 => 16131574849424261263
    | 6 => 13744348035396075551 | 7 => 9041951997099442239 | _ => 0
  | 2 => match q % 8 with
    | 0 => 16064048478707318010 | 1 => 13681352883705018613 | 2 => 8915961689422229994
    | 3 => 17831922279349543893 | 4 => 17288876604067465131 | 5 => 16059233015380873047
    | 6 => 13671723056580534191 | 7 => 8896702043763261279 | _ => 0
  | 3 => match q % 8 with
    | 0 => 17219226185552952054 | 1 => 15991708297379509741 | 2 => 13536671425816029915
    | 3 => 8626317307223987638 | 4 => 17180577024688237421 | 5 => 15986467573983041499
    | 6 => 13526472553511497655 | 7 => 8606202137120038767 | _ => 0
  | 4 => match q % 8 with
    | 0 => 17796813958682441454 | 1 => 17146883839343586781 | 2 => 15846743225217506235
    | 3 => 13174685877904193143 | 4 => 7902628777315495406 | 5 => 15805258649847716829
    | 6 => 13235831915257247675 | 7 => 8025202331293282167 | _ => 0
  | 5 => match q % 8 with
    | 0 => 18085331290155314910 | 1 => 17723917402794483133 | 2 => 16929313513289792379
    | 3 => 15412163328335050743 | 4 => 12377862958425698031 | 5 => 6309262218623704542
    | 6 => 12618804817007459261 | 7 => 6863204629320005499 | _ => 0
  | 6 => match q % 8 with
    | 0 => 18158791852372713150 | 1 => 17870557056547536253 | 2 => 17366146154151771131
    | 3 => 16357324353638496247 | 4 => 14339680752645369839 | 5 => 10304393554937372383
    | 6 => 2233820254738038206 | 7 => 4539698103514004349 | _ => 0
  | 7 => match q % 8 with
    | 0 => 71207632607559294 | 1 => 70076196200480253 | 2 => 68093698851470331
    | 3 => 64129799386822647 | 4 => 56202009013907439 | 5 => 40347523501449183
    | 6 => 8918927941680831 | 7 => 17837855883361662 | _ => 0
  | _ => 0

private def atkList8 (u : Nat) : List Nat :=
  match u / 8 with
  | 0 => match u % 8 with
    | 0 => [0,1,2,3,4,5,6,7,8,9,16,18,24,27,32,36,40,45,48,54,56,63]
    | 1 => [0,1,2,3,4,5,6,7,8,9,10,17,19,25,28,33,37,41,46,49,55,57]
    | 2 => [0,1,2,3,4,5,6,7,9,10,11,16,18,20,26,29,34,38,42,47,50,58]
    | 3 => [0,1,2,3,4,5,6,7,10,11,12,17,19,21,24,27,30,35,39,43,51,59]
    | 4 => [0,1,2,3,4,5,6,7,11,12,13,18,20,22,25,28,31,32,36,44,52,60]
    | 5 => [0,1,2,3,4,5,6,7,12,13,14,19,21,23,26,29,33,37,40,45,53,61]
    | 6 => [0,1,2,3,4,5,6,7,13,14,15,20,22,27,30,34,38,41,46,48,54,62]
    | 7 => [0,1,2,3,4,5,6,7,14,15,21,23,28,31,35,39,42,47,49,55,56,63] | _ => []
  | 1 => match u % 8 with
    | 0 => [0,1,8,9,10,11,12,13,14,15,16,17,24,26,32,35,40,44,48,53,56,62]
    | 1 => [0,1,2,8,9,10,11,12,13,14,15,16,17,18,25,27,33,36,41,45,49,54,57,63]
    | 2 => [1,2,3,8,9,10,11,12,13,14,15,17,18,19,24,26,28,34,37,42,46,50,55,58]
    | 3 => [2,3,4,8,9,10,11,12,13,14,15,18,19,20,25,27,29,32,35,38,43,47,51,59]
    | 4 => [3,4,5,8,9,10,11,12,13,14,15,19,20,21,26,28,30,33,36,39,40,44,52,60]
    | 5 => [4,5,6,8,9,10,11,12,13,14,15,20,21,22,27,29,31,34,37,41,45,48,53,61]
    | 6 => [5,6,7,8,9,10,11,12,13,14,15,21,22,23,28,30,35,38,42,46,49,54,56,62]
    | 7 => [6,7,8,9,10,11,12,13,14,15,22,23,29,31,36,39,43,47,50,55,57,63] | _ => []
  | 2 => match u % 8 with
    | 0 => [0,2,8,9,16,17,18,19,20,21,22,23,24,25,32,34,40,43,48,52,56,61]
    | 1 => [1,3,8,9,10,16,17,18,19,20,21,22,23,24,25,26,33,35,41,44,49,53,57,62]
    | 2 => [0,2,4,9,10,11,16,17,18,19,20,21,22,23,25,26,27,32,34,36,42,45,50,54,58,63]
    | 3 => [1,3,5,10,11,12,16,17,18,19,20,21,22,23,26,27,28,33,35,37,40,43,46,51,55,59]
    | 4 => [2,4,6,11,12,13,16,17,18,19,20,21,22,23,27,28,29,34,36,38,41,44,47,48,52,60]
    | 5 => [3,5,7,12,13,14,16,17,18,19,20,21,22,23,28,29,30,35,37,39,42,45,49,53,56,61]
    | 6 => [4,6,13,14,15,16,17,18,19,20,21,22,23,29,30,31,36,38,43,46,50,54,57,62]
    | 7 => [5,7,14,15,16,17,18,19,20,21,22,23,30,31,37,39,44,47,51,55,58,63] | _ => []
  | 3 => match u % 8 with
    | 0 => [0,3,8,10,16,17,24,25,26,27,28,29,30,31,32,33,40,42,48,51,56,60]
    | 1 => [1,4,9,11,16,17,18,24,25,26,27,28,29,30,31,32,33,34,41,43,49,52,57,61]
    | 2 => [2,5,8,10,12,17,18,19,24,25,26,27,28,29,30,31,33,34,35,40,42,44,50,53,58,62]
    | 3 => [0,3,6,9,11,13,18,19,20,24,25,26,27,28,29,30,31,34,35,36,41,43,45,48,51,54,59,63]
    | 4 => [1,4,7,10,12,14,19,20,21,24,25,26,27,28,29,30,31,35,36,37,42,44,46,49,52,55,56,60]
    | 5 => [2,5,11,13,15,20,21,22,24,25,26,27,28,29,30,31,36,37,38,43,45,47,50,53,57,61]
    | 6 => [3,6,12,14,21,22,23,24,25,26,27,28,29,30,31,37,38,39,44,46,51,54,58,62]
    | 7 => [4,7,13,15,22,23,24,25,26,27,28,29,30,31,38,39,45,47,52,55,59,63] | _ => []
  | 4 => match u % 8 with
    | 0 => [0,4,8,11,16,18,24,25,32,33,34,35,36,37,38,39,40,41,48,50,56,59]
    | 1 => [1,5,9,12,17,19,24,25,26,32,33,34,35,36,37,38,39,40,41,42,49,51,57,60]
    | 2 => [2,6,10,13,16,18,20,25,26,27,32,33,34,35,36,37,38,39,41,42,43,48,50,52,58,61]
    | 3 => [3,7,8,11,14,17,19,21,26,27,28,32,33,34,35,36,37,38,39,42,43,44,49,51,53,56,59,62]
    | 4 => [0,4,9,12,15,18,20,22,27,28,29,32,33,34,35,36,37,38,39,43,44,45,50,52,54,57,60,63]
    | 5 => [1,5,10,13,19,21,23,28,29,30,32,33,34,35,36,37,38,39,44,45,46,51,53,55,58,61]
    | 6 => [2,6,11,14,20,22,29,30,31,32,33,34,35,36,37,38,39,45,46,47,52,54,59,62]
    | 7 => [3,7,12,15,21,23,30,31,32,33,34,35,36,37,38,39,46,47,53,55,60,63] | _ => []
  | 5 => match u % 8 with
    | 0 => [0,5,8,12,16,19,24,26,32,33,40,41,42,43,44,45,46,47,48,49,56,58]
    | 1 => [1,6,9,13,17,20,25,27,32,33,34,40,41,42,43,44,45,46,47,48,49,50,57,59]
    | 2 => [2,7,10,14,18,21,24,26,28,33,34,35,40,41,42,43,44,45,46,47,49,50,51,56,58,60]
    | 3 => [3,11,15,16,19,22,25,27,29,34,35,36,40,41,42,43,44,45,46,47,50,51,52,57,59,61]
    | 4 => [4,8,12,17,20,23,26,28,30,35,36,37,40,41,42,43,44,45,46,47,51,52,53,58,60,62]
    | 5 => [0,5,9,13,18,21,27,29,31,36,37,38,40,41,42,43,44,45,46,47,52,53,54,59,61,63]
    | 6 => [1,6,10,14,19,22,28,30,37,38,39,40,41,42,43,44,45,46,47,53,54,55,60,62]
    | 7 => [2,7,11,15,20,23,29,31,38,39,40,41,42,43,44,45,46,47,54,55,61,63] | _ => []
  | 6 => match u % 8 with
    | 0 => [0,6,8,13,16,20,24,27,32,34,40,41,48,49,50,51,52,53,54,55,56,57]
    | 1 => [1,7,9,14,17,21,25,28,33,35,40,41,42,48,49,50,51,52,53,54,55,56,57,58]
    | 2 => [2,10,15,18,22,26,29,32,34,36,41,42,43,48,49,50,51,52,53,54,55,57,58,59]
    | 3 => [3,11,19,23,24,27,30,33,35,37,42,43,44,48,49,50,51,52,53,54,55,58,59,60]
    | 4 => [4,12,16,20,25,28,31,34,36,38,43,44,45,48,49,50,51,52,53,54,55,59,60,61]
    | 5 => [5,8,13,17,21,26,29,35,37,39,44,45,46,48,49,50,51,52,53,54,55,60,61,62]
    | 6 => [0,6,9,14,18,22,27,30,36,38,45,46,47,48,49,50,51,52,53,54,55,61,62,63]
    | 7 => [1,7,10,15,19,23,28,31,37,39,46,47,48,49,50,51,52,53,54,55,62,63] | _ => []
  | 7 => match u % 8 with
    | 0 => [0,7,8,14,16,21,24,28,32,35,40,42,48,49,56,57,58,59,60,61,62,63]
    | 1 => [1,9,15,17,22,25,29,33,36,41,43,48,49,50,56,57,58,59,60,61,62,63]
    | 2 => [2,10,18,23,26,30,34,37,40,42,44,49,50,51,56,57,58,59,60,61,62,63]
    | 3 => [3,11,19,27,31,32,35,38,41,43,45,50,51,52,56,57,58,59,60,61,62,63]
    | 4 => [4,12,20,24,28,33,36,39,42,44,46,51,52,53,56,57,58,59,60,61,62,63]
    | 5 => [5,13,16,21,25,29,34,37,43,45,47,52,53,54,56,57,58,59,60,61,62,63]
    | 6 => [6,8,14,17,22,26,30,35,38,44,46,53,54,55,56,57,58,59,60,61,62,63]
    | 7 => [0,7,9,15,18,23,27,31,36,39,45,47,54,55,56,57,58,59,60,61,62,63] | _ => []
  | _ => []

private def all8 (f : Nat → Bool) (b : Nat) : Bool :=
  f b && f (b + 1) && f (b + 2) && f (b + 3) &&
    f (b + 4) && f (b + 5) && f (b + 6) && f (b + 7)

private def all64 (f : Nat → Bool) : Bool :=
  all8 f 0 && all8 f 8 && all8 f 16 && all8 f 24 &&
    all8 f 32 && all8 f 40 && all8 f 48 && all8 f 56

private def tree8 {α : Type} (op : α → α → α) (f : Nat → α) (b : Nat) : α :=
  op (op (op (f b) (f (b + 1))) (op (f (b + 2)) (f (b + 3))))
     (op (op (f (b + 4)) (f (b + 5))) (op (f (b + 6)) (f (b + 7))))

private def tree64 {α : Type} (op : α → α → α) (f : Nat → α) : α :=
  op (op (op (tree8 op f 0) (tree8 op f 8)) (op (tree8 op f 16) (tree8 op f 24)))
     (op (op (tree8 op f 32) (tree8 op f 40)) (op (tree8 op f 48) (tree8 op f 56)))

private def firstOpt8 (a b : Nat) : Nat := if a < 64 then a else b

private def firstBit8 (rem : Nat) : Nat :=
  tree64 firstOpt8 (fun u ↦ if rem.testBit u then u else 64)

private def availCount8 (forb u : Nat) : Nat :=
  if forb == 0 then (atkList8 u).length
  else (atkList8 u).countP (fun q ↦ !forb.testBit q)

private def betterCand8 (a b : Nat × Nat) : Nat × Nat :=
  if b.2 < a.2 then b else a

private def pickPivot8 (rem forb : Nat) : Nat :=
  (tree64 betterCand8
    (fun u ↦ if rem.testBit u then (u, availCount8 forb u) else (0, 100))).1

private def checkCands8 (step : Nat → Nat → Bool) (rem forb : Nat) : List Nat → Bool
  | [] => true
  | q :: qs =>
      step (rem &&& clearMask8 q) forb &&
        checkCands8 step rem (forb ||| (1 <<< q)) qs

private def noDom1 (rem forb : Nat) : Bool :=
  if rem == 0 then false
  else
    let u := firstBit8 rem
    (atkList8 u).all (fun q ↦ (rem &&& clearMask8 q != 0) || (forb != 0 && forb.testBit q))

private def noDomStep (step : Nat → Nat → Bool) (rem forb : Nat) : Bool :=
  if rem == 0 then false
  else
    let u := pickPivot8 rem forb
    let cands := if forb == 0 then atkList8 u else (atkList8 u).filter (fun q ↦ !forb.testBit q)
    checkCands8 step rem forb cands

private def octantCands8 : List Nat := [0, 1, 2, 3, 9, 18, 27]

private lemma all8_spec {f : Nat → Bool} {b : Nat} (h : all8 f b = true) :
    ∀ k < 8, f (b + k) = true := by
  intro k hk
  simp only [all8, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma all64_spec {f : Nat → Bool} (h : all64 f = true) :
    ∀ u < 64, f u = true := by
  intro u hu
  simp only [all64, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h8⟩, h16⟩, h24⟩, h32⟩, h40⟩, h48⟩, h56⟩
  have hk : u % 8 < 8 := by omega
  rcases (by omega : u / 8 = 0 ∨ u / 8 = 1 ∨ u / 8 = 2 ∨ u / 8 = 3 ∨
      u / 8 = 4 ∨ u / 8 = 5 ∨ u / 8 = 6 ∨ u / 8 = 7) with
    hd | hd | hd | hd | hd | hd | hd | hd <;>
    (rw [show u = (u / 8) * 8 + u % 8 by omega]; rw [hd])
  · exact all8_spec h0 _ hk
  · exact all8_spec h8 _ hk
  · exact all8_spec h16 _ hk
  · exact all8_spec h24 _ hk
  · exact all8_spec h32 _ hk
  · exact all8_spec h40 _ hk
  · exact all8_spec h48 _ hk
  · exact all8_spec h56 _ hk

private theorem testBit_clearMask8_bool :
    all64 (fun q ↦ all64 (fun u ↦ (clearMask8 q).testBit u == !queenAtk8 q u)) = true := by
  decide

private lemma testBit_clearMask8 {q u : Nat} (hq : q < 64) (hu : u < 64) :
    (clearMask8 q).testBit u = !queenAtk8 q u :=
  beq_iff_eq.mp (all64_spec (all64_spec testBit_clearMask8_bool q hq) u hu)

private theorem clearMask8_le_bool :
    all64 (fun q ↦ decide (clearMask8 q ≤ fullMask8)) = true := by decide

private lemma clearMask8_le {q : Nat} (hq : q < 64) : clearMask8 q ≤ fullMask8 :=
  of_decide_eq_true (all64_spec clearMask8_le_bool q hq)

private theorem lt_of_mem_atkList8 :
    ∀ u < 64, ∀ q ∈ atkList8 u, q < 64 := by decide

private theorem length_atkList8_le :
    ∀ u < 64, (atkList8 u).length ≤ 28 := by decide

private theorem mem_atkList8_iff :
    ∀ u < 64, ∀ q < 64, q ∈ atkList8 u ↔ queenAtk8 q u = true := by decide

private lemma noDomStep_zero_eq (step : Nat → Nat → Bool) (rem : Nat)
    (hne : (rem == 0) = false) :
    noDomStep step rem 0 = checkCands8 step rem 0 (atkList8 (pickPivot8 rem 0)) := by
  have hne' : rem ≠ 0 := by simpa using hne
  simp [noDomStep, hne']

private lemma checkCands8_cons {step : Nat → Nat → Bool} {rem forb q : Nat} {qs : List Nat}
    (h1 : step (rem &&& clearMask8 q) forb = true)
    (h2 : checkCands8 step rem (forb ||| (1 <<< q)) qs = true) :
    checkCands8 step rem forb (q :: qs) = true := by
  simp [checkCands8, h1, h2]

private theorem noDom3_0 : noDomStep (noDomStep noDom1) (fullMask8 &&& clearMask8 0) 0 = true := by
  rw [noDomStep_zero_eq _ _ (by decide),
    show pickPivot8 (fullMask8 &&& clearMask8 0) 0 = 15 by decide,
    show atkList8 15 =
      [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 29, 31, 36, 39, 43, 47, 50, 55, 57, 63] by
      decide]
  repeat' refine checkCands8_cons (by decide) ?_
  rfl

private theorem noDom3_1 : noDomStep (noDomStep noDom1) (fullMask8 &&& clearMask8 1) 0 = true := by
  rw [noDomStep_zero_eq _ _ (by decide),
    show pickPivot8 (fullMask8 &&& clearMask8 1) 0 = 15 by decide,
    show atkList8 15 =
      [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 29, 31, 36, 39, 43, 47, 50, 55, 57, 63] by
      decide]
  repeat' refine checkCands8_cons (by decide) ?_
  rfl

private theorem noDom3_2 : noDomStep (noDomStep noDom1) (fullMask8 &&& clearMask8 2) 0 = true := by
  rw [noDomStep_zero_eq _ _ (by decide),
    show pickPivot8 (fullMask8 &&& clearMask8 2) 0 = 8 by decide,
    show atkList8 8 =
      [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 26, 32, 35, 40, 44, 48, 53, 56, 62] by
      decide]
  repeat' refine checkCands8_cons (by decide) ?_
  rfl

private theorem noDom3_3 : noDomStep (noDomStep noDom1) (fullMask8 &&& clearMask8 3) 0 = true := by
  rw [noDomStep_zero_eq _ _ (by decide),
    show pickPivot8 (fullMask8 &&& clearMask8 3) 0 = 8 by decide,
    show atkList8 8 =
      [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 26, 32, 35, 40, 44, 48, 53, 56, 62] by
      decide]
  repeat' refine checkCands8_cons (by decide) ?_
  rfl

private theorem noDom3_9 : noDomStep (noDomStep noDom1) (fullMask8 &&& clearMask8 9) 0 = true := by
  rw [noDomStep_zero_eq _ _ (by decide),
    show pickPivot8 (fullMask8 &&& clearMask8 9) 0 = 3 by decide,
    show atkList8 3 =
      [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 17, 19, 21, 24, 27, 30, 35, 39, 43, 51, 59] by
      decide]
  repeat' refine checkCands8_cons (by decide) ?_
  rfl

private theorem noDom3_18 :
    noDomStep (noDomStep noDom1) (fullMask8 &&& clearMask8 18) 0 = true := by decide
private theorem noDom3_27 :
    noDomStep (noDomStep noDom1) (fullMask8 &&& clearMask8 27) 0 = true := by decide

private def sqToIdx8 (v : Fin 8 × Fin 8) : Nat := v.1.1 * 8 + v.2.1

private lemma sqToIdx8_lt (v : Fin 8 × Fin 8) : sqToIdx8 v < 64 := by
  dsimp only [sqToIdx8]; omega

private def idxToSq8 (u : Nat) (hu : u < 64) : Fin 8 × Fin 8 :=
  (⟨u / 8, by omega⟩, ⟨u % 8, by omega⟩)

private lemma sqToIdx8_idxToSq8 (u : Nat) (hu : u < 64) :
    sqToIdx8 (idxToSq8 u hu) = u := by
  simp only [sqToIdx8, idxToSq8]; omega

private lemma queenAtk8_sqToIdx8 (v w : Fin 8 × Fin 8) :
    queenAtk8 (sqToIdx8 v) (sqToIdx8 w) = true ↔ v = w ∨ (queenGraphFin 8).Adj v w := by
  by_cases hvw : v = w
  · subst hvw
    simp only [queenAtk8, beq_self_eq_true, Bool.true_or, Or.inl]
  · rcases v with ⟨⟨r1, hr1⟩, ⟨c1, hc1⟩⟩
    rcases w with ⟨⟨r2, hr2⟩, ⟨c2, hc2⟩⟩
    have hneZ : ((r1 : ℤ), (c1 : ℤ)) ≠ ((r2 : ℤ), (c2 : ℤ)) := by
      intro heq
      apply hvw
      have hr : r1 = r2 := by have h1 := congrArg Prod.fst heq; dsimp at h1; omega
      have hc : c1 = c2 := by have h2 := congrArg Prod.snd heq; dsimp at h2; omega
      subst hr hc; rfl
    have hv : sqToIdx8 (⟨r1, hr1⟩, ⟨c1, hc1⟩) = r1 * 8 + c1 := rfl
    have hw : sqToIdx8 (⟨r2, hr2⟩, ⟨c2, hc2⟩) = r2 * 8 + c2 := rfl
    have hdiv1 : (r1 * 8 + c1) / 8 = r1 := by omega
    have hmod1 : (r1 * 8 + c1) % 8 = c1 := by omega
    have hdiv2 : (r2 * 8 + c2) / 8 = r2 := by omega
    have hmod2 : (r2 * 8 + c2) % 8 = c2 := by omega
    rw [hv, hw]
    dsimp only [queenAtk8]
    rw [hdiv1, hmod1, hdiv2, hmod2, queenGraphFin_adj, queenAdj_iff_sub_or_add]
    simp only [hvw, false_or, Bool.or_eq_true, beq_iff_eq]
    dsimp
    refine ⟨fun h ↦ ⟨hneZ, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
    · rcases h with ((h | h) | h) | h <;> omega
    · rcases h with h | h | h | h <;> omega

private lemma isDominatingSet_image_of_invol {φ : Fin 8 × Fin 8 → Fin 8 × Fin 8}
    (hinv : ∀ u, φ (φ u) = u)
    (hadj : ∀ u v, (queenGraphFin 8).Adj u v → (queenGraphFin 8).Adj (φ u) (φ v))
    {S : Finset (Fin 8 × Fin 8)}
    (hS : (queenGraphFin 8).IsDominatingSet (S : Set (Fin 8 × Fin 8))) :
    (queenGraphFin 8).IsDominatingSet ((S.image φ : Finset (Fin 8 × Fin 8)) :
      Set (Fin 8 × Fin 8)) := by
  rw [SimpleGraph.isDominatingSet_iff] at hS ⊢
  intro v hv
  by_cases hfv : φ v ∈ S
  · exact absurd (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨φ v, hfv, hinv v⟩)) hv
  · obtain ⟨w, hwS, hvw⟩ := hS (φ v) hfv
    refine ⟨φ w, Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hwS), ?_⟩
    simpa only [hinv v] using hadj (φ v) w hvw

private def swapSq (u : Fin 8 × Fin 8) : Fin 8 × Fin 8 := (u.2, u.1)

private lemma swapSq_adj {u v : Fin 8 × Fin 8} (h : (queenGraphFin 8).Adj u v) :
    (queenGraphFin 8).Adj (swapSq u) (swapSq v) := by
  rw [queenGraphFin_adj, queenAdj_iff_sub_or_add] at h ⊢
  rcases h with ⟨hne, h | h | h | h⟩ <;>
    refine ⟨fun heq ↦ hne (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)), ?_⟩
  · exact Or.inr (Or.inl (by dsimp [swapSq] at h ⊢; omega))
  · exact Or.inl (by dsimp [swapSq] at h ⊢; omega)
  · exact Or.inr (Or.inr (Or.inl (by dsimp [swapSq] at h ⊢; omega)))
  · exact Or.inr (Or.inr (Or.inr (by dsimp [swapSq] at h ⊢; omega)))

private def flipColSq (u : Fin 8 × Fin 8) : Fin 8 × Fin 8 := (u.1, ⟨7 - u.2.1, by omega⟩)

private lemma flipColSq_invol (u : Fin 8 × Fin 8) : flipColSq (flipColSq u) = u := by
  rcases u with ⟨r, ⟨c, hc⟩⟩
  ext
  · rfl
  · dsimp [flipColSq]; omega

private lemma flipColSq_adj {u v : Fin 8 × Fin 8} (h : (queenGraphFin 8).Adj u v) :
    (queenGraphFin 8).Adj (flipColSq u) (flipColSq v) := by
  rcases u with ⟨⟨r1, hr1⟩, ⟨c1, hc1⟩⟩
  rcases v with ⟨⟨r2, hr2⟩, ⟨c2, hc2⟩⟩
  rw [queenGraphFin_adj, queenAdj_iff_sub_or_add] at h ⊢
  obtain ⟨hne, hline⟩ := h
  refine ⟨fun heq ↦ hne ?_, ?_⟩
  · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    dsimp [flipColSq] at h1 h2
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · rcases hline with h | h | h | h
    · exact Or.inl (by dsimp [flipColSq] at h ⊢; omega)
    · exact Or.inr (Or.inl (by dsimp [flipColSq] at h ⊢; omega))
    · exact Or.inr (Or.inr (Or.inr (by dsimp [flipColSq] at h ⊢; omega)))
    · exact Or.inr (Or.inr (Or.inl (by dsimp [flipColSq] at h ⊢; omega)))

private def rot180Sq (u : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  (⟨7 - u.1.1, by omega⟩, ⟨7 - u.2.1, by omega⟩)

private lemma rot180Sq_invol (u : Fin 8 × Fin 8) : rot180Sq (rot180Sq u) = u := by
  rcases u with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩; ext <;> dsimp [rot180Sq] <;> omega

private lemma rot180Sq_adj {u v : Fin 8 × Fin 8} (h : (queenGraphFin 8).Adj u v) :
    (queenGraphFin 8).Adj (rot180Sq u) (rot180Sq v) := by
  rcases u with ⟨⟨r1, hr1⟩, ⟨c1, hc1⟩⟩
  rcases v with ⟨⟨r2, hr2⟩, ⟨c2, hc2⟩⟩
  rw [queenGraphFin_adj, queenAdj_iff_sub_or_add] at h ⊢
  obtain ⟨hne, hline⟩ := h
  refine ⟨fun heq ↦ hne ?_, ?_⟩
  · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    dsimp [rot180Sq] at h1 h2
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · rcases hline with h | h | h | h
    · exact Or.inl (by dsimp [rot180Sq] at h ⊢; omega)
    · exact Or.inr (Or.inl (by dsimp [rot180Sq] at h ⊢; omega))
    · exact Or.inr (Or.inr (Or.inl (by dsimp [rot180Sq] at h ⊢; omega)))
    · exact Or.inr (Or.inr (Or.inr (by dsimp [rot180Sq] at h ⊢; omega)))

private lemma exists_octantCand_of_isDominatingSet {S : Finset (Fin 8 × Fin 8)}
    (hS : (queenGraphFin 8).IsDominatingSet (S : Set (Fin 8 × Fin 8))) :
    ∃ S' : Finset (Fin 8 × Fin 8),
      (queenGraphFin 8).IsDominatingSet (S' : Set (Fin 8 × Fin 8)) ∧
      S'.card ≤ S.card ∧
      ∃ q ∈ octantCands8, q ∈ S'.image sqToIdx8 := by
  have hdom0 : ∃ w ∈ S, (0, 0) = w ∨ (queenGraphFin 8).Adj (0, 0) w := by
    by_cases h0 : ((0, 0) : Fin 8 × Fin 8) ∈ S
    · exact ⟨(0, 0), h0, Or.inl rfl⟩
    · rw [SimpleGraph.isDominatingSet_iff] at hS
      obtain ⟨w, hw, hadj⟩ := hS (0, 0) h0
      exact ⟨w, hw, Or.inr hadj⟩
  obtain ⟨w, hwS, hw0⟩ := hdom0
  rcases w with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  have hatk : r = 0 ∨ c = 0 ∨ r = c := by
    rw [← queenAtk8_sqToIdx8] at hw0
    have h0idx : sqToIdx8 (0, 0) = 0 := rfl
    have hwidx : sqToIdx8 (⟨r, hr⟩, ⟨c, hc⟩) = r * 8 + c := rfl
    have hdiv : (r * 8 + c) / 8 = r := by omega
    have hmod : (r * 8 + c) % 8 = c := by omega
    rw [h0idx, hwidx] at hw0
    dsimp only [queenAtk8] at hw0
    rw [hdiv, hmod] at hw0
    simp only [Nat.zero_div, Nat.zero_mod, zero_add, add_zero, Bool.or_eq_true, beq_iff_eq] at hw0
    rcases hw0 with ((h | h) | h) | h <;> omega
  have hmem_oct : ∀ r' ∈ List.range 8, ∀ c' ∈ List.range 8,
      ((r' = 0 ∧ c' < 4) ∨ (r' = c' ∧ r' < 4)) → r' * 8 + c' ∈ octantCands8 := by decide
  rcases hatk with rfl | rfl | rfl
  · by_cases hc4 : c < 4
    · exact ⟨S, hS, le_rfl, sqToIdx8 (⟨0, hr⟩, ⟨c, hc⟩),
        hmem_oct 0 (List.mem_range.mpr hr) c (List.mem_range.mpr hc) (Or.inl ⟨rfl, hc4⟩),
        Finset.mem_image_of_mem sqToIdx8 hwS⟩
    · refine ⟨S.image flipColSq,
        isDominatingSet_image_of_invol flipColSq_invol (fun _ _ ↦ flipColSq_adj) hS,
        Finset.card_image_le, sqToIdx8 (flipColSq (⟨0, hr⟩, ⟨c, hc⟩)),
        hmem_oct 0 (List.mem_range.mpr hr) (7 - c) (List.mem_range.mpr (by omega))
          (Or.inl ⟨rfl, by omega⟩),
        Finset.mem_image_of_mem sqToIdx8 (Finset.mem_image_of_mem flipColSq hwS)⟩
  · have hS1 := isDominatingSet_image_of_invol (φ := swapSq) (fun _ ↦ rfl)
      (fun _ _ ↦ swapSq_adj) hS
    have hw1 : swapSq (⟨r, hr⟩, ⟨0, hc⟩) ∈ S.image swapSq :=
      Finset.mem_image_of_mem swapSq hwS
    by_cases hr4 : r < 4
    · exact ⟨S.image swapSq, hS1, Finset.card_image_le,
        sqToIdx8 (swapSq (⟨r, hr⟩, ⟨0, hc⟩)),
        hmem_oct 0 (List.mem_range.mpr hc) r (List.mem_range.mpr hr) (Or.inl ⟨rfl, hr4⟩),
        Finset.mem_image_of_mem sqToIdx8 hw1⟩
    · refine ⟨(S.image swapSq).image flipColSq,
        isDominatingSet_image_of_invol flipColSq_invol (fun _ _ ↦ flipColSq_adj) hS1,
        Finset.card_image_le.trans Finset.card_image_le,
        sqToIdx8 (flipColSq (swapSq (⟨r, hr⟩, ⟨0, hc⟩))),
        hmem_oct 0 (List.mem_range.mpr hc) (7 - r) (List.mem_range.mpr (by omega))
          (Or.inl ⟨rfl, by omega⟩),
        Finset.mem_image_of_mem sqToIdx8 (Finset.mem_image_of_mem flipColSq hw1)⟩
  · by_cases hr4 : r < 4
    · exact ⟨S, hS, le_rfl, sqToIdx8 (⟨r, hr⟩, ⟨r, hc⟩),
        hmem_oct r (List.mem_range.mpr hr) r (List.mem_range.mpr hc) (Or.inr ⟨rfl, hr4⟩),
        Finset.mem_image_of_mem sqToIdx8 hwS⟩
    · refine ⟨S.image rot180Sq,
        isDominatingSet_image_of_invol rot180Sq_invol (fun _ _ ↦ rot180Sq_adj) hS,
        Finset.card_image_le, sqToIdx8 (rot180Sq (⟨r, hr⟩, ⟨r, hc⟩)),
        hmem_oct (7 - r) (List.mem_range.mpr (by omega)) (7 - r)
          (List.mem_range.mpr (by omega)) (Or.inr ⟨rfl, by omega⟩),
        Finset.mem_image_of_mem sqToIdx8 (Finset.mem_image_of_mem rot180Sq hwS)⟩

private def Covers8 (T : Finset Nat) (rem forb : Nat) : Prop :=
  ∀ u < 64, rem.testBit u = true →
    ∃ q ∈ T, q < 64 ∧ forb.testBit q = false ∧ queenAtk8 q u = true

private lemma covers8_init {S : Finset (Fin 8 × Fin 8)}
    (hS : (queenGraphFin 8).IsDominatingSet (S : Set (Fin 8 × Fin 8))) :
    Covers8 (S.image sqToIdx8) fullMask8 0 := by
  intro u hu _
  let v := idxToSq8 u hu
  have hdom : ∃ w ∈ S, v = w ∨ (queenGraphFin 8).Adj v w := by
    by_cases hv : v ∈ S
    · exact ⟨v, hv, Or.inl rfl⟩
    · rw [SimpleGraph.isDominatingSet_iff] at hS
      obtain ⟨w, hw, hadj⟩ := hS v hv
      exact ⟨w, hw, Or.inr hadj⟩
  obtain ⟨w, hwS, hvw⟩ := hdom
  have hatk : queenAtk8 (sqToIdx8 w) u = true := by
    rw [← sqToIdx8_idxToSq8 u hu]
    exact (queenAtk8_sqToIdx8 w v).mpr (hvw.imp Eq.symm (fun hadj ↦ hadj.symm))
  exact ⟨sqToIdx8 w, Finset.mem_image_of_mem sqToIdx8 hwS, sqToIdx8_lt w,
    Nat.zero_testBit _, hatk⟩

private lemma covers8_erase {T : Finset Nat} {rem forb q : Nat}
    (hCov : Covers8 T rem forb) (hq : q < 64) :
    Covers8 (T.erase q) (rem &&& clearMask8 q) forb := by
  intro u hu hbit
  rw [Nat.testBit_and, testBit_clearMask8 hq hu, Bool.and_eq_true, Bool.not_eq_true'] at hbit
  obtain ⟨q', hq'T, hq'64, hforb, hatk⟩ := hCov u hu hbit.1
  have hq'ne : q' ≠ q := by
    rintro rfl
    simp [hatk] at hbit
  exact ⟨q', Finset.mem_erase.mpr ⟨hq'ne, hq'T⟩, hq'64, hforb, hatk⟩

private lemma covers8_forbid {T : Finset Nat} {rem forb q : Nat}
    (hCov : Covers8 T rem forb) (hqT : q ∉ T) :
    Covers8 T rem (forb ||| (1 <<< q)) := by
  intro u hu hbit
  obtain ⟨q', hq'T, hq'64, hforb, hatk⟩ := hCov u hu hbit
  have hq'ne : q ≠ q' := fun heq ↦ hqT (heq ▸ hq'T)
  have hshift : (1 <<< q).testBit q' = false := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    exact decide_eq_false hq'ne
  exact ⟨q', hq'T, hq'64, by rw [Nat.testBit_or, hforb, hshift]; rfl, hatk⟩

private lemma exists_testBit_of_ne_zero {rem : Nat} (hle : rem ≤ fullMask8) (hne : rem ≠ 0) :
    ∃ u < 64, rem.testBit u = true := by
  by_contra! hall
  have h64 : fullMask8 < 2 ^ 64 := by decide
  have hrem64 : rem < 2 ^ 64 := lt_of_le_of_lt hle h64
  have hzero : ∀ u : Nat, rem.testBit u = (0 : Nat).testBit u := fun u ↦ by
    rw [Nat.zero_testBit]
    by_cases hu : u < 64
    · exact Bool.eq_false_iff.mpr (hall u hu)
    · have hpow : 2 ^ 64 ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hrem64 hpow)
  exact hne (Nat.eq_of_testBit_eq hzero)

private lemma tree8_inv {α : Type} {op : α → α → α} {f : Nat → α} (P : α → Prop)
    (hop : ∀ x y, P x → P y → P (op x y)) {b : Nat} (hb : b + 8 ≤ 64)
    (hf : ∀ u, u < 64 → P (f u)) : P (tree8 op f b) := by
  dsimp only [tree8]
  exact hop _ _
    (hop _ _ (hop _ _ (hf b (by omega)) (hf (b + 1) (by omega)))
      (hop _ _ (hf (b + 2) (by omega)) (hf (b + 3) (by omega))))
    (hop _ _ (hop _ _ (hf (b + 4) (by omega)) (hf (b + 5) (by omega)))
      (hop _ _ (hf (b + 6) (by omega)) (hf (b + 7) (by omega))))

private lemma tree64_inv {α : Type} {op : α → α → α} {f : Nat → α} (P : α → Prop)
    (hop : ∀ x y, P x → P y → P (op x y)) (hf : ∀ u, u < 64 → P (f u)) :
    P (tree64 op f) := by
  dsimp only [tree64]
  exact hop _ _
    (hop _ _ (hop _ _ (tree8_inv P hop (by omega) hf) (tree8_inv P hop (by omega) hf))
      (hop _ _ (tree8_inv P hop (by omega) hf) (tree8_inv P hop (by omega) hf)))
    (hop _ _ (hop _ _ (tree8_inv P hop (by omega) hf) (tree8_inv P hop (by omega) hf))
      (hop _ _ (tree8_inv P hop (by omega) hf) (tree8_inv P hop (by omega) hf)))

private lemma tree8_hit {α : Type} {op : α → α → α} {f : Nat → α} (Q : α → Prop)
    (hopl : ∀ x y, Q x → Q (op x y)) (hopr : ∀ x y, Q y → Q (op x y))
    {u₀ b : Nat} (hmem : b ≤ u₀ ∧ u₀ < b + 8) (hq : Q (f u₀)) : Q (tree8 op f b) := by
  dsimp only [tree8]
  rcases (by omega : u₀ = b ∨ u₀ = b + 1 ∨ u₀ = b + 2 ∨ u₀ = b + 3 ∨
      u₀ = b + 4 ∨ u₀ = b + 5 ∨ u₀ = b + 6 ∨ u₀ = b + 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hopl _ _ (hopl _ _ (hopl _ _ hq))
  · exact hopl _ _ (hopl _ _ (hopr _ _ hq))
  · exact hopl _ _ (hopr _ _ (hopl _ _ hq))
  · exact hopl _ _ (hopr _ _ (hopr _ _ hq))
  · exact hopr _ _ (hopl _ _ (hopl _ _ hq))
  · exact hopr _ _ (hopl _ _ (hopr _ _ hq))
  · exact hopr _ _ (hopr _ _ (hopl _ _ hq))
  · exact hopr _ _ (hopr _ _ (hopr _ _ hq))

private lemma tree64_hit {α : Type} {op : α → α → α} {f : Nat → α} (Q : α → Prop)
    (hopl : ∀ x y, Q x → Q (op x y)) (hopr : ∀ x y, Q y → Q (op x y))
    {u₀ : Nat} (hu₀ : u₀ < 64) (hq : Q (f u₀)) : Q (tree64 op f) := by
  dsimp only [tree64]
  rcases (by omega : u₀ < 8 ∨ (8 ≤ u₀ ∧ u₀ < 16) ∨ (16 ≤ u₀ ∧ u₀ < 24) ∨
      (24 ≤ u₀ ∧ u₀ < 32) ∨ (32 ≤ u₀ ∧ u₀ < 40) ∨ (40 ≤ u₀ ∧ u₀ < 48) ∨
      (48 ≤ u₀ ∧ u₀ < 56) ∨ (56 ≤ u₀ ∧ u₀ < 64)) with
    h | h | h | h | h | h | h | h
  · exact hopl _ _ (hopl _ _ (hopl _ _ (tree8_hit Q hopl hopr ⟨by omega, h⟩ hq)))
  · exact hopl _ _ (hopl _ _ (hopr _ _ (tree8_hit Q hopl hopr h hq)))
  · exact hopl _ _ (hopr _ _ (hopl _ _ (tree8_hit Q hopl hopr h hq)))
  · exact hopl _ _ (hopr _ _ (hopr _ _ (tree8_hit Q hopl hopr h hq)))
  · exact hopr _ _ (hopl _ _ (hopl _ _ (tree8_hit Q hopl hopr h hq)))
  · exact hopr _ _ (hopl _ _ (hopr _ _ (tree8_hit Q hopl hopr h hq)))
  · exact hopr _ _ (hopr _ _ (hopl _ _ (tree8_hit Q hopl hopr h hq)))
  · exact hopr _ _ (hopr _ _ (hopr _ _ (tree8_hit Q hopl hopr h hq)))

private lemma firstBit8_spec {rem : Nat} (hle : rem ≤ fullMask8) (hne : rem ≠ 0) :
    firstBit8 rem < 64 ∧ rem.testBit (firstBit8 rem) = true := by
  obtain ⟨u₀, hu₀, hbit₀⟩ := exists_testBit_of_ne_zero hle hne
  let f : Nat → Nat := fun u ↦ if rem.testBit u then u else 64
  have hP : ∀ u, u < 64 → f u ≤ 64 ∧ (f u < 64 → rem.testBit (f u) = true) := fun u hu ↦ by
    dsimp only [f]
    split_ifs with hbit
    · exact ⟨hu.le, fun _ ↦ hbit⟩
    · exact ⟨le_rfl, fun h ↦ absurd h (by omega)⟩
  have hPop : ∀ x y, (x ≤ 64 ∧ (x < 64 → rem.testBit x = true)) →
      (y ≤ 64 ∧ (y < 64 → rem.testBit y = true)) →
      firstOpt8 x y ≤ 64 ∧ (firstOpt8 x y < 64 → rem.testBit (firstOpt8 x y) = true) := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    dsimp only [firstOpt8]
    split_ifs
    · exact ⟨hx1, hx2⟩
    · exact ⟨hy1, hy2⟩
  have hQ_l : ∀ x y, x < 64 → firstOpt8 x y < 64 := fun x y hx ↦ by
    dsimp only [firstOpt8]; simp [hx]
  have hQ_r : ∀ x y, y < 64 → firstOpt8 x y < 64 := fun x y hy ↦ by
    dsimp only [firstOpt8]; split_ifs with hx <;> assumption
  have h1 := tree64_inv (op := firstOpt8) (f := f)
    (fun b ↦ b ≤ 64 ∧ (b < 64 → rem.testBit b = true)) hPop hP
  have h2 := tree64_hit (op := firstOpt8) (f := f) (fun b ↦ b < 64) hQ_l hQ_r hu₀
    (by dsimp only [f]; simp [hbit₀, hu₀])
  exact ⟨h2, h1.2 h2⟩

private lemma availCount8_lt {forb u : Nat} (hu : u < 64) : availCount8 forb u < 100 := by
  dsimp only [availCount8]
  have h2 : (atkList8 u).length ≤ 28 := length_atkList8_le u hu
  split_ifs
  · omega
  · have h1 : (atkList8 u).countP (fun q ↦ !forb.testBit q) ≤ (atkList8 u).length :=
      List.countP_le_length
    omega

private lemma pickPivot8_spec {rem forb : Nat} (hle : rem ≤ fullMask8) (hne : rem ≠ 0) :
    pickPivot8 rem forb < 64 ∧ rem.testBit (pickPivot8 rem forb) = true := by
  obtain ⟨u₀, hu₀, hbit₀⟩ := exists_testBit_of_ne_zero hle hne
  let f : Nat → Nat × Nat := fun u ↦ if rem.testBit u then (u, availCount8 forb u) else (0, 100)
  let P : Nat × Nat → Prop := fun acc ↦ acc.1 < 64 ∧ (acc.2 < 100 → rem.testBit acc.1 = true)
  have hP : ∀ u, u < 64 → P (f u) := fun u hu ↦ by
    dsimp only [f, P]
    split_ifs with hb
    · exact ⟨hu, fun _ ↦ hb⟩
    · exact ⟨by decide, fun h ↦ absurd h (by decide)⟩
  have hPop : ∀ x y, P x → P y → P (betterCand8 x y) := by
    rintro x y hx hy
    dsimp only [betterCand8]
    split_ifs <;> assumption
  have hQ_l : ∀ x y : Nat × Nat, x.2 < 100 → (betterCand8 x y).2 < 100 := fun x y hx ↦ by
    dsimp only [betterCand8]; split_ifs <;> omega
  have hQ_r : ∀ x y : Nat × Nat, y.2 < 100 → (betterCand8 x y).2 < 100 := fun x y hy ↦ by
    dsimp only [betterCand8]; split_ifs <;> omega
  have h1 := tree64_inv (op := betterCand8) (f := f) P hPop hP
  have h2 := tree64_hit (op := betterCand8) (f := f) (fun acc : Nat × Nat ↦ acc.2 < 100)
    hQ_l hQ_r hu₀ (by dsimp only [f]; simp [hbit₀, availCount8_lt hu₀])
  exact ⟨h1.1, h1.2 h2⟩

private lemma noDom1_sound (T : Finset Nat) (rem forb : Nat)
    (hrem : rem ≤ fullMask8) (_hcard : T.card ≤ 1) (hCov : Covers8 T rem forb)
    (hcheck : noDom1 rem forb = true) : False := by
  have hne : rem ≠ 0 := by
    intro h0; simp [noDom1, h0] at hcheck
  obtain ⟨hu, hbit⟩ := firstBit8_spec hrem hne
  have hall : (atkList8 (firstBit8 rem)).all
      (fun q ↦ (rem &&& clearMask8 q != 0) || (forb != 0 && forb.testBit q)) = true := by
    simpa [noDom1, hne] using hcheck
  obtain ⟨q, hqT, hq64, hforb, hatk⟩ := hCov (firstBit8 rem) hu hbit
  have hq_mem : q ∈ atkList8 (firstBit8 rem) :=
    (mem_atkList8_iff (firstBit8 rem) hu q hq64).mpr hatk
  have hq_prop := List.all_eq_true.mp hall q hq_mem
  have hcard0 : (T.erase q).card = 0 := by
    have := Finset.card_erase_add_one hqT
    omega
  have hCov0 : Covers8 ∅ (rem &&& clearMask8 q) forb := by
    rw [← Finset.card_eq_zero.mp hcard0]
    exact covers8_erase hCov hq64
  have hrem0 : rem &&& clearMask8 q = 0 := by
    by_contra hne0
    obtain ⟨u', hu', hbit'⟩ :=
      exists_testBit_of_ne_zero (Nat.and_le_right.trans (clearMask8_le hq64)) hne0
    obtain ⟨q', hq'mem, _⟩ := hCov0 u' hu' hbit'
    simp at hq'mem
  simp [hforb, hrem0] at hq_prop

private lemma checkCands8_sound {k : ℕ} {step : Nat → Nat → Bool}
    (hstep : ∀ (T : Finset Nat) (rem forb : Nat),
      rem ≤ fullMask8 → T.card ≤ k → Covers8 T rem forb → step rem forb = true → False)
    (T : Finset Nat) (rem forb : Nat) (_hrem : rem ≤ fullMask8) (hcard : T.card ≤ k + 1)
    (hCov : Covers8 T rem forb) (qs : List Nat) (hqs_lt : ∀ q ∈ qs, q < 64)
    (hex : ∃ q ∈ qs, q ∈ T ∧ forb.testBit q = false)
    (hcheck : checkCands8 step rem forb qs = true) : False := by
  induction qs generalizing forb with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hex
    simp at hmem
  | cons q qs ih =>
    simp only [checkCands8, Bool.and_eq_true] at hcheck
    have hq64 : q < 64 := hqs_lt q List.mem_cons_self
    by_cases hqT : q ∈ T
    · have hcard' : (T.erase q).card ≤ k := by
        have := Finset.card_erase_add_one hqT
        omega
      have hrem' : rem &&& clearMask8 q ≤ fullMask8 :=
        Nat.and_le_right.trans (clearMask8_le hq64)
      exact hstep (T.erase q) (rem &&& clearMask8 q) forb hrem' hcard'
        (covers8_erase hCov hq64) hcheck.1
    · obtain ⟨q', hq'mem, hq'T, hq'forb⟩ := hex
      have hq'qs : q' ∈ qs := (List.mem_cons.mp hq'mem).resolve_left fun heq ↦ hqT (heq ▸ hq'T)
      have hq'ne : q ≠ q' := fun heq ↦ hqT (heq ▸ hq'T)
      have hshift : (1 <<< q).testBit q' = false := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        exact decide_eq_false hq'ne
      have hforb' : (forb ||| (1 <<< q)).testBit q' = false := by
        rw [Nat.testBit_or, hq'forb, hshift]; rfl
      exact ih (forb ||| (1 <<< q)) (covers8_forbid hCov hqT)
        (fun x hx ↦ hqs_lt x (List.mem_cons_of_mem q hx))
        ⟨q', hq'qs, hq'T, hforb'⟩ hcheck.2

private lemma noDomStep_sound {k : ℕ} {step : Nat → Nat → Bool}
    (hstep : ∀ (T : Finset Nat) (rem forb : Nat),
      rem ≤ fullMask8 → T.card ≤ k → Covers8 T rem forb → step rem forb = true → False)
    (T : Finset Nat) (rem forb : Nat) (hrem : rem ≤ fullMask8) (hcard : T.card ≤ k + 1)
    (hCov : Covers8 T rem forb) (hcheck : noDomStep step rem forb = true) : False := by
  have hne : rem ≠ 0 := by
    intro h0; simp [noDomStep, h0] at hcheck
  obtain ⟨hu, hbit⟩ := pickPivot8_spec (forb := forb) hrem hne
  let u := pickPivot8 rem forb
  let cands := if forb == 0 then atkList8 u else (atkList8 u).filter (fun q ↦ !forb.testBit q)
  have hcheck' : checkCands8 step rem forb cands = true := by
    simpa [noDomStep, hne, u, cands] using hcheck
  obtain ⟨q, hqT, hq64, hforb, hatk⟩ := hCov u hu hbit
  have hq_atk : q ∈ atkList8 u := (mem_atkList8_iff u hu q hq64).mpr hatk
  have hq_mem : q ∈ cands := by
    dsimp only [cands]; split_ifs
    · exact hq_atk
    · exact List.mem_filter.mpr ⟨hq_atk, by simp [hforb]⟩
  have hcands_lt : ∀ x ∈ cands, x < 64 := by
    intro x hx; dsimp only [cands] at hx; split_ifs at hx
    · exact lt_of_mem_atkList8 u hu x hx
    · exact lt_of_mem_atkList8 u hu x (List.mem_filter.mp hx).1
  exact checkCands8_sound hstep T rem forb hrem hcard hCov cands hcands_lt
    ⟨q, hq_mem, hqT, hforb⟩ hcheck'

/-- Every dominating set $S$ of `queenGraphFin 8` has cardinality at least $5$. -/
theorem five_le_card_of_isDominatingSet_queenGraphFin_eight {S : Finset (Fin 8 × Fin 8)}
    (hS : (queenGraphFin 8).IsDominatingSet (S : Set (Fin 8 × Fin 8))) : 5 ≤ S.card := by
  by_contra! hlt
  have hle4 : S.card ≤ 4 := by omega
  obtain ⟨S', hS', hcard', q₁, hq₁_oct, hq₁_img⟩ := exists_octantCand_of_isDominatingSet hS
  let T := S'.image sqToIdx8
  have hq₁_T : q₁ ∈ T := hq₁_img
  have hT4 : T.card ≤ 4 := Finset.card_image_le.trans (hcard'.trans hle4)
  have hcard_erase := Finset.card_erase_add_one hq₁_T
  have hT3 : (T.erase q₁).card ≤ 3 := by omega
  have hCov0 : Covers8 T fullMask8 0 := covers8_init hS'
  have hstep3 := noDomStep_sound (noDomStep_sound noDom1_sound)
  simp only [octantCands8, List.mem_cons, List.not_mem_nil, or_false] at hq₁_oct
  rcases hq₁_oct with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hstep3 _ _ 0 (Nat.and_le_right.trans (clearMask8_le (by omega))) hT3
      (covers8_erase hCov0 (by omega)) noDom3_0
  · exact hstep3 _ _ 0 (Nat.and_le_right.trans (clearMask8_le (by omega))) hT3
      (covers8_erase hCov0 (by omega)) noDom3_1
  · exact hstep3 _ _ 0 (Nat.and_le_right.trans (clearMask8_le (by omega))) hT3
      (covers8_erase hCov0 (by omega)) noDom3_2
  · exact hstep3 _ _ 0 (Nat.and_le_right.trans (clearMask8_le (by omega))) hT3
      (covers8_erase hCov0 (by omega)) noDom3_3
  · exact hstep3 _ _ 0 (Nat.and_le_right.trans (clearMask8_le (by omega))) hT3
      (covers8_erase hCov0 (by omega)) noDom3_9
  · exact hstep3 _ _ 0 (Nat.and_le_right.trans (clearMask8_le (by omega))) hT3
      (covers8_erase hCov0 (by omega)) noDom3_18
  · exact hstep3 _ _ 0 (Nat.and_le_right.trans (clearMask8_le (by omega))) hT3
      (covers8_erase hCov0 (by omega)) noDom3_27

/-- Exact order-$8$ Queen domination number on `Fin 8 × Fin 8`:
$\gamma(\mathcal{Q}^{\mathrm{fin}}_8) = 5$. -/
theorem dominationNumber_queenGraphFin_eight : (queenGraphFin 8).dominationNumber = 5 := by
  refine le_antisymm dominationNumber_queenGraphFin_eight_le ?_
  obtain ⟨S, hdom, hcard⟩ := (queenGraphFin 8).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  exact five_le_card_of_isDominatingSet_queenGraphFin_eight hdom

/-- Exact order-$8$ Queen domination number on `squareBoard 8`:
$\gamma(\mathcal{Q}_8) = 5$. -/
theorem dominationNumber_queenGraph_squareBoard_eight :
    (queenGraph (squareBoard 8)).dominationNumber = 5 := by
  rw [(queenGraphFinIso 8).dominationNumber_eq]
  exact dominationNumber_queenGraphFin_eight

/-- For every board order $n \ge 2$, every cell $i$ of `squareBoard n` has at least one incoming
directed queen edge $j \to i$ in `queenGraph (squareBoard n)`. -/
theorem exists_inEdge_queenGraph_squareBoard {n : ℕ} (hn : 2 ≤ n) (i : squareBoard n) :
    ∃ j : squareBoard n, (queenGraph (squareBoard n)).Adj j i :=
  let ⟨j, hj⟩ := exists_adj_queenGraph_squareBoard hn i; ⟨j, hj.symm⟩

/-- Every cell of `squareBoard 8` has an incoming edge in `queenGraph (squareBoard 8)`. -/
theorem exists_inEdge_queenGraph_eight (i : squareBoard 8) :
    ∃ j : squareBoard 8, (queenGraph (squareBoard 8)).Adj j i :=
  exists_inEdge_queenGraph_squareBoard (by omega) i

/-- Every cell of `squareBoard 12` has an incoming edge in `queenGraph (squareBoard 12)`. -/
theorem exists_inEdge_queenGraph_twelve (i : squareBoard 12) :
    ∃ j : squareBoard 12, (queenGraph (squareBoard 12)).Adj j i :=
  exists_inEdge_queenGraph_squareBoard (by omega) i

/-- On `queenGraph (squareBoard 8)` with $0 < \eta$, both `domProjA` and `domProjB` are exact
metric projection selectors onto `domSetA` and `domSetB`. -/
theorem isMetricProj_domProjA_queenGraph_eight {η : ℝ} (hη : 0 < η) (k : ℕ) :
    VariationalAnalysis.IsMetricProj (domSetA (queenGraph (squareBoard 8)) η k)
      (domProjA (queenGraph (squareBoard 8)) exists_inEdge_queenGraph_eight η k) ∧
      VariationalAnalysis.IsMetricProj (domSetB (queenGraph (squareBoard 8)) η)
        (domProjB (queenGraph (squareBoard 8)) η) :=
  ⟨isMetricProj_domProjA _ exists_inEdge_queenGraph_eight hη k, isMetricProj_domProjB _ hη⟩

/-- On `queenGraph (squareBoard 12)` with $0 < \eta$, both `domProjA` and `domProjB` are exact
metric projection selectors onto `domSetA` and `domSetB`. -/
theorem isMetricProj_domProjA_queenGraph_twelve {η : ℝ} (hη : 0 < η) (k : ℕ) :
    VariationalAnalysis.IsMetricProj (domSetA (queenGraph (squareBoard 12)) η k)
      (domProjA (queenGraph (squareBoard 12)) exists_inEdge_queenGraph_twelve η k) ∧
      VariationalAnalysis.IsMetricProj (domSetB (queenGraph (squareBoard 12)) η)
        (domProjB (queenGraph (squareBoard 12)) η) :=
  ⟨isMetricProj_domProjA _ exists_inEdge_queenGraph_twelve hη k, isMetricProj_domProjB _ hη⟩

/-- **Order-$8$ queens' graph benchmark feasibility** ($|D| = 5$): for every $0 < \eta$,
`domSetA (queenGraph (squareBoard 8)) η 5 ∩ domSetB (queenGraph (squareBoard 8)) η` is nonempty. -/
theorem nonempty_domSetA_inter_domSetB_queenGraph_eight {η : ℝ} (hη : 0 < η) :
    (domSetA (queenGraph (squareBoard 8)) η 5 ∩
      domSetB (queenGraph (squareBoard 8)) η).Nonempty :=
  (nonempty_domSetA_inter_domSetB_iff (queenGraph (squareBoard 8)) hη 5).mpr
    dominationNumber_queenGraph_squareBoard_eight.le

/-- **Order-$8$ queens' graph minimality** ($|D| < 5$ infeasible): for every $0 < \eta$ and every
budget $k < 5$, the intersection of `domSetA (queenGraph (squareBoard 8)) η k` and
`domSetB (queenGraph (squareBoard 8)) η` is empty. -/
theorem domSetA_inter_domSetB_queenGraph_eight_eq_empty_of_lt {η : ℝ} (hη : 0 < η) {k : ℕ}
    (hk : k < 5) :
    domSetA (queenGraph (squareBoard 8)) η k ∩ domSetB (queenGraph (squareBoard 8)) η = ∅ := by
  rw [domSetA_inter_domSetB_eq_empty_iff (queenGraph (squareBoard 8)) hη k,
    dominationNumber_queenGraph_squareBoard_eight]
  exact hk

/-- On `queenGraph (squareBoard 8)` at budget $k = 5$ and $0 < \eta$, every fixed point $z$ of the
relaxed Douglas–Rachford operator ($\beta = 1 / 2$) extracts an exact minimum-size dominating set
`domOptVertSet` of cardinality $5$. -/
theorem card_eq_five_of_isFixedPt_queenGraph_eight {η : ℝ} (hη : 0 < η)
    {z : DomStateSpace (queenGraph (squareBoard 8))}
    (hfix : IsFixedPt (genDouglasRachford (1 / 2)
      (domProjA (queenGraph (squareBoard 8)) exists_inEdge_queenGraph_eight η 5)
      (domProjB (queenGraph (squareBoard 8)) η)) z) :
    let S := domOptVertSet (queenGraph (squareBoard 8)) exists_inEdge_queenGraph_eight η 5 z
    (queenGraph (squareBoard 8)).IsDominatingSet (S : Set (squareBoard 8)) ∧ S.card = 5 := by
  obtain ⟨hS_eq, hdom, hle⟩ :=
    isDominatingSet_of_isFixedPt_genDouglasRachford_half
      (queenGraph (squareBoard 8)) exists_inEdge_queenGraph_eight hη hfix
  rw [hS_eq] at hdom hle
  have hge : 5 ≤
      (domOptVertSet (queenGraph (squareBoard 8)) exists_inEdge_queenGraph_eight η 5 z).card := by
    nth_rw 1 [← dominationNumber_queenGraph_squareBoard_eight]
    exact (queenGraph (squareBoard 8)).dominationNumber_le_of_isDominatingSet hdom
  exact ⟨hdom, le_antisymm hle hge⟩

/-- **Order-$12$ queens' graph benchmark feasibility** ($|D| = 6$): for every $0 < \eta$,
`domSetA (queenGraph (squareBoard 12)) η 6 ∩ domSetB (queenGraph (squareBoard 12)) η` is
nonempty. -/
theorem nonempty_domSetA_inter_domSetB_queenGraph_twelve {η : ℝ} (hη : 0 < η) :
    (domSetA (queenGraph (squareBoard 12)) η 6 ∩
      domSetB (queenGraph (squareBoard 12)) η).Nonempty :=
  (nonempty_domSetA_inter_domSetB_iff (queenGraph (squareBoard 12)) hη 6).mpr
    dominationNumber_queenGraph_squareBoard_twelve.le

/-- **Order-$12$ queens' graph minimality** ($|D| < 6$ infeasible): for every $0 < \eta$ and every
budget $k < 6$, the intersection of `domSetA (queenGraph (squareBoard 12)) η k` and
`domSetB (queenGraph (squareBoard 12)) η` is empty. -/
theorem domSetA_inter_domSetB_queenGraph_twelve_eq_empty_of_lt {η : ℝ} (hη : 0 < η) {k : ℕ}
    (hk : k < 6) :
    domSetA (queenGraph (squareBoard 12)) η k ∩ domSetB (queenGraph (squareBoard 12)) η = ∅ := by
  rw [domSetA_inter_domSetB_eq_empty_iff (queenGraph (squareBoard 12)) hη k,
    dominationNumber_queenGraph_squareBoard_twelve]
  exact hk

/-- On `queenGraph (squareBoard 12)` at budget $k = 6$ and $0 < \eta$, every fixed point $z$ of the
relaxed Douglas–Rachford operator ($\beta = 1 / 2$) extracts an exact minimum-size dominating set
`domOptVertSet` of cardinality $6$. -/
theorem card_eq_six_of_isFixedPt_queenGraph_twelve {η : ℝ} (hη : 0 < η)
    {z : DomStateSpace (queenGraph (squareBoard 12))}
    (hfix : IsFixedPt (genDouglasRachford (1 / 2)
      (domProjA (queenGraph (squareBoard 12)) exists_inEdge_queenGraph_twelve η 6)
      (domProjB (queenGraph (squareBoard 12)) η)) z) :
    let S := domOptVertSet (queenGraph (squareBoard 12)) exists_inEdge_queenGraph_twelve η 6 z
    (queenGraph (squareBoard 12)).IsDominatingSet (S : Set (squareBoard 12)) ∧ S.card = 6 := by
  obtain ⟨hS_eq, hdom, hle⟩ :=
    isDominatingSet_of_isFixedPt_genDouglasRachford_half
      (queenGraph (squareBoard 12)) exists_inEdge_queenGraph_twelve hη hfix
  rw [hS_eq] at hdom hle
  have hge : 6 ≤
      (domOptVertSet (queenGraph (squareBoard 12)) exists_inEdge_queenGraph_twelve η 6 z).card := by
    nth_rw 1 [← dominationNumber_queenGraph_squareBoard_twelve]
    exact (queenGraph (squareBoard 12)).dominationNumber_le_of_isDominatingSet hdom
  exact ⟨hdom, le_antisymm hle hge⟩

end QueensBenchmarks

end Papers.arxiv_2106_05206

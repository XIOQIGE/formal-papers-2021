module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Cardinaels, Sem Borst, Johan S. H.
   van Leeuwaarden, "Power-of-two sampling in redundancy systems: the impact of assignment
   constraints", arXiv:2111.05777, https://arxiv.org/abs/2111.05777. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05777.LightTraffic

/-!
# Classical Power-of-$d$ Closed Forms and Full Pooling Stochastic Dominance

This module formalizes the classical uniform power-of-$d$ redundancy cancel-on-completion occupancy
and queue-length distributions, weighted-partition closed forms, and global stochastic dominance of
full pooling ($d = N$) over all stable weighted power-of-two policies (`arXiv:2111.05777v2`),
verified under standard Lean axioms.

## Main declarations

* `hyperCoveredServers`, `hyperCocServiceRate`, `hyperAlphaCoeff`, `hyperCocUnnormWeight`:
  central-queue covered server sets, state service rates, degree-$q$ occupancy coefficients, and
  unnormalized product-form weights on `ServerHyperedge N d`.
* `serverPairEquivHyperedgeTwo`, `hyperAlphaCoeff_uniformHyperPolicy_two`: canonical equivalence
  `ServerPair N ≃ ServerHyperedge N 2` and agreement of `hyperAlphaCoeff` with `alphaCoeff`.
* `mul_pow_hyperAlphaCoeff_uniformHyperPolicy`, `summable_hyperCocUnnormWeight_uniformHyperPolicy`,
  `hyperCocNormConst`, `hyperCocOccupancyPMF`, `hyperCocQueuePMF`, `hyperCocQueueMeasure`,
  `classicalBinomElemSymm`, `classicalBinomElemSymm_eq_sum_binary`,
  `hyperCocQueuePMF_uniformHyperPolicy_eq_sum_weightedPart`: complete homogeneous polynomial
  evaluation, summability, normalization product, binary-vector symmetric sums, and
  weighted-partition closed form for classical power-of-$d$ sampling.
* `hyperCocQueuePMF_fullPool_apply_toReal`, `hyperCocQueueMeasure_fullPool_Ici_toReal`,
  `alphaCoeff_div_le_server_count`, `le_cocTailProb_of_isCocStable`,
  `isStochasticallyDominated_fullPool_cocQueueMeasure`,
  `isStochasticallyDominated_fullPool_four_cocQueueMeasure`: geometric stationary law of full
  pooling ($d = N$) and global stochastic dominance over all stable power-of-two policies.

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Subsection 3.1 classical power-of-$d$ closed form (lines 265–279):
  `hyperCoveredServers`, `hyperCocServiceRate`, `hyperAlphaCoeff`, `hyperCocUnnormWeight`,
  `serverPairEquivHyperedgeTwo`, `hyperAlphaCoeff_uniformHyperPolicy_two`,
  `mul_pow_hyperAlphaCoeff_uniformHyperPolicy`,
  `summable_hyperCocUnnormWeight_uniformHyperPolicy`, `hyperCocNormConst`, `hyperCocOccupancyPMF`,
  `hyperCocQueuePMF`, `hyperCocQueueMeasure`,
  `hyperCocQueuePMF_uniformHyperPolicy_zero_toReal`, `classicalBinomElemSymm`,
  `classicalBinomElemSymm_eq_sum_binary`,
  `hyperCocQueuePMF_uniformHyperPolicy_eq_sum_weightedPart`.
* Subsection 3.1 fully pooled $d = N$ comparison (line 254):
  `hyperCocQueuePMF_fullPool_apply_toReal`, `hyperCocQueueMeasure_fullPool_Ici_toReal`,
  `alphaCoeff_div_le_server_count`, `le_cocTailProb_of_isCocStable`,
  `isStochasticallyDominated_fullPool_cocQueueMeasure`,
  `isStochasticallyDominated_fullPool_four_cocQueueMeasure`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2111_05777

/-! ### 1. Classical Power-of-$d$ Redundancy Occupancy Model and Partition Formula -/

section HyperedgeModel

/-- Busy servers $\bigcup_{j=1}^{|c|} c_j$ covered by central-queue hyperedge state `c`. -/
def hyperCoveredServers {N d : ℕ} (c : List (ServerHyperedge N d)) : Finset (Fin N) :=
  c.foldr (fun e acc ↦ e.1 ∪ acc) ∅

/-- Definitional unfolding of `hyperCoveredServers`. -/
theorem hyperCoveredServers_def {N d : ℕ} (c : List (ServerHyperedge N d)) :
    hyperCoveredServers c = c.foldr (fun e acc ↦ e.1 ∪ acc) ∅ := by rfl

@[simp, grind =]
theorem hyperCoveredServers_nil {N d : ℕ} :
    hyperCoveredServers ([] : List (ServerHyperedge N d)) = ∅ := by rfl

@[simp, grind =]
theorem hyperCoveredServers_cons {N d : ℕ} (e : ServerHyperedge N d)
    (c : List (ServerHyperedge N d)) :
    hyperCoveredServers (e :: c) = e.1 ∪ hyperCoveredServers c := by rfl

/-- A singleton central-queue state `[e]` covers `e.1`. -/
theorem hyperCoveredServers_singleton {N d : ℕ} (e : ServerHyperedge N d) :
    hyperCoveredServers [e] = e.1 := by simp

@[simp, grind =]
theorem hyperCoveredServers_append {N d : ℕ} (c₁ c₂ : List (ServerHyperedge N d)) :
    hyperCoveredServers (c₁ ++ c₂) = hyperCoveredServers c₁ ∪ hyperCoveredServers c₂ := by
  induction c₁ with
  | nil => simp
  | cons e tl ih => simp [ih, Finset.union_assoc]

@[simp, grind =]
theorem mem_hyperCoveredServers_iff {N d : ℕ} {c : List (ServerHyperedge N d)} {v : Fin N} :
    v ∈ hyperCoveredServers c ↔ ∃ e ∈ c, v ∈ e.1 := by
  induction c with
  | nil => simp
  | cons e tl ih => simp [ih]

/-- Prefix covered servers of `List.ofFn c` coincide with the `Finset.biUnion` over `j ≤ i`. -/
theorem hyperCoveredServers_take_ofFn {N d q : ℕ} (c : Fin q → ServerHyperedge N d) (i : Fin q) :
    hyperCoveredServers ((List.ofFn c).take (i.val + 1)) =
      (Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion (fun j ↦ (c j).1) := by
  ext v
  simp only [mem_hyperCoveredServers_iff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨e, he, hv⟩ ↦ ?_, fun ⟨j, hji, hv⟩ ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have hk_lt : k < i.val + 1 := by simp only [List.length_take, List.length_ofFn] at hk; omega
    exact ⟨⟨k, lt_of_lt_of_le hk_lt i.isLt⟩, Nat.lt_succ_iff.mp hk_lt, by simpa using hv⟩
  · refine ⟨c j, List.mem_iff_getElem.mpr ⟨j.val, ?_, ?_⟩, hv⟩
    · simp only [List.length_take, List.length_ofFn]; omega
    · rw [List.getElem_take, List.getElem_ofFn]

/-- Every nonempty hyperedge occupancy list covers at least $d$ servers. -/
theorem card_le_hyperCoveredServers {N d : ℕ} {c : List (ServerHyperedge N d)} (hc : c ≠ []) :
    d ≤ (hyperCoveredServers c).card := by
  rcases c with _ | ⟨e, tl⟩
  · contradiction
  · exact e.2.symm.trans_le (Finset.card_le_card Finset.subset_union_left)

/-- Aggregate service rate $\mu |\bigcup_{j=1}^{|c|} c_j|$ of central-queue hyperedge state `c`. -/
def hyperCocServiceRate {N d : ℕ} (mu : ℝ) (c : List (ServerHyperedge N d)) : ℝ :=
  mu * ((hyperCoveredServers c).card : ℝ)

/-- Definitional unfolding of `hyperCocServiceRate`. -/
theorem hyperCocServiceRate_def {N d : ℕ} (mu : ℝ) (c : List (ServerHyperedge N d)) :
    hyperCocServiceRate mu c = mu * ((hyperCoveredServers c).card : ℝ) := by rfl

@[simp, grind =]
theorem hyperCocServiceRate_nil {N d : ℕ} (mu : ℝ) :
    hyperCocServiceRate mu ([] : List (ServerHyperedge N d)) = 0 := by simp [hyperCocServiceRate]

/-- For $d \ge 1$ and $\mu > 0$, every nonempty occupancy state has positive service rate. -/
theorem hyperCocServiceRate_pos {N d : ℕ} (hd : 1 ≤ d) {mu : ℝ} (hmu : 0 < mu)
    {c : List (ServerHyperedge N d)} (hc : c ≠ []) : 0 < hyperCocServiceRate mu c :=
  mul_pos hmu (Nat.cast_pos.mpr
    (lt_of_lt_of_le Nat.zero_lt_one (hd.trans (card_le_hyperCoveredServers hc))))

/-- Degree-$q$ occupancy polynomial $\sum_c \prod_{i=1}^q P(c_i) / |\bigcup_{j \le i} c_j|$ on
`ServerHyperedge N d`. -/
noncomputable def hyperAlphaCoeff (N d : ℕ) (P : ServerHyperedge N d → ℝ) (q : ℕ) : ℝ :=
  ∑ c : Fin q → ServerHyperedge N d,
    ∏ i : Fin q, P (c i) /
      (((Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion (fun j ↦ (c j).1)).card : ℝ)

/-- Definitional unfolding of `hyperAlphaCoeff`. -/
theorem hyperAlphaCoeff_def (N d : ℕ) (P : ServerHyperedge N d → ℝ) (q : ℕ) :
    hyperAlphaCoeff N d P q =
      ∑ c : Fin q → ServerHyperedge N d,
        ∏ i : Fin q, P (c i) /
          (((Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion (fun j ↦ (c j).1)).card : ℝ) := by
  rfl

@[simp, grind =]
theorem hyperAlphaCoeff_zero (N d : ℕ) (P : ServerHyperedge N d → ℝ) :
    hyperAlphaCoeff N d P 0 = 1 := by simp [hyperAlphaCoeff]

/-- For any probability distribution $P$ on `ServerHyperedge N d`, `hyperAlphaCoeff N d P 1 = 1/d`.
-/
theorem hyperAlphaCoeff_one {N d : ℕ} {P : ServerHyperedge N d → ℝ} (hP : IsProbDist P) :
    hyperAlphaCoeff N d P 1 = 1 / (d : ℝ) := by
  rw [hyperAlphaCoeff_def, ← (Equiv.funUnique (Fin 1) (ServerHyperedge N d)).symm.sum_comp
    (fun c : Fin 1 → ServerHyperedge N d ↦ ∏ i : Fin 1, P (c i) /
      (((Finset.univ.filter (fun j : Fin 1 ↦ j ≤ i)).biUnion (fun j ↦ (c j).1)).card : ℝ))]
  have hterm : ∀ e : ServerHyperedge N d,
      (∏ i : Fin 1, P (((Equiv.funUnique (Fin 1) (ServerHyperedge N d)).symm e) i) /
        (((Finset.univ.filter (fun j : Fin 1 ↦ j ≤ i)).biUnion
          (fun j ↦ (((Equiv.funUnique (Fin 1) (ServerHyperedge N d)).symm e) j).1)).card : ℝ)) =
        P e / (d : ℝ) := fun e ↦ by rw [Fin.prod_univ_one]; simp [e.2]
  simp_rw [hterm, ← Finset.sum_div, hP.sum_eq_one]

/-- `hyperAlphaCoeff N d P q` is nonnegative whenever $P$ is pointwise nonnegative. -/
theorem hyperAlphaCoeff_nonneg {N d : ℕ} {P : ServerHyperedge N d → ℝ} (hP : ∀ e, 0 ≤ P e)
    (q : ℕ) : 0 ≤ hyperAlphaCoeff N d P q :=
  Finset.sum_nonneg fun c _ ↦ Finset.prod_nonneg fun i _ ↦
    div_nonneg (hP (c i)) (Nat.cast_nonneg _)

/-- Unnormalized product-form occupancy weight of hyperedge central-queue state `c`. -/
noncomputable def hyperCocUnnormWeight (N d : ℕ) (lam mu : ℝ) (P : ServerHyperedge N d → ℝ)
    (c : List (ServerHyperedge N d)) : ℝ :=
  ∏ i : Fin c.length,
    ((N : ℝ) * lam * P (c.get i)) / hyperCocServiceRate mu (c.take (i.val + 1))

/-- Definitional unfolding of `hyperCocUnnormWeight`. -/
theorem hyperCocUnnormWeight_def (N d : ℕ) (lam mu : ℝ) (P : ServerHyperedge N d → ℝ)
    (c : List (ServerHyperedge N d)) :
    hyperCocUnnormWeight N d lam mu P c =
      ∏ i : Fin c.length,
        ((N : ℝ) * lam * P (c.get i)) / hyperCocServiceRate mu (c.take (i.val + 1)) := by rfl

@[simp, grind =]
theorem hyperCocUnnormWeight_nil (N d : ℕ) (lam mu : ℝ) (P : ServerHyperedge N d → ℝ) :
    hyperCocUnnormWeight N d lam mu P [] = 1 := by simp [hyperCocUnnormWeight]

/-- Nonnegativity of `hyperCocUnnormWeight` for nonnegative rates and hyperedge weights. -/
theorem hyperCocUnnormWeight_nonneg {N d : ℕ} {lam mu : ℝ} {P : ServerHyperedge N d → ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hP : ∀ e, 0 ≤ P e) (c : List (ServerHyperedge N d)) :
    0 ≤ hyperCocUnnormWeight N d lam mu P c :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hlam) (hP _))
    (mul_nonneg hmu (Nat.cast_nonneg _))

/-- Summing `hyperCocUnnormWeight` over length-$q$ tuples yields
`hyperAlphaCoeff N d P q * (N * lam / mu) ^ q`. -/
theorem sum_hyperCocUnnormWeight_ofFn (N d : ℕ) (lam mu : ℝ) (P : ServerHyperedge N d → ℝ)
    (q : ℕ) :
    (∑ c : Fin q → ServerHyperedge N d, hyperCocUnnormWeight N d lam mu P (List.ofFn c)) =
      hyperAlphaCoeff N d P q * ((N : ℝ) * lam / mu) ^ q := by
  rw [hyperAlphaCoeff_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hyperCocUnnormWeight_def]
  have hlen : (List.ofFn c).length = q := List.length_ofFn
  rw [← (finCongr hlen).symm.prod_comp
    (fun i : Fin (List.ofFn c).length ↦
      ((N : ℝ) * lam * P ((List.ofFn c).get i)) /
        hyperCocServiceRate mu ((List.ofFn c).take (i.val + 1)))]
  have hfac : ∀ i : Fin q,
      (((N : ℝ) * lam * P ((List.ofFn c).get ((finCongr hlen).symm i))) /
        hyperCocServiceRate mu ((List.ofFn c).take (((finCongr hlen).symm i).val + 1))) =
        ((N : ℝ) * lam / mu) *
          (P (c i) / (((Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion
            (fun j ↦ (c j).1)).card : ℝ)) := fun i ↦ by
    have hget : (List.ofFn c).get ((finCongr hlen).symm i) = c i := by simp
    rw [hget, show ((finCongr hlen).symm i).val = i.val from rfl, hyperCocServiceRate_def,
      hyperCoveredServers_take_ofFn]
    exact mul_div_mul_comm ((N : ℝ) * lam) (P (c i)) mu _
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_comm]

private lemma min'_ne_max'_of_card_two {N : ℕ} (s : ServerHyperedge N 2) :
    s.1.min' (Finset.card_pos.mp (by omega)) ≠ s.1.max' (Finset.card_pos.mp (by omega)) := by
  intro heq
  have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : s.1 ⊆ {s.1.min' hne} := fun x hx ↦
    Finset.mem_singleton.mpr (le_antisymm ((s.1.le_max' x hx).trans_eq heq.symm) (s.1.min'_le x hx))
  have hle : s.1.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  omega

private lemma pair_min'_max'_eq {N : ℕ} (s : ServerHyperedge N 2) :
    ({s.1.min' (Finset.card_pos.mp (by omega)),
      s.1.max' (Finset.card_pos.mp (by omega))} : Finset (Fin N)) = s.1 := by
  have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : ({s.1.min' hne, s.1.max' hne} : Finset (Fin N)) ⊆ s.1 :=
    Finset.insert_subset_iff.mpr
      ⟨s.1.min'_mem hne, Finset.singleton_subset_iff.mpr (s.1.max'_mem hne)⟩
  have hcard : ({s.1.min' hne, s.1.max' hne} : Finset (Fin N)).card = 2 :=
    Finset.card_pair (min'_ne_max'_of_card_two s)
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Canonical equivalence between `ServerPair N` and $2$-server hyperedges `ServerHyperedge N 2`. -/
def serverPairEquivHyperedgeTwo (N : ℕ) : ServerPair N ≃ ServerHyperedge N 2 where
  toFun e := ⟨pairServers e, card_pairServers e⟩
  invFun s := mkServerPair (s.1.min' (Finset.card_pos.mp (by omega)))
    (s.1.max' (Finset.card_pos.mp (by omega))) (min'_ne_max'_of_card_two s)
  left_inv e := pairServers_injective <| by
    dsimp only; rw [pairServers_mkServerPair]
    exact pair_min'_max'_eq ⟨pairServers e, card_pairServers e⟩
  right_inv s := Subtype.ext <| by
    dsimp only; rw [pairServers_mkServerPair]; exact pair_min'_max'_eq s

/-- Definitional action of `serverPairEquivHyperedgeTwo` on a server pair `e`. -/
theorem serverPairEquivHyperedgeTwo_def (N : ℕ) (e : ServerPair N) :
    serverPairEquivHyperedgeTwo N e = ⟨pairServers e, card_pairServers e⟩ := by rfl

@[simp, grind =]
theorem coe_serverPairEquivHyperedgeTwo (N : ℕ) (e : ServerPair N) :
    (serverPairEquivHyperedgeTwo N e).1 = pairServers e := by rfl

@[simp, grind =]
theorem pairServers_serverPairEquivHyperedgeTwo_symm (N : ℕ) (s : ServerHyperedge N 2) :
    pairServers ((serverPairEquivHyperedgeTwo N).symm s) = s.1 := by
  simpa only [coe_serverPairEquivHyperedgeTwo] using
    congrArg Subtype.val ((serverPairEquivHyperedgeTwo N).apply_symm_apply s)

/-- On $2$-server hyperedges, `hyperAlphaCoeff N 2 P q` coincides with `alphaCoeff` on the
pulled-back edge selection policy `P ∘ serverPairEquivHyperedgeTwo N`. -/
theorem hyperAlphaCoeff_two_eq_alphaCoeff (N : ℕ) (P : ServerHyperedge N 2 → ℝ) (q : ℕ) :
    hyperAlphaCoeff N 2 P q = alphaCoeff N (P ∘ serverPairEquivHyperedgeTwo N) q := by
  rw [hyperAlphaCoeff_def, alphaCoeff_def]
  let ev : (Fin q → ServerPair N) ≃ (Fin q → ServerHyperedge N 2) :=
    Equiv.piCongrRight fun _ ↦ serverPairEquivHyperedgeTwo N
  rw [← ev.sum_comp]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.prod_congr rfl fun i _ ↦ by simp [ev]

/-- Under uniform sampling on $d = 2$ replicas, `hyperAlphaCoeff N 2 (uniformHyperPolicy N 2) q`
equals `alphaCoeff N (uniformPolicy N) q`. -/
@[simp]
theorem hyperAlphaCoeff_uniformHyperPolicy_two (N q : ℕ) :
    hyperAlphaCoeff N 2 (uniformHyperPolicy N 2) q = alphaCoeff N (uniformPolicy N) q := by
  rw [hyperAlphaCoeff_two_eq_alphaCoeff]; congr 1; ext e; simp

end HyperedgeModel

section ClassicalPowerOfD

private lemma card_filter_hyperedge_subset {N d : ℕ} (T : Finset (Fin N)) :
    (Finset.univ.filter (fun e : ServerHyperedge N d ↦ e.1 ⊆ T)).card = T.card.choose d := by
  rw [← Finset.card_powersetCard d T]
  exact Finset.card_bij (fun e _ ↦ e.1)
    (fun e he ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, e.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun s hs ↦
      ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hs).1⟩, rfl⟩

private lemma mul_pred_choose_pred_eq {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    k * (k - 1).choose (d - 1) = d * k.choose d := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  simpa only [Nat.add_sub_cancel, Nat.mul_comm] using Nat.add_one_mul_choose_eq k' d'

private lemma binom_ratio_cancel {N d k : ℕ} (hd : 1 ≤ d) (hN : d ≤ N) (hk : 1 ≤ k) :
    (((k.choose d : ℕ) : ℝ) * ((N.choose d : ℕ) : ℝ)⁻¹) / (k : ℝ) * (N : ℝ) =
      (((k - 1).choose (d - 1) : ℕ) : ℝ) / (((N - 1).choose (d - 1) : ℕ) : ℝ) := by
  have hkid : (k : ℝ) * (((k - 1).choose (d - 1) : ℕ) : ℝ) = (d : ℝ) * ((k.choose d : ℕ) : ℝ) := by
    exact_mod_cast mul_pred_choose_pred_eq hk hd
  have hNid : (N : ℝ) * (((N - 1).choose (d - 1) : ℕ) : ℝ) = (d : ℝ) * ((N.choose d : ℕ) : ℝ) := by
    exact_mod_cast mul_pred_choose_pred_eq (hd.trans hN) hd
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hNch_ne : ((N.choose d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hN).ne'
  have hN1ch_ne : (((N - 1).choose (d - 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right hN 1)).ne'
  rw [eq_div_iff hN1ch_ne]
  calc (((k.choose d : ℕ) : ℝ) * ((N.choose d : ℕ) : ℝ)⁻¹ / (k : ℝ) * (N : ℝ)) *
        (((N - 1).choose (d - 1) : ℕ) : ℝ)
      = (((k.choose d : ℕ) : ℝ) * ((N.choose d : ℕ) : ℝ)⁻¹ / (k : ℝ)) *
          ((d : ℝ) * ((N.choose d : ℕ) : ℝ)) := by linear_combination ((k.choose d : ℕ) : ℝ) *
          ((N.choose d : ℕ) : ℝ)⁻¹ / (k : ℝ) * hNid
    _ = (((k - 1).choose (d - 1) : ℕ) : ℝ) := by field_simp [hk_ne, hNch_ne]; linarith [hkid]

private lemma completeHomogPoly_add_zeros (m r q : ℕ) (x : Fin (m + r) → ℝ)
    (hz : ∀ s : Fin (m + r), m ≤ s.val → x s = 0) :
    completeHomogPoly (m + r) q x =
      completeHomogPoly m q (fun j : Fin m ↦ x ⟨j.val, by omega⟩) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hlast : x (Fin.last _) = 0 := hz (Fin.last _) (by simp)
    conv_lhs => rw [← Fin.snoc_init_self x, hlast]
    exact (completeHomogPoly_snoc_zero (m + r) q (Fin.init x)).trans
      (ih (Fin.init x) fun s hs ↦ by simpa [Fin.init] using hz s.castSucc hs)

private lemma completeHomogPoly_drop_trailing_zeros {m n : ℕ} (hmn : m ≤ n) (q : ℕ)
    (x : Fin n → ℝ) (hz : ∀ s : Fin n, m ≤ s.val → x s = 0) :
    completeHomogPoly n q x =
      completeHomogPoly m q (fun j : Fin m ↦ x ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact completeHomogPoly_add_zeros m r q x hz

/-- Exact complete homogeneous symmetric polynomial evaluation of the scaled degree-$q$ occupancy
coefficient `(N * rho) ^ q * hyperAlphaCoeff N d (uniformHyperPolicy N d) q` ($1 \le d \le N$). -/
theorem mul_pow_hyperAlphaCoeff_uniformHyperPolicy {N d : ℕ} (hd : 1 ≤ d) (hN : d ≤ N)
    (rho : ℝ) (q : ℕ) :
    ((N : ℝ) * rho) ^ q * hyperAlphaCoeff N d (uniformHyperPolicy N d) q =
      completeHomogPoly (N - d + 1) q (fun i : Fin (N - d + 1) ↦
        rho * (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ) /
          (((N - 1).choose (d - 1) : ℕ) : ℝ)) := by
  have hne : ∀ e : ServerHyperedge N d, e.1.Nonempty := fun e ↦
    Finset.card_pos.mp (by rw [e.2]; exact hd)
  rw [hyperAlphaCoeff_def,
    sum_prod_card_biUnion_inv_eq_avg_completeHomogPoly (hd.trans hN) hne (uniformHyperPolicy N d) q]
  let z : Fin N → ℝ := fun s ↦
    (((N - s.val).choose d : ℕ) : ℝ) * ((N.choose d : ℕ) : ℝ)⁻¹ / ((N - s.val : ℕ) : ℝ)
  have hcoord : ∀ (π : Equiv.Perm (Fin N)) (s : Fin N),
      (∑ e ∈ Finset.univ.filter (fun e : ServerHyperedge N d ↦ e.1 ⊆ tailFinset π s),
        uniformHyperPolicy N d e) / ((N - s.val : ℕ) : ℝ) = z s := fun π s ↦ by
    simp_rw [uniformHyperPolicy_apply]
    rw [Finset.sum_const, card_filter_hyperedge_subset, card_tailFinset, nsmul_eq_mul]
  simp_rw [hcoord]
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc ((N.factorial : ℝ))⁻¹, inv_mul_cancel₀ hfac_ne, one_mul, ← completeHomogPoly_smul]
  have hw : ∀ s : Fin N, (((N : ℝ) * rho) • z) s =
      rho * ((((N - s.val - 1).choose (d - 1) : ℕ) : ℝ) /
        (((N - 1).choose (d - 1) : ℕ) : ℝ)) := fun s ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, z]
    rw [show (N : ℝ) * rho * ((((N - s.val).choose d : ℕ) : ℝ) * ((N.choose d : ℕ) : ℝ)⁻¹ /
        ((N - s.val : ℕ) : ℝ)) = rho * ((((N - s.val).choose d : ℕ) : ℝ) *
        ((N.choose d : ℕ) : ℝ)⁻¹ / ((N - s.val : ℕ) : ℝ) * (N : ℝ)) by ring,
      binom_ratio_cancel hd hN (by omega)]
  rw [completeHomogPoly_drop_trailing_zeros (by omega : N - d + 1 ≤ N) q (((N : ℝ) * rho) • z)]
  · rw [← completeHomogPoly_comp_equiv Fin.revPerm q]
    congr 1; ext i
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev, hw]
    rw [show N - (N - d + 1 - (i.val + 1)) = d + i.val by omega, mul_div_assoc]
  · intro s hs
    rw [hw, Nat.choose_eq_zero_of_lt (by omega : N - s.val - 1 < d - 1)]; simp

private def hyperSigmaListEquiv (α : Type*) : (Σ q : ℕ, (Fin q → α)) ≃ List α :=
  (Equiv.sigmaCongrRight fun q ↦
    { toFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
      invFun := fun l i ↦ l.1[i.val]'(by rw [l.2]; exact i.isLt)
      left_inv := fun f ↦ funext fun i ↦ by simp
      right_inv := fun l ↦ Subtype.ext (List.ext_getElem (by simp [l.2]) (by simp)) }).trans
    (Equiv.sigmaFiberEquiv List.length)

private lemma hyperSigmaListEquiv_apply {α : Type*} (q : ℕ) (f : Fin q → α) :
    hyperSigmaListEquiv α ⟨q, f⟩ = List.ofFn f := rfl

private lemma hyper_coord_bounds {N d : ℕ} (hd : 1 ≤ d) (hN : d ≤ N) {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (i : Fin (N - d + 1)) :
    0 ≤ (lam / mu) * (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ) /
        (((N - 1).choose (d - 1) : ℕ) : ℝ) ∧
      |(lam / mu) * (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ) /
        (((N - 1).choose (d - 1) : ℕ) : ℝ)| < 1 := by
  have hmu : 0 < mu := hlam.trans hlt
  have hrho_pos : 0 < lam / mu := div_pos hlam hmu
  have hden_pos : (0 : ℝ) < (((N - 1).choose (d - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hN 1))
  have hch_le : (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ) ≤
      (((N - 1).choose (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (d - 1) (by omega)
  have hnn : 0 ≤ (lam / mu) * (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ) /
      (((N - 1).choose (d - 1) : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg hrho_pos.le (Nat.cast_nonneg _)) hden_pos.le
  have hle : (lam / mu) * (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ) /
      (((N - 1).choose (d - 1) : ℕ) : ℝ) ≤ lam / mu :=
    (div_le_iff₀ hden_pos).mpr (mul_le_mul_of_nonneg_left hch_le hrho_pos.le)
  exact ⟨hnn, by rw [abs_of_nonneg hnn]; exact hle.trans_lt ((div_lt_one hmu).mpr hlt)⟩

private lemma hasSum_list_of_hasSum_ofFn {α : Type*} [Fintype α] {f : List α → ℝ}
    (hf : ∀ c, 0 ≤ f c) {S : ℝ} (hS : HasSum (fun q : ℕ ↦ ∑ c : Fin q → α, f (List.ofFn c)) S) :
    HasSum f S := by
  have hsum : Summable f := by
    refine summable_of_sum_le (c := S) hf fun F ↦ ?_
    classical
    let L : ℕ := F.sup List.length
    let G : Finset (Σ q : ℕ, Fin q → α) := (Finset.range (L + 1)).sigma fun _ ↦ Finset.univ
    have hsub : F ⊆ G.map (hyperSigmaListEquiv α).toEmbedding := fun c hc ↦ by
      rw [Finset.mem_map_equiv]
      have happ := (hyperSigmaListEquiv α).apply_symm_apply c
      rcases hp : (hyperSigmaListEquiv α).symm c with ⟨q, g⟩
      rw [hp, hyperSigmaListEquiv_apply] at happ
      rw [Finset.mem_sigma, Finset.mem_range]
      dsimp only
      have hq : q = c.length := by simpa using congrArg List.length happ
      have hle : c.length ≤ L := Finset.le_sup (f := List.length) hc
      exact ⟨by omega, Finset.mem_univ _⟩
    calc ∑ c ∈ F, f c ≤ ∑ c ∈ G.map (hyperSigmaListEquiv α).toEmbedding, f c :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ ↦ hf c
      _ = ∑ q ∈ Finset.range (L + 1), ∑ c : Fin q → α, f (List.ofFn c) := by
          rw [Finset.sum_map, Finset.sum_sigma]; rfl
      _ ≤ S := hS.tsum_eq ▸ hS.summable.sum_le_tsum _ fun q _ ↦ Finset.sum_nonneg fun c _ ↦ hf _
  rw [hsum.hasSum_iff, ← (hyperSigmaListEquiv α).tsum_eq f]
  exact ((hyperSigmaListEquiv α).summable_iff.mpr hsum).tsum_sigma.trans
    ((tsum_congr fun q ↦ tsum_fintype _).trans hS.tsum_eq)

private lemma hasSum_hyperCocUnnormWeight_uniformHyperPolicy {N d : ℕ} (hd : 1 ≤ d) (hN : d ≤ N)
    {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    HasSum (hyperCocUnnormWeight N d lam mu (uniformHyperPolicy N d))
      (∏ i : Fin (N - d + 1),
        (1 - (lam / mu) * (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ) /
          (((N - 1).choose (d - 1) : ℕ) : ℝ))⁻¹) := by
  refine hasSum_list_of_hasSum_ofFn (hyperCocUnnormWeight_nonneg hlam.le (hlam.trans hlt).le
    (isProbDist_uniformHyperPolicy hN).nonneg) ?_
  have hfn : (fun q : ℕ ↦ ∑ c : Fin q → ServerHyperedge N d,
      hyperCocUnnormWeight N d lam mu (uniformHyperPolicy N d) (List.ofFn c)) =
      fun q ↦ completeHomogPoly (N - d + 1) q (fun i : Fin (N - d + 1) ↦
        (lam / mu) * (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ) /
          (((N - 1).choose (d - 1) : ℕ) : ℝ)) := funext fun q ↦ by
    rw [sum_hyperCocUnnormWeight_ofFn, mul_div_assoc (N : ℝ) lam mu, mul_comm,
      mul_pow_hyperAlphaCoeff_uniformHyperPolicy hd hN (lam / mu) q]
  rw [hfn]
  exact hasSum_completeHomogPoly fun i ↦ (hyper_coord_bounds hd hN hlam hlt i).2

/-- For $1 \le d \le N$ and $0 < \lambda < \mu$, `hyperCocUnnormWeight N d lam mu` under
`uniformHyperPolicy N d` is summable over `List (ServerHyperedge N d)`. -/
theorem summable_hyperCocUnnormWeight_uniformHyperPolicy {N d : ℕ} (hd : 1 ≤ d) (hN : d ≤ N)
    {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    Summable (hyperCocUnnormWeight N d lam mu (uniformHyperPolicy N d)) :=
  (hasSum_hyperCocUnnormWeight_uniformHyperPolicy hd hN hlam hlt).summable

/-- Closed-form product evaluation of the unnormalized partition function for classical power-of-$d$
sampling ($1 \le d \le N$, $0 < \lambda < \mu$). -/
theorem tsum_hyperCocUnnormWeight_uniformHyperPolicy {N d : ℕ} (hd : 1 ≤ d) (hN : d ≤ N)
    {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    (∑' c : List (ServerHyperedge N d),
        hyperCocUnnormWeight N d lam mu (uniformHyperPolicy N d) c) =
      ∏ i : Fin (N - d + 1),
        (1 - (lam / mu) * (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ) /
          (((N - 1).choose (d - 1) : ℕ) : ℝ))⁻¹ :=
  (hasSum_hyperCocUnnormWeight_uniformHyperPolicy hd hN hlam hlt).tsum_eq

/-- Normalization constant $C = (\sum_c w(c))^{-1}$ of a power-of-$d$ redundancy system. -/
noncomputable def hyperCocNormConst (N d : ℕ) (lam mu : ℝ) (P : ServerHyperedge N d → ℝ) : ℝ :=
  (∑' c : List (ServerHyperedge N d), hyperCocUnnormWeight N d lam mu P c)⁻¹

/-- Definitional unfolding of `hyperCocNormConst`. -/
theorem hyperCocNormConst_def (N d : ℕ) (lam mu : ℝ) (P : ServerHyperedge N d → ℝ) :
    hyperCocNormConst N d lam mu P =
      (∑' c : List (ServerHyperedge N d), hyperCocUnnormWeight N d lam mu P c)⁻¹ := by rfl

private lemma tsum_hyperCocUnnormWeight_uniformHyperPolicy_pos {N d : ℕ} (hd : 1 ≤ d) (hN : d ≤ N)
    {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    0 < ∑' c : List (ServerHyperedge N d),
      hyperCocUnnormWeight N d lam mu (uniformHyperPolicy N d) c := by
  rw [tsum_hyperCocUnnormWeight_uniformHyperPolicy hd hN hlam hlt]
  exact Finset.prod_pos fun i _ ↦ inv_pos.mpr
    (by linarith [(abs_lt.mp (hyper_coord_bounds hd hN hlam hlt i).2).2])

/-- Stationary central-queue occupancy `PMF` on `List (ServerHyperedge N d)` under classical uniform
power-of-$d$ sampling ($1 \le d \le N$, $0 < \lambda < \mu$). -/
noncomputable def hyperCocOccupancyPMF (N d : ℕ) (lam mu : ℝ)
    (hd : 1 ≤ d) (hN : d ≤ N) (hlam : 0 < lam) (hlt : lam < mu) :
    PMF (List (ServerHyperedge N d)) :=
  ⟨fun c ↦ ENNReal.ofReal (hyperCocNormConst N d lam mu (uniformHyperPolicy N d) *
      hyperCocUnnormWeight N d lam mu (uniformHyperPolicy N d) c), by
    rw [CompleteLattice.summable.hasSum_iff]
    have hpos := tsum_hyperCocUnnormWeight_uniformHyperPolicy_pos hd hN hlam hlt
    have hsum := summable_hyperCocUnnormWeight_uniformHyperPolicy hd hN hlam hlt
    have hnn : ∀ c, 0 ≤ hyperCocNormConst N d lam mu (uniformHyperPolicy N d) *
        hyperCocUnnormWeight N d lam mu (uniformHyperPolicy N d) c := fun c ↦
      mul_nonneg (inv_pos.mpr hpos).le (hyperCocUnnormWeight_nonneg hlam.le (hlam.trans hlt).le
        (isProbDist_uniformHyperPolicy hN).nonneg c)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsum.mul_left _), tsum_mul_left,
      hyperCocNormConst_def, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]⟩

/-- Definitional evaluation of `hyperCocOccupancyPMF`. -/
theorem hyperCocOccupancyPMF_def (N d : ℕ) (lam mu : ℝ)
    (hd : 1 ≤ d) (hN : d ≤ N) (hlam : 0 < lam) (hlt : lam < mu)
    (c : List (ServerHyperedge N d)) :
    hyperCocOccupancyPMF N d lam mu hd hN hlam hlt c =
      ENNReal.ofReal (hyperCocNormConst N d lam mu (uniformHyperPolicy N d) *
        hyperCocUnnormWeight N d lam mu (uniformHyperPolicy N d) c) := by rfl

@[simp, grind =]
theorem hyperCocOccupancyPMF_apply_toReal (N d : ℕ) (lam mu : ℝ)
    (hd : 1 ≤ d) (hN : d ≤ N) (hlam : 0 < lam) (hlt : lam < mu)
    (c : List (ServerHyperedge N d)) :
    (hyperCocOccupancyPMF N d lam mu hd hN hlam hlt c).toReal =
      hyperCocNormConst N d lam mu (uniformHyperPolicy N d) *
        hyperCocUnnormWeight N d lam mu (uniformHyperPolicy N d) c := by
  rw [hyperCocOccupancyPMF_def]
  exact ENNReal.toReal_ofReal (mul_nonneg
    (inv_pos.mpr (tsum_hyperCocUnnormWeight_uniformHyperPolicy_pos hd hN hlam hlt)).le
    (hyperCocUnnormWeight_nonneg hlam.le (hlam.trans hlt).le
      (isProbDist_uniformHyperPolicy hN).nonneg c))

/-- Stationary `PMF` of total jobs $Q^*_N = |c|$ under classical uniform power-of-$d$ sampling. -/
noncomputable def hyperCocQueuePMF (N d : ℕ) (lam mu : ℝ)
    (hd : 1 ≤ d) (hN : d ≤ N) (hlam : 0 < lam) (hlt : lam < mu) : PMF ℕ :=
  (hyperCocOccupancyPMF N d lam mu hd hN hlam hlt).map List.length

/-- Definitional unfolding of `hyperCocQueuePMF`. -/
theorem hyperCocQueuePMF_def (N d : ℕ) (lam mu : ℝ)
    (hd : 1 ≤ d) (hN : d ≤ N) (hlam : 0 < lam) (hlt : lam < mu) :
    hyperCocQueuePMF N d lam mu hd hN hlam hlt =
      (hyperCocOccupancyPMF N d lam mu hd hN hlam hlt).map List.length := by rfl

/-- Stationary probability measure on $\mathbb{N}$ of total jobs under classical uniform
power-of-$d$ sampling. -/
noncomputable def hyperCocQueueMeasure (N d : ℕ) (lam mu : ℝ)
    (hd : 1 ≤ d) (hN : d ≤ N) (hlam : 0 < lam) (hlt : lam < mu) : Measure ℕ :=
  (hyperCocQueuePMF N d lam mu hd hN hlam hlt).toMeasure

/-- Definitional unfolding of `hyperCocQueueMeasure`. -/
theorem hyperCocQueueMeasure_def (N d : ℕ) (lam mu : ℝ)
    (hd : 1 ≤ d) (hN : d ≤ N) (hlam : 0 < lam) (hlt : lam < mu) :
    hyperCocQueueMeasure N d lam mu hd hN hlam hlt =
      (hyperCocQueuePMF N d lam mu hd hN hlam hlt).toMeasure := by rfl

/-- Real-valued aggregation of `hyperCocQueuePMF` at queue length $q$ over length-$q$ hyperedge
occupancy tuples. -/
theorem hyperCocQueuePMF_apply_toReal_eq_sum (N d : ℕ) (lam mu : ℝ)
    (hd : 1 ≤ d) (hN : d ≤ N) (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    (hyperCocQueuePMF N d lam mu hd hN hlam hlt q).toReal =
      ∑ c : Fin q → ServerHyperedge N d,
        (hyperCocOccupancyPMF N d lam mu hd hN hlam hlt (List.ofFn c)).toReal := by
  classical
  have hpmf : hyperCocQueuePMF N d lam mu hd hN hlam hlt q =
      ∑ c : Fin q → ServerHyperedge N d,
        hyperCocOccupancyPMF N d lam mu hd hN hlam hlt (List.ofFn c) := by
    rw [hyperCocQueuePMF_def, PMF.map_apply]
    let g : List (ServerHyperedge N d) → ℝ≥0∞ :=
      fun a ↦ if q = a.length then hyperCocOccupancyPMF N d lam mu hd hN hlam hlt a else 0
    have hdec : (∑' a, @ite ℝ≥0∞ (q = a.length) (Classical.propDecidable _)
        (hyperCocOccupancyPMF N d lam mu hd hN hlam hlt a) 0) = ∑' a, g a :=
      tsum_congr fun a ↦ by dsimp only [g]; split_ifs <;> rfl
    rw [hdec, ← (hyperSigmaListEquiv (ServerHyperedge N d)).tsum_eq g, tsum_sigma']
    have hfiber : ∀ k : ℕ,
        (∑' c : Fin k → ServerHyperedge N d,
          g (hyperSigmaListEquiv (ServerHyperedge N d) ⟨k, c⟩)) =
        if k = q then ∑ c : Fin k → ServerHyperedge N d,
          hyperCocOccupancyPMF N d lam mu hd hN hlam hlt (List.ofFn c) else 0 := fun k ↦ by
      rw [tsum_fintype]; simp_rw [g, hyperSigmaListEquiv_apply, List.length_ofFn]
      by_cases hkq : k = q
      · subst hkq; simp
      · simp [Ne.symm hkq, hkq]
    simp_rw [hfiber]; simp
  rw [hpmf, ENNReal.toReal_sum fun c _ ↦
    PMF.apply_ne_top (hyperCocOccupancyPMF N d lam mu hd hN hlam hlt) _]

private lemma hyperCocQueuePMF_zero_eq_normConst {N d : ℕ} (hd : 1 ≤ d) (hN : d ≤ N)
    {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    (hyperCocQueuePMF N d lam mu hd hN hlam hlt 0).toReal =
      hyperCocNormConst N d lam mu (uniformHyperPolicy N d) := by
  rw [hyperCocQueuePMF_apply_toReal_eq_sum]; simp

/-- Exact closed-form product for the empty-system stationary probability under classical uniform
power-of-$d$ sampling ($1 \le d \le N$, $0 < \lambda < \mu$). -/
theorem hyperCocQueuePMF_uniformHyperPolicy_zero_toReal {N d : ℕ} (hd : 1 ≤ d) (hN : d ≤ N)
    {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    (hyperCocQueuePMF N d lam mu hd hN hlam hlt 0).toReal =
      ∏ i : Fin (N - d + 1),
        (1 - (lam / mu) * (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ) /
          (((N - 1).choose (d - 1) : ℕ) : ℝ)) := by
  rw [hyperCocQueuePMF_zero_eq_normConst, hyperCocNormConst_def,
    tsum_hyperCocUnnormWeight_uniformHyperPolicy hd hN hlam hlt, ← Finset.prod_inv_distrib]
  simp

/-- Complete homogeneous symmetric polynomial representation of `(hyperCocQueuePMF ... q).toReal`.
-/
theorem hyperCocQueuePMF_apply_toReal_eq_completeHomogPoly {N d : ℕ} (hd : 1 ≤ d) (hN : d ≤ N)
    {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    (hyperCocQueuePMF N d lam mu hd hN hlam hlt q).toReal =
      (hyperCocQueuePMF N d lam mu hd hN hlam hlt 0).toReal *
        completeHomogPoly (N - d + 1) q (fun i : Fin (N - d + 1) ↦
          (lam / mu) * (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ) /
            (((N - 1).choose (d - 1) : ℕ) : ℝ)) := by
  rw [hyperCocQueuePMF_apply_toReal_eq_sum, hyperCocQueuePMF_zero_eq_normConst]
  simp_rw [hyperCocOccupancyPMF_apply_toReal, ← Finset.mul_sum, sum_hyperCocUnnormWeight_ofFn]
  rw [mul_div_assoc (N : ℝ) lam mu,
    mul_comm (hyperAlphaCoeff N d (uniformHyperPolicy N d) q),
    mul_pow_hyperAlphaCoeff_uniformHyperPolicy hd hN (lam / mu) q]

/-- Elementary symmetric polynomial $F_j(N, d)$ evaluated at the binomial weights
$\binom{d - 1}{d - 1}, \binom{d}{d - 1}, \dots, \binom{N - 1}{d - 1}$. -/
noncomputable def classicalBinomElemSymm (N d j : ℕ) : ℝ :=
  elemSymmPoly (N - d + 1) j (fun i : Fin (N - d + 1) ↦
    (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ))

/-- Definitional unfolding of `classicalBinomElemSymm`. -/
theorem classicalBinomElemSymm_def (N d j : ℕ) :
    classicalBinomElemSymm N d j =
      elemSymmPoly (N - d + 1) j (fun i : Fin (N - d + 1) ↦
        (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ)) := by rfl

/-- Binary-vector sum representation of `classicalBinomElemSymm N d j` over all indicator vectors
$k \in \{0, 1\}^{N - d + 1}$ with $\sum_i k_i = j$. -/
theorem classicalBinomElemSymm_eq_sum_binary (N d j : ℕ) :
    classicalBinomElemSymm N d j =
      ∑ k ∈ (Fintype.piFinset fun _ : Fin (N - d + 1) ↦ ({0, 1} : Finset ℕ)).filter
          (fun k ↦ ∑ i : Fin (N - d + 1), k i = j),
        ∏ i : Fin (N - d + 1),
          ((((d + i.val - 1).choose (d - 1) : ℕ) : ℝ)) ^ (k i) := by
  classical
  rw [classicalBinomElemSymm_def, elemSymmPoly_eq_sum_powersetCard]
  let m := N - d + 1
  let y : Fin m → ℝ := fun i ↦ (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ)
  change (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ s, y i) =
    ∑ k ∈ (Fintype.piFinset fun _ : Fin m ↦ ({0, 1} : Finset ℕ)).filter
      (fun k ↦ ∑ i : Fin m, k i = j), ∏ i : Fin m, y i ^ (k i)
  refine Finset.sum_bij (fun s _ i ↦ if i ∈ s then 1 else 0) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ by split_ifs <;> simp, ?_⟩
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.mem_powersetCard.mp hs).2
  · intro s₁ _ s₂ _ heq
    ext i; have hi := congr_fun heq i
    by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp [h1, h2] at hi ⊢
  · intro k hk
    obtain ⟨hk01, hksum⟩ := Finset.mem_filter.mp hk
    rw [Fintype.mem_piFinset] at hk01
    let s : Finset (Fin m) := Finset.univ.filter fun i ↦ k i = 1
    have hki : ∀ i : Fin m, k i = if i ∈ s then 1 else 0 := fun i ↦ by
      rcases Finset.mem_insert.mp (hk01 i) with h0 | h1
      · simp [s, h0]
      · rw [Finset.mem_singleton] at h1; simp [s, h1]
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, funext fun i ↦ (hki i).symm⟩
    have hcard : ∑ i : Fin m, (if i ∈ s then 1 else 0) = s.card := by
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← hcard, ← hksum]
    exact Finset.sum_congr rfl fun i _ ↦ (hki i).symm
  · intro s _
    have hterm : ∀ i : Fin m, y i ^ (if i ∈ s then 1 else 0) = if i ∈ s then y i else 1 :=
      fun i ↦ by split_ifs <;> simp
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Closed-form stationary queue-length distribution for classical uniform power-of-$d$ sampling
($1 \le d \le N$, $0 < \lambda < \mu$) over `weightedPartFinset q` in terms of
`classicalBinomElemSymm`. -/
theorem hyperCocQueuePMF_uniformHyperPolicy_eq_sum_weightedPart {N d : ℕ}
    (hd : 1 ≤ d) (hN : d ≤ N) {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    (hyperCocQueuePMF N d lam mu hd hN hlam hlt q).toReal =
      (hyperCocQueuePMF N d lam mu hd hN hlam hlt 0).toReal *
        ((lam / mu) ^ q / (((N - 1).choose (d - 1) : ℕ) : ℝ) ^ q) *
        ∑ n ∈ weightedPartFinset q,
          (-1 : ℝ) ^ ((∑ j : Fin q, n j) + q) * ((∑ j : Fin q, n j).factorial : ℝ) *
            ∏ j : Fin q,
              classicalBinomElemSymm N d (j.val + 1) ^ n j / ((n j).factorial : ℝ) := by
  rw [hyperCocQueuePMF_apply_toReal_eq_completeHomogPoly hd hN hlam hlt q]
  have hsmul : (fun i : Fin (N - d + 1) ↦
      (lam / mu) * (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ) /
        (((N - 1).choose (d - 1) : ℕ) : ℝ)) =
      ((lam / mu) / (((N - 1).choose (d - 1) : ℕ) : ℝ)) •
        (fun i : Fin (N - d + 1) ↦ (((d + i.val - 1).choose (d - 1) : ℕ) : ℝ)) := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsmul, completeHomogPoly_smul, div_pow (lam / mu) _ q,
    completeHomogPoly_eq_sum_elemSymmPoly, ← mul_assoc]
  rfl

end ClassicalPowerOfD

/-! ### 2. Fully Pooled Power-of-$N$ ($d = N$) Geometric Law and Global Stochastic Dominance -/

section FullPoolingAndDominance

private lemma prod_fin_eq_of_eq_one {m : ℕ} (hm : m = 1) {f : Fin m → ℝ} {b : ℝ}
    (hf : ∀ i, f i = b) : (∏ i : Fin m, f i) = b := by subst hm; rw [Fin.prod_univ_one, hf 0]

private lemma completeHomogPoly_eq_pow_of_eq_one {m : ℕ} (hm : m = 1) (q : ℕ)
    {x : Fin m → ℝ} {a : ℝ} (hx : ∀ i, x i = a) : completeHomogPoly m q x = a ^ q := by
  subst hm; rw [completeHomogPoly_one_left, hx 0]

/-- Empty-system stationary probability $1 - \lambda / \mu$ under full pooling ($d = N \ge 1$). -/
@[simp]
theorem hyperCocQueuePMF_fullPool_zero_toReal {N : ℕ} (hN : 1 ≤ N) {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) :
    (hyperCocQueuePMF N N lam mu hN le_rfl hlam hlt 0).toReal = 1 - lam / mu := by
  rw [hyperCocQueuePMF_uniformHyperPolicy_zero_toReal hN le_rfl hlam hlt]
  exact prod_fin_eq_of_eq_one (by omega) fun i ↦ by simp [show i.val = 0 by omega]

/-- Geometric stationary queue-length distribution $(1 - \lambda / \mu) (\lambda / \mu)^q$ under
full pooling ($d = N \ge 1$, $0 < \lambda < \mu$). -/
theorem hyperCocQueuePMF_fullPool_apply_toReal {N : ℕ} (hN : 1 ≤ N) {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    (hyperCocQueuePMF N N lam mu hN le_rfl hlam hlt q).toReal =
      (1 - lam / mu) * (lam / mu) ^ q := by
  rw [hyperCocQueuePMF_apply_toReal_eq_completeHomogPoly hN le_rfl hlam hlt q,
    hyperCocQueuePMF_fullPool_zero_toReal hN hlam hlt]
  congr 1
  exact completeHomogPoly_eq_pow_of_eq_one (by omega) q fun i ↦ by simp [show i.val = 0 by omega]

/-- Geometric stationary upper-tail probability $(\lambda / \mu)^q$ under full pooling ($d = N$). -/
@[simp]
theorem hyperCocQueueMeasure_fullPool_Ici_toReal {N : ℕ} (hN : 1 ≤ N) {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    ((hyperCocQueueMeasure N N lam mu hN le_rfl hlam hlt) (Set.Ici q)).toReal =
      (lam / mu) ^ q := by
  have hmu : 0 < mu := hlam.trans hlt
  have hrho_nn : 0 ≤ lam / mu := (div_pos hlam hmu).le
  have hrho_lt : lam / mu < 1 := (div_lt_one hmu).mpr hlt
  rw [hyperCocQueueMeasure_def, pmf_toMeasure_Ici_toReal]
  have hterm : ∀ k : ℕ, (hyperCocQueuePMF N N lam mu hN le_rfl hlam hlt (q + k)).toReal =
      ((1 - lam / mu) * (lam / mu) ^ q) * (lam / mu) ^ k := fun k ↦ by
    rw [hyperCocQueuePMF_fullPool_apply_toReal hN hlam hlt (q + k), pow_add, mul_assoc]
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hrho_nn hrho_lt]
  rw [mul_comm (1 - lam / mu), mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hrho_lt).ne', mul_one]

/-- Peeling off the final job in `alphaCoeff` gives $\alpha_{q-1}(P) \le N \cdot \alpha_q(P)$ for
every edge selection probability distribution $P$ on `ServerPair N` and every $q \ge 1$. -/
theorem alphaCoeff_pred_le_mul_alphaCoeff {N : ℕ} {P : ServerPair N → ℝ} (hP : IsProbDist P)
    {q : ℕ} (hq : 1 ≤ q) :
    alphaCoeff N P (q - 1) ≤ (N : ℝ) * alphaCoeff N P q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  simp only [Nat.add_sub_cancel]
  have hN_pos : (0 : ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_server_of_isProbDist hP)
  rw [alphaCoeff_def N P (k + 1),
    ← (Fin.snocEquiv fun _ : Fin (k + 1) ↦ ServerPair N).sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ (e : ServerPair N) (c₀ : Fin k → ServerPair N),
      (∏ i : Fin k, P (c₀ i) /
          (((Finset.univ.filter (fun j : Fin k ↦ j ≤ i)).biUnion
            (fun j ↦ pairServers (c₀ j))).card : ℝ)) * (P e / (N : ℝ)) ≤
        ∏ i : Fin (k + 1),
          P (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ ServerPair N) (e, c₀) i) /
            (((Finset.univ.filter (fun j : Fin (k + 1) ↦ j ≤ i)).biUnion
              (fun j ↦ pairServers
                (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ ServerPair N) (e, c₀) j))).card : ℝ) := by
    intro e c₀
    let c : Fin (k + 1) → ServerPair N :=
      Fin.snocEquiv (fun _ : Fin (k + 1) ↦ ServerPair N) (e, c₀)
    have hc_def : c = Fin.snoc (α := fun _ ↦ ServerPair N) c₀ e := rfl
    change _ ≤ ∏ i : Fin (k + 1), P (c i) /
      (((Finset.univ.filter (fun j : Fin (k + 1) ↦ j ≤ i)).biUnion
        (fun j ↦ pairServers (c j))).card : ℝ)
    rw [Fin.prod_univ_castSucc]
    have hinit : (∏ i : Fin k, P (c i.castSucc) /
        (((Finset.univ.filter (fun j : Fin (k + 1) ↦ j ≤ i.castSucc)).biUnion
          (fun j ↦ pairServers (c j))).card : ℝ)) =
        ∏ i : Fin k, P (c₀ i) /
          (((Finset.univ.filter (fun j : Fin k ↦ j ≤ i)).biUnion
            (fun j ↦ pairServers (c₀ j))).card : ℝ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hci : c i.castSucc = c₀ i := by simp [hc_def]
      rw [hci]; congr 3; ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hji, hv⟩ ↦ ?_, fun ⟨j', hj'i, hv⟩ ↦
        ⟨j'.castSucc, Fin.castSucc_le_castSucc_iff.mpr hj'i, by simpa [hc_def] using hv⟩⟩
      let j' : Fin k := ⟨j.val, lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hji) i.isLt⟩
      have hj_eq : j = j'.castSucc := Fin.ext rfl
      rw [hj_eq] at hv
      exact ⟨j', Fin.le_iff_val_le_val.mpr hji, by simpa [hc_def] using hv⟩
    have hlast : c (Fin.last k) = e := by simp [hc_def]
    rw [hinit, hlast]
    refine mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun i _ ↦ div_nonneg (hP.nonneg _) (Nat.cast_nonneg _))
    exact div_le_div_of_nonneg_left (hP.nonneg e)
      (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_two
        (two_le_card_biUnion_pairServers c (Fin.last k))))
      (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun (e : ServerPair N) _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun (c₀ : Fin k → ServerPair N) _ ↦ hinner e c₀
  have hlhs : (∑ e : ServerPair N, ∑ c₀ : Fin k → ServerPair N,
      (∏ i : Fin k, P (c₀ i) /
        (((Finset.univ.filter (fun j : Fin k ↦ j ≤ i)).biUnion
          (fun j ↦ pairServers (c₀ j))).card : ℝ)) * (P e / (N : ℝ))) =
      alphaCoeff N P k / (N : ℝ) := by
    simp_rw [← Finset.sum_mul, ← alphaCoeff_def N P k, ← Finset.mul_sum, ← Finset.sum_div,
      hP.sum_eq_one, mul_one_div]
  rw [hlhs, div_le_iff₀ hN_pos] at hsum_le
  linarith

/-- For every edge selection probability distribution $P$ on `ServerPair N` and every $q \ge 1$,
$\alpha_{q-1}(P) / \alpha_q(P) \le N$. -/
theorem alphaCoeff_div_le_server_count {N : ℕ} {P : ServerPair N → ℝ} (hP : IsProbDist P)
    {q : ℕ} (hq : 1 ≤ q) : alphaCoeff N P (q - 1) / alphaCoeff N P q ≤ (N : ℝ) :=
  (div_le_iff₀ (alphaCoeff_pos hP q)).mpr (alphaCoeff_pred_le_mul_alphaCoeff hP hq)

private lemma alphaCoeff_le_pow_mul_add {N : ℕ} {P : ServerPair N → ℝ} (hP : IsProbDist P)
    (l m : ℕ) : alphaCoeff N P l ≤ (N : ℝ) ^ m * alphaCoeff N P (l + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := alphaCoeff_pred_le_mul_alphaCoeff hP (Nat.le_add_left 1 (l + m))
    simp only [Nat.add_sub_cancel] at hstep
    calc alphaCoeff N P l ≤ (N : ℝ) ^ m * alphaCoeff N P (l + m) := ih
      _ ≤ (N : ℝ) ^ m * ((N : ℝ) * alphaCoeff N P (l + m + 1)) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg (Nat.cast_nonneg N) m)
      _ = (N : ℝ) ^ (m + 1) * alphaCoeff N P (l + (m + 1)) := by
          rw [pow_succ, ← Nat.add_assoc]; ring

/-- Lower bound $(\lambda / \mu)^q \le \mathrm{cocTailProb}\,N\,\lambda\,\mu\,P\,q$ for every stable
weighted power-of-two policy $P$ and $q \in \mathbb{N}$. -/
theorem le_cocTailProb_of_isCocStable {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (q : ℕ) :
    (lam / mu) ^ q ≤ cocTailProb N lam mu P q := by
  rw [cocTailProb_def]
  have hrho_nn : 0 ≤ (lam / mu) ^ q := pow_nonneg (div_nonneg hStab.lam_pos.le hStab.mu_pos.le) q
  have hx_nn : 0 ≤ (N : ℝ) * lam / mu :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N) hStab.lam_pos.le) hStab.mu_pos.le
  have hsum := summable_alphaCoeff_mul_pow hP hStab
  have hden_pos : 0 < ∑' k : ℕ, alphaCoeff N P k * ((N : ℝ) * lam / mu) ^ k :=
    tsum_cocUnnormWeight_eq_tsum_alphaCoeff hP hStab ▸ tsum_cocUnnormWeight_pos hP hStab
  rw [le_div_iff₀ hden_pos, ← tsum_mul_left]
  refine (hsum.mul_left ((lam / mu) ^ q)).tsum_le_tsum (fun k ↦ ?_)
    (hsum.comp_injective (add_right_injective q))
  have hk_bound := Nat.add_comm k q ▸ alphaCoeff_le_pow_mul_add hP k q
  calc (lam / mu) ^ q * (alphaCoeff N P k * ((N : ℝ) * lam / mu) ^ k)
      = alphaCoeff N P k * ((lam / mu) ^ q * ((N : ℝ) * lam / mu) ^ k) := by ring
    _ ≤ ((N : ℝ) ^ q * alphaCoeff N P (q + k)) *
          ((lam / mu) ^ q * ((N : ℝ) * lam / mu) ^ k) :=
        mul_le_mul_of_nonneg_right hk_bound (mul_nonneg hrho_nn (pow_nonneg hx_nn k))
    _ = alphaCoeff N P (q + k) * (((N : ℝ) * (lam / mu)) ^ q * ((N : ℝ) * lam / mu) ^ k) := by
        rw [mul_pow]; ring
    _ = alphaCoeff N P (q + k) * ((N : ℝ) * lam / mu) ^ (q + k) := by
        rw [← mul_div_assoc (N : ℝ) lam mu, pow_add]

/-- **Global stochastic dominance of full pooling ($d = N$) over every stable power-of-two policy.**
For any $N$-server stable weighted power-of-two policy $P$, `hyperCocQueueMeasure N N lam mu ...`
stochastically dominates `cocQueueMeasure N lam mu P hP hStab`. -/
theorem isStochasticallyDominated_fullPool_cocQueueMeasure {N : ℕ} {lam mu : ℝ}
    {P : ServerPair N → ℝ} (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    IsStochasticallyDominated
      (hyperCocQueueMeasure N N lam mu
        (Nat.one_le_of_lt (two_le_server_of_isProbDist hP))
        le_rfl hStab.lam_pos (hStab.lam_lt_mu hP))
      (cocQueueMeasure N lam mu P hP hStab) := by
  rw [hyperCocQueueMeasure_def, cocQueueMeasure_def, isStochasticallyDominated_pmf_nat_iff]
  intro q
  rw [← hyperCocQueueMeasure_def, ← cocQueueMeasure_def,
    hyperCocQueueMeasure_fullPool_Ici_toReal, cocQueueMeasure_Ici_toReal]
  exact le_cocTailProb_of_isCocStable hP hStab q

/-- Four-server specialization ($N = d = 4$): classical power-of-$4$ sampling stochastically
dominates `cocQueueMeasure 4 lam mu P hP hStab` for every stable policy $P$ on $4$ servers. -/
theorem isStochasticallyDominated_fullPool_four_cocQueueMeasure {lam mu : ℝ}
    {P : ServerPair 4 → ℝ} (hP : IsProbDist P) (hStab : IsCocStable 4 lam mu P) :
    IsStochasticallyDominated
      (hyperCocQueueMeasure 4 4 lam mu
        (by decide : 1 ≤ 4) le_rfl hStab.lam_pos (hStab.lam_lt_mu hP))
      (cocQueueMeasure 4 lam mu P hP hStab) :=
  isStochasticallyDominated_fullPool_cocQueueMeasure hP hStab

end FullPoolingAndDominance


end Papers.arxiv_2111_05777

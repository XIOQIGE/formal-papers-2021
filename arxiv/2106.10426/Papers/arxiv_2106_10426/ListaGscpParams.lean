module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yandong Shi, Hayoung Choi, Yuanming Shi,
   Yong Zhou, "Algorithm Unrolling for Massive Access via Deep Neural Network with Theoretical
   Guarantee", arXiv:2106.10426 (v1), https://arxiv.org/abs/2106.10426. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10426.Coherence
public import Papers.arxiv_2106_10426.Networks

/-!
# MSTO Row-Norm Identity, Dataset Error Supremum, and LISTA-GSCP Good Parameters

Formalizes Section IV-A–B prerequisites for Theorem 2 (`thm:convergence1`) of Shi, Choi, Shi, and
Zhou (`arXiv:2106.10426v1`):
- the repaired MSTO row-norm lemma (`rowL2Norm_msto_eq_max`, `rowL2Norm_msto_eq_sub`) and
  inactive-row counterexample (`erratum1_msto_rowL2Norm_sub_counterexample`) for Erratum 1;
- the layer-wise dataset mixed `\ell_{2,1}` error supremum `supListaGscpL21Err`;
- uniform weight bounds via `minGoodWeightMaxNorm S`, `weightSeqL21Sup W`, and
  `weightSeqColL21Sup W`;
- Definition 2 (`def:good1`): `ListaGscpGoodParameters`, `ListaGscpGoodParametersCol`, and
  existence of good parameters (`exists_listaGscpGoodParameters`,
  `exists_listaGscpGoodParametersCol`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10426.rowL2Norm_msto_eq_max`,
  `Papers.arxiv_2106_10426.rowL2Norm_msto_eq_sub`,
  `Papers.arxiv_2106_10426.erratum1_msto_rowL2Norm_sub_counterexample`.
- `Papers.arxiv_2106_10426.supListaGscpL21Err`,
  `Papers.arxiv_2106_10426.bddAbove_listaGscpL21Err_image`,
  `Papers.arxiv_2106_10426.supListaGscpL21Err_zero_le`.
- `Papers.arxiv_2106_10426.minGoodWeightMaxNorm`,
  `Papers.arxiv_2106_10426.minGoodWeightMaxNorm_pos`,
  `Papers.arxiv_2106_10426.nonempty_and_colEuclidean_ne_zero_of_generalizedMutualCoherence_pos`.
- `Papers.arxiv_2106_10426.weightSeqL21Sup`,
  `Papers.arxiv_2106_10426.colL2Norm_eq_norm_colEuclidean`,
  `Papers.arxiv_2106_10426.colL2L1Norm_eq_sum_colEuclidean`,
  `Papers.arxiv_2106_10426.weightSeqColL21Sup`,
  `Papers.arxiv_2106_10426.ListaGscpGoodParameters`,
  `Papers.arxiv_2106_10426.ListaGscpGoodParametersCol`,
  `Papers.arxiv_2106_10426.goodListaGscpTheta`,
  `Papers.arxiv_2106_10426.goodListaGscpColTheta`,
  `Papers.arxiv_2106_10426.exists_listaGscpGoodParameters`,
  `Papers.arxiv_2106_10426.exists_listaGscpGoodParametersCol`.

## Source correspondence & errata

Corresponds to `LISTA.tex` (`arXiv:2106.10426v1`):
- Section IV-A, Definition 2 (`\label{def:good1}`, lines 719–730): `ListaGscpGoodParameters` and
  `ListaGscpGoodParametersCol`.
- Section IV-B, unnumbered MSTO Lemma (lines 754–760):
  **Erratum 1**: `\psi(\eta_\theta(\tilde{X})) = \psi(\tilde{X}) - \theta^k e` has a
  superscript typo `\theta^k` for `\theta` and omits `max(·, 0)` clamping on rows with norm
  at most `\theta`. Disproved by `erratum1_msto_rowL2Norm_sub_counterexample` and repaired by
  `rowL2Norm_msto_eq_max` and `rowL2Norm_msto_eq_sub`.
-/

public section

namespace Papers.arxiv_2106_10426

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

section MstoRowNorm

/-- Repaired MSTO row-norm identity (`LISTA.tex` lines 754–760, Erratum 1): for `0 ≤ θ`, the `i`-th
row Euclidean norm after `msto θ` equals `max (X.rowL2Norm i - θ) 0`. -/
theorem rowL2Norm_msto_eq_max {m n : Type*} [Fintype m] [Fintype n]
    {θ : ℝ} (hθ : 0 ≤ θ) (X : Matrix m n ℝ) (i : m) :
    (msto θ X).rowL2Norm i = max (X.rowL2Norm i - θ) 0 := by
  rcases le_or_gt (X.rowL2Norm i) θ with hle | hlt
  · have hm0 : msto θ X i = 0 := msto_row_eq_zero_of_le X hle
    rw [(Matrix.rowL2Norm_eq_zero_iff (msto θ X) i).mpr hm0, max_eq_right (sub_nonpos.mpr hle)]
  · have hpos : 0 < X.rowL2Norm i := hθ.trans_lt hlt
    rw [rowL2Norm_eq_norm_rowVec, msto_row_eq_of_lt X hpos hlt, norm_smul,
      ← rowL2Norm_eq_norm_rowVec]
    have h1 : 0 < 1 - θ / X.rowL2Norm i := by
      have : θ / X.rowL2Norm i < 1 := (div_lt_one hpos).mpr hlt
      linarith
    rw [Real.norm_of_nonneg h1.le, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne',
      max_eq_left (sub_nonneg.mpr hlt.le)]

/-- Active-row corollary of `rowL2Norm_msto_eq_max`: when `0 ≤ θ ≤ X.rowL2Norm i`,
`(msto θ X).rowL2Norm i = X.rowL2Norm i - θ`. -/
theorem rowL2Norm_msto_eq_sub {m n : Type*} [Fintype m] [Fintype n]
    {θ : ℝ} (hθ : 0 ≤ θ) {X : Matrix m n ℝ} {i : m} (hi : θ ≤ X.rowL2Norm i) :
    (msto θ X).rowL2Norm i = X.rowL2Norm i - θ := by
  rw [rowL2Norm_msto_eq_max hθ]
  exact max_eq_left (sub_nonneg.mpr hi)

/-- Counterexample to the unnumbered MSTO Lemma (`LISTA.tex` lines 754–760, Erratum 1): for a
realified 1-group-sparse signal `X` with `(X, 0) ∈ signalNoiseClass 1 1 0` and `θ = 1 / 2 > 0`,
the active row satisfies `(msto θ X).rowL2Norm i = X.rowL2Norm i - θ`, whereas every zero row
has `(msto θ X).rowL2Norm i = 0 ≠ -1 / 2 = X.rowL2Norm i - θ`. -/
theorem erratum1_msto_rowL2Norm_sub_counterexample :
    ∃ (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ) (θ : ℝ),
      0 < θ ∧
      (X, (0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ)) ∈
        signalNoiseClass (p := Fin 2 ⊕ Fin 2) (q := Fin 2 ⊕ Fin 2) (r := Fin 2) 1 1 0 ∧
      (∃ i : Fin 2 ⊕ Fin 2, (msto θ X).rowL2Norm i = X.rowL2Norm i - θ) ∧
      (∃ i : Fin 2 ⊕ Fin 2, (msto θ X).rowL2Norm i ≠ X.rowL2Norm i - θ) := by
  let Xc : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 0
  let X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ := realifyMat Xc
  have hnorm_inl0 : X.rowL2Norm (Sum.inl 0) = 1 := by
    rw [← sq_eq_sq₀ (Matrix.rowL2Norm_nonneg X _) zero_le_one, Matrix.rowL2Norm_sq]
    simp [X, Xc, Fin.sum_univ_two]
  have hrow_zero {i : Fin 2 ⊕ Fin 2} (hi : i ≠ Sum.inl 0) : X i = 0 := by
    ext j
    rcases i with i | i <;> fin_cases i <;> fin_cases j <;> simp_all [X, Xc]
  have hnorm_other {i : Fin 2 ⊕ Fin 2} (hi : i ≠ Sum.inl 0) : X.rowL2Norm i = 0 :=
    (Matrix.rowL2Norm_eq_zero_iff X i).mpr (hrow_zero hi)
  have hmem : (X, (0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ)) ∈
      signalNoiseClass (p := Fin 2 ⊕ Fin 2) (q := Fin 2 ⊕ Fin 2) (r := Fin 2) 1 1 0 := by
    rw [mem_signalNoiseClass_iff]
    refine ⟨fun i ↦ ?_, ?_, by simp⟩
    · by_cases hi : i = Sum.inl 0
      · subst hi; rw [hnorm_inl0]
      · rw [hnorm_other hi]; exact zero_le_one
    · have hsub : X.nonzeroRowFinset ⊆ {Sum.inl 0} := by
        intro i hi
        rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero] at hi
        by_contra hne
        exact hi (hrow_zero (Finset.notMem_singleton.mp hne))
      exact (Finset.card_le_card hsub).trans (by simp)
  refine ⟨X, 1 / 2, by norm_num, hmem, ?_, ?_⟩
  · refine ⟨Sum.inl 0, ?_⟩
    rw [rowL2Norm_msto_eq_sub (by norm_num) (by rw [hnorm_inl0]; norm_num), hnorm_inl0]
  · refine ⟨Sum.inl 1, ?_⟩
    have hne : (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ Sum.inl 0 := by decide
    rw [rowL2Norm_msto_eq_max (by norm_num), hnorm_other hne]
    norm_num

end MstoRowNorm

section DatasetSupremum

variable {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]

/-- Dataset-wide supremum of the mixed `\ell_{2,1}` estimation error at layer `k` of LISTA-GSCP
over `signalNoiseClass β s σ`. -/
noncomputable def supListaGscpL21Err (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) (β : ℝ) (s : ℕ) (σ : ℝ) (k : ℕ) : ℝ :=
  sSup ((fun pair : Matrix q r ℝ × Matrix p r ℝ ↦
    (listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k - pair.1).rowL2L1Norm) ''
    signalNoiseClass β s σ)

/-- Definitional formula for `supListaGscpL21Err`. -/
lemma supListaGscpL21Err_def (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) (β : ℝ) (s : ℕ) (σ : ℝ) (k : ℕ) :
    supListaGscpL21Err (r := r) S W theta β s σ k =
      sSup ((fun pair : Matrix q r ℝ × Matrix p r ℝ ↦
        (listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k - pair.1).rowL2L1Norm) ''
        signalNoiseClass β s σ) := by
  rfl

/-- Nonemptiness of the dataset error image when `0 ≤ β` and `0 ≤ σ`. -/
lemma nonempty_listaGscpL21Err_image (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) {β σ : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (s k : ℕ) :
    ((fun pair : Matrix q r ℝ × Matrix p r ℝ ↦
      (listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k - pair.1).rowL2L1Norm) ''
      signalNoiseClass β s σ).Nonempty :=
  ⟨_, ⟨((0 : Matrix q r ℝ), (0 : Matrix p r ℝ)), zero_mem_signalNoiseClass hβ hσ s, rfl⟩⟩

private lemma exists_frobenius_bound_listaGSCPIter (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) {β σ : ℝ} (hβ : 0 ≤ β) (s k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ pair ∈ signalNoiseClass (p := p) (q := q) (r := r) β s σ,
      ‖listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k‖ ≤ B := by
  induction k with
  | zero =>
    exact ⟨0, le_rfl, fun _ _ ↦ by simp [listaGSCPIter_zero]⟩
  | succ k ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    let BQ : ℝ := B + ‖(W k)ᵀ‖ * (‖S‖ * ((s : ℝ) * β) + max σ 0 + ‖S‖ * B)
    have hBQ0 : 0 ≤ BQ := by positivity
    let B' : ℝ := (Fintype.card q : ℝ) * (|theta k| + BQ)
    refine ⟨B', by positivity, fun pair hmem ↦ ?_⟩
    set Xk := listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k
    set Q := Xk + (W k)ᵀ * (S * pair.1 + pair.2 - S * Xk)
    have hX1 : ‖pair.1‖ ≤ (s : ℝ) * β :=
      (frobenius_norm_le_rowL2L1Norm pair.1).trans
        (rowL2L1Norm_le_of_mem_signalNoiseClass hβ hmem)
    have hZ : ‖pair.2‖ ≤ max σ 0 :=
      ((mem_signalNoiseClass_iff (X := pair.1) (Z := pair.2)).mp hmem).2.2.trans
        (le_max_left σ 0)
    have hQ : ‖Q‖ ≤ BQ := by
      have hsub : ‖S * pair.1 + pair.2 - S * Xk‖ ≤
          ‖S‖ * ((s : ℝ) * β) + max σ 0 + ‖S‖ * B := by
        calc
          ‖S * pair.1 + pair.2 - S * Xk‖
              ≤ ‖S * pair.1 + pair.2‖ + ‖S * Xk‖ := norm_sub_le _ _
          _ ≤ (‖S * pair.1‖ + ‖pair.2‖) + ‖S * Xk‖ := by gcongr; exact norm_add_le _ _
          _ ≤ (‖S‖ * ‖pair.1‖ + ‖pair.2‖) + ‖S‖ * ‖Xk‖ := by
              gcongr <;> exact Matrix.frobenius_norm_mul _ _
          _ ≤ ‖S‖ * ((s : ℝ) * β) + max σ 0 + ‖S‖ * B := by
              gcongr
              exact hB pair hmem
      calc
        ‖Q‖ ≤ ‖Xk‖ + ‖(W k)ᵀ * (S * pair.1 + pair.2 - S * Xk)‖ := norm_add_le _ _
        _ ≤ B + ‖(W k)ᵀ‖ * ‖S * pair.1 + pair.2 - S * Xk‖ := by
            gcongr
            exacts [hB pair hmem, Matrix.frobenius_norm_mul _ _]
        _ ≤ BQ := by
            dsimp only [BQ]
            gcongr
    rw [listaGSCPIter_succ]
    refine (frobenius_norm_le_rowL2L1Norm (msto (theta k) Q)).trans ?_
    rw [Matrix.rowL2L1Norm_def]
    calc
      ∑ i : q, (msto (theta k) Q).rowL2Norm i
          ≤ ∑ _i : q, (|theta k| + BQ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have htri : (msto (theta k) Q).rowL2Norm i ≤
            ‖(msto (theta k) Q).rowVec i - Q.rowVec i‖ + Q.rowL2Norm i := by
          rw [rowL2Norm_eq_norm_rowVec, rowL2Norm_eq_norm_rowVec]
          have := norm_add_le ((msto (theta k) Q).rowVec i - Q.rowVec i) (Q.rowVec i)
          simpa [sub_add_cancel] using this
        exact htri.trans (add_le_add (norm_rowVec_msto_sub_le (theta k) Q i)
          ((rowL2Norm_le_frobenius Q i).trans hQ))
      _ = B' := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B']

/-- Boundedness above of the dataset mixed `\ell_{2,1}` error image at every layer `k`. -/
theorem bddAbove_listaGscpL21Err_image (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) {β σ : ℝ} (hβ : 0 ≤ β) (s k : ℕ) :
    BddAbove ((fun pair : Matrix q r ℝ × Matrix p r ℝ ↦
      (listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k - pair.1).rowL2L1Norm) ''
      signalNoiseClass β s σ) := by
  obtain ⟨B, _, hB⟩ := exists_frobenius_bound_listaGSCPIter (r := r) S W theta hβ s k
  refine ⟨(Fintype.card q : ℝ) * B + (s : ℝ) * β, ?_⟩
  rintro _ ⟨pair, hmem, rfl⟩
  have hXk_l21 : (listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k).rowL2L1Norm ≤
      (Fintype.card q : ℝ) * B := by
    rw [Matrix.rowL2L1Norm_def]
    calc
      ∑ i : q, (listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k).rowL2Norm i
          ≤ ∑ _i : q, B :=
        Finset.sum_le_sum fun i _ ↦ (rowL2Norm_le_frobenius _ i).trans (hB pair hmem)
      _ = (Fintype.card q : ℝ) * B := by simp [nsmul_eq_mul]
  calc
    (listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k - pair.1).rowL2L1Norm
        = (listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k + (-pair.1)).rowL2L1Norm := by
          rw [sub_eq_add_neg]
    _ ≤ (listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k).rowL2L1Norm +
          (-pair.1).rowL2L1Norm := Matrix.rowL2L1Norm_add_le _ _
    _ = (listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k).rowL2L1Norm +
          pair.1.rowL2L1Norm := by rw [Matrix.rowL2L1Norm_neg]
    _ ≤ (Fintype.card q : ℝ) * B + (s : ℝ) * β :=
          add_le_add hXk_l21 (rowL2L1Norm_le_of_mem_signalNoiseClass hβ hmem)

/-- Nonnegativity of `supListaGscpL21Err`. -/
lemma supListaGscpL21Err_nonneg (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) (β : ℝ) (s : ℕ) (σ : ℝ) (k : ℕ) :
    0 ≤ supListaGscpL21Err (r := r) S W theta β s σ k := by
  rw [supListaGscpL21Err_def]
  exact Real.sSup_nonneg (by rintro _ ⟨pair, _, rfl⟩; exact Matrix.rowL2L1Norm_nonneg _)

/-- Every sample error in `signalNoiseClass β s σ` is bounded by `supListaGscpL21Err`. -/
theorem rowL2L1Norm_le_supListaGscpL21Err (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) {β σ : ℝ} (hβ : 0 ≤ β) {s : ℕ} (k : ℕ)
    {pair : Matrix q r ℝ × Matrix p r ℝ} (hmem : pair ∈ signalNoiseClass β s σ) :
    (listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k - pair.1).rowL2L1Norm ≤
      supListaGscpL21Err (r := r) S W theta β s σ k :=
  le_csSup (bddAbove_listaGscpL21Err_image (r := r) S W theta hβ s k)
    (Set.mem_image_of_mem _ hmem)

/-- Upper-bound characterization of `supListaGscpL21Err`. -/
theorem supListaGscpL21Err_le_iff (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) {β σ : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (s k : ℕ) {C : ℝ} :
    supListaGscpL21Err (r := r) S W theta β s σ k ≤ C ↔
      ∀ pair ∈ signalNoiseClass (p := p) (q := q) (r := r) β s σ,
        (listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k - pair.1).rowL2L1Norm ≤ C := by
  refine ⟨fun h pair hmem ↦
    (rowL2L1Norm_le_supListaGscpL21Err (r := r) S W theta hβ k hmem).trans h, fun h ↦ ?_⟩
  rw [supListaGscpL21Err_def]
  refine csSup_le (nonempty_listaGscpL21Err_image (r := r) S W theta hβ hσ s k) ?_
  rintro _ ⟨pair, hmem, rfl⟩
  exact h pair hmem

/-- Initial error bound `supListaGscpL21Err ... 0 ≤ s * β` from `X^0 = 0`. -/
theorem supListaGscpL21Err_zero_le (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) {β σ : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (s : ℕ) :
    supListaGscpL21Err (r := r) S W theta β s σ 0 ≤ (s : ℝ) * β := by
  rw [supListaGscpL21Err_le_iff (r := r) S W theta hβ hσ s 0]
  intro pair hmem
  simpa [listaGSCPIter_zero] using rowL2L1Norm_le_of_mem_signalNoiseClass hβ hmem

end DatasetSupremum

section GoodParameters

/-- Minimum `Matrix.entryMaxNorm` achieved on `S.optimalCoherenceWeights`. -/
noncomputable def minGoodWeightMaxNorm {p q : Type*} [Fintype p] [Finite q]
    (S : Matrix p q ℝ) : ℝ :=
  sInf ((fun W : Matrix p q ℝ ↦ W.entryMaxNorm) ''
    {W : Matrix p q ℝ | Wᵀ ∈ S.optimalCoherenceWeights})

/-- Definitional formula for `minGoodWeightMaxNorm`. -/
lemma minGoodWeightMaxNorm_def {p q : Type*} [Fintype p] [Finite q] (S : Matrix p q ℝ) :
    minGoodWeightMaxNorm S =
      sInf ((fun W : Matrix p q ℝ ↦ W.entryMaxNorm) ''
        {W : Matrix p q ℝ | Wᵀ ∈ S.optimalCoherenceWeights}) := by rfl

private lemma bddBelow_entryMaxNorm_optimal {p q : Type*} [Fintype p] [Finite q]
    (S : Matrix p q ℝ) :
    BddBelow ((fun W : Matrix p q ℝ ↦ W.entryMaxNorm) ''
      {W : Matrix p q ℝ | Wᵀ ∈ S.optimalCoherenceWeights}) :=
  ⟨0, by rintro _ ⟨W, _, rfl⟩; exact Matrix.entryMaxNorm_nonneg W⟩

/-- Every good weight matrix in `goodWeightSet S` has `W.entryMaxNorm = minGoodWeightMaxNorm S`. -/
theorem entryMaxNorm_eq_minGoodWeightMaxNorm_of_mem_goodWeightSet {p q : Type*}
    [Fintype p] [Finite q] {W S : Matrix p q ℝ} (hW : W ∈ goodWeightSet S) :
    W.entryMaxNorm = minGoodWeightMaxNorm S := by
  rw [mem_goodWeightSet_iff] at hW
  refine le_antisymm (le_csInf ⟨_, ⟨W, hW.1, rfl⟩⟩ ?_)
    (csInf_le (bddBelow_entryMaxNorm_optimal S) ⟨W, hW.1, rfl⟩)
  rintro _ ⟨W', hW', rfl⟩
  exact hW.2 W' hW'

/-- Positive `minGoodWeightMaxNorm S` when `q` is nonempty finite and columns are nonzero. -/
theorem minGoodWeightMaxNorm_pos {p q : Type*} [Fintype p] [Finite q] [Nonempty q]
    {S : Matrix p q ℝ} (hnz : ∀ j : q, Matrix.colEuclidean S j ≠ 0) :
    0 < minGoodWeightMaxNorm S := by
  obtain ⟨W, hW⟩ := nonempty_goodWeightSet hnz
  rw [← entryMaxNorm_eq_minGoodWeightMaxNorm_of_mem_goodWeightSet hW]
  let i₀ : q := Classical.arbitrary q
  have hadm := (isUnitDiagQuasiInverse_transpose_iff W S).mp
    (isUnitDiagQuasiInverse_of_mem_goodWeightSet hW) i₀
  have h1 := hadm.symm.trans_le ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (colNorm_le_card_mul_entryMaxNorm W i₀) (norm_nonneg _)))
  by_contra hle
  rw [le_antisymm (not_lt.mp hle) (Matrix.entryMaxNorm_nonneg W), mul_zero, zero_mul] at h1
  linarith

/-- Positive `S.generalizedMutualCoherence` implies `Nonempty q` and nonzero columns of `S`. -/
theorem nonempty_and_colEuclidean_ne_zero_of_generalizedMutualCoherence_pos {p q : Type*}
    [Fintype p] [Finite q] {S : Matrix p q ℝ} (hμ : 0 < S.generalizedMutualCoherence) :
    Nonempty q ∧ ∀ j : q, Matrix.colEuclidean S j ≠ 0 := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · by_contra hq
    rw [not_nonempty_iff] at hq
    have h0 : S.IsUnitDiagQuasiInverse (0 : Matrix q p ℝ) := fun i ↦ (IsEmpty.false i).elim
    have hcoh : ((0 : Matrix q p ℝ) * S).offDiagMax = 0 :=
      le_antisymm ((Matrix.offDiagMax_le_iff _ le_rfl).mpr fun i ↦ (IsEmpty.false i).elim)
        (Matrix.offDiagMax_nonneg _)
    linarith [(Matrix.generalizedMutualCoherence_le_offDiagMax h0).trans_eq hcoh]
  · have hemp : {c : ℝ | ∃ V : Matrix q p ℝ,
        S.IsUnitDiagQuasiInverse V ∧ c = (V * S).offDiagMax} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro c ⟨V, hV, _⟩
      have hjj := hV j
      have hrow : ∀ r : p, S r j = 0 := fun r ↦ by
        have h := congrFun (congrArg (fun v : EuclideanSpace ℝ p ↦ (v : p → ℝ)) hj) r
        simpa [Matrix.colEuclidean_apply] using h
      simp [Matrix.mul_apply, hrow] at hjj
    rw [Matrix.generalizedMutualCoherence_def, hemp, Real.sInf_empty] at hμ
    exact lt_irrefl 0 hμ

section WeightNormBounds

/-- Bridges `Matrix.colL2Norm` directly to `‖Matrix.colEuclidean W j‖`. -/
lemma colL2Norm_eq_norm_colEuclidean {p q : Type*} [Fintype p] (W : Matrix p q ℝ) (j : q) :
    W.colL2Norm j = ‖Matrix.colEuclidean W j‖ := by
  rw [Matrix.colL2Norm_def, rowL2Norm_eq_norm_rowVec]
  rfl

variable {p q : Type*} [Fintype p] [Fintype q] {W S : Matrix p q ℝ}

/-- Supremum `C_W = sup_{k ≥ 0} (W k).rowL2L1Norm` over a weight sequence (Definition 2). -/
noncomputable def weightSeqL21Sup (W : ℕ → Matrix p q ℝ) : ℝ :=
  sSup (Set.range fun k ↦ (W k).rowL2L1Norm)

/-- Definitional formula for `weightSeqL21Sup`. -/
lemma weightSeqL21Sup_def (W : ℕ → Matrix p q ℝ) :
    weightSeqL21Sup W = sSup (Set.range fun k ↦ (W k).rowL2L1Norm) := by rfl

/-- Supremum `sup_{k ≥ 0} (W k).colL2L1Norm` over a weight matrix sequence. -/
noncomputable def weightSeqColL21Sup (W : ℕ → Matrix p q ℝ) : ℝ :=
  sSup (Set.range fun k ↦ (W k).colL2L1Norm)

/-- Definitional formula for `weightSeqColL21Sup`. -/
lemma weightSeqColL21Sup_def (W : ℕ → Matrix p q ℝ) :
    weightSeqColL21Sup W = sSup (Set.range fun k ↦ (W k).colL2L1Norm) := by rfl

/-- `W.colL2L1Norm` equals the sum of Euclidean column norms `‖Matrix.colEuclidean W i‖`. -/
theorem colL2L1Norm_eq_sum_colEuclidean (W : Matrix p q ℝ) :
    W.colL2L1Norm = ∑ i : q, ‖Matrix.colEuclidean W i‖ := by
  rw [Matrix.colL2L1Norm_eq_sum_colL2Norm]
  exact Finset.sum_congr rfl fun i _ ↦ colL2Norm_eq_norm_colEuclidean W i

private lemma colL2L1Norm_le_card_mul_entryMaxNorm (W : Matrix p q ℝ) :
    W.colL2L1Norm ≤ (Fintype.card q : ℝ) * Real.sqrt (Fintype.card p) * W.entryMaxNorm := by
  rw [colL2L1Norm_eq_sum_colEuclidean]
  exact (Finset.sum_le_sum fun i _ ↦ colNorm_le_card_mul_entryMaxNorm W i).trans_eq
    (by simp [nsmul_eq_mul, mul_assoc])

/-- Upper bound on `W.rowL2L1Norm` for `W ∈ goodWeightSet S` depending only on `S`. -/
theorem rowL2L1Norm_le_of_mem_goodWeightSet (hW : W ∈ goodWeightSet S) :
    W.rowL2L1Norm ≤
      (Fintype.card p : ℝ) * Real.sqrt (Fintype.card q) * minGoodWeightMaxNorm S := by
  have hmax : Wᵀ.entryMaxNorm = minGoodWeightMaxNorm S :=
    (Matrix.entryMaxNorm_transpose W).trans
      (entryMaxNorm_eq_minGoodWeightMaxNorm_of_mem_goodWeightSet hW)
  simpa [Matrix.colL2L1Norm_def, hmax] using colL2L1Norm_le_card_mul_entryMaxNorm Wᵀ

/-- Upper bound on `W.colL2L1Norm` for `W ∈ goodWeightSet S` depending only on `S`. -/
theorem colL2L1Norm_le_of_mem_goodWeightSet (hW : W ∈ goodWeightSet S) :
    W.colL2L1Norm ≤
      (Fintype.card q : ℝ) * Real.sqrt (Fintype.card p) * minGoodWeightMaxNorm S :=
  (entryMaxNorm_eq_minGoodWeightMaxNorm_of_mem_goodWeightSet hW) ▸
    colL2L1Norm_le_card_mul_entryMaxNorm W

/-- Boundedness above of `Set.range (fun k ↦ (W k).rowL2L1Norm)` for good weight sequences. -/
theorem bddAbove_range_rowL2L1Norm_of_goodWeightSet {W : ℕ → Matrix p q ℝ}
    (hW : ∀ k : ℕ, W k ∈ goodWeightSet S) :
    BddAbove (Set.range fun k ↦ (W k).rowL2L1Norm) :=
  ⟨_, by rintro _ ⟨k, rfl⟩; exact rowL2L1Norm_le_of_mem_goodWeightSet (hW k)⟩

/-- Boundedness above of `Set.range (fun k ↦ (W k).colL2L1Norm)` for good weight sequences. -/
theorem bddAbove_range_colL2L1Norm_of_goodWeightSet {W : ℕ → Matrix p q ℝ}
    (hW : ∀ k : ℕ, W k ∈ goodWeightSet S) :
    BddAbove (Set.range fun k ↦ (W k).colL2L1Norm) :=
  ⟨_, by rintro _ ⟨k, rfl⟩; exact colL2L1Norm_le_of_mem_goodWeightSet (hW k)⟩

/-- `weightSeqL21Sup W` is always nonnegative. -/
lemma weightSeqL21Sup_nonneg (W : ℕ → Matrix p q ℝ) : 0 ≤ weightSeqL21Sup W :=
  Real.sSup_nonneg (by rintro _ ⟨k, rfl⟩; exact Matrix.rowL2L1Norm_nonneg (W k))

/-- `weightSeqColL21Sup W` is always nonnegative. -/
lemma weightSeqColL21Sup_nonneg (W : ℕ → Matrix p q ℝ) : 0 ≤ weightSeqColL21Sup W :=
  Real.sSup_nonneg (by rintro _ ⟨k, rfl⟩; exact Matrix.colL2L1Norm_nonneg (W k))

/-- Every matrix norm `(W k).rowL2L1Norm` in a good weight sequence is bounded by
`weightSeqL21Sup W`. -/
theorem rowL2L1Norm_le_weightSeqL21Sup {W : ℕ → Matrix p q ℝ}
    (hW : ∀ k : ℕ, W k ∈ goodWeightSet S) (k : ℕ) :
    (W k).rowL2L1Norm ≤ weightSeqL21Sup W :=
  le_csSup (bddAbove_range_rowL2L1Norm_of_goodWeightSet hW) ⟨k, rfl⟩

/-- Every column norm sum `(W k).colL2L1Norm` in a good weight sequence is bounded by
`weightSeqColL21Sup W`. -/
theorem colL2L1Norm_le_weightSeqColL21Sup {W : ℕ → Matrix p q ℝ}
    (hW : ∀ k : ℕ, W k ∈ goodWeightSet S) (k : ℕ) :
    (W k).colL2L1Norm ≤ weightSeqColL21Sup W :=
  le_csSup (bddAbove_range_colL2L1Norm_of_goodWeightSet hW) ⟨k, rfl⟩

/-- Uniform `(S)`-only upper bound on `weightSeqL21Sup W` for good weight sequences. -/
theorem weightSeqL21Sup_le_of_goodWeightSet {W : ℕ → Matrix p q ℝ}
    (hW : ∀ k : ℕ, W k ∈ goodWeightSet S) :
    weightSeqL21Sup W ≤
      (Fintype.card p : ℝ) * Real.sqrt (Fintype.card q) * minGoodWeightMaxNorm S :=
  csSup_le (Set.range_nonempty _)
    (by rintro _ ⟨k, rfl⟩; exact rowL2L1Norm_le_of_mem_goodWeightSet (hW k))

/-- Uniform `(S)`-only upper bound on `weightSeqColL21Sup W` for good weight sequences. -/
theorem weightSeqColL21Sup_le_of_goodWeightSet {W : ℕ → Matrix p q ℝ}
    (hW : ∀ k : ℕ, W k ∈ goodWeightSet S) :
    weightSeqColL21Sup W ≤
      (Fintype.card q : ℝ) * Real.sqrt (Fintype.card p) * minGoodWeightMaxNorm S :=
  csSup_le (Set.range_nonempty _)
    (by rintro _ ⟨k, rfl⟩; exact colL2L1Norm_le_of_mem_goodWeightSet (hW k))

end WeightNormBounds

section GoodTheta

variable {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]

/-- Good learning parameters `(W, theta)` for LISTA-GSCP (Definition 2, `\eqref{g1}`). -/
def ListaGscpGoodParameters (S : Matrix p q ℝ) (β : ℝ) (s : ℕ) (σ : ℝ)
    (W : ℕ → Matrix p q ℝ) (theta : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, W k ∈ goodWeightSet S) ∧ (∀ k : ℕ, theta k =
    S.generalizedMutualCoherence * supListaGscpL21Err (r := r) S W theta β s σ k +
      σ * weightSeqL21Sup W)

/-- Weight-set membership extracted from `ListaGscpGoodParameters`. -/
lemma ListaGscpGoodParameters.goodWeight {S : Matrix p q ℝ} {β : ℝ} {s : ℕ} {σ : ℝ}
    {W : ℕ → Matrix p q ℝ} {theta : ℕ → ℝ}
    (h : ListaGscpGoodParameters (r := r) S β s σ W theta) (k : ℕ) :
    W k ∈ goodWeightSet S := h.1 k

/-- Threshold equation extracted from `ListaGscpGoodParameters`. -/
lemma ListaGscpGoodParameters.theta_eq {S : Matrix p q ℝ} {β : ℝ} {s : ℕ} {σ : ℝ}
    {W : ℕ → Matrix p q ℝ} {theta : ℕ → ℝ}
    (h : ListaGscpGoodParameters (r := r) S β s σ W theta) (k : ℕ) :
    theta k = S.generalizedMutualCoherence * supListaGscpL21Err (r := r) S W theta β s σ k +
      σ * weightSeqL21Sup W := h.2 k

/-- Equivalence characterization for `ListaGscpGoodParameters`. -/
lemma listaGscpGoodParameters_iff {S : Matrix p q ℝ} {β : ℝ} {s : ℕ} {σ : ℝ}
    {W : ℕ → Matrix p q ℝ} {theta : ℕ → ℝ} :
    ListaGscpGoodParameters (r := r) S β s σ W theta ↔
      (∀ k : ℕ, W k ∈ goodWeightSet S) ∧ (∀ k : ℕ, theta k =
        S.generalizedMutualCoherence * supListaGscpL21Err (r := r) S W theta β s σ k +
          σ * weightSeqL21Sup W) := by
  rfl

/-- Column-wise good learning parameters for LISTA-GSCP (`\eqref{g1}`, `\eqref{mid2}`, Erratum 3):
replaces `weightSeqL21Sup W` with `weightSeqColL21Sup W = sup_k ‖(W^k)ᵀ‖_{2,1}` to match
the column-norm sum `\sum_{i ∈ I} ‖W^k[:,i]‖_2` (`LISTA.tex:833`). -/
def ListaGscpGoodParametersCol (S : Matrix p q ℝ) (β : ℝ) (s : ℕ) (σ : ℝ)
    (W : ℕ → Matrix p q ℝ) (theta : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, W k ∈ goodWeightSet S) ∧ (∀ k : ℕ, theta k =
    S.generalizedMutualCoherence * supListaGscpL21Err (r := r) S W theta β s σ k +
      σ * weightSeqColL21Sup W)

/-- Weight-set membership extracted from `ListaGscpGoodParametersCol`. -/
lemma ListaGscpGoodParametersCol.goodWeight {S : Matrix p q ℝ} {β : ℝ} {s : ℕ} {σ : ℝ}
    {W : ℕ → Matrix p q ℝ} {theta : ℕ → ℝ}
    (h : ListaGscpGoodParametersCol (r := r) S β s σ W theta) (k : ℕ) :
    W k ∈ goodWeightSet S := h.1 k

/-- Threshold equation extracted from `ListaGscpGoodParametersCol`. -/
lemma ListaGscpGoodParametersCol.theta_eq {S : Matrix p q ℝ} {β : ℝ} {s : ℕ} {σ : ℝ}
    {W : ℕ → Matrix p q ℝ} {theta : ℕ → ℝ}
    (h : ListaGscpGoodParametersCol (r := r) S β s σ W theta) (k : ℕ) :
    theta k = S.generalizedMutualCoherence * supListaGscpL21Err (r := r) S W theta β s σ k +
      σ * weightSeqColL21Sup W := h.2 k

/-- Equivalence characterization for `ListaGscpGoodParametersCol`. -/
lemma listaGscpGoodParametersCol_iff {S : Matrix p q ℝ} {β : ℝ} {s : ℕ} {σ : ℝ}
    {W : ℕ → Matrix p q ℝ} {theta : ℕ → ℝ} :
    ListaGscpGoodParametersCol (r := r) S β s σ W theta ↔
      (∀ k : ℕ, W k ∈ goodWeightSet S) ∧ (∀ k : ℕ, theta k =
        S.generalizedMutualCoherence * supListaGscpL21Err (r := r) S W theta β s σ k +
          σ * weightSeqColL21Sup W) := by
  rfl

/-- Congruence of `listaGSCPIter` at layer `k` with respect to thresholds on `j < k`. -/
theorem listaGSCPIter_congr_theta (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    {theta₁ theta₂ : ℕ → ℝ} (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) {k : ℕ}
    (hth : ∀ j < k, theta₁ j = theta₂ j) :
    listaGSCPIter S W theta₁ Y X0 k = listaGSCPIter S W theta₂ Y X0 k := by
  induction k with
  | zero => rw [listaGSCPIter_zero, listaGSCPIter_zero]
  | succ k ih =>
    simp only [listaGSCPIter_succ, hth k (Nat.lt_succ_self k),
      ih fun j hj ↦ hth j (Nat.lt_succ_of_lt hj)]

/-- Congruence of `supListaGscpL21Err` at layer `k` with respect to thresholds on `j < k`. -/
theorem supListaGscpL21Err_congr_theta (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    {theta₁ theta₂ : ℕ → ℝ} (β : ℝ) (s : ℕ) (σ : ℝ) {k : ℕ}
    (hth : ∀ j < k, theta₁ j = theta₂ j) :
    supListaGscpL21Err (r := r) S W theta₁ β s σ k =
      supListaGscpL21Err (r := r) S W theta₂ β s σ k := by
  simp only [supListaGscpL21Err_def]
  congr 1; ext val; simp only [Set.mem_image]
  exact ⟨fun ⟨pair, hmem, h⟩ ↦ ⟨pair, hmem, by rwa [← listaGSCPIter_congr_theta S W _ _ hth]⟩,
    fun ⟨pair, hmem, h⟩ ↦ ⟨pair, hmem, by rwa [listaGSCPIter_congr_theta S W _ _ hth]⟩⟩

private noncomputable def buildGoodTheta (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (β : ℝ) (s : ℕ) (σ CW : ℝ) : ℕ → ℝ :=
  fun k ↦ Nat.strongRecOn k fun n rec ↦ S.generalizedMutualCoherence *
    supListaGscpL21Err (r := r) S W (fun j ↦ if hj : j < n then rec j hj else 0) β s σ n + σ * CW

private lemma buildGoodTheta_eq (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (β : ℝ) (s : ℕ) (σ CW : ℝ) (k : ℕ) :
    buildGoodTheta (r := r) S W β s σ CW k = S.generalizedMutualCoherence *
      supListaGscpL21Err (r := r) S W (buildGoodTheta (r := r) S W β s σ CW) β s σ k + σ * CW := by
  dsimp only [buildGoodTheta]
  rw [Nat.strongRecOn, WellFounded.fix_eq]
  congr 2
  exact supListaGscpL21Err_congr_theta S W β s σ fun j hj ↦ dite_eq_left_of_eq_true (eq_true hj)

/-- Constructive recursive threshold sequence for `\eqref{g1}` with `weightSeqL21Sup W`. -/
noncomputable def goodListaGscpTheta (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (β : ℝ) (s : ℕ) (σ : ℝ) : ℕ → ℝ :=
  buildGoodTheta (r := r) S W β s σ (weightSeqL21Sup W)

/-- Fixed-point equation satisfied by `goodListaGscpTheta`. -/
theorem goodListaGscpTheta_eq (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ) (β : ℝ) (s : ℕ) (σ : ℝ)
    (k : ℕ) :
    goodListaGscpTheta (r := r) S W β s σ k = S.generalizedMutualCoherence *
      supListaGscpL21Err (r := r) S W (goodListaGscpTheta (r := r) S W β s σ) β s σ k +
        σ * weightSeqL21Sup W :=
  buildGoodTheta_eq S W β s σ (weightSeqL21Sup W) k

/-- Constructive recursive threshold sequence for `\eqref{g1}` with `weightSeqColL21Sup W`. -/
noncomputable def goodListaGscpColTheta (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (β : ℝ) (s : ℕ) (σ : ℝ) : ℕ → ℝ :=
  buildGoodTheta (r := r) S W β s σ (weightSeqColL21Sup W)

/-- Fixed-point equation satisfied by `goodListaGscpColTheta`. -/
theorem goodListaGscpColTheta_eq (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ) (β : ℝ) (s : ℕ) (σ : ℝ)
    (k : ℕ) :
    goodListaGscpColTheta (r := r) S W β s σ k = S.generalizedMutualCoherence *
      supListaGscpL21Err (r := r) S W (goodListaGscpColTheta (r := r) S W β s σ) β s σ k +
        σ * weightSeqColL21Sup W :=
  buildGoodTheta_eq S W β s σ (weightSeqColL21Sup W) k

/-- Existence of `ListaGscpGoodParameters` for any dictionary with nonzero columns. -/
theorem exists_listaGscpGoodParameters {S : Matrix p q ℝ}
    (hnz : ∀ j : q, Matrix.colEuclidean S j ≠ 0) (β : ℝ) (s : ℕ) (σ : ℝ) :
    ∃ W theta, ListaGscpGoodParameters (r := r) S β s σ W theta := by
  obtain ⟨W₀, hW₀⟩ := nonempty_goodWeightSet hnz
  exact ⟨fun _ ↦ W₀, goodListaGscpTheta (r := r) S (fun _ ↦ W₀) β s σ,
    fun _ ↦ hW₀, goodListaGscpTheta_eq S (fun _ ↦ W₀) β s σ⟩

/-- Existence of `ListaGscpGoodParametersCol` for any dictionary with nonzero columns. -/
theorem exists_listaGscpGoodParametersCol {S : Matrix p q ℝ}
    (hnz : ∀ j : q, Matrix.colEuclidean S j ≠ 0) (β : ℝ) (s : ℕ) (σ : ℝ) :
    ∃ W theta, ListaGscpGoodParametersCol (r := r) S β s σ W theta := by
  obtain ⟨W₀, hW₀⟩ := nonempty_goodWeightSet hnz
  exact ⟨fun _ ↦ W₀, goodListaGscpColTheta (r := r) S (fun _ ↦ W₀) β s σ,
    fun _ ↦ hW₀, goodListaGscpColTheta_eq S (fun _ ↦ W₀) β s σ⟩

end GoodTheta

end GoodParameters

end Papers.arxiv_2106_10426

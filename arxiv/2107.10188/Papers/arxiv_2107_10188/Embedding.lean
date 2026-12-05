module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingxiang Wang, Cezary Kaliszyk, "JEFL:
   Joint Embedding of Formal Proof Libraries", arXiv:2107.10188,
   https://arxiv.org/abs/2107.10188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.PredictionMarket.LMSR
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Embeddings, Cosine Similarity, Word2Vec Softmax Calculus, and Algorithm 1

This module formalizes the vector-embedding and Word2Vec components of JEFL from Sections 3.1
and 3.3 of Qingxiang Wang and Cezary Kaliszyk, *JEFL: Joint Embedding of Formal Proof Libraries*
(`arXiv:2107.10188`):

* Cosine similarity in `[-1, 1]` and set-average embeddings (Section 3.1, `main.tex:333-334`).
* Softmax probability distribution and log-softmax derivatives, reusing
  `Cslib.GameTheory.PredictionMarket.lmsrPrice` and `lmsrCost` from `CslibFrontier`.
* CBOW and skip-gram log-likelihood objectives, their exact Fréchet/partial derivatives, and
  coordinate concavity (Section 3.3, `main.tex:475-525`).
* The four-step softmax SGD update loop of Algorithm 1 (`alg:sgd-softmax`, `main.tex:526-564`)
  and its exact equivalence to gradient ascent on the CBOW and skip-gram log-likelihoods.

## Main definitions

* `cosineSimilarity`, `setEmbedding`: cosine similarity via `InnerProductGeometry.angle` and
  average vector representation of a finite set of units.
* `softmax`: abbreviation for `Cslib.GameTheory.PredictionMarket.lmsrPrice 1`.
* `Word2VecState`: `@[ext]` structure holding input matrix `M` and output matrix `N`.
* `cbowHidden`, `cbowSampleLoss`, `cbowCorpusLoss`, `skipGramPairLoss`, `skipGramCorpusLoss`.
* `softmaxInnerLoop`, `cbowAlgStep`, `skipGramPairAlgStep`: operational four-step Algorithm 1
  updates.

## Main results

* `cosineSimilarity_mem_Icc`, `cosineSimilarity_eq_inner_div`: range `[-1, 1]` and inner-product
  formula for cosine similarity.
* `hasFDerivAt_log_softmax`, `hasDerivAt_log_softmax_update`, `concaveOn_log_softmax`: exact
  derivative `δ_{kj} - softmax(x)_k` and concavity of log-softmax.
* `hasDerivAt_cbowSampleLoss_output`, `hasDerivAt_cbowSampleLoss_input`,
  `hasDerivAt_skipGramPairLoss_output`, `hasDerivAt_skipGramPairLoss_input`: exact partial
  derivatives matching the SGD ascent equations of Section 3.3 (`main.tex:496-504, 517-524`).
* `cbowAlgStep_eq_gradientAscent`, `skipGramPairAlgStep_eq_gradientAscent`: exact equivalence
  of Algorithm 1 (`alg:sgd-softmax`) to gradient ascent on `cbowSampleLoss` and
  `skipGramPairLoss`.
-/

public section

namespace Papers.arxiv_2107_10188

open scoped InnerProductSpace Matrix

/-! ### Cosine Similarity and Set-Average Embeddings (Section 3.1) -/

/-- Cosine similarity between two vectors in a real inner product space (including
`EuclideanSpace ℝ (Fin D)`), defined via `InnerProductGeometry.angle`
(Section 3.1, `main.tex:333`). -/
public noncomputable def cosineSimilarity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) : ℝ :=
  Real.cos (InnerProductGeometry.angle u v)

/-- Cosine similarity equals the normalized inner product `⟪u, v⟫ / (‖u‖ * ‖v‖)`. -/
public theorem cosineSimilarity_eq_inner_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    cosineSimilarity u v = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) :=
  InnerProductGeometry.cos_angle u v

/-- Cosine similarity always lies in `[-1, 1]` (`main.tex:333`). -/
public theorem cosineSimilarity_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    cosineSimilarity u v ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Cosine similarity is symmetric. -/
public theorem cosineSimilarity_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    cosineSimilarity u v = cosineSimilarity v u := by
  simp only [cosineSimilarity, InnerProductGeometry.angle_comm]

/-- Every nonzero vector has cosine similarity `1` with itself. -/
public theorem cosineSimilarity_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) :
    cosineSimilarity u u = 1 := by
  simp only [cosineSimilarity, InnerProductGeometry.angle_self hu, Real.cos_zero]

/-- Every nonzero vector has cosine similarity `-1` with its negation. -/
public theorem cosineSimilarity_neg_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) :
    cosineSimilarity u (-u) = -1 := by
  simp only [cosineSimilarity, InnerProductGeometry.angle_self_neg_of_ne_zero hu, Real.cos_pi]

/-- Cosine similarity is invariant under positive scalar multiplication in the first argument. -/
public theorem cosineSimilarity_smul_left_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) (u v : E) :
    cosineSimilarity (r • u) v = cosineSimilarity u v := by
  simp only [cosineSimilarity, InnerProductGeometry.angle_smul_left_of_pos u v hr]

/-- Cosine similarity is invariant under positive scalar multiplication in the second argument. -/
public theorem cosineSimilarity_smul_right_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) (u v : E) :
    cosineSimilarity u (r • v) = cosineSimilarity u v := by
  simp only [cosineSimilarity, InnerProductGeometry.angle_smul_right_of_pos u v hr]

/-- Cosine similarity equals `1` iff the vectors are nonzero positive scalar multiples. -/
public theorem cosineSimilarity_eq_one_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    cosineSimilarity u v = 1 ↔ u ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ v = r • u := by
  rw [cosineSimilarity, InnerProductGeometry.cos_eq_one_iff_angle_eq_zero,
    InnerProductGeometry.angle_eq_zero_iff]

/-- Vector representation of a finite set of units obtained by averaging their embeddings
(Section 3.1, `main.tex:334`). -/
public noncomputable def setEmbedding {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (emb : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ u ∈ S, emb u

/-- The average embedding of a singleton `{u}` equals `emb u`. -/
@[simp]
public theorem setEmbedding_singleton {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (emb : ι → E) (u : ι) :
    setEmbedding emb {u} = emb u := by
  simp [setEmbedding]

/-- Cosine similarity between two set-average embeddings lies in `[-1, 1]`. -/
public theorem setEmbedding_cosineSimilarity_mem_Icc {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (emb : ι → E) (S₁ S₂ : Finset ι) :
    cosineSimilarity (setEmbedding emb S₁) (setEmbedding emb S₂) ∈ Set.Icc (-1 : ℝ) 1 :=
  cosineSimilarity_mem_Icc _ _

/-! ### Softmax and Log-Softmax Calculus (Section 3.3, reusing `CslibFrontier` LMSR) -/

/-- Softmax probability distribution over a finite vocabulary `V`, directly reusing
`Cslib.GameTheory.PredictionMarket.lmsrPrice` at liquidity parameter `b = 1`
(Section 3.3, `main.tex:489, 510`). -/
public noncomputable abbrev softmax {V : Type*} [Fintype V] (x : V → ℝ) : V → ℝ :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice 1 x

/-- Explicit formula `softmax x j = exp (x j) / ∑ i, exp (x i)`. -/
public theorem softmax_apply {V : Type*} [Fintype V] (x : V → ℝ) (j : V) :
    softmax x j = Real.exp (x j) / ∑ i : V, Real.exp (x i) := by
  simp [softmax, Cslib.GameTheory.PredictionMarket.lmsrPrice_apply]

/-- Every softmax probability is strictly positive on a nonempty vocabulary. -/
public theorem softmax_pos {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) (j : V) :
    0 < softmax x j :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice_pos 1 x j

/-- Softmax probabilities sum to `1` on a nonempty vocabulary. -/
public theorem sum_softmax {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) :
    ∑ j : V, softmax x j = 1 :=
  Cslib.GameTheory.PredictionMarket.sum_lmsrPrice 1 x

/-- Every softmax probability is at most `1`. -/
public theorem softmax_le_one {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) (j : V) :
    softmax x j ≤ 1 := by
  have hle : softmax x j ≤ ∑ i : V, softmax x i :=
    Finset.single_le_sum (fun i _ ↦ (softmax_pos x i).le) (Finset.mem_univ j)
  rwa [sum_softmax] at hle

/-- Softmax is invariant under adding a constant shift to all logits. -/
public theorem softmax_add_const {V : Type*} [Fintype V] (x : V → ℝ) (c : ℝ) :
    softmax (fun i ↦ x i + c) = softmax x :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice_add_const x c

/-- Fundamental log-softmax identity: `log (softmax x j) = x j - lmsrCost 1 x`. -/
public theorem log_softmax_eq {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) (j : V) :
    Real.log (softmax x j) = x j - Cslib.GameTheory.PredictionMarket.lmsrCost 1 x := by
  have h := Cslib.GameTheory.PredictionMarket.sub_lmsrCost_eq_mul_log_lmsrPrice
    (Ω := V) (b := 1) (by norm_num) x j
  linarith

/-- Log-softmax is always nonpositive. -/
public theorem log_softmax_nonpos {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) (j : V) :
    Real.log (softmax x j) ≤ 0 :=
  Real.log_nonpos (softmax_pos x j).le (softmax_le_one x j)

/-- Exact Fréchet derivative of `x ↦ log (softmax x j)` at `x`:
`v ↦ v j - v ⬝ᵥ softmax x`. -/
public theorem hasFDerivAt_log_softmax {V : Type*} [Fintype V] [Nonempty V]
    (x : V → ℝ) (j : V) :
    HasFDerivAt (fun y : V → ℝ ↦ Real.log (softmax y j))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j -
        Cslib.GameTheory.PredictionMarket.dotCLM (softmax x)) x := by
  have hfun : (fun y : V → ℝ ↦ Real.log (softmax y j)) =
      (fun y : V → ℝ ↦ y j - Cslib.GameTheory.PredictionMarket.lmsrCost 1 y) := by
    funext y
    exact log_softmax_eq y j
  rw [hfun]
  exact (hasFDerivAt_apply j x).sub
    (Cslib.GameTheory.PredictionMarket.hasFDerivAt_lmsrCost (Ω := V) (b := 1) (by norm_num) x)

/-- Exact coordinate partial derivative of log-softmax:
`∂/∂x_k log (softmax x j) = δ_{kj} - softmax(x)_k`. -/
public theorem hasDerivAt_log_softmax_update {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (x : V → ℝ) (k j : V) :
    HasDerivAt (fun t : ℝ ↦ Real.log (softmax (Function.update x k t) j))
      ((if k = j then (1 : ℝ) else 0) - softmax x k) (x k) := by
  have hfun : (fun t : ℝ ↦ Real.log (softmax (Function.update x k t) j)) =
      (fun t : ℝ ↦ Function.update x k t j -
        Cslib.GameTheory.PredictionMarket.lmsrCost 1 (Function.update x k t)) := by
    funext t
    exact log_softmax_eq (Function.update x k t) j
  rw [hfun]
  have hcost := Cslib.GameTheory.PredictionMarket.hasDerivAt_lmsrCost_update
    (Ω := V) (b := 1) (by norm_num) x k
  by_cases hkj : k = j
  · subst hkj
    simp only [Function.update_self, ↓reduceIte]
    exact (hasDerivAt_id (x k)).sub hcost
  · have hjne : j ≠ k := Ne.symm hkj
    simp only [Function.update_of_ne hjne, hkj, ↓reduceIte]
    exact (hasDerivAt_const (x k) (x j)).sub hcost

/-- Concavity of `x ↦ log (softmax x j)` on all of `V → ℝ`. -/
public theorem concaveOn_log_softmax {V : Type*} [Fintype V] [Nonempty V] (j : V) :
    ConcaveOn ℝ (Set.univ : Set (V → ℝ)) (fun x : V → ℝ ↦ Real.log (softmax x j)) := by
  have hfun : (fun x : V → ℝ ↦ Real.log (softmax x j)) =
      (fun x : V → ℝ ↦ x j + -Cslib.GameTheory.PredictionMarket.lmsrCost 1 x) := by
    funext x
    rw [log_softmax_eq, sub_eq_add_neg]
  rw [hfun]
  have hlin : ConcaveOn ℝ (Set.univ : Set (V → ℝ)) (fun x : V → ℝ ↦ x j) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hneg : ConcaveOn ℝ (Set.univ : Set (V → ℝ))
      (fun x : V → ℝ ↦ -Cslib.GameTheory.PredictionMarket.lmsrCost 1 x) :=
    (Cslib.GameTheory.PredictionMarket.convexOn_lmsrCost (Ω := V) (b := 1) (by norm_num)).neg
  exact hlin.add hneg

/-! ### CBOW and Skip-Gram Objectives, Exact Gradients, and Concavity (Section 3.3) -/

/-- State of the Word2Vec embedding model (Section 3.3, `main.tex:476-477`):
input matrix `M ∈ ℝ^{V × D}` and output matrix `N ∈ ℝ^{V × D}`. -/
@[ext]
public structure Word2VecState (V D : Type*) where
  /-- Input word-vector matrix `M ∈ ℝ^{V × D}` whose `w`-th row is `M_w`. -/
  input : Matrix V D ℝ
  /-- Output matrix `N ∈ ℝ^{V × D}` whose `u`-th row is `N_u`. -/
  output : Matrix V D ℝ

/-- Update a single matrix entry `(i, j)` of `A` to `t`. -/
public def updateEntry {V D : Type*} [DecidableEq V] [DecidableEq D]
    (A : Matrix V D ℝ) (i : V) (j : D) (t : ℝ) : Matrix V D ℝ :=
  Matrix.updateRow A i (Function.update (A i) j t)

@[simp]
public theorem updateEntry_self {V D : Type*} [DecidableEq V] [DecidableEq D]
    (A : Matrix V D ℝ) (i : V) (j : D) (t : ℝ) :
    updateEntry A i j t i j = t := by
  simp [updateEntry]

public theorem updateEntry_apply {V D : Type*} [DecidableEq V] [DecidableEq D]
    (A : Matrix V D ℝ) (i : V) (j : D) (t : ℝ) (i' : V) (j' : D) :
    updateEntry A i j t i' j' = if i' = i ∧ j' = j then t else A i' j' := by
  unfold updateEntry
  by_cases hi : i' = i
  · subst hi
    by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]
  · simp [hi]

@[simp]
public theorem updateEntry_eq_self {V D : Type*} [DecidableEq V] [DecidableEq D]
    (A : Matrix V D ℝ) (i : V) (j : D) :
    updateEntry A i j (A i j) = A := by
  ext i' j'
  rw [updateEntry_apply]
  split_ifs with h
  · rw [h.1, h.2]
  · rfl

/-- Hidden vector `h = |context(w)|⁻¹ ∑_{u ∈ context(w)} M_u` for CBOW
(Section 3.3, `main.tex:493`). -/
public noncomputable def cbowHidden {V D : Type*} (M : Matrix V D ℝ) (ctx : List V) : D → ℝ :=
  fun d ↦ (ctx.length : ℝ)⁻¹ * (ctx.map (fun u ↦ M u d)).sum

/-- For a singleton context `[w]`, the CBOW hidden vector equals the row `M_w`. -/
@[simp]
public theorem cbowHidden_singleton {V D : Type*} (M : Matrix V D ℝ) (w : V) :
    cbowHidden M [w] = M w := by
  ext d
  simp [cbowHidden]

/-- For a duplicate-free context list `ctx`, `cbowHidden` agrees coordinate-wise with the
set-average embedding over `ctx.toFinset`. -/
public theorem cbowHidden_eq_finset_avg {V D : Type*} [DecidableEq V] (M : Matrix V D ℝ)
    {ctx : List V} (hnd : ctx.Nodup) (d : D) :
    cbowHidden M ctx d = (ctx.toFinset.card : ℝ)⁻¹ * ∑ u ∈ ctx.toFinset, M u d := by
  simp only [cbowHidden, List.toFinset_card_of_nodup hnd, List.sum_toFinset _ hnd]

/-- Single-sample CBOW log-likelihood `log softmax(N h^T)_w` (Section 3.3, `main.tex:489`). -/
public noncomputable def cbowSampleLoss {V D : Type*} [Fintype V] [Fintype D]
    (M N : Matrix V D ℝ) (w : V) (ctx : List V) : ℝ :=
  Real.log (softmax (N *ᵥ cbowHidden M ctx) w)

/-- Corpus CBOW log-likelihood `∑_{(w, ctx) ∈ C} log softmax(N h^T)_w`
(Section 3.3, `main.tex:487-490`). -/
public noncomputable def cbowCorpusLoss {V D : Type*} [Fintype V] [Fintype D]
    (M N : Matrix V D ℝ) (samples : List (V × List V)) : ℝ :=
  (samples.map (fun s ↦ cbowSampleLoss M N s.1 s.2)).sum

/-- Product-to-sum log-likelihood identity for CBOW (`main.tex:488-489`). -/
public theorem log_prod_cbow_eq_cbowCorpusLoss {V D : Type*} [Fintype V] [Fintype D] [Nonempty V]
    (M N : Matrix V D ℝ) (samples : List (V × List V)) :
    Real.log (samples.map (fun s ↦ softmax (N *ᵥ cbowHidden M s.2) s.1)).prod =
      cbowCorpusLoss M N samples := by
  induction samples with
  | nil => simp [cbowCorpusLoss]
  | cons s rest ih =>
    have hs : softmax (N *ᵥ cbowHidden M s.2) s.1 ≠ 0 := (softmax_pos _ _).ne'
    have hrest : (rest.map (fun s' ↦ softmax (N *ᵥ cbowHidden M s'.2) s'.1)).prod ≠ 0 := by
      apply List.prod_ne_zero
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨s', _, hs'⟩ := hmem
      exact (softmax_pos _ _).ne' hs'
    simp only [List.map_cons, List.prod_cons, cbowCorpusLoss, List.sum_cons, cbowSampleLoss]
    rw [Real.log_mul hs hrest, ih]
    rfl

/-- Single-pair skip-gram log-likelihood `log softmax(N M_w^T)_u`
(Section 3.3, `main.tex:510, 514`). -/
public noncomputable def skipGramPairLoss {V D : Type*} [Fintype V] [Fintype D]
    (M N : Matrix V D ℝ) (w u : V) : ℝ :=
  Real.log (softmax (N *ᵥ M w) u)

/-- Skip-gram pair loss is the singleton-context specialization of CBOW sample loss. -/
public theorem skipGramPairLoss_eq_cbowSampleLoss {V D : Type*} [Fintype V] [Fintype D]
    (M N : Matrix V D ℝ) (w u : V) :
    skipGramPairLoss M N w u = cbowSampleLoss M N u [w] := by
  simp [skipGramPairLoss, cbowSampleLoss]

/-- Corpus skip-gram log-likelihood `∑_{(w, ctx) ∈ C} ∑_{u ∈ ctx} log softmax(N M_w^T)_u`
(Section 3.3, `main.tex:507-510`). -/
public noncomputable def skipGramCorpusLoss {V D : Type*} [Fintype V] [Fintype D]
    (M N : Matrix V D ℝ) (samples : List (V × List V)) : ℝ :=
  (samples.map (fun s ↦ (s.2.map (fun u ↦ skipGramPairLoss M N s.1 u)).sum)).sum

private lemma log_prod_skipGram_ctx {V D : Type*} [Fintype V] [Fintype D] [Nonempty V]
    (M N : Matrix V D ℝ) (w : V) (ctx : List V) :
    Real.log (ctx.map (fun u ↦ softmax (N *ᵥ M w) u)).prod =
      (ctx.map (fun u ↦ skipGramPairLoss M N w u)).sum := by
  induction ctx with
  | nil => simp
  | cons u rest ih =>
    have hu : softmax (N *ᵥ M w) u ≠ 0 := (softmax_pos _ _).ne'
    have hrest : (rest.map (fun u' ↦ softmax (N *ᵥ M w) u')).prod ≠ 0 := by
      apply List.prod_ne_zero
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨u', _, hu'⟩ := hmem
      exact (softmax_pos _ _).ne' hu'
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Real.log_mul hu hrest, ih]
    rfl

/-- Product-to-sum log-likelihood identity for skip-gram (`main.tex:508-510`). -/
public theorem log_prod_skipGram_eq_skipGramCorpusLoss {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty V] (M N : Matrix V D ℝ) (samples : List (V × List V)) :
    Real.log (samples.map (fun s ↦ (s.2.map (fun u ↦ softmax (N *ᵥ M s.1) u)).prod)).prod =
      skipGramCorpusLoss M N samples := by
  induction samples with
  | nil => simp [skipGramCorpusLoss]
  | cons s rest ih =>
    have hs : (s.2.map (fun u ↦ softmax (N *ᵥ M s.1) u)).prod ≠ 0 := by
      apply List.prod_ne_zero
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨u, _, hu⟩ := hmem
      exact (softmax_pos _ _).ne' hu
    have hrest : (rest.map (fun s' ↦
        (s'.2.map (fun u ↦ softmax (N *ᵥ M s'.1) u)).prod)).prod ≠ 0 := by
      apply List.prod_ne_zero
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨s', _, hs'⟩ := hmem
      apply List.prod_ne_zero _ hs'
      intro hmem2
      rw [List.mem_map] at hmem2
      obtain ⟨u, _, hu⟩ := hmem2
      exact (softmax_pos _ _).ne' hu
    simp only [List.map_cons, List.prod_cons, skipGramCorpusLoss, List.sum_cons]
    rw [Real.log_mul hs hrest, log_prod_skipGram_ctx, ih]
    rfl

/-- Analytical gradient of `cbowSampleLoss` with respect to output entry `N_{u, d}`
(Section 3.3, `main.tex:498`). -/
public noncomputable def cbowOutputGrad {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (M N : Matrix V D ℝ) (w : V) (ctx : List V) (u : V) (d : D) : ℝ :=
  ((if u = w then (1 : ℝ) else 0) - softmax (N *ᵥ cbowHidden M ctx) u) * cbowHidden M ctx d

/-- Analytical gradient of `cbowSampleLoss` with respect to input entry `M_{u, d}`
(Section 3.3, `main.tex:502`, accounting for multiplicity `ctx.count u` in a context list). -/
public noncomputable def cbowInputGrad {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (M N : Matrix V D ℝ) (w : V) (ctx : List V) (u : V) (d : D) : ℝ :=
  ((ctx.count u : ℝ) / (ctx.length : ℝ)) *
    ∑ v : V, ((if v = w then (1 : ℝ) else 0) - softmax (N *ᵥ cbowHidden M ctx) v) * N v d

/-- Analytical gradient of `skipGramPairLoss` with respect to output entry `N_{w̃, d}`
(Section 3.3, `main.tex:519`). -/
public noncomputable def skipGramOutputGrad {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (M N : Matrix V D ℝ) (w u w' : V) (d : D) : ℝ :=
  ((if w' = u then (1 : ℝ) else 0) - softmax (N *ᵥ M w) w') * M w d

/-- Analytical gradient of `skipGramPairLoss` with respect to input entry `M_{w, d}`
(Section 3.3, `main.tex:523`). -/
public noncomputable def skipGramInputGrad {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (M N : Matrix V D ℝ) (w u : V) (d : D) : ℝ :=
  ∑ v : V, ((if v = u then (1 : ℝ) else 0) - softmax (N *ᵥ M w) v) * N v d

private lemma sum_map_updateEntry {V D : Type*} [DecidableEq V] [DecidableEq D]
    (M : Matrix V D ℝ) (u : V) (d : D) (t : ℝ) (ctx : List V) :
    (ctx.map (fun v ↦ updateEntry M u d t v d)).sum =
      (ctx.map (fun v ↦ M v d)).sum + (ctx.count u : ℝ) * (t - M u d) := by
  induction ctx with
  | nil => simp
  | cons v rest ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, updateEntry_apply]
    by_cases hv : v = u
    · subst hv
      simp only [and_self, ↓reduceIte, List.count_cons_self, Nat.cast_add, Nat.cast_one]
      ring
    · have hne : (v == u) = false := beq_false_of_ne hv
      simp only [hv, false_and, ↓reduceIte, List.count_cons, hne, Bool.false_eq_true, add_zero]
      ring

private lemma mulVec_updateEntry_output {V D : Type*} [Fintype D] [DecidableEq V] [DecidableEq D]
    (N : Matrix V D ℝ) (h : D → ℝ) (u : V) (d : D) (t : ℝ) :
    updateEntry N u d t *ᵥ h =
      Function.update (N *ᵥ h) u ((N *ᵥ h) u + h d * (t - N u d)) := by
  ext v
  by_cases hv : v = u
  · subst hv
    simp only [Function.update_self, Matrix.mulVec, dotProduct]
    have hsum : ∑ j : D, updateEntry N v d t v j * h j - ∑ j : D, N v j * h j =
        h d * (t - N v d) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single d]
      · simp only [updateEntry_self]
        ring
      · intro j _ hjd
        simp [updateEntry_apply, hjd]
      · intro hd
        exact absurd (Finset.mem_univ d) hd
    linarith
  · simp only [Function.update_of_ne hv, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [updateEntry_apply, hv]

private lemma mulVec_cbowHidden_updateEntry_input {V D : Type*} [Fintype D]
    [DecidableEq V] [DecidableEq D] (M N : Matrix V D ℝ) (ctx : List V)
    (u : V) (d : D) (t : ℝ) (v : V) :
    (N *ᵥ cbowHidden (updateEntry M u d t) ctx) v =
      (N *ᵥ cbowHidden M ctx) v +
        ((ctx.count u : ℝ) / (ctx.length : ℝ) * N v d) * (t - M u d) := by
  simp only [Matrix.mulVec, dotProduct]
  have hdiff : ∑ j : D, N v j * cbowHidden (updateEntry M u d t) ctx j -
      ∑ j : D, N v j * cbowHidden M ctx j =
      ((ctx.count u : ℝ) / (ctx.length : ℝ) * N v d) * (t - M u d) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single d]
    · simp only [cbowHidden, sum_map_updateEntry]
      ring
    · intro j _ hjd
      have hmap : ctx.map (fun w' ↦ updateEntry M u d t w' j) = ctx.map (fun w' ↦ M w' j) := by
        refine List.map_congr_left fun w' _ ↦ ?_
        simp [updateEntry_apply, hjd]
      simp [cbowHidden, hmap]
    · intro hd
      exact absurd (Finset.mem_univ d) hd
  linarith

/-- Exact Fréchet derivative of `h ↦ log softmax(N h^T)_w` with respect to the hidden vector `h`
(Section 3.3, `main.tex:489, 502`). -/
public theorem hasFDerivAt_log_softmax_mulVec {V D : Type*} [Fintype V] [Fintype D] [Nonempty V]
    [DecidableEq V] (N : Matrix V D ℝ) (w : V) (h : D → ℝ) :
    HasFDerivAt (fun x : D → ℝ ↦ Real.log (softmax (N *ᵥ x) w))
      (Cslib.GameTheory.PredictionMarket.dotCLM
        (fun d ↦ ∑ v : V, ((if v = w then (1 : ℝ) else 0) - softmax (N *ᵥ h) v) * N v d)) h := by
  let L : (D → ℝ) →L[ℝ] (V → ℝ) := (Matrix.mulVecLin N).toContinuousLinearMap
  have hcomp := (hasFDerivAt_log_softmax (N *ᵥ h) w).comp h L.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext x
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, Cslib.GameTheory.PredictionMarket.dotCLM_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, dotProduct, Matrix.mulVec, L]
  have h1 : ∑ d : D, N w d * x d =
      ∑ v : V, (if v = w then (1 : ℝ) else 0) * ∑ d : D, N v d * x d := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro v _ hvw; simp [hvw]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  have h2 : ∑ v : V, (∑ d : D, N v d * x d) * softmax (N *ᵥ h) v =
      ∑ v : V, softmax (N *ᵥ h) v * ∑ d : D, N v d * x d := by
    refine Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
  symm
  calc
    ∑ d : D, x d * ∑ v : V, ((if v = w then (1 : ℝ) else 0) - softmax (N *ᵥ h) v) * N v d
        = ∑ d : D, ∑ v : V,
            ((if v = w then (1 : ℝ) else 0) - softmax (N *ᵥ h) v) * (N v d * x d) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
    _ = ∑ v : V, ∑ d : D,
          ((if v = w then (1 : ℝ) else 0) - softmax (N *ᵥ h) v) * (N v d * x d) :=
          Finset.sum_comm
    _ = ∑ v : V, ((if v = w then (1 : ℝ) else 0) - softmax (N *ᵥ h) v) *
          ∑ d : D, N v d * x d := by
          refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ v : V, (if v = w then (1 : ℝ) else 0) * ∑ d : D, N v d * x d) -
          ∑ v : V, softmax (N *ᵥ h) v * ∑ d : D, N v d * x d := by
          simp_rw [sub_mul]
          exact Finset.sum_sub_distrib _ _
    _ = (∑ d : D, N w d * x d) - ∑ v : V, (∑ d : D, N v d * x d) * softmax (N *ᵥ h) v := by
          rw [← h1, ← h2]

/-- Exact partial derivative of CBOW sample log-likelihood with respect to output entry `N_{u, d}`
(Section 3.3, `main.tex:498`). -/
public theorem hasDerivAt_cbowSampleLoss_output {V D : Type*} [Fintype V] [Fintype D] [Nonempty V]
    [DecidableEq V] [DecidableEq D] (M N : Matrix V D ℝ) (w : V) (ctx : List V)
    (u : V) (d : D) :
    HasDerivAt (fun t : ℝ ↦ cbowSampleLoss M (updateEntry N u d t) w ctx)
      (cbowOutputGrad M N w ctx u d) (N u d) := by
  let h := cbowHidden M ctx
  let f : ℝ → ℝ := fun t ↦ (N *ᵥ h) u + h d * (t - N u d)
  have hf : HasDerivAt f (h d) (N u d) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - N u d) 1 (N u d) :=
      (hasDerivAt_id (N u d)).sub_const (N u d)
    simpa [f] using (h1.const_mul (h d)).const_add ((N *ᵥ h) u)
  have hf0 : f (N u d) = (N *ᵥ h) u := by simp [f]
  have houter := hasDerivAt_log_softmax_update (N *ᵥ h) u w
  rw [← hf0] at houter
  have hcomp := houter.comp (N u d) hf
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, cbowSampleLoss, h, f, mulVec_updateEntry_output]

/-- Exact partial derivative of CBOW sample log-likelihood with respect to input entry `M_{u, d}`
(Section 3.3, `main.tex:502`, generalized to context lists with multiplicity). -/
public theorem hasDerivAt_cbowSampleLoss_input {V D : Type*} [Fintype V] [Fintype D] [Nonempty V]
    [DecidableEq V] [DecidableEq D] (M N : Matrix V D ℝ) (w : V) (ctx : List V)
    (u : V) (d : D) :
    HasDerivAt (fun t : ℝ ↦ cbowSampleLoss (updateEntry M u d t) N w ctx)
      (cbowInputGrad M N w ctx u d) (M u d) := by
  let h := cbowHidden M ctx
  let coeff : ℝ := (ctx.count u : ℝ) / (ctx.length : ℝ)
  let dir : V → ℝ := fun v ↦ coeff * N v d
  let g : ℝ → (V → ℝ) := fun t ↦ N *ᵥ h + (t - M u d) • dir
  have hg : HasDerivAt g dir (M u d) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - M u d) 1 (M u d) :=
      (hasDerivAt_id (M u d)).sub_const (M u d)
    simpa [g] using (h1.smul_const dir).const_add (N *ᵥ h)
  have hg0 : g (M u d) = N *ᵥ h := by
    simp [g]
  have houter := hasFDerivAt_log_softmax (N *ᵥ h) w
  rw [← hg0] at houter
  have hcomp := houter.comp_hasDerivAt (M u d) hg
  have hderiv_eq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) w -
      Cslib.GameTheory.PredictionMarket.dotCLM (softmax (N *ᵥ h))) dir =
      cbowInputGrad M N w ctx u d := by
    simp only [sub_apply, ContinuousLinearMap.proj_apply,
      Cslib.GameTheory.PredictionMarket.dotCLM_apply, dotProduct, cbowInputGrad, h, dir, coeff]
    have h1 : coeff * N w d =
        coeff * ∑ v : V, (if v = w then (1 : ℝ) else 0) * N v d := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw; simp [hvw]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    calc
      coeff * N w d - ∑ v : V, coeff * N v d * softmax (N *ᵥ h) v
          = coeff * ∑ v : V, (if v = w then (1 : ℝ) else 0) * N v d -
              coeff * ∑ v : V, softmax (N *ᵥ h) v * N v d := by
            rw [← h1, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = coeff * ∑ v : V, ((if v = w then (1 : ℝ) else 0) - softmax (N *ᵥ h) v) * N v d := by
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hg0, hderiv_eq] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, cbowSampleLoss]
  congr 2
  ext v
  simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir, coeff]
  rw [mulVec_cbowHidden_updateEntry_input M N ctx u d t v]
  ring

/-- When `ctx` has no duplicates and `u ∈ ctx`, `cbowInputGrad` simplifies to the exact
displayed formula of Section 3.3 (`main.tex:502`). -/
public theorem cbowInputGrad_of_nodup_mem {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (M N : Matrix V D ℝ) (w : V) {ctx : List V} (hnd : ctx.Nodup) {u : V} (hu : u ∈ ctx) (d : D) :
    cbowInputGrad M N w ctx u d =
      (ctx.length : ℝ)⁻¹ *
        ∑ v : V, ((if v = w then (1 : ℝ) else 0) - softmax (N *ᵥ cbowHidden M ctx) v) * N v d := by
  simp only [cbowInputGrad, List.count_eq_one_of_mem hnd hu, Nat.cast_one, one_div]

/-- Exact partial derivative of skip-gram pair log-likelihood with respect to output entry
`N_{w̃, d}` (Section 3.3, `main.tex:519`). -/
public theorem hasDerivAt_skipGramPairLoss_output {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty V] [DecidableEq V] [DecidableEq D] (M N : Matrix V D ℝ) (w u w' : V) (d : D) :
    HasDerivAt (fun t : ℝ ↦ skipGramPairLoss M (updateEntry N w' d t) w u)
      (skipGramOutputGrad M N w u w' d) (N w' d) := by
  simpa only [skipGramPairLoss_eq_cbowSampleLoss, skipGramOutputGrad, cbowOutputGrad,
    cbowHidden_singleton] using hasDerivAt_cbowSampleLoss_output M N u [w] w' d

/-- Exact partial derivative of skip-gram pair log-likelihood with respect to input entry `M_{w, d}`
(Section 3.3, `main.tex:523`). -/
public theorem hasDerivAt_skipGramPairLoss_input {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty V] [DecidableEq V] [DecidableEq D] (M N : Matrix V D ℝ) (w u : V) (d : D) :
    HasDerivAt (fun t : ℝ ↦ skipGramPairLoss (updateEntry M w d t) N w u)
      (skipGramInputGrad M N w u d) (M w d) := by
  have h := hasDerivAt_cbowSampleLoss_input M N u [w] w d
  simpa only [skipGramPairLoss_eq_cbowSampleLoss, skipGramInputGrad, cbowInputGrad,
    cbowHidden_singleton, List.count_cons_self, List.count_nil, List.length_singleton,
    Nat.zero_add, Nat.cast_one, div_one, one_mul] using h

/-- Skip-gram pair log-likelihood has zero derivative with respect to any unrelated input row
`M_{w', d}` (`w' ≠ w`). -/
public theorem hasDerivAt_skipGramPairLoss_input_of_ne {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty V] [DecidableEq V] [DecidableEq D] (M N : Matrix V D ℝ) {w w' : V} (hne : w' ≠ w)
    (u : V) (d : D) :
    HasDerivAt (fun t : ℝ ↦ skipGramPairLoss (updateEntry M w' d t) N w u) 0 (M w' d) := by
  have h := hasDerivAt_cbowSampleLoss_input M N u [w] w' d
  have hcnt : [w].count w' = 0 := List.count_eq_zero.mpr (by simpa [List.mem_singleton] using hne)
  simpa only [skipGramPairLoss_eq_cbowSampleLoss, cbowInputGrad, hcnt, Nat.cast_zero, zero_div,
    zero_mul] using h

/-- Holding `M` fixed, the CBOW sample log-likelihood is concave in the output matrix `N`. -/
public theorem concaveOn_cbowSampleLoss_output {V D : Type*} [Fintype V] [Fintype D] [Nonempty V]
    (M : Matrix V D ℝ) (w : V) (ctx : List V) :
    ConcaveOn ℝ (Set.univ : Set (Matrix V D ℝ)) (fun N ↦ cbowSampleLoss M N w ctx) := by
  refine ⟨convex_univ, fun N₁ _ N₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : (a • N₁ + b • N₂) *ᵥ cbowHidden M ctx =
      a • (N₁ *ᵥ cbowHidden M ctx) + b • (N₂ *ᵥ cbowHidden M ctx) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  simpa only [cbowSampleLoss, hlin] using
    (concaveOn_log_softmax (V := V) w).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Holding `N` fixed, the CBOW sample log-likelihood is concave in the input matrix `M`. -/
public theorem concaveOn_cbowSampleLoss_input {V D : Type*} [Fintype V] [Fintype D] [Nonempty V]
    (N : Matrix V D ℝ) (w : V) (ctx : List V) :
    ConcaveOn ℝ (Set.univ : Set (Matrix V D ℝ)) (fun M ↦ cbowSampleLoss M N w ctx) := by
  refine ⟨convex_univ, fun M₁ _ M₂ _ a b ha hb hab ↦ ?_⟩
  have hhid : cbowHidden (a • M₁ + b • M₂) ctx =
      a • cbowHidden M₁ ctx + b • cbowHidden M₂ ctx := by
    ext d
    have hsum : (ctx.map (fun u ↦ (a • M₁ + b • M₂) u d)).sum =
        a * (ctx.map (fun u ↦ M₁ u d)).sum + b * (ctx.map (fun u ↦ M₂ u d)).sum := by
      induction ctx with
      | nil => simp
      | cons u rest ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    simp only [cbowHidden, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum]
    ring
  have hlin : N *ᵥ cbowHidden (a • M₁ + b • M₂) ctx =
      a • (N *ᵥ cbowHidden M₁ ctx) + b • (N *ᵥ cbowHidden M₂ ctx) := by
    rw [hhid, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simpa only [cbowSampleLoss, hlin] using
    (concaveOn_log_softmax (V := V) w).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-! ### Algorithm 1 (`alg:sgd-softmax`): Four-Step Softmax SGD Loop and Equivalence -/

/-- Shared inner softmax loop of Algorithm 1 (lines 10–14 for CBOW and lines 24–28 for skip-gram,
`main.tex:536-542, 550-556`): evaluates `probs = softmax(N h^T)`, accumulates the gradient
`g := g + α N_u`, and updates each output row `N_u := N_u + α h`. -/
public noncomputable def softmaxInnerLoop {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (N : Matrix V D ℝ) (h : D → ℝ) (target : V) (η : ℝ) (vocab : List V) :
    (D → ℝ) × Matrix V D ℝ :=
  let probs := softmax (N *ᵥ h)
  vocab.foldl
    (fun acc u ↦
      let α : ℝ := η * ((if u = target then (1 : ℝ) else 0) - probs u)
      let g' : D → ℝ := fun d ↦ acc.1 d + α * acc.2 u d
      let N' : Matrix V D ℝ := Matrix.updateRow acc.2 u (fun d ↦ acc.2 u d + α * h d)
      (g', N'))
    (0, N)

/-- One CBOW update step of Algorithm 1 (`alg:sgd-softmax`, lines 4–18, `main.tex:530-546`). -/
public noncomputable def cbowAlgStep {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (st : Word2VecState V D) (w : V) (ctx : List V) (η : ℝ) (vocab : List V) :
    Word2VecState V D :=
  let h := cbowHidden st.input ctx
  let inner := softmaxInnerLoop st.output h w η vocab
  let gAvg : D → ℝ := fun d ↦ inner.1 d / (ctx.length : ℝ)
  let M' := ctx.foldl
    (fun M u ↦ Matrix.updateRow M u (fun d ↦ M u d + gAvg d))
    st.input
  ⟨M', inner.2⟩

/-- One skip-gram pair update step of Algorithm 1 (`alg:sgd-softmax`, lines 21–30 for a single
context word `u ∈ context(w)`, `main.tex:548-557`). -/
public noncomputable def skipGramPairAlgStep {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (st : Word2VecState V D) (w u : V) (η : ℝ) (vocab : List V) :
    Word2VecState V D :=
  let h := st.input w
  let inner := softmaxInnerLoop st.output h u η vocab
  let M' := Matrix.updateRow st.input w (fun d ↦ st.input w d + inner.1 d)
  ⟨M', inner.2⟩

private lemma foldl_softmaxInnerLoop {V D : Type*} [DecidableEq V]
    (probs : V → ℝ) (h : D → ℝ) (target : V) (η : ℝ) (N₀ : Matrix V D ℝ) :
    ∀ (l : List V) (g₀ : D → ℝ) (Ncur : Matrix V D ℝ),
      l.Nodup →
      (∀ u ∈ l, Ncur u = N₀ u) →
      let res := l.foldl
        (fun (acc : (D → ℝ) × Matrix V D ℝ) u ↦
          let α : ℝ := η * ((if u = target then (1 : ℝ) else 0) - probs u)
          (fun d ↦ acc.1 d + α * acc.2 u d,
           Matrix.updateRow acc.2 u (fun d ↦ acc.2 u d + α * h d)))
        (g₀, Ncur)
      (∀ d, res.1 d = g₀ d +
        (l.map (fun u ↦ η * ((if u = target then (1 : ℝ) else 0) - probs u) * N₀ u d)).sum) ∧
      (∀ u d, res.2 u d =
        if u ∈ l then
          N₀ u d + η * ((if u = target then (1 : ℝ) else 0) - probs u) * h d
        else Ncur u d)
  | [], g₀, Ncur, _, _ => by
    refine ⟨fun d ↦ by simp, fun u d ↦ by simp⟩
  | v :: rest, g₀, Ncur, hnd, hagree => by
    rw [List.nodup_cons] at hnd
    have hv_eq : Ncur v = N₀ v := hagree v (List.mem_cons_self ..)
    let αv : ℝ := η * ((if v = target then (1 : ℝ) else 0) - probs v)
    let g₁ : D → ℝ := fun d ↦ g₀ d + αv * Ncur v d
    let N₁ : Matrix V D ℝ := Matrix.updateRow Ncur v (fun d ↦ Ncur v d + αv * h d)
    have hagree₁ : ∀ u ∈ rest, N₁ u = N₀ u := by
      intro u hu
      have huv : u ≠ v := fun heq ↦ hnd.1 (heq ▸ hu)
      simp only [N₁, Matrix.updateRow_ne huv]
      exact hagree u (List.mem_cons_of_mem v hu)
    obtain ⟨ihg, ihN⟩ := foldl_softmaxInnerLoop probs h target η N₀ rest g₁ N₁ hnd.2 hagree₁
    simp only [List.foldl_cons]
    refine ⟨fun d ↦ ?_, fun u d ↦ ?_⟩
    · rw [ihg d]
      simp only [g₁, αv, hv_eq, List.map_cons, List.sum_cons]
      ring
    · rw [ihN u d]
      by_cases hu : u ∈ rest
      · simp [hu]
      · by_cases huv : u = v
        · subst huv
          simp [hu, N₁, αv, hv_eq]
        · simp [hu, huv, N₁]

/-- Exact closed-form evaluation of `softmaxInnerLoop` for any complete duplicate-free
enumeration `vocab` of the vocabulary `V` (order-independent!). -/
public theorem softmaxInnerLoop_eq {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (N : Matrix V D ℝ) (h : D → ℝ) (target : V) (η : ℝ) {vocab : List V}
    (hnd : vocab.Nodup) (hmem : ∀ u : V, u ∈ vocab) :
    (∀ d, (softmaxInnerLoop N h target η vocab).1 d =
      η * ∑ u : V, ((if u = target then (1 : ℝ) else 0) - softmax (N *ᵥ h) u) * N u d) ∧
    (∀ u d, (softmaxInnerLoop N h target η vocab).2 u d =
      N u d + η * ((if u = target then (1 : ℝ) else 0) - softmax (N *ᵥ h) u) * h d) := by
  obtain ⟨hg, hN⟩ := foldl_softmaxInnerLoop (softmax (N *ᵥ h)) h target η N vocab 0 N hnd
    (fun _ _ ↦ rfl)
  have hfin : vocab.toFinset = Finset.univ := by
    ext u
    simp [hmem u]
  refine ⟨fun d ↦ ?_, fun u d ↦ ?_⟩
  · have hsum : (vocab.map (fun u ↦
        η * ((if u = target then (1 : ℝ) else 0) - softmax (N *ᵥ h) u) * N u d)).sum =
        ∑ u : V, η * ((if u = target then (1 : ℝ) else 0) - softmax (N *ᵥ h) u) * N u d := by
      rw [← hfin, ← List.sum_toFinset _ hnd]
    have hgd := hg d
    simp only [softmaxInnerLoop, Pi.zero_apply, zero_add] at hgd ⊢
    rw [hgd, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  · have hNud := hN u d
    simp only [softmaxInnerLoop, hmem u, ↓reduceIte] at hNud ⊢
    exact hNud

private lemma foldl_updateRow_add {V D : Type*} [DecidableEq V] (g : D → ℝ) (l : List V) :
    ∀ (M : Matrix V D ℝ) (u : V) (d : D),
      (l.foldl (fun A v ↦ Matrix.updateRow A v (fun j ↦ A v j + g j)) M) u d =
        M u d + (l.count u : ℝ) * g d := by
  induction l with
  | nil => intro M u d; simp
  | cons v rest ih =>
    intro M u d
    rw [List.foldl_cons, ih]
    by_cases huv : u = v
    · subst huv
      simp only [Matrix.updateRow_self, List.count_cons_self, Nat.cast_add, Nat.cast_one]
      ring
    · have hne : (v == u) = false := beq_false_of_ne (Ne.symm huv)
      simp only [Matrix.updateRow_ne huv, List.count_cons, hne, Bool.false_eq_true, ↓reduceIte,
        add_zero]

/-- **Algorithm 1 CBOW equivalence** (`alg:sgd-softmax`, lines 4–18, `main.tex:496-504, 530-546`):
for any complete duplicate-free vocabulary enumeration `vocab`, `cbowAlgStep` performs an exact
gradient ascent step of learning rate `η` on `cbowSampleLoss` for both `output` and `input`. -/
public theorem cbowAlgStep_eq_gradientAscent {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (st : Word2VecState V D) (w : V) (ctx : List V) (η : ℝ) {vocab : List V}
    (hnd : vocab.Nodup) (hmem : ∀ u : V, u ∈ vocab) :
    (∀ u d, (cbowAlgStep st w ctx η vocab).output u d =
      st.output u d + η * cbowOutputGrad st.input st.output w ctx u d) ∧
    (∀ u d, (cbowAlgStep st w ctx η vocab).input u d =
      st.input u d + η * cbowInputGrad st.input st.output w ctx u d) := by
  obtain ⟨hg, hN⟩ := softmaxInnerLoop_eq st.output (cbowHidden st.input ctx) w η hnd hmem
  refine ⟨fun u d ↦ ?_, fun u d ↦ ?_⟩
  · simp only [cbowAlgStep, cbowOutputGrad]
    rw [hN u d]
    ring
  · simp only [cbowAlgStep, foldl_updateRow_add, hg, cbowInputGrad]
    ring

/-- **Algorithm 1 Skip-Gram equivalence** (`alg:sgd-softmax`, lines 21–30,
`main.tex:517-524, 548-557`): for any complete duplicate-free vocabulary enumeration `vocab`,
`skipGramPairAlgStep` performs an exact gradient ascent step of learning rate `η` on
`skipGramPairLoss` for both `output` and `input`. -/
public theorem skipGramPairAlgStep_eq_gradientAscent {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] (st : Word2VecState V D) (w u : V) (η : ℝ) {vocab : List V}
    (hnd : vocab.Nodup) (hmem : ∀ v : V, v ∈ vocab) :
    (∀ w' d, (skipGramPairAlgStep st w u η vocab).output w' d =
      st.output w' d + η * skipGramOutputGrad st.input st.output w u w' d) ∧
    (∀ d, (skipGramPairAlgStep st w u η vocab).input w d =
      st.input w d + η * skipGramInputGrad st.input st.output w u d) ∧
    (∀ w' d, w' ≠ w → (skipGramPairAlgStep st w u η vocab).input w' d = st.input w' d) := by
  obtain ⟨hg, hN⟩ := softmaxInnerLoop_eq st.output (st.input w) u η hnd hmem
  refine ⟨fun w' d ↦ ?_, fun d ↦ ?_, fun w' d hne ↦ ?_⟩
  · simp only [skipGramPairAlgStep, skipGramOutputGrad]
    rw [hN w' d]
    ring
  · simp only [skipGramPairAlgStep, Matrix.updateRow_self, hg, skipGramInputGrad]
  · simp only [skipGramPairAlgStep, Matrix.updateRow_ne hne]

/-! ### Non-Degenerate Intended-Domain Witness (`V = Fin 3`, `D = Fin 2`) -/

/-- Non-degenerate witness showing that the hypotheses of `cbowAlgStep_eq_gradientAscent`,
`skipGramPairAlgStep_eq_gradientAscent`, and `cosineSimilarity_mem_Icc` are jointly satisfied on
non-zero `3 × 2` embedding matrices and a multi-token context `[0, 2, 0]`. -/
public theorem embedding_nonvacuity_witness :
    ∃ (st : Word2VecState (Fin 3) (Fin 2)) (ctx : List (Fin 3)) (vocab : List (Fin 3)),
      st.input 0 ≠ 0 ∧ st.output 1 ≠ 0 ∧ ctx.length = 3 ∧
      vocab.Nodup ∧ (∀ u : Fin 3, u ∈ vocab) ∧
      cosineSimilarity
        (WithLp.toLp 2 (st.input 0)) (WithLp.toLp 2 (st.input 1)) ∈ Set.Icc (-1 : ℝ) 1 := by
  let M : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ (i.val + 1 : ℝ) + (j.val : ℝ)
  let N : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ (i.val : ℝ) - (j.val + 1 : ℝ)
  refine ⟨⟨M, N⟩, [0, 2, 0], [0, 1, 2], ?_, ?_, rfl, by decide, ?_, cosineSimilarity_mem_Icc _ _⟩
  · intro h0
    have h00 : M 0 0 = 0 := congrFun h0 0
    norm_num [M] at h00
  · intro h1
    have h11 : N 1 1 = 0 := congrFun h1 1
    norm_num [N] at h11
  · intro u
    fin_cases u <;> simp

end Papers.arxiv_2107_10188

end

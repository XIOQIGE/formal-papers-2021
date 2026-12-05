module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan Stipanović, "DN-ADMM: Distributed
Newton ADMM for Multi-agent Optimization", arXiv:2109.14243v1, https://arxiv.org/abs/2109.14243.
Original paper copyright (c) 2021 Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan
Stipanović, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.BlockIncidence
public import Mathlib.Order.Sym2

import Mathlib.Analysis.Matrix.Order

/-!
# Network Constraint Matrices, Spectral Coercivity, and Block Coordinates for DN-ADMM

This module formalizes the multi-agent network graph and consensus constraint operators underlying
Distributed Newton ADMM (DN-ADMM) for consensus composite optimization over an undirected finite
network graph `G : SimpleGraph (Fin n)` with decision dimension `d`.

Given an edge orientation `src tgt : Fin m → Fin n` and an anchor agent `l : Fin n`, we construct:
1. A canonical `i < j` orientation `(canonicalSrc G, canonicalTgt G)` of any finite graph on
   `Fin n`, together with the scalar signed incidence matrix `signedIncMatrix` ($\mathcal{A}$), the
   anchor-augmented incidence matrix `augIncMatrix` ($[\mathcal{A}, e^l]$), the Laplacian identity
   $\mathcal{A}\mathcal{A}^\top = L$, and strict positive definiteness of $L + e^l (e^l)^\top$ when
   `G` is connected.
2. The Kronecker-lifted network constraint matrices $A = \mathcal{A} \otimes I_d$ (`blockIncA`),
   $E^l = e^l \otimes I_d$ (`blockAnchorE`), and $B = [\mathcal{A}, e^l] \otimes I_d$
   (`constraintB`), along with the product identities $A A^\top = L \otimes I_d$,
   $B B^\top = (L + e^l (e^l)^\top) \otimes I_d$, and positive definiteness of $B B^\top$.
3. The smallest positive eigenvalue $\lambda_{\min}(B^\top B)$ (`smallestPosEigBTB`), its strict
   positivity and spectral membership when `G` is connected and `0 < d`, and the Rayleigh-quotient
   coercivity bound $\lambda_{\min}(B^\top B) \|y\|^2 \le \|B y\|^2$ for every dual vector
   $y \in \mathrm{range}(B^\top)$.
4. Agent-block (`agentBlock`, `ofAgentBlocks`, `constAgentBlocks`) and edge/anchor-block
   (`edgeBlock`, `anchorBlock`, `edgeConcat`, `embedAnchor`) coordinates on Euclidean product
   spaces, their orthogonal norm/inner-product decompositions, the blockwise action identities for
   $B$, $B^\top$, $A^\top$, $E^l$, and $L \otimes I_d$, and the consensus feasibility equivalence
   $B^\top x = [0, \dots, 0, \hat{z}^\top]^\top \iff \forall i,\, x^i = \hat{z}$ on connected
   graphs.

## Main declarations

- **Canonical orientation and scalar incidence matrices**:
  `DNADMM.canonicalEdgeEquiv`, `DNADMM.canonicalSrc`, `DNADMM.canonicalTgt`,
  `DNADMM.canonicalSrc_lt_canonicalTgt`, `DNADMM.isGraphOrientation_canonical`,
  `DNADMM.signedIncMatrix`, `DNADMM.signedIncMatrix_transpose_mulVec`,
  `DNADMM.signedIncMatrix_mul_transpose`, `DNADMM.augIncMatrix`,
  `DNADMM.augIncMatrix_mul_transpose`, `DNADMM.posDef_lapMatrix_add_anchor`.
- **Kronecker-lifted constraint matrices**:
  `DNADMM.blockIncA`, `DNADMM.blockAnchorE`, `DNADMM.constraintB`,
  `DNADMM.blockIncA_mul_transpose`, `DNADMM.constraintB_mul_transpose`,
  `DNADMM.posDef_constraintB_mul_transpose`.
- **Smallest positive eigenvalue $\lambda_{\min}(B^\top B)$**:
  `DNADMM.smallestPosEigBTB`, `DNADMM.nonempty_pos_spectrum_constraintB`,
  `DNADMM.smallestPosEigBTB_pos`, `DNADMM.smallestPosEigBTB_mem_spectrum`,
  `DNADMM.smallestPosEigBTB_mul_norm_sq_le`,
  `DNADMM.smallestPosEigBTB_mul_norm_sq_le_of_exists`.
- **Stacked block coordinates and action identities**:
  `DNADMM.agentBlock`, `DNADMM.ofAgentBlocks`, `DNADMM.constAgentBlocks`,
  `DNADMM.norm_sq_eq_sum_agentBlock`, `DNADMM.inner_eq_sum_agentBlock`,
  `DNADMM.norm_agentBlock_le`, `DNADMM.edgeBlock`, `DNADMM.anchorBlock`,
  `DNADMM.edgeConcat`, `DNADMM.embedAnchor`, `DNADMM.norm_sq_eq_edgeConcat_add_anchorBlock`,
  `DNADMM.norm_embedAnchor`, `DNADMM.inner_embedAnchor_left`,
  `DNADMM.toEuclideanLin_constraintB_eq_add`,
  `DNADMM.agentBlock_toEuclideanLin_blockAnchorE`,
  `DNADMM.toEuclideanLin_constraintB_embedAnchor`,
  `DNADMM.norm_toEuclideanLin_constraintB_embedAnchor`,
  `DNADMM.edgeConcat_toEuclideanLin_constraintB_transpose`,
  `DNADMM.edgeBlock_toEuclideanLin_constraintB_transpose`,
  `DNADMM.anchorBlock_toEuclideanLin_constraintB_transpose`,
  `DNADMM.toEuclideanLin_constraintB_transpose_constAgentBlocks`,
  `DNADMM.embedAnchor_mem_range_constraintB_transpose`,
  `DNADMM.agentBlock_toEuclideanLin_lapMatrix_kronecker`,
  `DNADMM.norm_toEuclideanLin_blockIncA_transpose_sq`,
  `DNADMM.toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff`,
  `DNADMM.toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff_of_connected`,
  `DNADMM.pathGraph_three_witness`.

## Source correspondence

Corresponds to `work.tex` (`arXiv:2109.14243`):
- Section II-A: consensus reformulation, signed incidence matrix
  $\mathcal{A}$, augmented constraint matrix $B = [A, E^l]$ with $A = \mathcal{A} \otimes I_d$ and
  $E^l = e^l \otimes I_d$, stacked vectors $x = [(x^1)^\top, \dots, (x^n)^\top]^\top$ and
  $z = [0, \dots, 0, \hat{z}^\top]^\top$, and consensus equivalence $B^\top x = z$.
- Section III-A: identity $B B^\top = (L + e^l (e^l)^\top) \otimes I_d$.
- Section III-B (Algorithm 1 & dual decomposition $B y = A y^{[m]} + E^l y^{m+1}$):
  `toEuclideanLin_constraintB_eq_add`, `agentBlock_toEuclideanLin_lapMatrix_kronecker`, and
  `norm_toEuclideanLin_constraintB_embedAnchor`.
- Section IV & Appendix A: range inclusion
  $z = B^\top b$ for constant-block $b$, positive definiteness of $B B^\top$, and Rayleigh lower
  bound $\|B y\|^2 \ge \lambda_{\min}(B^\top B) \|y\|^2$ on $\mathrm{range}(B^\top)$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix MatrixOrder Kronecker InnerProductSpace

namespace Papers.arxiv_2109_14243

/-! ### 1. Canonical Orientation and Signed/Augmented Incidence Matrices -/

section ScalarIncidence

/-- Canonical bijection between `Fin G.edgeFinset.card` and `G.edgeFinset` for a finite simple
graph `G` on `Fin n`. -/
noncomputable def canonicalEdgeEquiv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin G.edgeFinset.card ≃ G.edgeFinset :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm

/-- Definitional unfolding of `DNADMM.canonicalEdgeEquiv`. -/
lemma canonicalEdgeEquiv_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    canonicalEdgeEquiv G = (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm :=
  rfl

/-- Canonical source endpoint map `Fin G.edgeFinset.card → Fin n` orienting every edge `{u, v}`
from `min u v` to `max u v`. -/
noncomputable def canonicalSrc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin G.edgeFinset.card) : Fin n :=
  Sym2.inf (canonicalEdgeEquiv G e).1

/-- Definitional unfolding of `DNADMM.canonicalSrc`. -/
lemma canonicalSrc_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin G.edgeFinset.card) :
    canonicalSrc G e = Sym2.inf (canonicalEdgeEquiv G e).1 :=
  rfl

/-- Canonical target endpoint map `Fin G.edgeFinset.card → Fin n` orienting every edge `{u, v}`
from `min u v` to `max u v`. -/
noncomputable def canonicalTgt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin G.edgeFinset.card) : Fin n :=
  Sym2.sup (canonicalEdgeEquiv G e).1

/-- Definitional unfolding of `DNADMM.canonicalTgt`. -/
lemma canonicalTgt_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin G.edgeFinset.card) :
    canonicalTgt G e = Sym2.sup (canonicalEdgeEquiv G e).1 :=
  rfl

@[simp, grind =]
lemma sym2_canonicalSrc_canonicalTgt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin G.edgeFinset.card) :
    s(canonicalSrc G e, canonicalTgt G e) = (canonicalEdgeEquiv G e).1 :=
  Sym2.sortEquiv.left_inv (canonicalEdgeEquiv G e).1

/-- Every edge index `e` satisfies `canonicalSrc G e < canonicalTgt G e`. -/
theorem canonicalSrc_lt_canonicalTgt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin G.edgeFinset.card) :
    canonicalSrc G e < canonicalTgt G e := by
  have hadj : G.Adj (canonicalSrc G e) (canonicalTgt G e) := by
    rw [← G.mem_edgeSet, sym2_canonicalSrc_canonicalTgt]
    exact G.mem_edgeFinset.mp (canonicalEdgeEquiv G e).2
  exact lt_of_le_of_ne (Sym2.inf_le_sup (canonicalEdgeEquiv G e).1) hadj.ne

/-- The pair `(canonicalSrc G, canonicalTgt G)` forms a graph orientation of `G` indexed by
`Fin G.edgeFinset.card`. -/
theorem isGraphOrientation_canonical {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.IsGraphOrientation (canonicalSrc G) (canonicalTgt G) := by
  refine ⟨fun e ↦ ?_, fun e₁ e₂ he ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [← G.mem_edgeSet, sym2_canonicalSrc_canonicalTgt]
    exact G.mem_edgeFinset.mp (canonicalEdgeEquiv G e).2
  · apply (canonicalEdgeEquiv G).injective
    apply Subtype.ext
    simpa only [sym2_canonicalSrc_canonicalTgt] using he
  · let s : G.edgeFinset := ⟨s(u, v), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv)⟩
    let e : Fin G.edgeFinset.card := (canonicalEdgeEquiv G).symm s
    have hpair : s(canonicalSrc G e, canonicalTgt G e) = s(u, v) := by
      rw [sym2_canonicalSrc_canonicalTgt, Equiv.apply_symm_apply]
    exact ⟨e, Sym2.eq_iff.mp hpair⟩

/-- The scalar signed vertex-edge incidence matrix $\mathcal{A} \in \mathbb{R}^{n \times m}$
associated with endpoint maps `src tgt : Fin m → Fin n`, with $(i, e)$-entry
$\mathbf{1}_{i = \mathrm{src}(e)} - \mathbf{1}_{i = \mathrm{tgt}(e)}$. -/
noncomputable def signedIncMatrix {n m : ℕ} (src tgt : Fin m → Fin n) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i e ↦ (if i = src e then 1 else 0) - (if i = tgt e then 1 else 0)

/-- Definitional unfolding of `DNADMM.signedIncMatrix`. -/
lemma signedIncMatrix_def {n m : ℕ} (src tgt : Fin m → Fin n) :
    signedIncMatrix src tgt =
      Matrix.of fun i e ↦ (if i = src e then 1 else 0) - (if i = tgt e then 1 else 0) :=
  rfl

@[simp, grind =]
lemma signedIncMatrix_apply {n m : ℕ} (src tgt : Fin m → Fin n) (i : Fin n) (e : Fin m) :
    signedIncMatrix src tgt i e =
      (if i = src e then 1 else 0) - (if i = tgt e then 1 else 0) :=
  rfl

/-- Applying the transpose of `signedIncMatrix` to a scalar vertex vector computes oriented edge
differences $e \mapsto v(\mathrm{src}(e)) - v(\mathrm{tgt}(e))$. -/
@[simp, grind =]
theorem signedIncMatrix_transpose_mulVec {n m : ℕ} (src tgt : Fin m → Fin n) (v : Fin n → ℝ) :
    (signedIncMatrix src tgt)ᵀ *ᵥ v = fun e ↦ v (src e) - v (tgt e) := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, signedIncMatrix_apply, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Applying `signedIncMatrix` to an edge vector agrees with `SimpleGraph.blockIncidence`. -/
theorem signedIncMatrix_mulVec_apply {n m : ℕ} (src tgt : Fin m → Fin n) (w : Fin m → ℝ)
    (i : Fin n) :
    (signedIncMatrix src tgt *ᵥ w) i = SimpleGraph.blockIncidence src tgt w i := by
  simp only [Matrix.mulVec, dotProduct, signedIncMatrix_apply, SimpleGraph.blockIncidence_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

/-- For any graph orientation `(src, tgt)` of `G`, the signed incidence matrix satisfies
$\mathcal{A} \mathcal{A}^\top = L(G)$. -/
theorem signedIncMatrix_mul_transpose {n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) :
    signedIncMatrix src tgt * (signedIncMatrix src tgt)ᵀ = G.lapMatrix ℝ := by
  set M : Matrix (Fin n) (Fin n) ℝ := signedIncMatrix src tgt * (signedIncMatrix src tgt)ᵀ
  have hoff : ∀ i j : Fin n, i ≠ j → M i j = G.lapMatrix ℝ i j := fun i j hij ↦ by
    have hlap : G.lapMatrix ℝ i j = -(if G.Adj i j then (1 : ℝ) else 0) := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij, SimpleGraph.adjMatrix_apply]
    rw [hlap]
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, signedIncMatrix_apply]
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceIte]
      obtain ⟨e₀, he₀, huniq⟩ := h.existsUnique_edge hadj
      rw [Finset.sum_eq_single e₀]
      · rcases Sym2.eq_iff.mp he₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hij, hij.symm]
        · simp [hij, hij.symm]
      · intro e _ hne
        have hnot1 : ¬ (i = src e ∧ j = tgt e) := fun ⟨hs, ht⟩ ↦
          hne (huniq e (by rw [hs, ht]))
        have hnot2 : ¬ (i = tgt e ∧ j = src e) := fun ⟨hs, ht⟩ ↦
          hne (huniq e (by rw [hs, ht, Sym2.eq_swap]))
        by_cases his : i = src e
        · have hjs : j ≠ src e := his ▸ hij.symm
          have hjt : j ≠ tgt e := fun hjt ↦ hnot1 ⟨his, hjt⟩
          simp [his, hjs, hjt]
        · by_cases hit : i = tgt e
          · have hjs : j ≠ src e := fun hjs ↦ hnot2 ⟨hit, hjs⟩
            have hjt : j ≠ tgt e := hit ▸ hij.symm
            simp [hit, hjs, hjt]
          · simp [his, hit]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · simp only [hadj, ↓reduceIte, neg_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases his : i = src e
      · have hjs : j ≠ src e := his ▸ hij.symm
        have hjt : j ≠ tgt e := fun hjt ↦ hadj (his ▸ hjt ▸ h.adj e)
        simp [his, hjs, hjt]
      · by_cases hit : i = tgt e
        · have hjs : j ≠ src e := fun hjs ↦ hadj (hit ▸ hjs ▸ (h.adj e).symm)
          have hjt : j ≠ tgt e := hit ▸ hij.symm
          simp [hit, hjs, hjt]
        · simp [his, hit]
  have hrow : M *ᵥ 1 = 0 := by
    rw [← Matrix.mulVec_mulVec, signedIncMatrix_transpose_mulVec]
    have hzero : (fun e : Fin m ↦ (1 : Fin n → ℝ) (src e) - (1 : Fin n → ℝ) (tgt e)) = 0 := by
      ext e; simp
    rw [hzero, Matrix.mulVec_zero]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiff : ((M - G.lapMatrix ℝ) *ᵥ (1 : Fin n → ℝ)) i = 0 := by
      rw [Matrix.sub_mulVec, hrow, G.lapMatrix_mulVec_one_eq_zero ℝ, sub_self, Pi.zero_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.one_apply, mul_one] at hdiff
    rw [Finset.sum_eq_single i] at hdiff
    · exact sub_eq_zero.mp hdiff
    · intro k _ hki
      exact sub_eq_zero.mpr (hoff i k hki.symm)
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · exact hoff i j hij

/-- The scalar augmented incidence matrix $[\mathcal{A}, e^l] \in \mathbb{R}^{n \times (m + 1)}$,
appending the coordinate unit vector $e^l$ of anchor agent `l` as the last column of
`signedIncMatrix src tgt`. -/
noncomputable def augIncMatrix {n m : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) :
    Matrix (Fin n) (Fin (m + 1)) ℝ :=
  Matrix.of fun i k ↦
    Fin.lastCases (if i = l then (1 : ℝ) else 0) (fun e ↦ signedIncMatrix src tgt i e) k

/-- Definitional unfolding of `DNADMM.augIncMatrix`. -/
lemma augIncMatrix_def {n m : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) :
    augIncMatrix src tgt l =
      Matrix.of fun i k ↦
        Fin.lastCases (if i = l then (1 : ℝ) else 0) (fun e ↦ signedIncMatrix src tgt i e) k :=
  rfl

lemma augIncMatrix_apply {n m : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (i : Fin n)
    (k : Fin (m + 1)) :
    augIncMatrix src tgt l i k =
      Fin.lastCases (if i = l then (1 : ℝ) else 0) (fun e ↦ signedIncMatrix src tgt i e) k :=
  rfl

@[simp, grind =]
lemma augIncMatrix_apply_castSucc {n m : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (i : Fin n)
    (e : Fin m) :
    augIncMatrix src tgt l i (Fin.castSucc e) = signedIncMatrix src tgt i e := by
  simp [augIncMatrix_apply]

@[simp, grind =]
lemma augIncMatrix_apply_last {n m : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (i : Fin n) :
    augIncMatrix src tgt l i (Fin.last m) = if i = l then 1 else 0 := by
  simp [augIncMatrix_apply]

/-- For any graph orientation `(src, tgt)` of `G` and anchor `l : Fin n`, the augmented incidence
matrix satisfies $[\mathcal{A}, e^l][\mathcal{A}, e^l]^\top = L(G) + e^l (e^l)^\top$. -/
theorem augIncMatrix_mul_transpose {n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (l : Fin n) :
    augIncMatrix src tgt l * (augIncMatrix src tgt l)ᵀ =
      G.lapMatrix ℝ + Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.transpose_apply, augIncMatrix_apply_castSucc, augIncMatrix_apply_last,
    Matrix.add_apply, Matrix.vecMulVec_apply, Pi.single_apply]
  have hinc :
      ∑ e : Fin m, signedIncMatrix src tgt i e * signedIncMatrix src tgt j e =
        G.lapMatrix ℝ i j := by
    rw [← signedIncMatrix_mul_transpose h, Matrix.mul_apply]
    rfl
  rw [hinc]

/-- On a connected graph `G`, adding the rank-one anchor matrix $e^l (e^l)^\top$ to the graph
Laplacian $L(G)$ yields a strictly positive definite matrix. -/
theorem posDef_lapMatrix_add_anchor {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (l : Fin n) :
    (G.lapMatrix ℝ + Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1)).PosDef := by
  have hL_psd : (G.lapMatrix ℝ).PosSemidef := G.posSemidef_lapMatrix ℝ
  have hE_psd : (Matrix.vecMulVec (Pi.single l (1 : ℝ)) (Pi.single l (1 : ℝ))).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (Pi.single l (1 : ℝ))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hL_psd.add hE_psd).isHermitian fun x hx ↦ ?_
  have hL_nonneg : 0 ≤ star x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := hL_psd.dotProduct_mulVec_nonneg x
  have hE_eq : star x ⬝ᵥ (Matrix.vecMulVec (Pi.single l (1 : ℝ)) (Pi.single l 1) *ᵥ x) =
      (x l) ^ 2 := by
    simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply]
    rw [Finset.sum_eq_single l]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single l]
      · simp [sq]
      · intro j _ hjl; simp [hjl]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro i _ hil
      simp [hil]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [Matrix.add_mulVec, dotProduct_add, hE_eq]
  have hsum_nonneg : 0 ≤ star x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) + (x l) ^ 2 :=
    add_nonneg hL_nonneg (sq_nonneg _)
  refine lt_of_le_of_ne hsum_nonneg fun hzero ↦ hx ?_
  have hzero' := hzero.symm
  have hxl2 : (x l) ^ 2 = 0 := by nlinarith [sq_nonneg (x l)]
  have hxl : x l = 0 := sq_eq_zero_iff.mp hxl2
  have hLx0 : (G.lapMatrix ℝ).toLinearMap₂' ℝ x x = 0 := by
    have hdot0 : star x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = 0 := by linarith
    simpa only [Matrix.toLinearMap₂'_apply', star_trivial] using hdot0
  have hconst := (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ x).mp hLx0
  ext i
  exact (hconst i l (hconn i l)).trans hxl

end ScalarIncidence

/-! ### 2. Kronecker-Lifted Network Constraint Matrices ($A, E^l, B$) -/

section KroneckerMatrices

/-- The block signed incidence matrix
$A = \mathcal{A} \otimes I_d \in \mathbb{R}^{nd \times md}$. -/
noncomputable def blockIncA {n m : ℕ} (src tgt : Fin m → Fin n) (d : ℕ) :
    Matrix (Fin n × Fin d) (Fin m × Fin d) ℝ :=
  signedIncMatrix src tgt ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `DNADMM.blockIncA`. -/
lemma blockIncA_def {n m : ℕ} (src tgt : Fin m → Fin n) (d : ℕ) :
    blockIncA src tgt d = signedIncMatrix src tgt ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) :=
  rfl

@[simp, grind =]
lemma blockIncA_apply {n m : ℕ} (src tgt : Fin m → Fin n) (d : ℕ)
    (p : Fin n × Fin d) (q : Fin m × Fin d) :
    blockIncA src tgt d p q = if p.2 = q.2 then signedIncMatrix src tgt p.1 q.1 else 0 := by
  simp [blockIncA_def, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma blockIncA_transpose {n m : ℕ} (src tgt : Fin m → Fin n) (d : ℕ) :
    (blockIncA src tgt d)ᵀ = (signedIncMatrix src tgt)ᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [blockIncA_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

/-- The block coordinate-selection matrix $E^l = e^l \otimes I_d \in \mathbb{R}^{nd \times d}$
selecting the $d$-dimensional block of anchor agent `l : Fin n`. -/
noncomputable def blockAnchorE (n d : ℕ) (l : Fin n) :
    Matrix (Fin n × Fin d) (Fin d) ℝ :=
  Matrix.of fun p b ↦ if p.1 = l ∧ p.2 = b then 1 else 0

/-- Definitional unfolding of `DNADMM.blockAnchorE`. -/
lemma blockAnchorE_def (n d : ℕ) (l : Fin n) :
    blockAnchorE n d l = Matrix.of fun p b ↦ if p.1 = l ∧ p.2 = b then 1 else 0 :=
  rfl

@[simp, grind =]
lemma blockAnchorE_apply (n d : ℕ) (l : Fin n) (p : Fin n × Fin d) (b : Fin d) :
    blockAnchorE n d l p b = if p.1 = l ∧ p.2 = b then 1 else 0 :=
  rfl

/-- Outer-product identity $E^l (E^l)^\top = (e^l (e^l)^\top) \otimes I_d$. -/
theorem blockAnchorE_mul_transpose (n d : ℕ) (l : Fin n) :
    blockAnchorE n d l * (blockAnchorE n d l)ᵀ =
      Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockAnchorE_apply, Matrix.kronecker_apply,
    Matrix.vecMulVec_apply, Pi.single_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · by_cases hi : i = l <;> by_cases hj : j = l <;> simp [hi, hj]
    · intro c _ hca; simp [Ne.symm hca]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · simp only [hab, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hac : a = c
    · subst hac; simp [Ne.symm hab]
    · simp [hac]

/-- Isometry identity $(E^l)^\top E^l = I_d$. -/
@[simp]
theorem blockAnchorE_transpose_mul (n d : ℕ) (l : Fin n) :
    (blockAnchorE n d l)ᵀ * blockAnchorE n d l = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockAnchorE_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (l, a)]
  · by_cases hab : a = b <;> simp [hab]
  · rintro ⟨i, c⟩ _ hne
    have hnot : ¬ (i = l ∧ c = a) := by
      rintro ⟨rfl, rfl⟩; exact hne rfl
    simp [hnot]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- The full network constraint matrix
$B = [\mathcal{A}, e^l] \otimes I_d \in \mathbb{R}^{nd \times (m+1)d}$. -/
noncomputable def constraintB {n m : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (d : ℕ) :
    Matrix (Fin n × Fin d) (Fin (m + 1) × Fin d) ℝ :=
  augIncMatrix src tgt l ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `DNADMM.constraintB`. -/
lemma constraintB_def {n m : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (d : ℕ) :
    constraintB src tgt l d = augIncMatrix src tgt l ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) :=
  rfl

@[simp, grind =]
lemma constraintB_apply {n m : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (d : ℕ)
    (p : Fin n × Fin d) (q : Fin (m + 1) × Fin d) :
    constraintB src tgt l d p q = if p.2 = q.2 then augIncMatrix src tgt l p.1 q.1 else 0 := by
  simp [constraintB_def, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma constraintB_transpose {n m : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (d : ℕ) :
    (constraintB src tgt l d)ᵀ =
      (augIncMatrix src tgt l)ᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [constraintB_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

/-- For any graph orientation `(src, tgt)` of `G`, the Kronecker-lifted incidence matrix satisfies
$A A^\top = L(G) \otimes I_d$. -/
theorem blockIncA_mul_transpose {n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (d : ℕ) :
    blockIncA src tgt d * (blockIncA src tgt d)ᵀ =
      G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [blockIncA_transpose, blockIncA_def, ← Matrix.mul_kronecker_mul,
    signedIncMatrix_mul_transpose h, mul_one]

/-- For any graph orientation `(src, tgt)` of `G` and anchor `l : Fin n`, the constraint matrix $B$
satisfies $B B^\top = (L(G) + e^l (e^l)^\top) \otimes I_d$. -/
theorem constraintB_mul_transpose {n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (l : Fin n) (d : ℕ) :
    constraintB src tgt l d * (constraintB src tgt l d)ᵀ =
      (G.lapMatrix ℝ + Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1)) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [constraintB_transpose, constraintB_def, ← Matrix.mul_kronecker_mul,
    augIncMatrix_mul_transpose h l, mul_one]

/-- On a connected graph `G`, the matrix product $B B^\top$ is strictly positive definite. -/
theorem posDef_constraintB_mul_transpose {n m : ℕ} {G : SimpleGraph (Fin n)}
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (hconn : G.Connected)
    (l : Fin n) (d : ℕ) :
    (constraintB src tgt l d * (constraintB src tgt l d)ᵀ).PosDef := by
  classical
  rw [constraintB_mul_transpose h l d]
  exact (posDef_lapMatrix_add_anchor hconn l).kronecker Matrix.PosDef.one

end KroneckerMatrices

/-! ### 3. Smallest Positive Eigenvalue $\lambda_{\min}(B^\top B)$ -/

section SmallestPosEig

/-- The smallest strictly positive eigenvalue $\lambda_{\min}(B^\top B)$ of $B^\top B$, defined as
the infimum of the strictly positive elements of the real spectrum of $B^\top B$. -/
noncomputable def smallestPosEigBTB {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    (B : Matrix N M ℝ) : ℝ :=
  sInf {μ ∈ spectrum ℝ (Bᵀ * B) | 0 < μ}

/-- Definitional unfolding of `DNADMM.smallestPosEigBTB`. -/
lemma smallestPosEigBTB_def {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    (B : Matrix N M ℝ) :
    smallestPosEigBTB B = sInf {μ ∈ spectrum ℝ (Bᵀ * B) | 0 < μ} :=
  rfl

/-- `smallestPosEigBTB B` is always nonnegative. -/
theorem smallestPosEigBTB_nonneg {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    (B : Matrix N M ℝ) :
    0 ≤ smallestPosEigBTB B := by
  rw [smallestPosEigBTB_def]
  exact Real.sInf_nonneg fun _ h ↦ h.2.le

/-- On a connected graph `G` with `0 < d`, the set of strictly positive eigenvalues of $B^\top B$
for $B = \mathrm{constraintB}(\mathrm{src}, \mathrm{tgt}, l, d)$ is nonempty. -/
theorem nonempty_pos_spectrum_constraintB {n m d : ℕ} {G : SimpleGraph (Fin n)}
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt)
    (hconn : G.Connected) (l : Fin n) (hd : 0 < d) :
    {μ ∈ spectrum ℝ ((constraintB src tgt l d)ᵀ * constraintB src tgt l d) | 0 < μ}.Nonempty := by
  set B := constraintB src tgt l d
  have hP : (B * Bᵀ).PosDef := posDef_constraintB_mul_transpose h hconn l d
  let i₀ : Fin n × Fin d := (l, ⟨0, hd⟩)
  set μ₀ : ℝ := hP.isHermitian.eigenvalues i₀
  have hμ₀_pos : 0 < μ₀ := hP.eigenvalues_pos i₀
  let u : Fin n × Fin d → ℝ := ⇑(hP.isHermitian.eigenvectorBasis i₀)
  have hu_eig : (B * Bᵀ) *ᵥ u = μ₀ • u := hP.isHermitian.mulVec_eigenvectorBasis i₀
  have hu_ne : u ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (hP.isHermitian.eigenvectorBasis.orthonormal.ne_zero i₀)
  let v : Fin (m + 1) × Fin d → ℝ := Bᵀ *ᵥ u
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : (B * Bᵀ) *ᵥ u = 0 := by
      rw [← Matrix.mulVec_mulVec]
      exact (congrArg (B *ᵥ ·) hv0).trans (Matrix.mulVec_zero B)
    rw [hu_eig] at h1
    exact hu_ne ((smul_eq_zero.mp h1).resolve_left hμ₀_pos.ne')
  have hv_eig : (Bᵀ * B) *ᵥ v = μ₀ • v := by
    calc
      (Bᵀ * B) *ᵥ v = Bᵀ *ᵥ (B *ᵥ (Bᵀ *ᵥ u)) := by
        simpa [v] using (Matrix.mulVec_mulVec (Bᵀ *ᵥ u) Bᵀ B).symm
      _ = Bᵀ *ᵥ ((B * Bᵀ) *ᵥ u) := by
        rw [Matrix.mulVec_mulVec u B Bᵀ]
      _ = Bᵀ *ᵥ (μ₀ • u) := by
        rw [hu_eig]
      _ = μ₀ • v := by
        rw [Matrix.mulVec_smul]
  have hμ₀_mem : μ₀ ∈ spectrum ℝ (Bᵀ * B) := by
    rw [← Matrix.spectrum_toLin']
    apply Module.End.HasEigenvalue.mem_spectrum
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_genEigenspace_one.mpr hv_eig, hv_ne⟩
  exact ⟨μ₀, hμ₀_mem, hμ₀_pos⟩

private lemma smallestPosEigBTB_mem_set_constraintB {n m d : ℕ} {G : SimpleGraph (Fin n)}
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt)
    (hconn : G.Connected) (l : Fin n) (hd : 0 < d) :
    smallestPosEigBTB (constraintB src tgt l d) ∈
      {μ ∈ spectrum ℝ ((constraintB src tgt l d)ᵀ * constraintB src tgt l d) | 0 < μ} := by
  set B := constraintB src tgt l d
  have hfin : {μ ∈ spectrum ℝ (Bᵀ * B) | 0 < μ}.Finite :=
    (Bᵀ * B).finite_real_spectrum.subset fun _ hμ ↦ hμ.1
  have hne := nonempty_pos_spectrum_constraintB h hconn l hd
  have hbdd : BddBelow {μ ∈ spectrum ℝ (Bᵀ * B) | 0 < μ} := ⟨0, fun _ hμ ↦ hμ.2.le⟩
  rw [smallestPosEigBTB_def]
  exact hfin.isClosed.csInf_mem hne hbdd

/-- On a connected graph `G` with `0 < d`, the smallest positive eigenvalue
`smallestPosEigBTB (constraintB src tgt l d)` is strictly positive. -/
theorem smallestPosEigBTB_pos {n m d : ℕ} {G : SimpleGraph (Fin n)}
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (hconn : G.Connected)
    (l : Fin n) (hd : 0 < d) :
    0 < smallestPosEigBTB (constraintB src tgt l d) :=
  (smallestPosEigBTB_mem_set_constraintB h hconn l hd).2

/-- On a connected graph `G` with `0 < d`, `smallestPosEigBTB (constraintB src tgt l d)` belongs to
the real spectrum of $B^\top B$. -/
theorem smallestPosEigBTB_mem_spectrum {n m d : ℕ} {G : SimpleGraph (Fin n)}
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (hconn : G.Connected)
    (l : Fin n) (hd : 0 < d) :
    smallestPosEigBTB (constraintB src tgt l d) ∈
      spectrum ℝ ((constraintB src tgt l d)ᵀ * constraintB src tgt l d) :=
  (smallestPosEigBTB_mem_set_constraintB h hconn l hd).1

private lemma inner_toEuclideanLin_transpose_left {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] (B : Matrix N M ℝ)
    (u : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ M) :
    ⟪Matrix.toEuclideanLin Bᵀ u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin B v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Rayleigh-quotient lower bound on $\mathrm{range}(B^\top)$: for any matrix $B \in \mathbb{R}^{N
\times M}$ and any vector $y \in \mathrm{range}(B^\top) \subseteq \mathbb{R}^M$,
$\lambda_{\min}(B^\top B) \|y\|^2 \le \|B y\|^2$. -/
theorem smallestPosEigBTB_mul_norm_sq_le {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] (B : Matrix N M ℝ) {y : EuclideanSpace ℝ M}
    (hy : y ∈ LinearMap.range (Matrix.toEuclideanLin Bᵀ)) :
    smallestPosEigBTB B * ‖y‖ ^ 2 ≤ ‖Matrix.toEuclideanLin B y‖ ^ 2 := by
  obtain ⟨u, rfl⟩ := hy
  set y : EuclideanSpace ℝ M := Matrix.toEuclideanLin Bᵀ u
  have hQ_psd : (Bᵀ * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  let b : OrthonormalBasis M ℝ (EuclideanSpace ℝ M) := hQ_psd.isHermitian.eigenvectorBasis
  let lam : M → ℝ := hQ_psd.isHermitian.eigenvalues
  have hQ_eig : ∀ k : M, Matrix.toEuclideanLin (Bᵀ * B) (b k) = lam k • b k := fun k ↦ by
    apply PiLp.ext
    intro j
    exact congr_fun (hQ_psd.isHermitian.mulVec_eigenvectorBasis k) j
  have hzero_orth : ∀ k : M, lam k = 0 → ⟪b k, y⟫_ℝ = 0 := fun k hk0 ↦ by
    have hBbk_sq : ‖Matrix.toEuclideanLin B (b k)‖ ^ 2 = 0 := by
      calc
        ‖Matrix.toEuclideanLin B (b k)‖ ^ 2
            = ⟪Matrix.toEuclideanLin B (b k), Matrix.toEuclideanLin B (b k)⟫_ℝ :=
              (real_inner_self_eq_norm_sq _).symm
        _ = ⟪Matrix.toEuclideanLin Bᵀ (Matrix.toEuclideanLin B (b k)), b k⟫_ℝ :=
              (inner_toEuclideanLin_transpose_left B _ _).symm
        _ = ⟪Matrix.toEuclideanLin (Bᵀ * B) (b k), b k⟫_ℝ := by
              congr 1
              apply PiLp.ext; intro j
              simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        _ = ⟪lam k • b k, b k⟫_ℝ := by rw [hQ_eig k]
        _ = 0 := by rw [hk0, zero_smul, inner_zero_left]
    have hBbk : Matrix.toEuclideanLin B (b k) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hBbk_sq)
    calc
      ⟪b k, Matrix.toEuclideanLin Bᵀ u⟫_ℝ
          = ⟪Matrix.toEuclideanLin Bᵀ u, b k⟫_ℝ := real_inner_comm _ _
      _ = ⟪u, Matrix.toEuclideanLin B (b k)⟫_ℝ := inner_toEuclideanLin_transpose_left B u (b k)
      _ = 0 := by rw [hBbk, inner_zero_right]
  have hy_norm : ‖y‖ ^ 2 = ∑ k : M, ⟪b k, y⟫_ℝ ^ 2 := by
    have hp := b.sum_sq_norm_inner_right y
    simp only [Real.norm_eq_abs, sq_abs] at hp
    exact hp.symm
  have hBy_norm : ‖Matrix.toEuclideanLin B y‖ ^ 2 = ∑ k : M, lam k * ⟪b k, y⟫_ℝ ^ 2 := by
    have hrepr : y = ∑ k : M, ⟪b k, y⟫_ℝ • b k := (b.sum_repr' y).symm
    have hQy : Matrix.toEuclideanLin (Bᵀ * B) y =
        ∑ k : M, (lam k * ⟪b k, y⟫_ℝ) • b k := by
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, hQ_eig k, smul_smul, mul_comm]
    calc
      ‖Matrix.toEuclideanLin B y‖ ^ 2
          = ⟪Matrix.toEuclideanLin B y, Matrix.toEuclideanLin B y⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
      _ = ⟪Matrix.toEuclideanLin Bᵀ (Matrix.toEuclideanLin B y), y⟫_ℝ :=
            (inner_toEuclideanLin_transpose_left B _ _).symm
      _ = ⟪Matrix.toEuclideanLin (Bᵀ * B) y, y⟫_ℝ := by
            congr 1
            apply PiLp.ext; intro j
            simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = ⟪∑ k : M, (lam k * ⟪b k, y⟫_ℝ) • b k, y⟫_ℝ := by rw [hQy]
      _ = ∑ k : M, lam k * ⟪b k, y⟫_ℝ ^ 2 := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [inner_smul_left]
            simp [sq, mul_assoc]
  have hbdd : BddBelow {μ ∈ spectrum ℝ (Bᵀ * B) | 0 < μ} := ⟨0, fun _ hμ ↦ hμ.2.le⟩
  rw [hy_norm, hBy_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hky : ⟪b k, y⟫_ℝ = 0
  · simp [hky]
  · have hlam_ne : lam k ≠ 0 := fun hk0 ↦ hky (hzero_orth k hk0)
    have hlam_pos : 0 < lam k := lt_of_le_of_ne (hQ_psd.eigenvalues_nonneg k) hlam_ne.symm
    have hle : smallestPosEigBTB B ≤ lam k := by
      rw [smallestPosEigBTB_def]
      exact csInf_le hbdd ⟨hQ_psd.isHermitian.eigenvalues_mem_spectrum_real k, hlam_pos⟩
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Existential-witness form of `DNADMM.smallestPosEigBTB_mul_norm_sq_le`. -/
theorem smallestPosEigBTB_mul_norm_sq_le_of_exists {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] (B : Matrix N M ℝ) {y : EuclideanSpace ℝ M}
    (hy : ∃ u : EuclideanSpace ℝ N, Matrix.toEuclideanLin Bᵀ u = y) :
    smallestPosEigBTB B * ‖y‖ ^ 2 ≤ ‖Matrix.toEuclideanLin B y‖ ^ 2 :=
  smallestPosEigBTB_mul_norm_sq_le B (LinearMap.mem_range.mpr hy)

end SmallestPosEig

/-! ### 4. Stacked Block Coordinates and Action Identities -/

section AgentBlocks

/-- Extracts the $i$-th agent's $d$-dimensional block $x^i \in \mathbb{R}^d$ from a stacked primal
vector $x \in \mathbb{R}^{nd}$. -/
noncomputable def agentBlock {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun a ↦ x (i, a))

/-- Definitional unfolding of `DNADMM.agentBlock`. -/
lemma agentBlock_def {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock x i = WithLp.toLp 2 (fun a ↦ x (i, a)) :=
  rfl

@[simp, grind =]
lemma agentBlock_apply {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) (a : Fin d) :
    agentBlock x i a = x (i, a) :=
  rfl

@[simp, grind =]
lemma agentBlock_zero {n d : ℕ} (i : Fin n) :
    agentBlock (0 : EuclideanSpace ℝ (Fin n × Fin d)) i = 0 := by
  ext a; rfl

@[simp, grind =]
lemma agentBlock_add {n d : ℕ} (x y : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (x + y) i = agentBlock x i + agentBlock y i := by
  ext a; rfl

@[simp, grind =]
lemma agentBlock_sub {n d : ℕ} (x y : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (x - y) i = agentBlock x i - agentBlock y i := by
  ext a; rfl

@[simp, grind =]
lemma agentBlock_smul {n d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (c • x) i = c • agentBlock x i := by
  ext a; rfl

@[simp, grind =]
lemma agentBlock_neg {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (-x) i = -agentBlock x i := by
  ext a; rfl

/-- Two stacked vectors in `EuclideanSpace ℝ (Fin n × Fin d)` are equal if all of their agent
blocks agree. -/
theorem ext_agentBlock {n d : ℕ} {x y : EuclideanSpace ℝ (Fin n × Fin d)}
    (h : ∀ i : Fin n, agentBlock x i = agentBlock y i) :
    x = y := by
  ext ⟨i, a⟩
  exact congr_fun (congrArg WithLp.ofLp (h i)) a

/-- Stacks an agent-indexed family of blocks `x : Fin n → EuclideanSpace ℝ (Fin d)` into a single
vector in `EuclideanSpace ℝ (Fin n × Fin d)`. -/
noncomputable def ofAgentBlocks {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  WithLp.toLp 2 (fun p ↦ x p.1 p.2)

/-- Definitional unfolding of `DNADMM.ofAgentBlocks`. -/
lemma ofAgentBlocks_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofAgentBlocks x = WithLp.toLp 2 (fun p ↦ x p.1 p.2) :=
  rfl

@[simp, grind =]
lemma ofAgentBlocks_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (p : Fin n × Fin d) :
    ofAgentBlocks x p = x p.1 p.2 :=
  rfl

@[simp, grind =]
lemma agentBlock_ofAgentBlocks {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    agentBlock (ofAgentBlocks x) i = x i := by
  ext a; rfl

@[simp, grind =]
lemma ofAgentBlocks_agentBlock {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ofAgentBlocks (agentBlock x) = x := by
  ext ⟨i, a⟩; rfl

@[simp, grind =]
lemma ofAgentBlocks_zero {n d : ℕ} :
    ofAgentBlocks (0 : Fin n → EuclideanSpace ℝ (Fin d)) = 0 := by
  ext ⟨i, a⟩; rfl

@[simp, grind =]
lemma ofAgentBlocks_add {n d : ℕ} (x y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofAgentBlocks (x + y) = ofAgentBlocks x + ofAgentBlocks y := by
  ext ⟨i, a⟩; rfl

@[simp, grind =]
lemma ofAgentBlocks_sub {n d : ℕ} (x y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofAgentBlocks (x - y) = ofAgentBlocks x - ofAgentBlocks y := by
  ext ⟨i, a⟩; rfl

@[simp, grind =]
lemma ofAgentBlocks_smul {n d : ℕ} (c : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofAgentBlocks (c • x) = c • ofAgentBlocks x := by
  ext ⟨i, a⟩; rfl

@[simp, grind =]
lemma ofAgentBlocks_neg {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofAgentBlocks (-x) = -ofAgentBlocks x := by
  ext ⟨i, a⟩; rfl

/-- Constructs the consensus vector $[w^\top, \dots, w^\top]^\top \in \mathbb{R}^{nd}$ repeating a
common $d$-dimensional vector `w` across all `n` agents. -/
noncomputable def constAgentBlocks (n : ℕ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  ofAgentBlocks (fun _ ↦ w)

/-- Definitional unfolding of `DNADMM.constAgentBlocks`. -/
lemma constAgentBlocks_def (n : ℕ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    constAgentBlocks n w = ofAgentBlocks (fun _ ↦ w) :=
  rfl

@[simp, grind =]
lemma constAgentBlocks_apply (n : ℕ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (p : Fin n × Fin d) :
    constAgentBlocks n w p = w p.2 :=
  rfl

@[simp, grind =]
lemma agentBlock_constAgentBlocks (n : ℕ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    agentBlock (constAgentBlocks n w) i = w := by
  ext a; rfl

@[simp, grind =]
lemma constAgentBlocks_zero (n : ℕ) {d : ℕ} :
    constAgentBlocks n (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext ⟨i, a⟩; rfl

@[simp, grind =]
lemma constAgentBlocks_add (n : ℕ) {d : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    constAgentBlocks n (w₁ + w₂) = constAgentBlocks n w₁ + constAgentBlocks n w₂ := by
  ext ⟨i, a⟩; rfl

@[simp, grind =]
lemma constAgentBlocks_sub (n : ℕ) {d : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    constAgentBlocks n (w₁ - w₂) = constAgentBlocks n w₁ - constAgentBlocks n w₂ := by
  ext ⟨i, a⟩; rfl

@[simp, grind =]
lemma constAgentBlocks_smul (n : ℕ) {d : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    constAgentBlocks n (c • w) = c • constAgentBlocks n w := by
  ext ⟨i, a⟩; rfl

@[simp, grind =]
lemma constAgentBlocks_neg (n : ℕ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    constAgentBlocks n (-w) = -constAgentBlocks n w := by
  ext ⟨i, a⟩; rfl

/-- Decomposition of the Euclidean inner product into the sum of agent-block inner products:
$\langle x, y \rangle = \sum_{i=1}^n \langle x^i, y^i \rangle$. -/
theorem inner_eq_sum_agentBlock {n d : ℕ} (x y : EuclideanSpace ℝ (Fin n × Fin d)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin n, ⟪agentBlock x i, agentBlock y i⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, agentBlock_apply]

/-- Decomposition of the squared Euclidean norm into the sum of squared agent-block norms:
$\|x\|^2 = \sum_{i=1}^n \|x^i\|^2$. -/
theorem norm_sq_eq_sum_agentBlock {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖agentBlock x i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_agentBlock]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (agentBlock x i)

/-- Every individual agent block has norm bounded by the stacked vector norm:
$\|x^i\| \le \|x\|$. -/
theorem norm_agentBlock_le {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    ‖agentBlock x i‖ ≤ ‖x‖ := by
  have hsq : ‖agentBlock x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_agentBlock]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖agentBlock x j‖) (Finset.mem_univ i)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2

end AgentBlocks

section EdgeAnchorBlocks

/-- Extracts the $e$-th edge's $d$-dimensional dual block $y^e \in \mathbb{R}^d$ from an augmented
dual/constraint vector $y \in \mathbb{R}^{(m+1)d}$. -/
noncomputable def edgeBlock {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (e : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun a ↦ y (Fin.castSucc e, a))

/-- Definitional unfolding of `DNADMM.edgeBlock`. -/
lemma edgeBlock_def {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (e : Fin m) :
    edgeBlock y e = WithLp.toLp 2 (fun a ↦ y (Fin.castSucc e, a)) :=
  rfl

@[simp, grind =]
lemma edgeBlock_apply {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (e : Fin m)
    (a : Fin d) :
    edgeBlock y e a = y (Fin.castSucc e, a) :=
  rfl

@[simp, grind =]
lemma edgeBlock_zero {m d : ℕ} (e : Fin m) :
    edgeBlock (0 : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) e = 0 := by
  ext a; rfl

@[simp, grind =]
lemma edgeBlock_add {m d : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (e : Fin m) :
    edgeBlock (y₁ + y₂) e = edgeBlock y₁ e + edgeBlock y₂ e := by
  ext a; rfl

@[simp, grind =]
lemma edgeBlock_sub {m d : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (e : Fin m) :
    edgeBlock (y₁ - y₂) e = edgeBlock y₁ e - edgeBlock y₂ e := by
  ext a; rfl

@[simp, grind =]
lemma edgeBlock_smul {m d : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (e : Fin m) :
    edgeBlock (c • y) e = c • edgeBlock y e := by
  ext a; rfl

@[simp, grind =]
lemma edgeBlock_neg {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (e : Fin m) :
    edgeBlock (-y) e = -edgeBlock y e := by
  ext a; rfl

/-- Extracts the $(m + 1)$-th (anchor) $d$-dimensional block $y^{m+1} \in \mathbb{R}^d$ from an
augmented dual/constraint vector $y \in \mathbb{R}^{(m+1)d}$. -/
noncomputable def anchorBlock {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun a ↦ y (Fin.last m, a))

/-- Definitional unfolding of `DNADMM.anchorBlock`. -/
lemma anchorBlock_def {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    anchorBlock y = WithLp.toLp 2 (fun a ↦ y (Fin.last m, a)) :=
  rfl

@[simp, grind =]
lemma anchorBlock_apply {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (a : Fin d) :
    anchorBlock y a = y (Fin.last m, a) :=
  rfl

@[simp, grind =]
lemma anchorBlock_zero {m d : ℕ} :
    anchorBlock (0 : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) = 0 := by
  ext a; rfl

@[simp, grind =]
lemma anchorBlock_add {m d : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    anchorBlock (y₁ + y₂) = anchorBlock y₁ + anchorBlock y₂ := by
  ext a; rfl

@[simp, grind =]
lemma anchorBlock_sub {m d : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    anchorBlock (y₁ - y₂) = anchorBlock y₁ - anchorBlock y₂ := by
  ext a; rfl

@[simp, grind =]
lemma anchorBlock_smul {m d : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    anchorBlock (c • y) = c • anchorBlock y := by
  ext a; rfl

@[simp, grind =]
lemma anchorBlock_neg {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    anchorBlock (-y) = -anchorBlock y := by
  ext a; rfl

/-- Concatenates the first $m$ blocks of $y \in \mathbb{R}^{(m+1)d}$ into the edge-dual vector
$y^{[m]} \in \mathbb{R}^{md}$. -/
noncomputable def edgeConcat {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    EuclideanSpace ℝ (Fin m × Fin d) :=
  WithLp.toLp 2 (fun p ↦ y (Fin.castSucc p.1, p.2))

/-- Definitional unfolding of `DNADMM.edgeConcat`. -/
lemma edgeConcat_def {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    edgeConcat y = WithLp.toLp 2 (fun p ↦ y (Fin.castSucc p.1, p.2)) :=
  rfl

@[simp, grind =]
lemma edgeConcat_apply {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (p : Fin m × Fin d) :
    edgeConcat y p = y (Fin.castSucc p.1, p.2) :=
  rfl

@[simp, grind =]
lemma agentBlock_edgeConcat {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (e : Fin m) :
    agentBlock (edgeConcat y) e = edgeBlock y e := by
  ext a; rfl

@[simp, grind =]
lemma edgeConcat_zero {m d : ℕ} :
    edgeConcat (0 : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) = 0 := by
  ext ⟨e, a⟩; rfl

@[simp, grind =]
lemma edgeConcat_add {m d : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    edgeConcat (y₁ + y₂) = edgeConcat y₁ + edgeConcat y₂ := by
  ext ⟨e, a⟩; rfl

@[simp, grind =]
lemma edgeConcat_sub {m d : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    edgeConcat (y₁ - y₂) = edgeConcat y₁ - edgeConcat y₂ := by
  ext ⟨e, a⟩; rfl

@[simp, grind =]
lemma edgeConcat_smul {m d : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    edgeConcat (c • y) = c • edgeConcat y := by
  ext ⟨e, a⟩; rfl

@[simp, grind =]
lemma edgeConcat_neg {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    edgeConcat (-y) = -edgeConcat y := by
  ext ⟨e, a⟩; rfl

/-- Two vectors in `EuclideanSpace ℝ (Fin (m + 1) × Fin d)` are equal if and only if all of their
edge blocks and their anchor block agree. -/
theorem ext_edgeBlock_anchorBlock {m d : ℕ} {y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hedge : ∀ e : Fin m, edgeBlock y₁ e = edgeBlock y₂ e)
    (hanchor : anchorBlock y₁ = anchorBlock y₂) :
    y₁ = y₂ := by
  ext ⟨k, a⟩
  refine Fin.lastCases ?_ ?_ k
  · exact congr_fun (congrArg WithLp.ofLp hanchor) a
  · intro e
    exact congr_fun (congrArg WithLp.ofLp (hedge e)) a

/-- Embeds an anchor vector `ẑ ∈ EuclideanSpace ℝ (Fin d)` into the last block
`[0, ..., 0, ẑᵀ]ᵀ` with zero on the first `m` blocks. -/
noncomputable def embedAnchor (m : ℕ) {d : ℕ} (zHat : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (m + 1) × Fin d) :=
  WithLp.toLp 2 (fun p ↦ if p.1 = Fin.last m then zHat p.2 else 0)

/-- Definitional unfolding of `DNADMM.embedAnchor`. -/
lemma embedAnchor_def (m : ℕ) {d : ℕ} (zHat : EuclideanSpace ℝ (Fin d)) :
    embedAnchor m zHat = WithLp.toLp 2 (fun p ↦ if p.1 = Fin.last m then zHat p.2 else 0) :=
  rfl

@[simp, grind =]
lemma embedAnchor_apply (m : ℕ) {d : ℕ} (zHat : EuclideanSpace ℝ (Fin d))
    (p : Fin (m + 1) × Fin d) :
    embedAnchor m zHat p = if p.1 = Fin.last m then zHat p.2 else 0 :=
  rfl

@[simp, grind =]
lemma embedAnchor_zero (m : ℕ) {d : ℕ} :
    embedAnchor m (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext ⟨k, a⟩; simp [embedAnchor_apply]

@[simp, grind =]
lemma embedAnchor_add (m : ℕ) {d : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin d)) :
    embedAnchor m (z₁ + z₂) = embedAnchor m z₁ + embedAnchor m z₂ := by
  ext ⟨k, a⟩; simp [embedAnchor_apply]; split_ifs <;> abel

@[simp, grind =]
lemma embedAnchor_sub (m : ℕ) {d : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin d)) :
    embedAnchor m (z₁ - z₂) = embedAnchor m z₁ - embedAnchor m z₂ := by
  ext ⟨k, a⟩; simp [embedAnchor_apply]; split_ifs <;> abel

@[simp, grind =]
lemma embedAnchor_smul (m : ℕ) {d : ℕ} (c : ℝ) (zHat : EuclideanSpace ℝ (Fin d)) :
    embedAnchor m (c • zHat) = c • embedAnchor m zHat := by
  ext ⟨k, a⟩; simp [embedAnchor_apply, mul_ite]

@[simp, grind =]
lemma embedAnchor_neg (m : ℕ) {d : ℕ} (zHat : EuclideanSpace ℝ (Fin d)) :
    embedAnchor m (-zHat) = -embedAnchor m zHat := by
  ext ⟨k, a⟩; simp [embedAnchor_apply]; split_ifs <;> abel

@[simp, grind =]
lemma edgeBlock_embedAnchor (m : ℕ) {d : ℕ} (zHat : EuclideanSpace ℝ (Fin d)) (e : Fin m) :
    edgeBlock (embedAnchor m zHat) e = 0 := by
  ext a
  simp [edgeBlock_apply, embedAnchor_apply, Fin.castSucc_ne_last]

@[simp, grind =]
lemma anchorBlock_embedAnchor (m : ℕ) {d : ℕ} (zHat : EuclideanSpace ℝ (Fin d)) :
    anchorBlock (embedAnchor m zHat) = zHat := by
  ext a
  simp [anchorBlock_apply, embedAnchor_apply]

@[simp, grind =]
lemma edgeConcat_embedAnchor (m : ℕ) {d : ℕ} (zHat : EuclideanSpace ℝ (Fin d)) :
    edgeConcat (embedAnchor m zHat) = 0 := by
  ext ⟨e, a⟩
  simp [edgeConcat_apply, embedAnchor_apply, Fin.castSucc_ne_last]

/-- Inner-product decomposition into edge concatenation and anchor block:
$\langle y_1, y_2 \rangle = \langle y_1^{[m]}, y_2^{[m]} \rangle + \langle y_1^{m+1}, y_2^{m+1}
\rangle$. -/
theorem inner_eq_edgeConcat_add_anchorBlock {m d : ℕ}
    (y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    ⟪y₁, y₂⟫_ℝ = ⟪edgeConcat y₁, edgeConcat y₂⟫_ℝ + ⟪anchorBlock y₁, anchorBlock y₂⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, edgeConcat_apply, anchorBlock_apply]
  rw [Fin.sum_univ_castSucc]

/-- Orthogonal norm decomposition $\|y\|^2 = \|y^{[m]}\|^2 + \|y^{m+1}\|^2$. -/
theorem norm_sq_eq_edgeConcat_add_anchorBlock {m d : ℕ}
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    ‖y‖ ^ 2 = ‖edgeConcat y‖ ^ 2 + ‖anchorBlock y‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_eq_edgeConcat_add_anchorBlock]

/-- The squared norm of the edge-block concatenation is bounded by the full squared norm:
$\|y^{[m]}\|^2 \le \|y\|^2$. -/
theorem norm_edgeConcat_sq_le {m d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    ‖edgeConcat y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [norm_sq_eq_edgeConcat_add_anchorBlock]
  linarith [sq_nonneg ‖anchorBlock y‖]

/-- Embedding an anchor block preserves the Euclidean norm: $\|[0, \dots, 0, \hat{z}^\top]^\top\| =
\|\hat{z}\|$. -/
@[simp]
theorem norm_embedAnchor (m : ℕ) {d : ℕ} (zHat : EuclideanSpace ℝ (Fin d)) :
    ‖embedAnchor m zHat‖ = ‖zHat‖ := by
  have hsq : ‖embedAnchor m zHat‖ ^ 2 = ‖zHat‖ ^ 2 := by
    rw [norm_sq_eq_edgeConcat_add_anchorBlock, edgeConcat_embedAnchor, anchorBlock_embedAnchor,
      norm_zero]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Inner product of an embedded anchor vector on the left reduces to the anchor block:
$\langle [0, \dots, 0, \hat{z}^\top]^\top, y \rangle = \langle \hat{z}, y^{m+1} \rangle$. -/
@[simp]
theorem inner_embedAnchor_left (m : ℕ) {d : ℕ} (zHat : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    ⟪embedAnchor m zHat, y⟫_ℝ = ⟪zHat, anchorBlock y⟫_ℝ := by
  rw [inner_eq_edgeConcat_add_anchorBlock, edgeConcat_embedAnchor, anchorBlock_embedAnchor,
    inner_zero_left, zero_add]

/-- Inner product of an embedded anchor vector on the right reduces to the anchor block:
$\langle y, [0, \dots, 0, \hat{z}^\top]^\top \rangle = \langle y^{m+1}, \hat{z} \rangle$. -/
@[simp]
theorem inner_embedAnchor_right (m : ℕ) {d : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) :
    ⟪y, embedAnchor m zHat⟫_ℝ = ⟪anchorBlock y, zHat⟫_ℝ := by
  rw [real_inner_comm, inner_embedAnchor_left, real_inner_comm]

end EdgeAnchorBlocks

section ActionIdentities

private lemma kronecker_one_mulVec_apply {N M : Type*} [Fintype M] {d : ℕ}
    (P : Matrix N M ℝ) (v : M × Fin d → ℝ) (i : N) (a : Fin d) :
    ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v) (i, a) =
      ∑ j : M, P i j * v (j, a) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Ne.symm hba]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Block decomposition of the constraint action $B y = A y^{[m]} + E^l y^{m+1}$. -/
theorem toEuclideanLin_constraintB_eq_add {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    Matrix.toEuclideanLin (constraintB src tgt l d) y =
      Matrix.toEuclideanLin (blockIncA src tgt d) (edgeConcat y) +
        Matrix.toEuclideanLin (blockAnchorE n d l) (anchorBlock y) := by
  ext ⟨i, a⟩
  simp only [PiLp.add_apply, Matrix.toLpLin_apply, PiLp.toLp_apply]
  rw [constraintB_def, kronecker_one_mulVec_apply, Fin.sum_univ_castSucc,
    blockIncA_def, kronecker_one_mulVec_apply]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [augIncMatrix_apply_castSucc, edgeConcat_apply]
  · rw [augIncMatrix_apply_last]
    simp only [Matrix.mulVec, dotProduct, blockAnchorE_apply, anchorBlock_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hil : i = l <;> simp [hil]
    · intro b _ hba; simp [Ne.symm hba]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Agent-block evaluation of the coordinate-selection operator $E^l$: $(E^l w)^i = w$ if $i = l$
and $0$ otherwise. -/
@[simp, grind =]
theorem agentBlock_toEuclideanLin_blockAnchorE (n d : ℕ) (l : Fin n)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    agentBlock (Matrix.toEuclideanLin (blockAnchorE n d l) w) i = if i = l then w else 0 := by
  ext a
  simp only [agentBlock_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, blockAnchorE_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hil : i = l <;> simp [hil]
  · intro b _ hba; simp [Ne.symm hba]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Agent-block evaluation of the block incidence operator $A = \mathcal{A} \otimes I_d$ agrees
with `SimpleGraph.blockIncidence`. -/
theorem agentBlock_toEuclideanLin_blockIncA {n m d : ℕ} (src tgt : Fin m → Fin n)
    (w : EuclideanSpace ℝ (Fin m × Fin d)) (i : Fin n) :
    agentBlock (Matrix.toEuclideanLin (blockIncA src tgt d) w) i =
      SimpleGraph.blockIncidence src tgt (agentBlock w) i := by
  ext a
  simp only [agentBlock_apply, Matrix.toLpLin_apply, blockIncA_def,
    kronecker_one_mulVec_apply, signedIncMatrix_apply, SimpleGraph.blockIncidence_apply]
  have hsum :
      (∑ e : Fin m, ((if i = src e then agentBlock w e else 0) -
        (if i = tgt e then agentBlock w e else 0))) a =
      ∑ e : Fin m, (((if i = src e then agentBlock w e else 0) -
        (if i = tgt e then agentBlock w e else 0)) a) := by
    let f : Fin m → EuclideanSpace ℝ (Fin d) := fun e ↦
      (if i = src e then agentBlock w e else 0) - (if i = tgt e then agentBlock w e else 0)
    change (∑ e : Fin m, f e).ofLp a = ∑ e : Fin m, (f e).ofLp a
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp [agentBlock_apply]

/-- Acting with $B$ on an embedded anchor vector $[0, \dots, 0, \hat{z}^\top]^\top$ coincides with
the anchor-selection operator $E^l \hat{z}$. -/
@[simp]
theorem toEuclideanLin_constraintB_embedAnchor {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    (zHat : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (constraintB src tgt l d) (embedAnchor m zHat) =
      Matrix.toEuclideanLin (blockAnchorE n d l) zHat := by
  rw [toEuclideanLin_constraintB_eq_add, edgeConcat_embedAnchor, anchorBlock_embedAnchor,
    map_zero, zero_add]

/-- Isometric action of the coordinate-selection operator $E^l$:
$\|E^l \hat{z}\| = \|\hat{z}\|$. -/
@[simp]
theorem norm_toEuclideanLin_blockAnchorE (n d : ℕ) (l : Fin n)
    (zHat : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin (blockAnchorE n d l) zHat‖ = ‖zHat‖ := by
  have hsq : ‖Matrix.toEuclideanLin (blockAnchorE n d l) zHat‖ ^ 2 = ‖zHat‖ ^ 2 := by
    rw [norm_sq_eq_sum_agentBlock, Finset.sum_eq_single l]
    · simp
    · intro i _ hil; simp [hil]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Isometric action of $B$ on embedded anchor vectors:
$\|B [0, \dots, 0, \hat{z}^\top]^\top\| = \|\hat{z}\|$. -/
theorem norm_toEuclideanLin_constraintB_embedAnchor {n m d : ℕ} (src tgt : Fin m → Fin n)
    (l : Fin n) (zHat : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin (constraintB src tgt l d) (embedAnchor m zHat)‖ = ‖zHat‖ := by
  rw [toEuclideanLin_constraintB_embedAnchor, norm_toEuclideanLin_blockAnchorE]

/-- The first $m$ blocks of $B^\top x$ equal $A^\top x$. -/
@[simp]
theorem edgeConcat_toEuclideanLin_constraintB_transpose {n m d : ℕ} (src tgt : Fin m → Fin n)
    (l : Fin n) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    edgeConcat (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x) =
      Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x := by
  ext ⟨e, a⟩
  simp only [edgeConcat_apply, Matrix.toLpLin_apply, PiLp.toLp_apply, constraintB_transpose,
    blockIncA_transpose, kronecker_one_mulVec_apply, Matrix.transpose_apply,
    augIncMatrix_apply_castSucc]

/-- Edge-block evaluation of $A^\top x$:
$(A^\top x)^e = x^{\mathrm{src}(e)} - x^{\mathrm{tgt}(e)}$. -/
@[simp, grind =]
theorem agentBlock_toEuclideanLin_blockIncA_transpose {n m d : ℕ} (src tgt : Fin m → Fin n)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (e : Fin m) :
    agentBlock (Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x) e =
      agentBlock x (src e) - agentBlock x (tgt e) := by
  ext a
  simp only [agentBlock_apply, PiLp.sub_apply, Matrix.toLpLin_apply, blockIncA_transpose,
    kronecker_one_mulVec_apply]
  change ((signedIncMatrix src tgt)ᵀ *ᵥ fun i ↦ x (i, a)) e = x (src e, a) - x (tgt e, a)
  rw [signedIncMatrix_transpose_mulVec]

/-- Edge-block evaluation of $B^\top x$:
$(B^\top x)^e = x^{\mathrm{src}(e)} - x^{\mathrm{tgt}(e)}$. -/
@[simp, grind =]
theorem edgeBlock_toEuclideanLin_constraintB_transpose {n m d : ℕ} (src tgt : Fin m → Fin n)
    (l : Fin n) (x : EuclideanSpace ℝ (Fin n × Fin d)) (e : Fin m) :
    edgeBlock (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x) e =
      agentBlock x (src e) - agentBlock x (tgt e) := by
  rw [← agentBlock_edgeConcat, edgeConcat_toEuclideanLin_constraintB_transpose,
    agentBlock_toEuclideanLin_blockIncA_transpose]

/-- Anchor-block evaluation of $B^\top x$: $(B^\top x)^{m+1} = x^l$. -/
@[simp, grind =]
theorem anchorBlock_toEuclideanLin_constraintB_transpose {n m d : ℕ} (src tgt : Fin m → Fin n)
    (l : Fin n) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    anchorBlock (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x) = agentBlock x l := by
  ext a
  simp only [anchorBlock_apply, agentBlock_apply, Matrix.toLpLin_apply, constraintB_transpose,
    kronecker_one_mulVec_apply, Matrix.transpose_apply, augIncMatrix_apply_last, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Applying $B^\top$ to the consensus vector $[w^\top, \dots, w^\top]^\top$ produces the embedded
anchor vector $[0, \dots, 0, w^\top]^\top$. -/
@[simp]
theorem toEuclideanLin_constraintB_transpose_constAgentBlocks {n m d : ℕ}
    (src tgt : Fin m → Fin n) (l : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ (constAgentBlocks n w) =
      embedAnchor m w := by
  apply ext_edgeBlock_anchorBlock
  · intro e
    simp
  · simp

/-- Every embedded anchor vector $[0, \dots, 0, w^\top]^\top$ lies in the range of $B^\top$. -/
theorem embedAnchor_mem_range_constraintB_transpose {n m : ℕ} (src tgt : Fin m → Fin n)
    (l : Fin n) (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    embedAnchor m w ∈ LinearMap.range (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ) :=
  ⟨constAgentBlocks n w, toEuclideanLin_constraintB_transpose_constAgentBlocks src tgt l w⟩

/-- Agent-block evaluation of the Kronecker-lifted graph Laplacian $L(G) \otimes I_d$:
$((L(G) \otimes I_d) x)^i = \sum_{j \in \mathcal{N}^i} (x^i - x^j)$. -/
theorem agentBlock_toEuclideanLin_lapMatrix_kronecker {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (Matrix.toEuclideanLin (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) x) i =
      ∑ j ∈ G.neighborFinset i, (agentBlock x i - agentBlock x j) := by
  ext a
  simp only [agentBlock_apply, Matrix.toLpLin_apply, kronecker_one_mulVec_apply]
  have hlap :
      (∑ j : Fin n, G.lapMatrix ℝ i j * x (j, a)) =
        (G.lapMatrix ℝ *ᵥ fun j ↦ x (j, a)) i := rfl
  rw [hlap, G.lapMatrix_mulVec_apply']
  have hsum :
      (∑ j ∈ G.neighborFinset i, (agentBlock x i - agentBlock x j)) a =
        ∑ j ∈ G.neighborFinset i, ((agentBlock x i - agentBlock x j) a) := by
    let f : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ agentBlock x i - agentBlock x j
    change (∑ j ∈ G.neighborFinset i, f j).ofLp a = ∑ j ∈ G.neighborFinset i, (f j).ofLp a
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsum]
  rfl

/-- For any graph orientation `(src, tgt)` of `G`, the squared norm $\|A^\top x\|^2$ equals the
Kronecker-Laplacian quadratic form $\langle (L(G) \otimes I_d) x, x \rangle$. -/
theorem norm_toEuclideanLin_blockIncA_transpose_sq {n m d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x‖ ^ 2 =
      ⟪Matrix.toEuclideanLin (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) x, x⟫_ℝ := by
  calc
    ‖Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x‖ ^ 2
        = ⟪Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x,
            Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
    _ = ⟪x, Matrix.toEuclideanLin (blockIncA src tgt d)
            (Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x)⟫_ℝ :=
          inner_toEuclideanLin_transpose_left (blockIncA src tgt d) x _
    _ = ⟪Matrix.toEuclideanLin (blockIncA src tgt d * (blockIncA src tgt d)ᵀ) x, x⟫_ℝ := by
          rw [real_inner_comm]
          congr 1
          ext ⟨i, a⟩
          simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    _ = ⟪Matrix.toEuclideanLin (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) x, x⟫_ℝ := by
          rw [blockIncA_mul_transpose h d]

/-- Consensus feasibility equivalence on an arbitrary oriented graph `G`: $B^\top x = [0, \dots, 0,
\hat{z}^\top]^\top$ holds if and only if neighboring agents agree ($x^i = x^j$ for all
$G.\mathrm{Adj}\, i\, j$) and the anchor agent satisfies $x^l = \hat{z}$. -/
theorem toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff {n m d : ℕ}
    {G : SimpleGraph (Fin n)} {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt)
    (l : Fin n) (x : EuclideanSpace ℝ (Fin n × Fin d)) (zHat : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x = embedAnchor m zHat ↔
      (∀ i j : Fin n, G.Adj i j → agentBlock x i = agentBlock x j) ∧
        agentBlock x l = zHat := by
  constructor
  · intro heq
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · obtain ⟨e, he⟩ := h.2.2 i j hij
      have hedge := congrArg (fun y ↦ edgeBlock y e) heq
      simp only [edgeBlock_toEuclideanLin_constraintB_transpose, edgeBlock_embedAnchor,
        sub_eq_zero] at hedge
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hedge
      · exact hedge.symm
    · have hanc := congrArg anchorBlock heq
      simpa only [anchorBlock_toEuclideanLin_constraintB_transpose,
        anchorBlock_embedAnchor] using hanc
  · rintro ⟨hadj, hanc⟩
    apply ext_edgeBlock_anchorBlock
    · intro e
      simp [hadj (src e) (tgt e) (h.adj e)]
    · simp [hanc]

/-- Consensus feasibility equivalence on a connected graph `G`: $B^\top x = [0, \dots, 0,
\hat{z}^\top]^\top$ holds if and only if every agent's block equals $\hat{z}$. -/
theorem toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff_of_connected {n m d : ℕ}
    {G : SimpleGraph (Fin n)} {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt)
    (hconn : G.Connected) (l : Fin n) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x = embedAnchor m zHat ↔
      ∀ i : Fin n, agentBlock x i = zHat := by
  rw [toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff h]
  constructor
  · rintro ⟨hadj, hl⟩ i
    obtain ⟨w⟩ := hconn i l
    have hwalk : ∀ {u v : Fin n}, G.Walk u v → agentBlock x u = agentBlock x v := by
      intro u v p
      induction p with
      | nil => rfl
      | cons hA _ ih => exact (hadj _ _ hA).trans ih
    exact (hwalk w).trans hl
  · intro hall
    exact ⟨fun i j _ ↦ (hall i).trans (hall j).symm, hall l⟩

/-- Stacked-vector form of consensus feasibility on a connected graph `G`: $B^\top x = [0, \dots,
0, \hat{z}^\top]^\top$ holds if and only if $x = [\hat{z}^\top, \dots, \hat{z}^\top]^\top$. -/
theorem toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff_eq_constAgentBlocks {n m d : ℕ}
    {G : SimpleGraph (Fin n)} {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt)
    (hconn : G.Connected) (l : Fin n) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x = embedAnchor m zHat ↔
      x = constAgentBlocks n zHat := by
  rw [toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff_of_connected h hconn]
  constructor
  · intro hall
    exact ext_agentBlock fun i ↦ (hall i).trans (agentBlock_constAgentBlocks n zHat i).symm
  · rintro rfl i
    exact agentBlock_constAgentBlocks n zHat i

/-- Non-degenerate 3-agent, 2-dimensional network witness on the path graph $P_3$ verifying joint
satisfiability of canonical orientation, connectivity, positive definiteness of $B B^\top$, and
strict positivity of $\lambda_{\min}(B^\top B)$. -/
theorem pathGraph_three_witness :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let src := canonicalSrc G
    let tgt := canonicalTgt G
    G.IsGraphOrientation src tgt ∧
      G.Connected ∧
      (constraintB src tgt 0 2 * (constraintB src tgt 0 2)ᵀ).PosDef ∧
      0 < smallestPosEigBTB (constraintB src tgt 0 2) := by
  dsimp only
  have horient := isGraphOrientation_canonical (SimpleGraph.pathGraph 3)
  have hconn : (SimpleGraph.pathGraph 3).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by decide)
  exact ⟨horient, hconn, posDef_constraintB_mul_transpose horient hconn 0 2,
    smallestPosEigBTB_pos horient hconn 0 (by decide)⟩

end ActionIdentities

end Papers.arxiv_2109_14243

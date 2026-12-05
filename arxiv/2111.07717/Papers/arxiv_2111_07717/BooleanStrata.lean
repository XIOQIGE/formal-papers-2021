module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Dolžan, "The Metric Dimension of the
   Zero-Divisor Graph of a Matrix Semiring", arXiv:2111.07717 (v1),
   https://arxiv.org/abs/2111.07717. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07717.Preliminaries

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Row/Column Strata, Twins, and Distance Bounds for Boolean Matrices

This module formalizes the $2 \times 2$ base case, the prescribed zero-row/column strata
$T_{I, J} \subseteq M_n(\mathbb{B})$ and their cardinalities $t_{I, J}$, twin classes in the
zero-divisor graph $\Gamma(M_n(\mathbb{B}))$, and the distance-$2$ and distance-$3$ bounds between
Boolean matrix strata from Section 3 of Dolžan's paper, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_07717.exampleTwoByTwoCol`, `Papers.arxiv_2111_07717.exampleTwoByTwoRow`,
  `Papers.arxiv_2111_07717.exampleTwoByTwoSet`,
  `Papers.arxiv_2111_07717.metricDim_zeroDivisorGraph_boolMatrix_two`: the $2 \times 2$ Boolean
  matrix resolving basis and $\mathrm{dim}_M(\Gamma(M_2(\mathbb{B}))) = 2$.
* `Papers.arxiv_2111_07717.boolStratum`, `Papers.arxiv_2111_07717.boolStratumCard`,
  `Papers.arxiv_2111_07717.boolStratumVertices`, `Papers.arxiv_2111_07717.defaultX`,
  `Papers.arxiv_2111_07717.defaultY`, `Papers.arxiv_2111_07717.defaultZ`: prescribed
  zero-row/column strata $T_{I, J}$, their cardinalities $t_{I, J}$, and canonical representatives.
* `Papers.arxiv_2111_07717.boolStratumCard_eq_one_of_card_eq_sub_one`,
  `Papers.arxiv_2111_07717.boolStratumCard_int_eq`,
  `Papers.arxiv_2111_07717.boolStratumCardBySize`,
  `Papers.arxiv_2111_07717.pairwise_isTwin_boolStratumVertices`: cardinality formulas and twin
  equivalence on strata.
* `Papers.arxiv_2111_07717.transposeVertex`, `Papers.arxiv_2111_07717.dist_transposeVertex`,
  `Papers.arxiv_2111_07717.dist_le_two_of_mem_boolStratum_card_one`,
  `Papers.arxiv_2111_07717.dist_eq_three_of_disjoint_boolStratum`: transpose symmetry and
  distance-$2$ / distance-$3$ bounds in $\Gamma(M_n(\mathbb{B}))$.

## Source correspondence

* Section 3 (`main.tex`, lines 178–252, 285–311): Example 3.1
  (``), strata $T_{I, J}$, Lemma 3.2 (``), Lemma 3.3
  (``), Remark 3.4(2), Lemma 3.5 (``), Lemma 3.8
  (``), and Lemma 3.9 (``).

## Formalization Notes

* **Proper-subset hypothesis in Lemma 3.2** (`arXiv:2111.07717v1`, line 201): `t_{I, J} = 1`
  requires both `I, J ⊂ N_n` (`boolStratumCard_three_univ_counterexample`).
* **Nonempty-union condition in Lemma 3.5** (`arXiv:2111.07717v1`, line 240): lifting $T_{I, J}$
  into $V(\Gamma(M_n(\mathbb{B})))$ requires `I ∪ J ≠ ∅`, since `1 ∈ T_{∅, ∅}` is invertible
  (`one_mem_boolStratum_empty_and_not_mem_zeroDivisors`).
-/

@[expose] public section

namespace Papers.arxiv_2111_07717

private lemma boolSemifield_eq_one_of_ne_zero {x : BoolSemifield} (hx : x ≠ 0) : x = 1 := by
  rcases x with ⟨_ | _⟩; · exact absurd rfl hx
  rfl

@[simp] private lemma boolSemifield_mk_false : (⟨false⟩ : BoolSemifield) = 0 := rfl
@[simp] private lemma boolSemifield_mk_true : (⟨true⟩ : BoolSemifield) = 1 := rfl

/-- In a finite nontrivial zero-sum-free domain semiring `S` (`1 ≤ n`), the zero-divisors and the
matrices with no zero row and no zero column partition $M_n(S)$. -/
theorem card_zeroDivisorsFinset_matrix_add_noZeroRowCol {n : ℕ} {S : Type*} [Semiring S]
    [NoZeroDivisors S] [IsZeroSumFree S] [Nontrivial S] [Fintype S] (hn : 1 ≤ n) :
    (zeroDivisorsFinset (Matrix (Fin n) (Fin n) S)).card +
        (noZeroRowColFinset n n S).card = Fintype.card S ^ (n * n) := by
  classical
  have hcompl : (zeroDivisorsFinset (Matrix (Fin n) (Fin n) S))ᶜ = noZeroRowColFinset n n S := by
    ext A; rw [Finset.mem_compl, ← Finset.mem_coe, coe_zeroDivisorsFinset,
      mem_zeroDivisors_matrix_iff hn, mem_noZeroRowColFinset_iff]
    simp only [Finset.nonempty_iff_ne_empty, not_or, Classical.not_not]
  rw [← hcompl, Finset.card_add_card_compl]
  change Fintype.card (Fin n → Fin n → S) = Fintype.card S ^ (n * n)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]

/-! ### 1. Metric dimension of $\Gamma(M_2(\mathbb{B}))$ -/

section TwoByTwo

/-- The first $2 \times 2$ Boolean resolving matrix $\begin{bmatrix} 1 & 0 \\ 1 & 0 \end{bmatrix}$
having column $0$ equal to $1$ and column $1$ equal to $0$. -/
def exampleTwoByTwoCol : Matrix (Fin 2) (Fin 2) BoolSemifield :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional expansion of `exampleTwoByTwoCol`. -/
theorem exampleTwoByTwoCol_def :
    exampleTwoByTwoCol = Matrix.of fun _ j ↦ if j = 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `exampleTwoByTwoCol`. -/
@[simp, grind =]
theorem exampleTwoByTwoCol_apply (i j : Fin 2) :
    exampleTwoByTwoCol i j = if j = 0 then 1 else 0 := rfl

/-- The second $2 \times 2$ Boolean resolving matrix $\begin{bmatrix} 1 & 1 \\ 0 & 0 \end{bmatrix}$
having row $0$ equal to $1$ and row $1$ equal to $0$. -/
def exampleTwoByTwoRow : Matrix (Fin 2) (Fin 2) BoolSemifield :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Definitional expansion of `exampleTwoByTwoRow`. -/
theorem exampleTwoByTwoRow_def :
    exampleTwoByTwoRow = Matrix.of fun i _ ↦ if i = 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `exampleTwoByTwoRow`. -/
@[simp, grind =]
theorem exampleTwoByTwoRow_apply (i j : Fin 2) :
    exampleTwoByTwoRow i j = if i = 0 then 1 else 0 := rfl

/-- `exampleTwoByTwoCol` is a nonzero two-sided zero-divisor in $M_2(\mathbb{B})$. -/
theorem exampleTwoByTwoCol_mem_nonZeroZeroDivisors :
    exampleTwoByTwoCol ∈ nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield) := by
  rw [mem_nonZeroZeroDivisors_matrix_iff]
  exact ⟨fun h ↦ absurd (congr_fun₂ h 0 0) (by decide),
    Or.inr ⟨1, mem_zeroCols_iff.mpr fun _ ↦ by simp⟩⟩

/-- `exampleTwoByTwoRow` is a nonzero two-sided zero-divisor in $M_2(\mathbb{B})$. -/
theorem exampleTwoByTwoRow_mem_nonZeroZeroDivisors :
    exampleTwoByTwoRow ∈ nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield) := by
  rw [mem_nonZeroZeroDivisors_matrix_iff]
  exact ⟨fun h ↦ absurd (congr_fun₂ h 0 0) (by decide),
    Or.inl ⟨1, mem_zeroRows_iff.mpr fun _ ↦ by simp⟩⟩

/-- Vertex of $\Gamma(M_2(\mathbb{B}))$ corresponding to `exampleTwoByTwoCol`. -/
def exampleTwoByTwoColVertex : nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield) :=
  ⟨exampleTwoByTwoCol, exampleTwoByTwoCol_mem_nonZeroZeroDivisors⟩

/-- Definitional expansion of `exampleTwoByTwoColVertex`. -/
theorem exampleTwoByTwoColVertex_def :
    exampleTwoByTwoColVertex =
      ⟨exampleTwoByTwoCol, exampleTwoByTwoCol_mem_nonZeroZeroDivisors⟩ := rfl

/-- Underlying matrix of `exampleTwoByTwoColVertex`. -/
@[simp, grind =]
theorem coe_exampleTwoByTwoColVertex :
    (exampleTwoByTwoColVertex : Matrix (Fin 2) (Fin 2) BoolSemifield) = exampleTwoByTwoCol := rfl

/-- Vertex of $\Gamma(M_2(\mathbb{B}))$ corresponding to `exampleTwoByTwoRow`. -/
def exampleTwoByTwoRowVertex : nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield) :=
  ⟨exampleTwoByTwoRow, exampleTwoByTwoRow_mem_nonZeroZeroDivisors⟩

/-- Definitional expansion of `exampleTwoByTwoRowVertex`. -/
theorem exampleTwoByTwoRowVertex_def :
    exampleTwoByTwoRowVertex =
      ⟨exampleTwoByTwoRow, exampleTwoByTwoRow_mem_nonZeroZeroDivisors⟩ := rfl

/-- Underlying matrix of `exampleTwoByTwoRowVertex`. -/
@[simp, grind =]
theorem coe_exampleTwoByTwoRowVertex :
    (exampleTwoByTwoRowVertex : Matrix (Fin 2) (Fin 2) BoolSemifield) = exampleTwoByTwoRow := rfl

/-- The two-element resolving set $W = \{C, R\}$ in $\Gamma(M_2(\mathbb{B}))$. -/
def exampleTwoByTwoSet : Finset (nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield)) :=
  {exampleTwoByTwoColVertex, exampleTwoByTwoRowVertex}

/-- Definitional expansion of `exampleTwoByTwoSet`. -/
theorem exampleTwoByTwoSet_def :
    exampleTwoByTwoSet = {exampleTwoByTwoColVertex, exampleTwoByTwoRowVertex} := rfl

/-- The resolving set `exampleTwoByTwoSet` has cardinality $2$. -/
@[simp]
theorem card_exampleTwoByTwoSet : exampleTwoByTwoSet.card = 2 :=
  Finset.card_pair fun h ↦ absurd (congr_fun₂ (congrArg Subtype.val h) 0 1) (by decide)

/-- The semiring $M_2(\mathbb{B})$ has exactly $8$ nonzero zero-divisors. -/
theorem card_nonZeroZeroDivisors_boolMatrix_two :
    (nonZeroZeroDivisorsFinset (Matrix (Fin 2) (Fin 2) BoolSemifield)).card = 8 := by
  have hno : ((noZeroRowColFinset 2 2 BoolSemifield).card : ℤ) = 7 := by
    rw [card_noZeroRowColFinset_int, BoolSemifield.card_eq_two]; norm_num [Finset.sum_range_succ]
  have hno_nat : (noZeroRowColFinset 2 2 BoolSemifield).card = 7 := by exact_mod_cast hno
  have hzd :=
    card_zeroDivisorsFinset_matrix_add_noZeroRowCol (S := BoolSemifield) (by decide : 1 ≤ 2)
  rw [hno_nat, BoolSemifield.card_eq_two,
    card_zeroDivisorsFinset_eq_card_nonZeroZeroDivisorsFinset_add_one] at hzd; omega

/-- The zero-divisor graph $\Gamma(M_2(\mathbb{B}))$ has diameter at most $3$. -/
theorem diam_zeroDivisorGraph_boolMatrix_two_le :
    (zeroDivisorGraph (Matrix (Fin 2) (Fin 2) BoolSemifield)).diam ≤ 3 :=
  diam_zeroDivisorGraph_le_three _

private def mkMat2 (a b c d : Bool) : Matrix (Fin 2) (Fin 2) BoolSemifield :=
  Matrix.of fun i j ↦ ⟨if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)⟩

private def boolMatDist2 (A B : Matrix (Fin 2) (Fin 2) BoolSemifield) : ℕ :=
  if A = B then 0 else if A * B = 0 ∨ B * A = 0 then 1
  else if ∃ a b c d : Bool, let Z := mkMat2 a b c d
    Z ≠ 0 ∧ Z ≠ A ∧ Z ≠ B ∧ (A * Z = 0 ∨ Z * A = 0) ∧ (Z * B = 0 ∨ B * Z = 0) then 2 else 3

private lemma dist_zeroDivisorGraph_two_eq
    (u v : nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield)) :
    (zeroDivisorGraph (Matrix (Fin 2) (Fin 2) BoolSemifield)).dist u v =
      boolMatDist2 u.1 v.1 := by
  let G := zeroDivisorGraph (Matrix (Fin 2) (Fin 2) BoolSemifield)
  have hconn := connected_zeroDivisorGraph_matrix (S := BoolSemifield) (by decide : 2 ≤ 2)
  change G.dist u v = boolMatDist2 u.1 v.1; unfold boolMatDist2
  by_cases huv_val : u.1 = v.1
  · rw [ite_eq_left huv_val, Subtype.ext huv_val, SimpleGraph.dist_self]
  · have huv : u ≠ v := fun h ↦ huv_val (congrArg Subtype.val h)
    have hne0 : G.dist u v ≠ 0 := by rwa [Ne, (hconn u v).dist_eq_zero_iff]
    rw [ite_eq_right huv_val]
    by_cases hmul : u.1 * v.1 = 0 ∨ v.1 * u.1 = 0
    · rw [ite_eq_left hmul]; exact SimpleGraph.dist_eq_one_iff_adj.mpr ⟨huv, hmul⟩
    · have hne1 : G.dist u v ≠ 1 :=
        fun h1 ↦ hmul (SimpleGraph.dist_eq_one_iff_adj.mp h1).2
      rw [ite_eq_right hmul]; split_ifs with hex
      · obtain ⟨a, b, c, d, hZ0, hZu, hZv, h1, h2⟩ := hex
        let z : nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield) :=
          ⟨mkMat2 a b c d, mk_mem_nonZeroZeroDivisors hZ0 (coe_ne_zero u) h1.symm⟩
        have huz : G.Adj u z := ⟨fun h ↦ hZu (congrArg Subtype.val h).symm, h1⟩
        have hzv : G.Adj z v := ⟨fun h ↦ hZv (congrArg Subtype.val h), h2⟩
        have hle2 : G.dist u v ≤ 2 := ENat.toNat_le_of_le_natCast (calc
          G.edist u v ≤ G.edist u z + G.edist z v := SimpleGraph.edist_triangle
          _ = 1 + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr huz,
            SimpleGraph.edist_eq_one_iff_adj.mpr hzv]
          _ = 2 := one_add_one_eq_two)
        omega
      · have hle3 : G.dist u v ≤ 3 := dist_zeroDivisorGraph_le_three u v
        have hne2 : G.dist u v ≠ 2 := fun h2 ↦ by
          obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist; rw [h2] at hp
          rcases p with _ | @⟨_, z, _, ha, _ | ⟨hb, _ | _⟩⟩
          · simp at hp
          · simp at hp
          · have hmk : mkMat2 (z.1 0 0).val (z.1 0 1).val (z.1 1 0).val (z.1 1 1).val = z.1 := by
              refine Matrix.ext fun i j ↦ BoolSemifield.ext ?_; fin_cases i <;> fin_cases j <;> rfl
            refine hex ⟨(z.1 0 0).val, (z.1 0 1).val, (z.1 1 0).val, (z.1 1 1).val, ?_⟩
            dsimp only; rw [hmk]; exact ⟨coe_ne_zero z, fun h ↦ ha.1 (Subtype.ext h.symm),
              fun h ↦ hb.1 (Subtype.ext h), ha.2, hb.2⟩
          · simp at hp
        omega

private def decodeTwoByTwo : ℕ × ℕ → Bool × Bool × Bool × Bool
  | (1, 1) => (false, false, false, true) | (1, 2) => (false, false, true, false)
  | (1, 3) => (false, false, true, true)  | (2, 1) => (false, true, false, false)
  | (3, 1) => (false, true, false, true)  | (2, 2) => (true, false, false, false)
  | (0, 2) => (true, false, true, false)  | (2, 0) => (true, true, false, false)
  | _ => (false, false, false, false)

private lemma decodeTwoByTwo_boolMatDist2 :
    ∀ a b c d : Bool, (a || b || c || d) = true →
      ((!a && !b) || (!c && !d) || (!a && !c) || (!b && !d)) = true →
      decodeTwoByTwo (boolMatDist2 (mkMat2 a b c d) exampleTwoByTwoCol,
        boolMatDist2 (mkMat2 a b c d) exampleTwoByTwoRow) = (a, b, c, d) := by decide

/-- The two-element set `exampleTwoByTwoSet` is a metric generator (resolving set) for
$\Gamma(M_2(\mathbb{B}))$. -/
theorem isMetricGenerator_exampleTwoByTwoSet :
    (zeroDivisorGraph (Matrix (Fin 2) (Fin 2) BoolSemifield)).IsMetricGenerator
      (exampleTwoByTwoSet : Set (nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield))) := by
  let G := zeroDivisorGraph (Matrix (Fin 2) (Fin 2) BoolSemifield)
  have hconn := connected_zeroDivisorGraph_matrix (S := BoolSemifield) (by decide : 2 ≤ 2)
  have hdec : ∀ u : nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield),
      decodeTwoByTwo (G.dist u exampleTwoByTwoColVertex, G.dist u exampleTwoByTwoRowVertex) =
        ((u.1 0 0).val, (u.1 0 1).val, (u.1 1 0).val, (u.1 1 1).val) := fun u ↦ by
    obtain ⟨hu0, hzd⟩ := (mem_nonZeroZeroDivisors_matrix_iff u.1).mp u.2
    have hmk : mkMat2 (u.1 0 0).val (u.1 0 1).val (u.1 1 0).val (u.1 1 1).val = u.1 := by
      refine Matrix.ext fun i j ↦ BoolSemifield.ext ?_; fin_cases i <;> fin_cases j <;> rfl
    have hne : ((u.1 0 0).val || (u.1 0 1).val || (u.1 1 0).val || (u.1 1 1).val) = true := by
      by_contra h; simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at h
      exact hu0 (by rw [← hmk, h.1.1.1, h.1.1.2, h.1.2, h.2]; ext i j
                    fin_cases i <;> fin_cases j <;> rfl)
    have hrc : ((!(u.1 0 0).val && !(u.1 0 1).val) || (!(u.1 1 0).val && !(u.1 1 1).val) ||
        (!(u.1 0 0).val && !(u.1 1 0).val) || (!(u.1 0 1).val && !(u.1 1 1).val)) = true := by
      rcases hzd with ⟨r, hr⟩ | ⟨c, hc⟩
      · fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one] at hr <;>
          (have h0 := congrArg BoolSemifield.val (mem_zeroRows_iff.mp hr 0);
           have h1 := congrArg BoolSemifield.val (mem_zeroRows_iff.mp hr 1); simp [h0, h1])
      · fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one] at hc <;>
          (have h0 := congrArg BoolSemifield.val (mem_zeroCols_iff.mp hc 0);
           have h1 := congrArg BoolSemifield.val (mem_zeroCols_iff.mp hc 1); simp [h0, h1])
    rw [dist_zeroDivisorGraph_two_eq, dist_zeroDivisorGraph_two_eq, coe_exampleTwoByTwoColVertex,
      coe_exampleTwoByTwoRowVertex]; conv_lhs => rw [← hmk]
    exact decodeTwoByTwo_boolMatDist2 _ _ _ _ hne hrc
  rw [hconn.isMetricGenerator_iff_dist]; intro x y hxy; by_contra hsame; push Not at hsame
  have h1 : G.dist x exampleTwoByTwoColVertex = G.dist y exampleTwoByTwoColVertex := by
    simpa [SimpleGraph.dist_comm] using
      hsame exampleTwoByTwoColVertex (by simp [exampleTwoByTwoSet])
  have h2 : G.dist x exampleTwoByTwoRowVertex = G.dist y exampleTwoByTwoRowVertex := by
    simpa [SimpleGraph.dist_comm] using
      hsame exampleTwoByTwoRowVertex (by simp [exampleTwoByTwoSet])
  have hd := (hdec x).symm.trans ((congrArg decodeTwoByTwo (Prod.ext h1 h2)).trans (hdec y))
  exact hxy (Subtype.ext (Matrix.ext fun i j ↦ BoolSemifield.ext
    (by fin_cases i <;> fin_cases j <;> simp_all)))

/-- Since $\Gamma(M_2(\mathbb{B}))$ has $8$ vertices and diameter at most $3$ (at most $4$ possible
distances from a single vertex), no subset of cardinality at most $1$ resolves it. -/
theorem not_isMetricGenerator_of_card_le_one_boolMatrix_two
    (W : Finset (nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield)))
    (hW : W.card ≤ 1) :
    ¬ (zeroDivisorGraph (Matrix (Fin 2) (Fin 2) BoolSemifield)).IsMetricGenerator
      (W : Set (nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield))) := by
  classical
  let V := nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield)
  let G := zeroDivisorGraph (Matrix (Fin 2) (Fin 2) BoolSemifield)
  have : Nonempty V := ⟨exampleTwoByTwoColVertex⟩
  have hcardV : Fintype.card V = 8 := by
    rw [← Nat.card_eq_fintype_card, natCard_nonZeroZeroDivisors_eq_card_nonZeroZeroDivisorsFinset,
      card_nonZeroZeroDivisors_boolMatrix_two]
  intro hgen; rcases Finset.card_le_one_iff_subset_singleton.mp hW with ⟨w, hwsub⟩
  have hgen_w : G.IsMetricGenerator ({w} : Set V) := hgen.mono (by exact_mod_cast hwsub)
  have hconn := connected_zeroDivisorGraph_matrix (S := BoolSemifield) (by decide : 2 ≤ 2)
  have hrange : Set.range (fun _ : Fin 1 ↦ w) = ({w} : Set V) := by ext x; simp [eq_comm]
  rw [← hrange, isMetricGenerator_range_iff_injective_metricRep hconn] at hgen_w
  let f : V → Fin 4 := fun v ↦ ⟨G.dist v w, Nat.lt_succ_of_le (dist_zeroDivisorGraph_le_three v w)⟩
  have hle4 := Fintype.card_le_of_injective f fun x y hxy ↦
    hgen_w (funext fun i ↦ by fin_cases i; exact congrArg Fin.val hxy)
  rw [hcardV, Fintype.card_fin] at hle4; omega

/-- The metric dimension of $\Gamma(M_2(\mathbb{B}))$ is $2$. -/
theorem metricDim_zeroDivisorGraph_boolMatrix_two :
    (zeroDivisorGraph (Matrix (Fin 2) (Fin 2) BoolSemifield)).metricDim = 2 := by
  refine le_antisymm ((SimpleGraph.metricDim_le_of_isMetricGenerator
    isMetricGenerator_exampleTwoByTwoSet).trans_eq card_exampleTwoByTwoSet) ?_
  classical
  obtain ⟨W, hcard, hW⟩ :=
    (zeroDivisorGraph (Matrix (Fin 2) (Fin 2) BoolSemifield)).exists_finset_card_eq_metricDim
  by_contra hlt; exact not_isMetricGenerator_of_card_le_one_boolMatrix_two W (by omega) hW

/-- The two-element set `exampleTwoByTwoSet` is a metric basis of $\Gamma(M_2(\mathbb{B}))$. -/
theorem isMetricBasis_exampleTwoByTwoSet :
    (zeroDivisorGraph (Matrix (Fin 2) (Fin 2) BoolSemifield)).IsMetricBasis
      (exampleTwoByTwoSet : Set (nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) BoolSemifield))) :=
  SimpleGraph.isMetricBasis_coe_finset_iff.mpr ⟨isMetricGenerator_exampleTwoByTwoSet,
    card_exampleTwoByTwoSet.trans metricDim_zeroDivisorGraph_boolMatrix_two.symm⟩

end TwoByTwo

/-! ### 2. Prescribed zero-row/column strata $T_{I, J}$, cardinalities $t_{I, J}$, and twins -/

section StrataAndTwins

/-- The stratum $T_{I, J} \subseteq M_n(\mathbb{B})$ of $n \times n$ Boolean matrices whose zero-row
index set equals `I` and whose zero-column index set equals `J`. -/
noncomputable def boolStratum (n : ℕ) (I J : Finset (Fin n)) :
    Finset (Matrix (Fin n) (Fin n) BoolSemifield) := by
  classical exact Finset.univ.filter fun A ↦ zeroRows A = I ∧ zeroCols A = J

/-- Definitional characterization of `boolStratum`. -/
theorem boolStratum_def (n : ℕ) (I J : Finset (Fin n)) :
    boolStratum n I J =
      (by classical exact Finset.univ.filter fun A ↦ zeroRows A = I ∧ zeroCols A = J) := rfl

/-- Membership in `boolStratum n I J` holds iff `zeroRows A = I` and `zeroCols A = J`. -/
@[simp, grind =]
theorem mem_boolStratum_iff {n : ℕ} {I J : Finset (Fin n)}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} :
    A ∈ boolStratum n I J ↔ zeroRows A = I ∧ zeroCols A = J := by classical simp [boolStratum]

/-- Entrywise characterization of `A ∈ boolStratum n I J`: rows in `I` and columns in `J` vanish
identically, while every row outside `I` and every column outside `J` contains a nonzero entry. -/
theorem mem_boolStratum_iff_entries {n : ℕ} {I J : Finset (Fin n)}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} :
    A ∈ boolStratum n I J ↔
      (∀ i ∈ I, ∀ k, A i k = 0) ∧ (∀ j ∈ J, ∀ k, A k j = 0) ∧
      (∀ s ∉ I, ∃ t, A s t ≠ 0) ∧ (∀ u ∉ J, ∃ v, A v u ≠ 0) := by
  rw [mem_boolStratum_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun _ hi ↦ mem_zeroRows_iff.mp hi, fun _ hj ↦ mem_zeroCols_iff.mp hj,
      fun s hs ↦ by rwa [mem_zeroRows_iff, not_forall] at hs,
      fun u hu ↦ by rwa [mem_zeroCols_iff, not_forall] at hu⟩
  · rintro ⟨hr0, hc0, hrnz, hcnz⟩
    exact ⟨Finset.ext fun i ↦ by
        rw [mem_zeroRows_iff]
        exact ⟨fun hi ↦ by_contra fun hni ↦ let ⟨t, ht⟩ := hrnz i hni; ht (hi t), hr0 i⟩,
      Finset.ext fun j ↦ by
        rw [mem_zeroCols_iff]
        exact ⟨fun hj ↦ by_contra fun hnj ↦ let ⟨v, hv⟩ := hcnz j hnj; hv (hj v), hc0 j⟩⟩

/-- The cardinality $t_{I, J} = |T_{I, J}|$ of `boolStratum n I J`. -/
noncomputable def boolStratumCard (n : ℕ) (I J : Finset (Fin n)) : ℕ := (boolStratum n I J).card

/-- Definitional expansion of `boolStratumCard`. -/
theorem boolStratumCard_def (n : ℕ) (I J : Finset (Fin n)) :
    boolStratumCard n I J = (boolStratum n I J).card := rfl

/-- The finset of vertices of $\Gamma(M_n(\mathbb{B}))$ whose underlying matrix belongs to
`boolStratum n I J`. -/
noncomputable def boolStratumVertices (n : ℕ) (I J : Finset (Fin n)) :
    Finset (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)) := by
  classical exact Finset.univ.filter fun u ↦ u.1 ∈ boolStratum n I J

/-- Definitional characterization of `boolStratumVertices`. -/
theorem boolStratumVertices_def (n : ℕ) (I J : Finset (Fin n)) :
    boolStratumVertices n I J =
      (by classical exact Finset.univ.filter fun u ↦ u.1 ∈ boolStratum n I J) := rfl

/-- Membership in `boolStratumVertices n I J` holds iff the underlying matrix is in
`boolStratum n I J`. -/
@[simp, grind =]
theorem mem_boolStratumVertices_iff {n : ℕ} {I J : Finset (Fin n)}
    {u : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)} :
    u ∈ boolStratumVertices n I J ↔
      (u : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolStratum n I J := by
  classical simp [boolStratumVertices]

/-- Whenever `I ⊂ Finset.univ`, `J ⊂ Finset.univ`, and `(I ∪ J).Nonempty`, every matrix in
`boolStratum n I J` is a nonzero two-sided zero-divisor. -/
theorem mem_nonZeroZeroDivisors_of_mem_boolStratum {n : ℕ} {I J : Finset (Fin n)}
    (hI : I ⊂ Finset.univ) (hJ : J ⊂ Finset.univ) (hne : (I ∪ J).Nonempty)
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (hA : A ∈ boolStratum n I J) :
    A ∈ nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield) := by
  obtain ⟨hzr, hzc⟩ := mem_boolStratum_iff.mp hA; rw [mem_nonZeroZeroDivisors_matrix_iff]
  obtain ⟨x, hx⟩ := hne; rcases Finset.mem_union.mp hx with hxI | hxJ
  · exact ⟨zeroRows_ssubset_univ_iff.mp (hzr.symm ▸ hI), Or.inl ⟨x, hzr.symm ▸ hxI⟩⟩
  · exact ⟨zeroCols_ssubset_univ_iff.mp (hzc.symm ▸ hJ), Or.inr ⟨x, hzc.symm ▸ hxJ⟩⟩

/-- Whenever `I ⊂ Finset.univ`, `J ⊂ Finset.univ`, and `(I ∪ J).Nonempty`, `boolStratumVertices`
bijects with `boolStratum` via `Subtype.val`, hence has cardinality `boolStratumCard n I J`. -/
theorem card_boolStratumVertices {n : ℕ} {I J : Finset (Fin n)}
    (hI : I ⊂ Finset.univ) (hJ : J ⊂ Finset.univ) (hne : (I ∪ J).Nonempty) :
    (boolStratumVertices n I J).card = boolStratumCard n I J :=
  Finset.card_bij (fun u _ ↦ (u : Matrix (Fin n) (Fin n) BoolSemifield))
    (fun _ hu ↦ mem_boolStratumVertices_iff.mp hu) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun A hA ↦ ⟨⟨A, mem_nonZeroZeroDivisors_of_mem_boolStratum hI hJ hne hA⟩,
      mem_boolStratumVertices_iff.mpr hA, rfl⟩

/-- Canonical choice of representative $X_{I, J} \in T_{I, J}$ having `1` outside rows `I` and
columns `J`, and `0` elsewhere. -/
noncomputable def defaultX (n : ℕ) (I J : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) BoolSemifield := by
  classical exact Matrix.of fun i j ↦ if i ∉ I ∧ j ∉ J then 1 else 0

/-- Definitional expansion of `defaultX`. -/
theorem defaultX_def (n : ℕ) (I J : Finset (Fin n)) :
    defaultX n I J = (by classical exact Matrix.of fun i j ↦ if i ∉ I ∧ j ∉ J then 1 else 0) := rfl

/-- Entrywise evaluation of `defaultX`. -/
@[simp, grind =]
theorem defaultX_apply {n : ℕ} (I J : Finset (Fin n)) (i j : Fin n) :
    defaultX n I J i j = (by classical exact if i ∉ I ∧ j ∉ J then 1 else 0) := rfl

/-- Canonical choice of representative $Y_{I, \emptyset} \in T_{I, \emptyset}$ having `1` outside
rows `I` and `0` on rows `I`. -/
noncomputable def defaultY (n : ℕ) (I : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) BoolSemifield := defaultX n I ∅

/-- Definitional expansion of `defaultY`. -/
theorem defaultY_def (n : ℕ) (I : Finset (Fin n)) : defaultY n I = defaultX n I ∅ := rfl

/-- Canonical choice of representative $Z_{\emptyset, J} \in T_{\emptyset, J}$ having `1` outside
columns `J` and `0` on columns `J`. -/
noncomputable def defaultZ (n : ℕ) (J : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) BoolSemifield := defaultX n ∅ J

/-- Definitional expansion of `defaultZ`. -/
theorem defaultZ_def (n : ℕ) (J : Finset (Fin n)) : defaultZ n J = defaultX n ∅ J := rfl

/-- `defaultX n I J` belongs to `boolStratum n I J` whenever `I ⊂ Finset.univ` and
`J ⊂ Finset.univ`. -/
theorem defaultX_mem_boolStratum {n : ℕ} {I J : Finset (Fin n)}
    (hI : I ⊂ Finset.univ) (hJ : J ⊂ Finset.univ) :
    defaultX n I J ∈ boolStratum n I J := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_of_ssubset hI
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_of_ssubset hJ
  exact mem_boolStratum_iff_entries.mpr ⟨fun i hi _ ↦ by simp [defaultX_apply, hi],
    fun j hj _ ↦ by simp [defaultX_apply, hj], fun s hs ↦ ⟨j₀, by simp [defaultX_apply, hs, hj₀]⟩,
    fun u hu ↦ ⟨i₀, by simp [defaultX_apply, hi₀, hu]⟩⟩

/-- `defaultY n I` belongs to `boolStratum n I ∅` whenever `I.Nonempty` and `I ⊂ Finset.univ`. -/
theorem defaultY_mem_boolStratum {n : ℕ} {I : Finset (Fin n)}
    (hIne : I.Nonempty) (hI : I ⊂ Finset.univ) : defaultY n I ∈ boolStratum n I ∅ :=
  let ⟨x, _⟩ := hIne
  defaultX_mem_boolStratum hI
    ((Finset.ssubset_iff_of_subset (Finset.empty_subset _)).mpr ⟨x, Finset.mem_univ x, by simp⟩)

/-- `defaultZ n J` belongs to `boolStratum n ∅ J` whenever `J.Nonempty` and `J ⊂ Finset.univ`. -/
theorem defaultZ_mem_boolStratum {n : ℕ} {J : Finset (Fin n)}
    (hJne : J.Nonempty) (hJ : J ⊂ Finset.univ) : defaultZ n J ∈ boolStratum n ∅ J :=
  let ⟨x, _⟩ := hJne
  defaultX_mem_boolStratum
    ((Finset.ssubset_iff_of_subset (Finset.empty_subset _)).mpr ⟨x, Finset.mem_univ x, by simp⟩) hJ

/-- For any proper subsets `I, J ⊂ Finset.univ`, `0 < boolStratumCard n I J`. -/
theorem boolStratumCard_pos {n : ℕ} {I J : Finset (Fin n)}
    (hI : I ⊂ Finset.univ) (hJ : J ⊂ Finset.univ) : 0 < boolStratumCard n I J :=
  Finset.card_pos.mpr ⟨defaultX n I J, defaultX_mem_boolStratum hI hJ⟩

/-- When `I ⊂ Finset.univ`, `J ⊂ Finset.univ`, and either `I.card = n - 1` or `J.card = n - 1`, the
stratum `boolStratum n I J` contains a unique matrix, so `boolStratumCard n I J = 1`. -/
theorem boolStratumCard_eq_one_of_card_eq_sub_one {n : ℕ} {I J : Finset (Fin n)}
    (hI : I ⊂ Finset.univ) (hJ : J ⊂ Finset.univ)
    (hcard : I.card = n - 1 ∨ J.card = n - 1) : boolStratumCard n I J = 1 := by
  classical
  have heq : boolStratum n I J = {defaultX n I J} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨defaultX_mem_boolStratum hI hJ, fun A hA ↦ ?_⟩
    obtain ⟨hr0, hc0, hrnz, hcnz⟩ := mem_boolStratum_iff_entries.mp hA
    have hn_pos : 1 ≤ n := by
      have := Finset.card_lt_card hI; simp [Finset.card_univ, Fintype.card_fin] at this; omega
    refine Matrix.ext fun i j ↦ ?_; rw [defaultX_apply]
    by_cases hi : i ∈ I; · simp [hi, hr0 i hi j]
    by_cases hj : j ∈ J; · simp [hj, hc0 j hj i]
    simp only [hi, not_false_eq_true, hj, and_self, ↓reduceIte]
    rcases hcard with hIc | hJc
    · have hs : (Finset.univ \ I).card = 1 := by
        rw [Finset.card_sdiff_of_subset hI.subset, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨v, hv⟩ := hcnz j hj
      exact boolSemifield_eq_one_of_ne_zero ((Finset.card_le_one.mp hs.le v
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvI ↦ hv (hr0 v hvI j)⟩) i
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)) ▸ hv)
    · have hs : (Finset.univ \ J).card = 1 := by
        rw [Finset.card_sdiff_of_subset hJ.subset, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨t, ht⟩ := hrnz i hi
      exact boolSemifield_eq_one_of_ne_zero ((Finset.card_le_one.mp hs.le t
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, fun htJ ↦ ht (hc0 t htJ i)⟩) j
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)) ▸ ht)
  rw [boolStratumCard_def, heq, Finset.card_singleton]

/-- Counterexample showing the necessity of `J ⊂ Finset.univ` when `I.card = n - 1`: at `n = 3`
with `I = {0, 1}` and `J = Finset.univ`, `I.card = 3 - 1` whereas `boolStratumCard 3 {0, 1} univ`
equals `0` rather than `1`. -/
theorem boolStratumCard_three_univ_counterexample :
    ({(0 : Fin 3), 1} : Finset (Fin 3)).card = 3 - 1 ∧
      boolStratumCard 3 {0, 1} Finset.univ = 0 := by
  refine ⟨by decide, ?_⟩
  rw [boolStratumCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA; obtain ⟨hzr, hzc⟩ := mem_boolStratum_iff.mp hA
  rw [zeroCols_eq_univ_iff.mp hzc, zeroRows_zero] at hzr
  exact absurd (hzr ▸ Finset.mem_univ (2 : Fin 3)) (by decide)

private lemma boolStratumCard_eq_card_noZeroRowCol {n : ℕ} {I J : Finset (Fin n)}
    (hI : I ⊂ Finset.univ) (hJ : J ⊂ Finset.univ) :
    boolStratumCard n I J = (noZeroRowColFinset (n - I.card) (n - J.card) BoolSemifield).card := by
  classical
  let I' : Finset (Fin n) := Finset.univ \ I; let J' : Finset (Fin n) := Finset.univ \ J
  have hcI' : Fintype.card I' = n - I.card := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hI.subset, Finset.card_univ, Fintype.card_fin]
  have hcJ' : Fintype.card J' = n - J.card := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hJ.subset, Finset.card_univ, Fintype.card_fin]
  let eI : Fin (n - I.card) ≃ I' := (Fintype.equivFinOfCardEq hcI').symm
  let eJ : Fin (n - J.card) ≃ J' := (Fintype.equivFinOfCardEq hcJ').symm
  refine Finset.card_bij (fun A _ ↦ Matrix.of fun r c ↦ A (eI r).1 (eJ c).1) ?_ ?_ ?_
  · intro A hA; obtain ⟨hr0, hc0, hrnz, hcnz⟩ := mem_boolStratum_iff_entries.mp hA
    refine mem_noZeroRowColFinset_iff.mpr ⟨Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_,
      Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_⟩
    · obtain ⟨j, hj⟩ := hrnz (eI r).1 (Finset.mem_sdiff.mp (eI r).2).2
      have hj' : j ∈ J' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun h ↦ hj (hc0 j h _)⟩
      exact hj (by simpa using mem_zeroRows_iff.mp hr (eJ.symm ⟨j, hj'⟩))
    · obtain ⟨i, hi⟩ := hcnz (eJ c).1 (Finset.mem_sdiff.mp (eJ c).2).2
      have hi' : i ∈ I' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h ↦ hi (hr0 i h _)⟩
      exact hi (by simpa using mem_zeroCols_iff.mp hc (eI.symm ⟨i, hi'⟩))
  · intro A₁ hA₁ A₂ hA₂ hEq
    obtain ⟨hr₁, hc₁, _, _⟩ := mem_boolStratum_iff_entries.mp hA₁
    obtain ⟨hr₂, hc₂, _, _⟩ := mem_boolStratum_iff_entries.mp hA₂
    refine Matrix.ext fun i j ↦ ?_
    by_cases hi : i ∈ I; · rw [hr₁ i hi j, hr₂ i hi j]
    by_cases hj : j ∈ J; · rw [hc₁ j hj i, hc₂ j hj i]
    simpa only [Matrix.of_apply, Equiv.apply_symm_apply] using congr_fun₂ hEq
      (eI.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      (eJ.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  · intro B hB; obtain ⟨hBr, hBc⟩ := mem_noZeroRowColFinset_iff.mp hB
    let A : Matrix (Fin n) (Fin n) BoolSemifield := Matrix.of fun i j ↦
      if hi : i ∈ I' then if hj : j ∈ J' then B (eI.symm ⟨i, hi⟩) (eJ.symm ⟨j, hj⟩) else 0 else 0
    refine ⟨A, mem_boolStratum_iff_entries.mpr ⟨fun i hi k ↦ ?_, fun j hj k ↦ ?_,
      fun s hs ↦ ?_, fun u hu ↦ ?_⟩, Matrix.ext fun r c ↦ by simp [A]⟩
    · have hi' : i ∉ I' := fun h ↦ (Finset.mem_sdiff.mp h).2 hi; simp [A, hi']
    · have hj' : j ∉ J' := fun h ↦ (Finset.mem_sdiff.mp h).2 hj
      by_cases hk : k ∈ I' <;> simp [A, hk, hj']
    · have hs' : s ∈ I' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩
      have hnr : eI.symm ⟨s, hs'⟩ ∉ zeroRows B := by simp [hBr]
      rw [mem_zeroRows_iff, not_forall] at hnr; obtain ⟨c, hc⟩ := hnr
      exact ⟨(eJ c).1, by simpa [A, hs', (eJ c).2] using hc⟩
    · have hu' : u ∈ J' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      have hnc : eJ.symm ⟨u, hu'⟩ ∉ zeroCols B := by simp [hBc]
      rw [mem_zeroCols_iff, not_forall] at hnc; obtain ⟨r, hr⟩ := hnc
      exact ⟨(eI r).1, by simpa [A, (eI r).2, hu'] using hr⟩

/-- Inclusion-exclusion formula for the stratum cardinality $t_{I, J}$ when `I ⊂ Finset.univ` and
`J ⊂ Finset.univ`:
$$t_{I, J} = \sum_{k=0}^{n - |J|} (-1)^k \binom{n - |J|}{k} (2^{n - |J| - k} - 1)^{n - |I|}.$$ -/
theorem boolStratumCard_int_eq {n : ℕ} {I J : Finset (Fin n)}
    (hI : I ⊂ Finset.univ) (hJ : J ⊂ Finset.univ) :
    (boolStratumCard n I J : ℤ) =
      ∑ k ∈ Finset.range (n - J.card + 1),
        (-1 : ℤ) ^ k * ((n - J.card).choose k : ℤ) *
          ((2 : ℤ) ^ (n - J.card - k) - 1) ^ (n - I.card) := by
  rw [boolStratumCard_eq_card_noZeroRowCol hI hJ, card_noZeroRowColFinset_int,
    BoolSemifield.card_eq_two]; rfl

/-- Size-indexed stratum cardinality $t_{i, j}$, defined as the number of $(n - i) \times (n - j)$
Boolean matrices having no zero row and no zero column. -/
noncomputable def boolStratumCardBySize (n i j : ℕ) : ℕ :=
  (noZeroRowColFinset (n - i) (n - j) BoolSemifield).card

/-- Definitional expansion of `boolStratumCardBySize`. -/
theorem boolStratumCardBySize_def (n i j : ℕ) :
    boolStratumCardBySize n i j = (noZeroRowColFinset (n - i) (n - j) BoolSemifield).card := rfl

/-- For proper subsets `I, J ⊂ Finset.univ`, `boolStratumCard n I J` depends only on
`(I.card, J.card)` via `boolStratumCardBySize`. -/
theorem boolStratumCard_eq_boolStratumCardBySize {n : ℕ} {I J : Finset (Fin n)}
    (hI : I ⊂ Finset.univ) (hJ : J ⊂ Finset.univ) :
    boolStratumCard n I J = boolStratumCardBySize n I.card J.card :=
  boolStratumCard_eq_card_noZeroRowCol hI hJ

/-- Strata whose zero-row and zero-column index sets are proper subsets of `Finset.univ` of equal
respective cardinalities have the same cardinality. -/
theorem boolStratumCard_eq_of_card_eq {n : ℕ} {I₁ J₁ I₂ J₂ : Finset (Fin n)}
    (hI₁ : I₁ ⊂ Finset.univ) (hJ₁ : J₁ ⊂ Finset.univ)
    (hI₂ : I₂ ⊂ Finset.univ) (hJ₂ : J₂ ⊂ Finset.univ)
    (hcI : I₁.card = I₂.card) (hcJ : J₁.card = J₂.card) :
    boolStratumCard n I₁ J₁ = boolStratumCard n I₂ J₂ := by
  rw [boolStratumCard_eq_boolStratumCardBySize hI₁ hJ₁,
    boolStratumCard_eq_boolStratumCardBySize hI₂ hJ₂, hcI, hcJ]

private lemma prefix_finset_card_and_ssubset {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ n - 1) :
    (Finset.univ.filter fun k : Fin n ↦ k.val < m).card = m ∧
      (Finset.univ.filter fun k : Fin n ↦ k.val < m) ⊂ Finset.univ := by
  have hmn : m < n := by omega
  exact ⟨(Finset.card_bij (fun k hk ↦ (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    fun b _ ↦ ⟨⟨b.val, lt_trans b.isLt hmn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩).trans (by simp),
    (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
      ⟨⟨m, hmn⟩, Finset.mem_univ _, by simp⟩⟩

/-- For `1 ≤ i ≤ n - 1` and `1 ≤ j ≤ n - 1`, `boolStratumCardBySize n i j` agrees with the
cardinality of the initial-segment stratum $T_{\{1, \dots, i\}, \{1, \dots, j\}}$. -/
theorem boolStratumCardBySize_eq_prefix {n i j : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) :
    boolStratumCardBySize n i j =
      boolStratumCard n (Finset.univ.filter fun k : Fin n ↦ k.val < i)
        (Finset.univ.filter fun k : Fin n ↦ k.val < j) := by
  obtain ⟨hci, hsi⟩ := prefix_finset_card_and_ssubset hi1 hi2
  obtain ⟨hcj, hsj⟩ := prefix_finset_card_and_ssubset hj1 hj2
  rw [boolStratumCard_eq_boolStratumCardBySize hsi hsj, hci, hcj]

/-- All vertices in `boolStratumVertices n I J` are pairwise twins in $\Gamma(M_n(\mathbb{B}))$. -/
theorem pairwise_isTwin_boolStratumVertices {n : ℕ} {I J : Finset (Fin n)} :
    (boolStratumVertices n I J :
      Set (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))).Pairwise
      (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).IsTwin := by
  intro u hu v hv huv
  obtain ⟨hu_r, hu_c⟩ := mem_boolStratum_iff.mp (mem_boolStratumVertices_iff.mp hu)
  obtain ⟨hv_r, hv_c⟩ := mem_boolStratum_iff.mp (mem_boolStratumVertices_iff.mp hv)
  rw [SimpleGraph.isTwin_iff_forall_adj_of_ne]; refine ⟨huv, fun w hwu hwv ↦ ?_⟩
  simp only [zeroDivisorGraph_adj, hwu.symm, hwv.symm, Ne, not_false_eq_true, true_and,
    matrix_mul_eq_zero_iff, hu_r, hu_c, hv_r, hv_c]

/-- Any two vertices in `boolStratumVertices n I J` (equal or distinct) are `twinSetoid`-related in
$\Gamma(M_n(\mathbb{B}))$. -/
theorem twinSetoid_of_mem_boolStratumVertices {n : ℕ} {I J : Finset (Fin n)}
    {u v : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)}
    (hu : u ∈ boolStratumVertices n I J) (hv : v ∈ boolStratumVertices n I J) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).twinSetoid.r u v :=
  (eq_or_ne u v).imp id (pairwise_isTwin_boolStratumVertices hu hv)

/-- For `1 ≤ n`, the identity matrix `1` belongs to `boolStratum n ∅ ∅` yet is not a zero-divisor in
$M_n(\mathbb{B})$, demonstrating that $(I \cup J) \neq \emptyset$ is required to lift $T_{I, J}$
into the vertex set of $\Gamma(M_n(\mathbb{B}))$. -/
theorem one_mem_boolStratum_empty_and_not_mem_zeroDivisors {n : ℕ} (hn : 1 ≤ n) :
    (1 : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolStratum n ∅ ∅ ∧
      (1 : Matrix (Fin n) (Fin n) BoolSemifield) ∉
        zeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield) := by
  have hzr : zeroRows (1 : Matrix (Fin n) (Fin n) BoolSemifield) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by simpa using mem_zeroRows_iff.mp hi i
  have hzc : zeroCols (1 : Matrix (Fin n) (Fin n) BoolSemifield) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by simpa using mem_zeroCols_iff.mp hj j
  exact ⟨mem_boolStratum_iff.mpr ⟨hzr, hzc⟩,
    by rw [mem_zeroDivisors_matrix_iff hn, hzr, hzc]; simp⟩

end StrataAndTwins

/-! ### 3. Transpose symmetry and distance bounds in $\Gamma(M_n(\mathbb{B}))$ -/

section DistanceBounds

/-- Zero-row index set of a transposed Boolean matrix equals its zero-column index set. -/
@[simp, grind =]
theorem zeroRows_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    zeroRows A.transpose = zeroCols A := by ext i; simp [mem_zeroRows_iff, mem_zeroCols_iff]

/-- Zero-column index set of a transposed Boolean matrix equals its zero-row index set. -/
@[simp, grind =]
theorem zeroCols_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    zeroCols A.transpose = zeroRows A := by ext j; simp [mem_zeroRows_iff, mem_zeroCols_iff]

/-- Matrix transposition swaps `boolStratum n I J` and `boolStratum n J I`. -/
theorem transpose_mem_boolStratum_iff {n : ℕ} {I J : Finset (Fin n)}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} :
    A.transpose ∈ boolStratum n J I ↔ A ∈ boolStratum n I J := by
  rw [mem_boolStratum_iff, mem_boolStratum_iff, zeroRows_transpose, zeroCols_transpose, and_comm]

/-- Matrix transposition as an involution on the vertex type of $\Gamma(M_n(\mathbb{B}))$. -/
def transposeVertex {n : ℕ}
    (u : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)) :
    nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield) :=
  ⟨u.1.transpose, by
    obtain ⟨hu0, hzd⟩ := (mem_nonZeroZeroDivisors_matrix_iff u.1).mp u.2
    rw [mem_nonZeroZeroDivisors_matrix_iff, zeroRows_transpose, zeroCols_transpose, or_comm]
    exact ⟨fun h ↦ hu0 (by simpa using congrArg Matrix.transpose h), hzd⟩⟩

/-- Definitional expansion of `transposeVertex`. -/
theorem transposeVertex_def {n : ℕ}
    (u : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)) :
    (transposeVertex u : Matrix (Fin n) (Fin n) BoolSemifield) = u.1.transpose := rfl

/-- Underlying matrix of `transposeVertex u` is `u.1.transpose`. -/
@[simp, grind =]
theorem coe_transposeVertex {n : ℕ}
    (u : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)) :
    (transposeVertex u : Matrix (Fin n) (Fin n) BoolSemifield) = u.1.transpose := rfl

/-- `transposeVertex` is an involution on $V(\Gamma(M_n(\mathbb{B})))$. -/
@[simp, grind =]
theorem transposeVertex_involutive {n : ℕ}
    (u : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)) :
    transposeVertex (transposeVertex u) = u := Subtype.ext (Matrix.transpose_transpose u.1)

private def transposeHom (n : ℕ) :
    zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield) →g
      zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield) :=
  ⟨transposeVertex, fun {u v} huv ↦ by
    have hinj : Function.Injective (transposeVertex (n := n)) :=
      Function.LeftInverse.injective transposeVertex_involutive
    obtain ⟨hne, hm⟩ := zeroDivisorGraph_adj.mp huv
    refine zeroDivisorGraph_adj.mpr ⟨hinj.ne hne, ?_⟩
    change u.1.transpose * v.1.transpose = 0 ∨ v.1.transpose * u.1.transpose = 0
    rwa [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.transpose_eq_zero,
      Matrix.transpose_eq_zero, or_comm]⟩

/-- Matrix transposition preserves graph distances in $\Gamma(M_n(\mathbb{B}))$ (`2 ≤ n`). -/
theorem dist_transposeVertex {n : ℕ} (hn : 2 ≤ n)
    (u v : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).dist
        (transposeVertex u) (transposeVertex v) =
      (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).dist u v := by
  have hconn := connected_zeroDivisorGraph_matrix (S := BoolSemifield) hn
  have hle : ∀ x y, (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).dist
      (transposeVertex x) (transposeVertex y) ≤
      (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).dist x y := fun x y ↦ by
    obtain ⟨p, hp⟩ := (hconn x y).exists_walk_length_eq_dist
    exact (SimpleGraph.dist_le (p.map (transposeHom n))).trans_eq
      ((SimpleGraph.Walk.length_map _ _).trans hp)
  exact le_antisymm (hle u v) (by simpa using hle (transposeVertex u) (transposeVertex v))

/-- Extended distance in $\Gamma(M_n(\mathbb{B}))$ is at most `1` whenever `u * v = 0` or
`v * u = 0`. -/
theorem edist_le_one_of_mul_eq_zero {n : ℕ}
    (u v : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))
    (hm : u.1 * v.1 = 0 ∨ v.1 * u.1 = 0) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).edist u v ≤ 1 := by
  rcases eq_or_ne u v with rfl | huv; · simp
  have hadj : (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).Adj u v := ⟨huv, hm⟩
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]

/-- Whenever `a ∈ T_{IA, JA}` with `IA.Nonempty` and `JA.Nonempty`, `a` lies at distance at most
$2$ from every vertex `b` in $\Gamma(M_n(\mathbb{B}))$. -/
theorem dist_le_two_of_mem_boolStratum_nonempty {n : ℕ} {IA JA : Finset (Fin n)}
    {a b : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)}
    (ha : (a : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolStratum n IA JA)
    (hIA : IA.Nonempty) (hJA : JA.Nonempty) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).dist a b ≤ 2 := by
  obtain ⟨hzr_a, hzc_a⟩ := mem_boolStratum_iff.mp ha
  obtain ⟨i, hi⟩ := hIA; obtain ⟨j, hj⟩ := hJA
  obtain ⟨hb0, hzd_b⟩ := (mem_nonZeroZeroDivisors_matrix_iff b.1).mp b.2
  rcases hzd_b with ⟨k, hk⟩ | ⟨k, hk⟩
  · have haE := (mul_stdMatrix_eq_zero_iff a.1 j k).mpr (hzc_a ▸ hj)
    have hEb := (stdMatrix_mul_eq_zero_iff j k b.1).mpr hk
    let e : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield) :=
      ⟨stdMatrix BoolSemifield j k,
        mk_mem_nonZeroZeroDivisors (stdMatrix_ne_zero j k) (coe_ne_zero a) (Or.inr haE)⟩
    exact ENat.toNat_le_of_le_natCast ((SimpleGraph.edist_triangle).trans
      ((add_le_add (edist_le_one_of_mul_eq_zero a e (Or.inl haE))
        (edist_le_one_of_mul_eq_zero e b (Or.inl hEb))).trans_eq one_add_one_eq_two))
  · have hEa := (stdMatrix_mul_eq_zero_iff k i a.1).mpr (hzr_a ▸ hi)
    have hbE := (mul_stdMatrix_eq_zero_iff b.1 k i).mpr hk
    let e : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield) :=
      ⟨stdMatrix BoolSemifield k i,
        mk_mem_nonZeroZeroDivisors (stdMatrix_ne_zero k i) hb0 (Or.inr hbE)⟩
    exact ENat.toNat_le_of_le_natCast ((SimpleGraph.edist_triangle).trans
      ((add_le_add (edist_le_one_of_mul_eq_zero a e (Or.inr hEa))
        (edist_le_one_of_mul_eq_zero e b (Or.inr hbE))).trans_eq one_add_one_eq_two))

/-- Whenever `a ∈ T_{IA, JA}` with `IA.card = 1` and `JA.card = 1`, `a` lies at distance at most
$2$ from every vertex `b` in $\Gamma(M_n(\mathbb{B}))$. -/
theorem dist_le_two_of_mem_boolStratum_card_one {n : ℕ} {IA JA : Finset (Fin n)}
    {a b : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)}
    (ha : (a : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolStratum n IA JA)
    (hIA : IA.card = 1) (hJA : JA.card = 1) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).dist a b ≤ 2 :=
  dist_le_two_of_mem_boolStratum_nonempty ha
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))

private lemma dist_eq_three_row_aux {n : ℕ} {IA IB : Finset (Fin n)}
    {a b : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)}
    (ha : (a : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolStratum n IA ∅)
    (hb : (b : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolStratum n IB ∅)
    (hIA : IA ⊂ Finset.univ) (hIB : IB ⊂ Finset.univ) (hdisj : Disjoint IA IB) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).dist a b = 3 := by
  let G := zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)
  obtain ⟨hra, hca⟩ := mem_boolStratum_iff.mp ha; obtain ⟨hrb, hcb⟩ := mem_boolStratum_iff.mp hb
  have hIA_ne : IA.Nonempty := by
    obtain ⟨_, hzd⟩ := (mem_nonZeroZeroDivisors_matrix_iff a.1).mp a.2
    rw [hra, hca] at hzd; simpa using hzd
  have hIB_ne : IB.Nonempty := by
    obtain ⟨_, hzd⟩ := (mem_nonZeroZeroDivisors_matrix_iff b.1).mp b.2
    rw [hrb, hcb] at hzd; simpa using hzd
  have hn : 2 ≤ n := by
    have hc := Finset.card_le_card (Finset.subset_univ (IA ∪ IB))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hc
    have := Finset.card_pos.mpr hIA_ne; have := Finset.card_pos.mpr hIB_ne; omega
  have hab : a ≠ b := fun heq ↦
    let ⟨x, hx⟩ := hIA_ne; Finset.disjoint_left.mp hdisj hx (by rw [← hrb, ← heq, hra]; exact hx)
  have hnadj : ¬ G.Adj a b := by
    rintro ⟨_, hab_m | hba_m⟩
    · have hs := (matrix_mul_eq_zero_iff a.1 b.1).mp hab_m
      rw [hca, Finset.sdiff_empty, hrb] at hs; exact hIB.not_subset hs
    · have hs := (matrix_mul_eq_zero_iff b.1 a.1).mp hba_m
      rw [hcb, Finset.sdiff_empty, hra] at hs; exact hIA.not_subset hs
  have hconn := connected_zeroDivisorGraph_matrix (S := BoolSemifield) hn
  have hle3 : G.dist a b ≤ 3 := dist_zeroDivisorGraph_le_three a b
  have hne0 : G.dist a b ≠ 0 := by rwa [Ne, (hconn a b).dist_eq_zero_iff]
  have hne1 : G.dist a b ≠ 1 := fun h1 ↦ hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
  have hne2 : G.dist a b ≠ 2 := fun h2 ↦ by
    obtain ⟨p, hp⟩ := (hconn a b).exists_walk_length_eq_dist; rw [h2] at hp
    rcases p with _ | @⟨_, c, _, hac, _ | ⟨hcb', _ | _⟩⟩
    · simp at hp
    · simp at hp
    · have hca_m := hac.2.resolve_left fun hm ↦ coe_ne_zero c (zeroRows_eq_univ_iff.mp
        ((Finset.subset_univ _).antisymm
          (by simpa [hca] using (matrix_mul_eq_zero_iff a.1 c.1).mp hm)))
      have hcb_m := hcb'.2.resolve_right fun hm ↦ coe_ne_zero c (zeroRows_eq_univ_iff.mp
        ((Finset.subset_univ _).antisymm
          (by simpa [hcb] using (matrix_mul_eq_zero_iff b.1 c.1).mp hm)))
      have hsA := hra ▸ (matrix_mul_eq_zero_iff c.1 a.1).mp hca_m
      have hsB := hrb ▸ (matrix_mul_eq_zero_iff c.1 b.1).mp hcb_m
      refine coe_ne_zero c (zeroCols_eq_univ_iff.mp (Finset.ext fun j ↦ ?_))
      simp only [Finset.mem_univ, iff_true]; by_contra hj
      exact Finset.disjoint_left.mp hdisj
        (hsA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩))
        (hsB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩))
    · simp at hp
  change G.dist a b = 3; omega

/-- If either `a ∈ T_{IA, ∅}` and `b ∈ T_{IB, ∅}` with disjoint proper subsets
`IA, IB ⊂ Finset.univ`, or `a ∈ T_{∅, JA}` and `b ∈ T_{∅, JB}` with disjoint proper subsets
`JA, JB ⊂ Finset.univ`, then the distance between `a` and `b` in $\Gamma(M_n(\mathbb{B}))$
equals $3$. -/
theorem dist_eq_three_of_disjoint_boolStratum {n : ℕ}
    {a b : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)}
    (h : (∃ IA IB : Finset (Fin n),
            (a : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolStratum n IA ∅ ∧
            (b : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolStratum n IB ∅ ∧
            IA ⊂ Finset.univ ∧ IB ⊂ Finset.univ ∧ Disjoint IA IB) ∨
         (∃ JA JB : Finset (Fin n),
            (a : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolStratum n ∅ JA ∧
            (b : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolStratum n ∅ JB ∧
            JA ⊂ Finset.univ ∧ JB ⊂ Finset.univ ∧ Disjoint JA JB)) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).dist a b = 3 := by
  rcases h with ⟨IA, IB, ha, hb, hIA, hIB, hdisj⟩ | ⟨JA, JB, ha, hb, hJA, hJB, hdisj⟩
  · exact dist_eq_three_row_aux ha hb hIA hIB hdisj
  · obtain ⟨hra, hca⟩ := mem_boolStratum_iff.mp ha; obtain ⟨hrb, hcb⟩ := mem_boolStratum_iff.mp hb
    have hJA_ne : JA.Nonempty := by
      obtain ⟨_, hzd⟩ := (mem_nonZeroZeroDivisors_matrix_iff a.1).mp a.2
      rw [hra, hca] at hzd; simpa using hzd
    have hJB_ne : JB.Nonempty := by
      obtain ⟨_, hzd⟩ := (mem_nonZeroZeroDivisors_matrix_iff b.1).mp b.2
      rw [hrb, hcb] at hzd; simpa using hzd
    have hn : 2 ≤ n := by
      have hc := Finset.card_le_card (Finset.subset_univ (JA ∪ JB))
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hc
      have := Finset.card_pos.mpr hJA_ne; have := Finset.card_pos.mpr hJB_ne; omega
    rw [← dist_transposeVertex hn a b]
    exact dist_eq_three_row_aux (transpose_mem_boolStratum_iff.mpr ha)
      (transpose_mem_boolStratum_iff.mpr hb) hJA hJB hdisj

end DistanceBounds

end Papers.arxiv_2111_07717

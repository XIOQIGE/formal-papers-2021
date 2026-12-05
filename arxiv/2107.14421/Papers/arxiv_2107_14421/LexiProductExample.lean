module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueheng Zhang, "On the principal
   eigenvector of a graph", arXiv:2107.14421, https://arxiv.org/abs/2107.14421. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14421.Defs
public import Papers.arxiv_2107_14421.Preliminaries
import PaperLib.Combinatorics.SpectralGraph.DiameterBounds
import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
import PaperLib.Combinatorics.FailedZeroForcing.Products
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cube-Root Diameter Bound and Lexicographic Product Family

This module formalizes Section 6.1 of Yueheng Zhang's "On the principal eigenvector of a graph"
(`arXiv:2107.14421`), all proved under standard Lean axioms:

1. **Cube-root regular diameter bounds**: `regular_diam_le_cubeRoot_gap` and
   `regular_diam_le_n_pow_sixth_of_sqrt_gap`.
2. **Lexicographic product $C_r \circ \overline{K}_s$**: `lexCycleEmpty`, with adjacency API,
   vertex count `card_lexCycleEmpty`, connectivity `connected_lexCycleEmpty`, regularity
   `isRegularOfDegree_lexCycleEmpty`, and exact diameter `diam_lexCycleEmpty`.
3. **Adjacency spectrum, algebraic connectivity, and Taylor expansion**: `charpoly_allOnesMatrix`,
   `charpoly_adjMatrix_lexCycleEmpty`, `secondAdjEigenvalue_lexCycleEmpty`,
   `algebraicConnectivity_lexCycleEmpty`, and `two_mul_one_sub_cos_taylor`.
4. **Repaired $4 \pi^2$ asymptotic families**: `exists_lexCycleEmpty_family_of_t` (for any
   $0 < t < 1$) and `exists_lexCycleEmpty_sqrt_family` (at $t = 1 / 2$).
-/

public section

namespace Papers.arxiv_2107_14421

open scoped Matrix Kronecker Polynomial

/-! ### 1. Cube-root regular diameter bounds -/

section RegularDiameterBounds

/-- Cube-root Alon--Milman diameter bound for connected `d`-regular finite graphs: there exists
`C > 0` such that `diam(G) ≤ C * (|V| / a(G)) ^ (1 / 3) * (log |V|) ^ (2 / 3)`. -/
theorem regular_diam_le_cubeRoot_gap :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        G.Connected → G.IsRegularOfDegree d →
        (G.diam : ℝ) ≤
          C * ((Fintype.card V : ℝ) / G.algebraicConnectivity) ^ ((1 : ℝ) / 3) *
            (Real.log (Fintype.card V : ℝ)) ^ ((2 : ℝ) / 3) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < 24 / (Real.log 2) ^ 2 := by positivity
  refine ⟨(24 / (Real.log 2) ^ 2) ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos hc _, ?_⟩
  intro V _ G _ d hG hreg
  have hbase := hreg.diam_le_cubeRoot_alonMilman hG
  have ha : 0 ≤ (Fintype.card V : ℝ) / G.algebraicConnectivity :=
    div_nonneg (Nat.cast_nonneg _) (SimpleGraph.algebraicConnectivity_nonneg G)
  have : Nonempty V := hG.nonempty
  have hlog : 0 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V))
  rw [Real.mul_rpow (mul_nonneg hc.le ha) (sq_nonneg _), Real.mul_rpow hc.le ha,
    ← Real.rpow_natCast (Real.log (Fintype.card V : ℝ)) 2, ← Real.rpow_mul hlog] at hbase
  rw [show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at hbase
  exact hbase

/-- For connected `d`-regular finite graphs with algebraic connectivity at least `c₀ * √|V|`
(`c₀ > 0`), the diameter is `O(|V| ^ (1 / 6) * (log |V|) ^ (2 / 3))`. -/
theorem regular_diam_le_n_pow_sixth_of_sqrt_gap {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        G.Connected → G.IsRegularOfDegree d →
        c₀ * Real.sqrt (Fintype.card V) ≤ G.algebraicConnectivity →
        (G.diam : ℝ) ≤
          C' * (Fintype.card V : ℝ) ^ ((1 : ℝ) / 6) *
            (Real.log (Fintype.card V : ℝ)) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, hC_pos, hC⟩ := regular_diam_le_cubeRoot_gap
  refine ⟨C * (1 / c₀) ^ ((1 : ℝ) / 3),
    mul_pos hC_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hc₀) _), ?_⟩
  intro V _ G _ d hG hreg hgap
  have : Nonempty V := hG.nonempty
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdiv_le : (Fintype.card V : ℝ) / G.algebraicConnectivity ≤
      (1 / c₀) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2) := by
    refine (div_le_div_of_nonneg_left hn_pos.le (mul_pos hc₀ hsqrt_pos) hgap).trans_eq ?_
    rw [← Real.sqrt_eq_rpow]; conv_lhs => arg 1; rw [← Real.mul_self_sqrt hn_pos.le]
    field_simp [hc₀.ne', hsqrt_pos.ne']
  have hrpow_le : ((Fintype.card V : ℝ) / G.algebraicConnectivity) ^ ((1 : ℝ) / 3) ≤
      (1 / c₀) ^ ((1 : ℝ) / 3) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / 6) := by
    have hpow := Real.rpow_le_rpow
      (div_nonneg hn_pos.le (SimpleGraph.algebraicConnectivity_nonneg G))
      hdiv_le (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rw [Real.mul_rpow (one_div_pos.mpr hc₀).le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le] at hpow
    rwa [show ((1 : ℝ) / 2) * ((1 : ℝ) / 3) = (1 : ℝ) / 6 by norm_num] at hpow
  have hlog_nn : 0 ≤ (Real.log (Fintype.card V : ℝ)) ^ ((2 : ℝ) / 3) :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) _
  exact (hC G hG hreg).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow_le hC_pos.le) hlog_nn).trans_eq (by ring))

end RegularDiameterBounds

/-! ### 2. Lexicographic Product $C_r \circ \overline{K}_s$ -/

section LexCycleEmpty

/-- The lexicographic product `C_r ∘ K̄_s` of the `r`-cycle with the `s`-vertex edgeless
graph. -/
def lexCycleEmpty (r s : ℕ) : SimpleGraph (Fin r × Fin s) :=
  (SimpleGraph.cycleGraph r).lexProd (⊥ : SimpleGraph (Fin s))

/-- Definitional unfolding of `lexCycleEmpty`. -/
theorem lexCycleEmpty_def (r s : ℕ) :
    lexCycleEmpty r s = (SimpleGraph.cycleGraph r).lexProd (⊥ : SimpleGraph (Fin s)) := by
  rfl

/-- Characterization of adjacency in `lexCycleEmpty r s`. -/
@[simp, grind =]
theorem lexCycleEmpty_adj {r s : ℕ} {x y : Fin r × Fin s} :
    (lexCycleEmpty r s).Adj x y ↔ (SimpleGraph.cycleGraph r).Adj x.1 y.1 := by
  simp [lexCycleEmpty_def]

/-- Decidable adjacency relation for `lexCycleEmpty r s`. -/
instance instDecidableRelLexCycleEmptyAdj (r s : ℕ) : DecidableRel (lexCycleEmpty r s).Adj :=
  fun _ _ ↦ decidable_of_iff' _ lexCycleEmpty_adj

/-- Vertex count of `lexCycleEmpty r s`: `r * s`. -/
theorem card_lexCycleEmpty (r s : ℕ) : Fintype.card (Fin r × Fin s) = r * s := by simp

/-- For `3 ≤ r` and `1 ≤ s`, `lexCycleEmpty r s` is connected. -/
theorem connected_lexCycleEmpty {r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s) :
    (lexCycleEmpty r s).Connected := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [lexCycleEmpty_def]
  exact SimpleGraph.connected_cycleGraph_add_one.lexProd_of_nontrivial (⊥ : SimpleGraph (Fin s))

/-- For `3 ≤ r` and `1 ≤ s`, `lexCycleEmpty r s` is `(2 * s)`-regular. -/
theorem isRegularOfDegree_lexCycleEmpty {r s : ℕ} (hr : 3 ≤ r) (_hs : 1 ≤ s) :
    (lexCycleEmpty r s).IsRegularOfDegree (2 * s) := by
  intro ⟨u, w⟩
  have hdegC : (SimpleGraph.cycleGraph r).degree u = 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
    exact SimpleGraph.cycleGraph_degree_three_le
  have hnb :
      (lexCycleEmpty r s).neighborFinset (u, w) =
        (SimpleGraph.cycleGraph r).neighborFinset u ×ˢ (Finset.univ : Finset (Fin s)) := by
    ext ⟨a, b⟩; simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree, hdegC]

private def finNorm (r : ℕ) (x : Fin r) : ℕ := min x.val (r - x.val)

private lemma finNorm_add_le {r : ℕ} (x y : Fin r) :
    finNorm r (x + y) ≤ finNorm r x + finNorm r y := by
  simp only [finNorm, Fin.val_add]
  have hx := x.isLt; have hy := y.isLt
  by_cases hsum : x.val + y.val < r
  · rw [Nat.mod_eq_of_lt hsum]; omega
  · have hmod : (x.val + y.val) % r = x.val + y.val - r := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

private lemma finNorm_neg {m : ℕ} (x : Fin (m + 2)) :
    finNorm (m + 2) (-x) = finNorm (m + 2) x := by
  simp only [finNorm]
  by_cases hx0 : x.val = 0
  · have h0 : x = 0 := Fin.ext hx0; subst h0; simp
  · have hneg : (-x).val = m + 2 - x.val := by
      rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx0 (Fin.ext_iff.mp h)))]
    rw [hneg, Nat.sub_sub_self x.isLt.le, min_comm]

private lemma finNorm_sub_le_walk_length {m : ℕ} {u v : Fin (m + 2)}
    (w : (SimpleGraph.cycleGraph (m + 2)).Walk u v) :
    finNorm (m + 2) (v - u) ≤ w.length := by
  induction w with
  | nil => simp [finNorm]
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.cycleGraph_adj] at hadj
    have h1 : finNorm (m + 2) (1 : Fin (m + 2)) = 1 := by simp [finNorm]
    have hstep : finNorm (m + 2) (b - a) = 1 := by
      rcases hadj with h | h
      · rw [show b - a = -(a - b) by abel, finNorm_neg, h, h1]
      · rw [h, h1]
    have htri : finNorm (m + 2) (c - a) ≤
        finNorm (m + 2) (c - b) + finNorm (m + 2) (b - a) := by
      rw [show c - a = (c - b) + (b - a) by abel]
      exact finNorm_add_le (c - b) (b - a)
    rw [SimpleGraph.Walk.length_cons]; omega

private lemma cycleGraph_edist_add_nat_le {m : ℕ} (a : Fin (m + 2)) (k : ℕ) :
    (SimpleGraph.cycleGraph (m + 2)).edist a (a + Fin.ofNat (m + 2) k) ≤ (k : ℕ∞) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : Fin.ofNat (m + 2) (k + 1) = Fin.ofNat (m + 2) k + 1 := by
      ext; simp [Fin.val_add, Nat.add_mod]
    have hadj : (SimpleGraph.cycleGraph (m + 2)).Adj (a + Fin.ofNat (m + 2) k)
        (a + Fin.ofNat (m + 2) (k + 1)) := by
      rw [SimpleGraph.cycleGraph_adj]; right; rw [hsucc, sub_eq_iff_eq_add]; abel
    calc (SimpleGraph.cycleGraph (m + 2)).edist a (a + Fin.ofNat (m + 2) (k + 1))
        ≤ (SimpleGraph.cycleGraph (m + 2)).edist a (a + Fin.ofNat (m + 2) k) +
            (SimpleGraph.cycleGraph (m + 2)).edist (a + Fin.ofNat (m + 2) k)
              (a + Fin.ofNat (m + 2) (k + 1)) := SimpleGraph.edist_triangle
      _ ≤ (k : ℕ∞) + 1 := add_le_add ih (SimpleGraph.edist_le hadj.toWalk)
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; ring

private lemma cycleGraph_edist_le_half {m : ℕ} (a b : Fin (m + 2)) :
    (SimpleGraph.cycleGraph (m + 2)).edist a b ≤ (((m + 2) / 2 : ℕ) : ℕ∞) := by
  have hof : ∀ x y : Fin (m + 2), x + Fin.ofNat (m + 2) (y - x).val = y := fun x y ↦ by
    have h : Fin.ofNat (m + 2) (y - x).val = y - x := Fin.ext (Nat.mod_eq_of_lt (y - x).isLt)
    rw [h]; abel
  have h1 : (SimpleGraph.cycleGraph (m + 2)).edist a b ≤ ((b - a).val : ℕ∞) := by
    simpa [hof a b] using cycleGraph_edist_add_nat_le a (b - a).val
  have h2 : (SimpleGraph.cycleGraph (m + 2)).edist a b ≤ ((a - b).val : ℕ∞) := by
    rw [SimpleGraph.edist_comm]; simpa [hof b a] using cycleGraph_edist_add_nat_le b (a - b).val
  by_cases hab : a = b
  · subst hab; simp
  · have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hneg : (a - b).val = (m + 2) - (b - a).val := by
      rw [show a - b = -(b - a) by abel, Fin.val_neg]; simp [hne]
    have hlt := (b - a).isLt
    rcases le_total (b - a).val (a - b).val with hba | hab'
    · exact h1.trans (Nat.cast_le.mpr (by omega))
    · exact h2.trans (Nat.cast_le.mpr (by omega))

private lemma lexCycleEmpty_edist_le_of_walk {r s : ℕ} {a b : Fin r} (hab : a ≠ b)
    (u v : Fin s) (w : (SimpleGraph.cycleGraph r).Walk a b) :
    (lexCycleEmpty r s).edist (a, u) (b, v) ≤ (w.length : ℕ∞) := by
  induction w generalizing u with
  | nil => exact False.elim (hab rfl)
  | @cons a c b hadj q ih =>
    rw [SimpleGraph.Walk.length_cons]
    by_cases hcb : c = b
    · subst hcb
      have hadj' : (lexCycleEmpty r s).Adj (a, u) (c, v) := lexCycleEmpty_adj.mpr hadj
      have hlen : (hadj'.toWalk.length : ℕ∞) = 1 := rfl
      exact (SimpleGraph.edist_le hadj'.toWalk).trans (by rw [hlen]; norm_cast; omega)
    · have hadj' : (lexCycleEmpty r s).Adj (a, u) (c, u) := lexCycleEmpty_adj.mpr hadj
      calc (lexCycleEmpty r s).edist (a, u) (b, v)
          ≤ (lexCycleEmpty r s).edist (a, u) (c, u) +
              (lexCycleEmpty r s).edist (c, u) (b, v) := SimpleGraph.edist_triangle
        _ ≤ 1 + (q.length : ℕ∞) := add_le_add (SimpleGraph.edist_le hadj'.toWalk) (ih hcb u)
        _ = ((q.length + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- For `4 ≤ r` and `1 ≤ s`, the diameter of `lexCycleEmpty r s` equals `r / 2`. -/
theorem diam_lexCycleEmpty {r s : ℕ} (hr : 4 ≤ r) (hs : 1 ≤ s) :
    (lexCycleEmpty r s).diam = r / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 4 := ⟨r - 4, by omega⟩
  have hC : (SimpleGraph.cycleGraph (m + 4)).Connected := SimpleGraph.connected_cycleGraph_add_one
  have hUpper : (lexCycleEmpty (m + 4) s).ediam ≤ (((m + 4) / 2 : ℕ) : ℕ∞) := by
    refine SimpleGraph.ediam_le_of_edist_le fun ⟨a, u⟩ ⟨b, v⟩ ↦ ?_
    by_cases hab : a = b
    · subst hab
      by_cases huv : u = v
      · subst huv; simp
      · have hadjC : (SimpleGraph.cycleGraph (m + 4)).Adj a (a + 1) := by
          rw [SimpleGraph.cycleGraph_adj]; right; exact add_sub_cancel_left a 1
        have h1 : (lexCycleEmpty (m + 4) s).Adj (a, u) (a + 1, u) := lexCycleEmpty_adj.mpr hadjC
        have h2 : (lexCycleEmpty (m + 4) s).Adj (a + 1, u) (a, v) :=
          lexCycleEmpty_adj.mpr hadjC.symm
        have hw : (SimpleGraph.Walk.cons h1 h2.toWalk).length = 2 := rfl
        exact (SimpleGraph.edist_le _).trans (by rw [hw]; norm_cast; omega)
    · obtain ⟨w, hw⟩ := hC.exists_walk_length_eq_dist a b
      have hw_ed : (w.length : ℕ∞) = (SimpleGraph.cycleGraph (m + 4)).edist a b := by
        rw [hw, (hC a b).coe_dist_eq_edist]
      exact (lexCycleEmpty_edist_le_of_walk hab u v w).trans
        (hw_ed ▸ cycleGraph_edist_le_half (m := m + 2) a b)
  have hLower : (((m + 4) / 2 : ℕ) : ℕ∞) ≤ (lexCycleEmpty (m + 4) s).ediam := by
    let v₀ : Fin (m + 4) := ⟨(m + 4) / 2, by omega⟩
    let w₀ : Fin s := ⟨0, by omega⟩
    let proj : lexCycleEmpty (m + 4) s →g SimpleGraph.cycleGraph (m + 4) :=
      { toFun := Prod.fst, map_rel' := fun h ↦ lexCycleEmpty_adj.mp h }
    have hnorm : finNorm (m + 4) (v₀ - 0) = (m + 4) / 2 := by
      rw [sub_zero]; simp only [finNorm, v₀]; omega
    have hed : (((m + 4) / 2 : ℕ) : ℕ∞) ≤ (lexCycleEmpty (m + 4) s).edist (0, w₀) (v₀, w₀) := by
      rw [SimpleGraph.edist_eq_sInf, le_sInf_iff]
      rintro _ ⟨p, rfl⟩
      have hlen := finNorm_sub_le_walk_length (m := m + 2) (p.map proj)
      dsimp [proj] at hlen; rw [SimpleGraph.Walk.length_map, hnorm] at hlen
      exact Nat.cast_le.mpr hlen
    exact hed.trans SimpleGraph.edist_le_ediam
  simp [SimpleGraph.diam, le_antisymm hUpper hLower]

end LexCycleEmpty

/-! ### 3. Spectrum, Algebraic Connectivity, and Cosine Taylor Bound -/

section SpectrumAndTaylor

/-- For `1 ≤ s`, the characteristic polynomial of the `s × s` all-ones real matrix is
`(X - C s) * X ^ (s - 1)`. -/
theorem charpoly_allOnesMatrix {s : ℕ} (hs : 1 ≤ s) :
    (Matrix.of (fun _ _ : Fin s ↦ (1 : ℝ))).charpoly =
      (Polynomial.X - Polynomial.C (s : ℝ)) * Polynomial.X ^ (s - 1) := by
  have h : Matrix.of (fun _ _ : Fin s ↦ (1 : ℝ)) =
      Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [h, Matrix.charpoly_vecMulVec]
  simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Polynomial.smul_eq_C_mul]
  have hpow : (Polynomial.X : Polynomial ℝ) ^ s = Polynomial.X * Polynomial.X ^ (s - 1) := by
    conv_lhs => rw [show s = 1 + (s - 1) by omega, pow_add, pow_one]
  rw [hpow]; ring

/-- Characteristic polynomial of `(lexCycleEmpty r s).adjMatrix ℝ` for `3 ≤ r` and `1 ≤ s`. -/
theorem charpoly_adjMatrix_lexCycleEmpty {r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s) :
    ((lexCycleEmpty r s).adjMatrix ℝ).charpoly =
      (∏ j : Fin r,
        (Polynomial.X -
          Polynomial.C (2 * (s : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ))))) *
        Polynomial.X ^ ((s - 1) * r) := by
  let J : Matrix (Fin s) (Fin s) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hadj_eq : (lexCycleEmpty r s).adjMatrix ℝ =
      (SimpleGraph.cycleGraph r).adjMatrix ℝ ⊗ₖ J := by
    rw [show (lexCycleEmpty r s).adjMatrix ℝ =
        ((SimpleGraph.cycleGraph r).lexProd (⊥ : SimpleGraph (Fin s))).adjMatrix ℝ by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [SimpleGraph.adjMatrix_apply],
      adjMatrix_lexProd (R := ℝ) (SimpleGraph.cycleGraph r) (⊥ : SimpleGraph (Fin s)),
      show (⊥ : SimpleGraph (Fin s)).adjMatrix ℝ = 0 by
        ext i j; simp [SimpleGraph.adjMatrix_apply],
      Matrix.kronecker_zero, add_zero]
  let f : Fin r → ℝ := fun j ↦ 2 * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ))
  have hC_char : ((SimpleGraph.cycleGraph r).adjMatrix ℝ).charpoly =
      ∏ j : Fin r, (Polynomial.X - Polynomial.C (f j)) := charpoly_adjMatrix_cycleGraph hr
  have hC_splits : ((SimpleGraph.cycleGraph r).adjMatrix ℝ).charpoly.Splits :=
    hC_char ▸ Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  have hC_roots : ((SimpleGraph.cycleGraph r).adjMatrix ℝ).charpoly.roots =
      Finset.univ.val.map f := by
    rw [hC_char, show (∏ j : Fin r, (Polynomial.X - Polynomial.C (f j))) =
        ((Finset.univ.val.map f).map fun a ↦ Polynomial.X - Polynomial.C a).prod from by
      rw [Multiset.map_map]; rfl, Polynomial.roots_multiset_prod_X_sub_C]
  have hJ_char : J.charpoly = (Polynomial.X - Polynomial.C (s : ℝ)) * Polynomial.X ^ (s - 1) :=
    charpoly_allOnesMatrix hs
  have hJ_splits : J.charpoly.Splits :=
    hJ_char ▸ (Polynomial.Splits.X_sub_C _).mul ((Polynomial.Splits.X).pow _)
  have hJ_roots : J.charpoly.roots = (s : ℝ) ::ₘ Multiset.replicate (s - 1) (0 : ℝ) := by
    rw [hJ_char, show (Polynomial.X - Polynomial.C (s : ℝ)) * Polynomial.X ^ (s - 1) =
        (((s : ℝ) ::ₘ Multiset.replicate (s - 1) (0 : ℝ)).map
          fun a ↦ Polynomial.X - Polynomial.C a).prod from by
      simp [Multiset.map_replicate, Multiset.prod_replicate],
      Polynomial.roots_multiset_prod_X_sub_C]
  rw [hadj_eq, Matrix.charpoly_kronecker_of_splits hC_splits hJ_splits, hC_roots, hJ_roots,
    Multiset.product_cons, Multiset.map_add, Multiset.prod_add]
  congr 1
  · rw [Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, show ∀ j : Fin r, Polynomial.X - Polynomial.C (f j * (s : ℝ)) =
      Polynomial.X - Polynomial.C (2 * (s : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ))) from
      fun j ↦ by dsimp [f]; ring]; rfl
  · have hzero :
        (((Finset.univ.val.map f) ×ˢ Multiset.replicate (s - 1) (0 : ℝ)).map
            fun pq : ℝ × ℝ ↦ Polynomial.X - Polynomial.C (pq.1 * pq.2)) =
          Multiset.replicate ((s - 1) * r) Polynomial.X := by
      refine Multiset.eq_replicate.mpr ⟨by simp [Multiset.card_product, mul_comm], fun q hq ↦ ?_⟩
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Multiset.mem_map.mp hq
      have hb : b = 0 := Multiset.eq_of_mem_replicate (Multiset.mem_product.mp hab).2; simp [hb]
    rw [hzero, Multiset.prod_replicate]

private lemma cos_two_pi_mul_le_cos_two_pi_div {r : ℕ} (hr : 3 ≤ r) (j : Fin r)
    (hj : j.val ≠ 0) :
    Real.cos (2 * Real.pi * (j.val : ℝ) / (r : ℝ)) ≤ Real.cos (2 * Real.pi / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hfirst : ∀ q : ℕ, 1 ≤ q → 2 * q ≤ r →
      Real.cos (2 * Real.pi * (q : ℝ) / (r : ℝ)) ≤ Real.cos (2 * Real.pi / (r : ℝ)) := by
    intro q hq1 hq2
    refine Real.strictAntiOn_cos.antitoneOn ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_
    · rw [div_le_iff₀ hr_pos]
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      nlinarith [Real.pi_pos]
    · rw [div_le_iff₀ hr_pos]
      have : (2 : ℝ) * (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hq2
      nlinarith [Real.pi_pos]
    · rw [div_le_div_iff_of_pos_right hr_pos]
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      nlinarith [Real.pi_pos]
  by_cases hhalf : 2 * j.val ≤ r
  · exact hfirst j.val (Nat.pos_of_ne_zero hj) hhalf
  · have hq_cast : ((r - j.val : ℕ) : ℝ) = (r : ℝ) - (j.val : ℝ) := Nat.cast_sub j.isLt.le
    rw [show 2 * Real.pi * (j.val : ℝ) / (r : ℝ) =
        2 * Real.pi - 2 * Real.pi * ((r - j.val : ℕ) : ℝ) / (r : ℝ) by
      rw [hq_cast]; field_simp [hr_pos.ne']; ring, Real.cos_two_pi_sub]
    exact hfirst (r - j.val) (by omega) (by omega)

/-- For `4 ≤ r` and `1 ≤ s`, the second-largest adjacency eigenvalue of `lexCycleEmpty r s` is
`2 * s * cos (2π / r)`. -/
theorem secondAdjEigenvalue_lexCycleEmpty {r s : ℕ} (hr : 4 ≤ r) (hs : 1 ≤ s) :
    (lexCycleEmpty r s).adjEigenvalues
        ⟨1, by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith⟩ =
      2 * (s : ℝ) * Real.cos (2 * Real.pi / (r : ℝ)) := by
  let G := lexCycleEmpty r s
  have hcard : Fintype.card (Fin r × Fin s) = r * s := card_lexCycleEmpty r s
  have : NeZero (Fintype.card (Fin r × Fin s)) := ⟨by rw [hcard]; nlinarith⟩
  let i0 : Fin (Fintype.card (Fin r × Fin s)) := ⟨0, by rw [hcard]; nlinarith⟩
  let i1 : Fin (Fintype.card (Fin r × Fin s)) := ⟨1, by rw [hcard]; nlinarith⟩
  let μ : ℝ := 2 * (s : ℝ) * Real.cos (2 * Real.pi / (r : ℝ))
  let f : Fin r → ℝ := fun j ↦ 2 * (s : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ))
  have hG_roots : Multiset.map G.adjEigenvalues Finset.univ.val =
      (Finset.univ.val.map f) + Multiset.replicate ((s - 1) * r) (0 : ℝ) := by
    have hpoly : (G.adjMatrix ℝ).charpoly =
        (((Finset.univ.val.map f) + Multiset.replicate ((s - 1) * r) (0 : ℝ)).map
          fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [charpoly_adjMatrix_lexCycleEmpty (by omega) hs, Multiset.map_add, Multiset.prod_add,
        Multiset.map_map, Multiset.map_replicate, Multiset.prod_replicate]
      simp only [Function.comp_def, f, Polynomial.C_0, sub_zero]; rfl
    rw [← G.roots_charpoly_adjMatrix_real, hpoly, Polynomial.roots_multiset_prod_X_sub_C]
  have hs_nn : (0 : ℝ) ≤ 2 * (s : ℝ) := by positivity
  have hcos_nonneg : 0 ≤ Real.cos (2 * Real.pi / (r : ℝ)) := by
    refine Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, (by positivity : 0 ≤ 2 * Real.pi / (r : ℝ))], ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith [Real.pi_pos]
  let r0 : Fin r := ⟨0, by omega⟩
  have hf_0 : f r0 = 2 * (s : ℝ) := by simp [f, r0]
  have h_all_le_2s :
      ∀ x ∈ (Finset.univ.val.map f) + Multiset.replicate ((s - 1) * r) (0 : ℝ),
        x ≤ 2 * (s : ℝ) := by
    intro x hx; rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
      exact mul_le_of_le_one_right hs_nn (Real.cos_le_one _)
    · rw [Multiset.eq_of_mem_replicate hx]; exact hs_nn
  have h0_eq : G.adjEigenvalues i0 = 2 * (s : ℝ) := by
    refine le_antisymm (h_all_le_2s _ (hG_roots ▸ Multiset.mem_map_of_mem _
      (Finset.mem_val.mpr (Finset.mem_univ _)))) ?_
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp (hG_roots ▸ Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_map.mpr ⟨r0, Finset.mem_val.mpr (Finset.mem_univ _), hf_0⟩)))
    exact hk ▸ G.adjEigenvalues_antitone (Fin.zero_le k)
  have hU_erase : ∀ {α : Type} [Fintype α] [DecidableEq α] (x : α),
      (Finset.univ : Finset α).val = x ::ₘ (Finset.univ.erase x).val := fun x ↦ by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase x Finset.univ),
      Finset.insert_erase (Finset.mem_univ x)]
  have hrest_eq : (Finset.univ.erase i0).val.map G.adjEigenvalues =
      ((Finset.univ.erase r0).val.map f) + Multiset.replicate ((s - 1) * r) (0 : ℝ) := by
    have hsplit := hG_roots
    rw [hU_erase i0, hU_erase r0, Multiset.map_cons, Multiset.map_cons, Multiset.cons_add,
      h0_eq, hf_0] at hsplit
    exact add_left_cancel (by simpa only [← Multiset.singleton_add] using hsplit)
  have h_rest_le_μ :
      ∀ x ∈ ((Finset.univ.erase r0).val.map f) + Multiset.replicate ((s - 1) * r) (0 : ℝ),
        x ≤ μ := by
    intro x hx; rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
      have hj0 : j.val ≠ 0 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_val.mp hj)).1 (Fin.ext (by simp [r0, h]))
      exact mul_le_mul_of_nonneg_left (cos_two_pi_mul_le_cos_two_pi_div (by omega) j hj0) hs_nn
    · rw [Multiset.eq_of_mem_replicate hx]; exact mul_nonneg hs_nn hcos_nonneg
  have hi1_mem : i1 ∈ (Finset.univ.erase i0).val := Finset.mem_val.mpr
    (Finset.mem_erase.mpr ⟨fun h ↦ by simpa [i1, i0] using congrArg Fin.val h, Finset.mem_univ _⟩)
  have hr1_mem : (⟨1, by omega⟩ : Fin r) ∈ (Finset.univ.erase r0).val := Finset.mem_val.mpr
    (Finset.mem_erase.mpr ⟨fun h ↦ by simpa [r0] using congrArg Fin.val h, Finset.mem_univ _⟩)
  refine le_antisymm (h_rest_le_μ _ (hrest_eq ▸ Multiset.mem_map_of_mem _ hi1_mem)) ?_
  have hμ_mem : μ ∈ (Finset.univ.erase i0).val.map G.adjEigenvalues :=
    hrest_eq ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr
      ⟨⟨1, by omega⟩, hr1_mem, by simp [f, μ]⟩))
  obtain ⟨k, hk_mem, hk_eq⟩ := Multiset.mem_map.mp hμ_mem
  have hk_ne : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_val.mp hk_mem)).1
  exact hk_eq.symm.trans_le (G.adjEigenvalues_antitone (by
    change 1 ≤ k.val; have hk0 : k.val ≠ 0 := fun h ↦ hk_ne (Fin.ext h); omega))

/-- For `4 ≤ r` and `1 ≤ s`, the algebraic connectivity of `lexCycleEmpty r s` equals
`2 * s * (1 - cos (2π / r))`. -/
theorem algebraicConnectivity_lexCycleEmpty {r s : ℕ} (hr : 4 ≤ r) (hs : 1 ≤ s) :
    (lexCycleEmpty r s).algebraicConnectivity =
      2 * (s : ℝ) * (1 - Real.cos (2 * Real.pi / (r : ℝ))) := by
  have : Nontrivial (Fin r × Fin s) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; nlinarith)
  rw [IsRegularOfDegree.algebraicConnectivity_eq_sub_secondAdjEigenvalue
    (isRegularOfDegree_lexCycleEmpty (by omega : 3 ≤ r) hs)]
  have h2 := secondAdjEigenvalue_lexCycleEmpty hr hs
  have heig :
      (lexCycleEmpty r s).adjEigenvalues ⟨1, Fintype.one_lt_card⟩ =
        (lexCycleEmpty r s).adjEigenvalues
          ⟨1, by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith⟩ := rfl
  rw [heig, h2]; push_cast; ring

private lemma cos_lt_taylor4 {x : ℝ} (hx : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hderiv : ∀ t : ℝ, deriv g t = Real.sin t - (t - t ^ 3 / 6) := fun t ↦ by
    simp (disch := fun_prop) [g]; ring
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by dsimp [g]; fun_prop)
    intro t ht; rw [interior_Ici] at ht; rw [hderiv t, sub_pos]; exact Real.sin_gt_sub_cube ht
  have h0 : g 0 < g x := hmono (by simp) hx.le hx
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0; dsimp [g] at h0; linarith

/-- Fourth-order Taylor error bounds for `2 * (1 - cos (2π / r))` relative to `4π² / r²`
for `1 ≤ r`. -/
theorem two_mul_one_sub_cos_taylor {r : ℕ} (hr : 1 ≤ r) :
    0 < 4 * Real.pi ^ 2 / (r : ℝ) ^ 2 - 2 * (1 - Real.cos (2 * Real.pi / (r : ℝ))) ∧
      4 * Real.pi ^ 2 / (r : ℝ) ^ 2 - 2 * (1 - Real.cos (2 * Real.pi / (r : ℝ))) <
        2 ^ 5 * Real.pi ^ 4 / (24 * (r : ℝ) ^ 4) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  let x : ℝ := 2 * Real.pi / (r : ℝ)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hlow := Real.one_sub_sq_div_two_lt_cos hx_pos.ne'
  have hhigh := cos_lt_taylor4 hx_pos
  have hx2 : x ^ 2 = 4 * Real.pi ^ 2 / (r : ℝ) ^ 2 := by dsimp [x]; ring
  have hx4 : 2 * (x ^ 4 / 24) = 2 ^ 5 * Real.pi ^ 4 / (24 * (r : ℝ) ^ 4) := by dsimp [x]; ring
  refine ⟨?_, ?_⟩
  · change 0 < 4 * Real.pi ^ 2 / (r : ℝ) ^ 2 - 2 * (1 - Real.cos x); rw [← hx2]; linarith
  · change 4 * Real.pi ^ 2 / (r : ℝ) ^ 2 - 2 * (1 - Real.cos x) <
        2 ^ 5 * Real.pi ^ 4 / (24 * (r : ℝ) ^ 4)
    rw [← hx2, ← hx4]; linarith

end SpectrumAndTaylor

/-! ### 4. Repaired $4 \pi^2$ Asymptotic Families -/

section AsymptoticFamilies

private lemma rpow_one_add_le_self {a u : ℝ} (ha : 0 ≤ a) (hu1 : u ≤ 1) :
    (1 + a) ^ u ≤ 1 + a := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + a) hu1

private lemma inv_rpow_le_two_mul_of_rpow_le {R N α : ℝ} (e u : ℝ) (hR : 0 < R) (hN : 0 < N)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hrel : (1 + α) * u = e) (hN_le : N ≤ 2 * R ^ (1 + α)) :
    R ^ (-e) ≤ 2 * N ^ (-u) := by
  have hpow := Real.rpow_le_rpow hN.le hN_le hu0
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le, hrel] at hpow
  have h2u : (2 : ℝ) ^ u ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hu1
  have hmul : N ^ u ≤ 2 * R ^ e :=
    hpow.trans (mul_le_mul_of_nonneg_right h2u (Real.rpow_nonneg hR.le _))
  rw [Real.rpow_neg hR.le, Real.rpow_neg hN.le, inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hR _) (Real.rpow_pos_of_pos hN _)]
  linarith

private lemma lexCycleEmpty_seq_basic {r s n : ℕ → ℕ} (hr4 : ∀ k, 4 ≤ r k) (hs : ∀ k, 1 ≤ s k)
    (hk_le : ∀ k, k ≤ r k) (hn : ∀ k, n k = Fintype.card (Fin (r k) × Fin (s k)))
    (heven : ∀ k, r k = 2 * (r k / 2)) :
    (∀ k, (0 : ℝ) < (r k : ℝ)) ∧ (∀ k, (lexCycleEmpty (r k) (s k)).Connected) ∧
      (∀ k, (lexCycleEmpty (r k) (s k)).IsRegularOfDegree (2 * s k)) ∧
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
      (∀ k, ((lexCycleEmpty (r k) (s k)).diam : ℝ) = (r k : ℝ) / 2) := by
  have hr_pos : ∀ k, (0 : ℝ) < (r k : ℝ) := fun k ↦
    by exact_mod_cast (by have := hr4 k; omega : 0 < r k)
  refine ⟨hr_pos,
    fun k ↦ connected_lexCycleEmpty (by have := hr4 k; omega) (hs k),
    fun k ↦ isRegularOfDegree_lexCycleEmpty (by have := hr4 k; omega) (hs k), ?_, fun k ↦ ?_⟩
  · refine Filter.tendsto_atTop_mono (fun k ↦ ?_) Filter.tendsto_id
    rw [hn k, card_lexCycleEmpty]
    exact (hk_le k).trans (Nat.le_mul_of_pos_right _ (hs k))
  · rw [diam_lexCycleEmpty (hr4 k) (hs k)]
    have hmul : (r k : ℝ) = 2 * ((r k / 2 : ℕ) : ℝ) := by exact_mod_cast heven k
    linarith

/-- Repaired general lexicographic product family (`0 < t < 1`): taking `r k = 2 * (k + 2)` and
`s k = ⌈(r k) ^ ((2 + t) / (1 - t))⌉` yields connected `(2 * s k)`-regular graphs with `n k → ∞`,
diameter `(1 / 2) n ^ ((1 - t) / 3) (1 - O(n ^ (-(2 + t) / 3))) ≤ D ≤ (1 / 2) n ^ ((1 - t) / 3)`,
and algebraic connectivity `4 * π ^ 2 * n ^ t + O(n ^ t * n ^ ((2 * t - 2) / 3))`. -/
theorem exists_lexCycleEmpty_family_of_t {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let r : ℕ → ℕ := fun k ↦ 2 * (k + 2)
    let s : ℕ → ℕ := fun k ↦ Nat.ceil ((r k : ℝ) ^ ((2 + t) / (1 - t)))
    let n : ℕ → ℕ := fun k ↦ Fintype.card (Fin (r k) × Fin (s k))
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ k, (lexCycleEmpty (r k) (s k)).Connected) ∧
      (∀ k, (lexCycleEmpty (r k) (s k)).IsRegularOfDegree (2 * s k)) ∧
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
      (∀ k, ((lexCycleEmpty (r k) (s k)).diam : ℝ) ≤
          (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 - t) / 3)) ∧
      (∀ k, (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 - t) / 3) *
          (1 - C₁ * (n k : ℝ) ^ (-(2 + t) / 3)) ≤
          ((lexCycleEmpty (r k) (s k)).diam : ℝ)) ∧
      (∀ k, |(lexCycleEmpty (r k) (s k)).algebraicConnectivity -
          4 * Real.pi ^ 2 * (n k : ℝ) ^ t| ≤
          C₂ * (n k : ℝ) ^ t * (n k : ℝ) ^ ((2 * t - 2) / 3)) := by
  intro r s n
  let C₁ : ℝ := 2
  let C₂ : ℝ := 8 * Real.pi ^ 2 + 16 / 3 * Real.pi ^ 4
  have ht_sub : 0 < 1 - t := sub_pos.mpr ht1
  let α : ℝ := (2 + t) / (1 - t)
  have hα_pos : 0 < α := by positivity
  have h1addα : 1 + α = 3 / (1 - t) := by dsimp [α]; field_simp [ht_sub.ne']; ring
  have hr4 : ∀ k, 4 ≤ r k := fun k ↦ by dsimp [r]; omega
  have hs1 : ∀ k, 1 ≤ s k := fun k ↦
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by dsimp [r]; positivity) _)
  obtain ⟨hr_pos, hconn, hreg, htend, hdiam_eq⟩ := lexCycleEmpty_seq_basic
    hr4 hs1 (fun k ↦ by dsimp [r]; omega) (fun _ ↦ rfl) (fun k ↦ by dsimp [r]; omega)
  have hr1 : ∀ k, (1 : ℝ) ≤ (r k : ℝ) := fun k ↦
    by exact_mod_cast (by have := hr4 k; omega : 1 ≤ r k)
  have hn_cast : ∀ k, (n k : ℝ) = (r k : ℝ) * (s k : ℝ) := fun k ↦ by
    dsimp [n]; rw [card_lexCycleEmpty, Nat.cast_mul]
  have hS_bounds : ∀ k, (r k : ℝ) ^ α ≤ (s k : ℝ) ∧ (s k : ℝ) < (r k : ℝ) ^ α + 1 := fun k ↦
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (Real.rpow_nonneg (hr_pos k).le _)⟩
  have hn_lower_pow : ∀ k, (r k : ℝ) ^ (1 + α) ≤ (n k : ℝ) := fun k ↦ by
    rw [Real.rpow_add (hr_pos k), Real.rpow_one, hn_cast k]
    exact mul_le_mul_of_nonneg_left (hS_bounds k).1 (hr_pos k).le
  have hn_upper_fac : ∀ k, (n k : ℝ) ≤ (r k : ℝ) ^ (1 + α) * (1 + (r k : ℝ) ^ (-α)) :=
    fun k ↦ by
      have hmul : (r k : ℝ) ^ (1 + α) * (1 + (r k : ℝ) ^ (-α)) =
          (r k : ℝ) * ((r k : ℝ) ^ α + 1) := by
        rw [mul_add, mul_one, ← Real.rpow_add (hr_pos k), show (1 + α) + -α = (1 : ℝ) by ring,
          Real.rpow_one, Real.rpow_add (hr_pos k), Real.rpow_one]; ring
      rw [hmul, hn_cast k]; exact mul_le_mul_of_nonneg_left (hS_bounds k).2.le (hr_pos k).le
  have hR_neg_le1 : ∀ k, (r k : ℝ) ^ (-α) ≤ 1 := fun k ↦ by
    rw [Real.rpow_neg (hr_pos k).le, inv_le_one_iff₀]
    exact Or.inr (Real.one_le_rpow (hr1 k) hα_pos.le)
  have hn_upper_two : ∀ k, (n k : ℝ) ≤ 2 * (r k : ℝ) ^ (1 + α) := fun k ↦
    (hn_upper_fac k).trans (by
      rw [mul_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left
        (by linarith [hR_neg_le1 k]) (Real.rpow_nonneg (hr_pos k).le _))
  have hn_ge1 : ∀ k, (1 : ℝ) ≤ (n k : ℝ) := fun k ↦ by
    exact_mod_cast (by
      dsimp [n]; rw [card_lexCycleEmpty]; have := hr4 k; have := hs1 k; nlinarith : 1 ≤ n k)
  have hn_pos : ∀ k, (0 : ℝ) < (n k : ℝ) := fun k ↦ by linarith [hn_ge1 k]
  have hdiam_upper : ∀ k, ((lexCycleEmpty (r k) (s k)).diam : ℝ) ≤
      (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 - t) / 3) := fun k ↦ by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hr_pos k).le _) (hn_lower_pow k)
      (by positivity : 0 ≤ (1 - t) / 3)
    rw [← Real.rpow_mul (hr_pos k).le, h1addα,
      show 3 / (1 - t) * ((1 - t) / 3) = (1 : ℝ) by field_simp [ht_sub.ne'],
      Real.rpow_one] at hpow
    rw [hdiam_eq k]; linarith
  have hdiam_lower : ∀ k,
      (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 - t) / 3) * (1 - C₁ * (n k : ℝ) ^ (-(2 + t) / 3)) ≤
        ((lexCycleEmpty (r k) (s k)).diam : ℝ) := fun k ↦ by
    have hpow := Real.rpow_le_rpow (hn_pos k).le (hn_upper_fac k)
      (by positivity : 0 ≤ (1 - t) / 3)
    rw [Real.mul_rpow (Real.rpow_nonneg (hr_pos k).le _) (by positivity),
      ← Real.rpow_mul (hr_pos k).le, h1addα,
      show 3 / (1 - t) * ((1 - t) / 3) = (1 : ℝ) by field_simp [ht_sub.ne'],
      Real.rpow_one] at hpow
    have hnp_le : (n k : ℝ) ^ ((1 - t) / 3) ≤ (r k : ℝ) * (1 + (r k : ℝ) ^ (-α)) :=
      hpow.trans (mul_le_mul_of_nonneg_left
        (rpow_one_add_le_self (Real.rpow_nonneg (hr_pos k).le _) (by linarith)) (hr_pos k).le)
    have hprod_le : (n k : ℝ) ^ ((1 - t) / 3) * (1 - (r k : ℝ) ^ (-α)) ≤ (r k : ℝ) :=
      (mul_le_mul_of_nonneg_right hnp_le (sub_nonneg.mpr (hR_neg_le1 k))).trans
        (by nlinarith [sq_nonneg ((r k : ℝ) ^ (-α)), hr_pos k])
    have hR_neg_α := inv_rpow_le_two_mul_of_rpow_le α ((2 + t) / 3) (hr_pos k) (hn_pos k)
      (by positivity) (by linarith) (by rw [h1addα]; dsimp [α]; field_simp [ht_sub.ne'])
      (hn_upper_two k)
    rw [show -((2 + t) / 3) = -(2 + t) / 3 by ring] at hR_neg_α
    have hmul : (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 - t) / 3) * (1 - C₁ * (n k : ℝ) ^ (-(2 + t) / 3)) ≤
        (1 / 2 : ℝ) * ((n k : ℝ) ^ ((1 - t) / 3) * (1 - (r k : ℝ) ^ (-α))) := by
      dsimp [C₁]; rw [mul_assoc]; gcongr
    rw [hdiam_eq k]; linarith [hmul, hprod_le]
  have hgap_bound : ∀ k,
      |(lexCycleEmpty (r k) (s k)).algebraicConnectivity -
          4 * Real.pi ^ 2 * (n k : ℝ) ^ t| ≤
        C₂ * (n k : ℝ) ^ t * (n k : ℝ) ^ ((2 * t - 2) / 3) := fun k ↦ by
    have hS_nn : (0 : ℝ) ≤ (s k : ℝ) := Nat.cast_nonneg _
    have hr_sq_pos : 0 < (r k : ℝ) ^ 2 := sq_pos_of_pos (hr_pos k)
    have hR_neg2 : 1 / (r k : ℝ) ^ 2 = (r k : ℝ) ^ (-2 : ℝ) := by
      rw [one_div, ← Real.rpow_natCast (r k : ℝ) 2, ← Real.rpow_neg (hr_pos k).le]; norm_num
    have hS_div_upper :
        (s k : ℝ) / (r k : ℝ) ^ 2 ≤ (r k : ℝ) ^ (α - 2) + (r k : ℝ) ^ (-2 : ℝ) := by
      rw [div_le_iff₀ hr_sq_pos, add_mul, ← Real.rpow_natCast (r k : ℝ) 2,
        ← Real.rpow_add (hr_pos k), ← Real.rpow_add (hr_pos k)]
      norm_num; exact (hS_bounds k).2.le
    have h1αt : (1 + α) * t = α - 2 := by dsimp [α]; field_simp [ht_sub.ne']; ring
    have hnt_lower : (r k : ℝ) ^ (α - 2) ≤ (n k : ℝ) ^ t := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hr_pos k).le _) (hn_lower_pow k) ht0.le
      rwa [← Real.rpow_mul (hr_pos k).le, h1αt] at hpow
    have hnt_upper : (n k : ℝ) ^ t ≤ (r k : ℝ) ^ (α - 2) + (r k : ℝ) ^ (-2 : ℝ) := by
      have hpow := Real.rpow_le_rpow (hn_pos k).le (hn_upper_fac k) ht0.le
      rw [Real.mul_rpow (Real.rpow_nonneg (hr_pos k).le _) (by positivity),
        ← Real.rpow_mul (hr_pos k).le, h1αt] at hpow
      have hmul := hpow.trans (mul_le_mul_of_nonneg_left
        (rpow_one_add_le_self (Real.rpow_nonneg (hr_pos k).le _) ht1.le)
        (Real.rpow_nonneg (hr_pos k).le _))
      rwa [mul_add, mul_one, ← Real.rpow_add (hr_pos k),
        show (α - 2) + -α = (-2 : ℝ) by ring] at hmul
    have hS_div_lower : (r k : ℝ) ^ (α - 2) ≤ (s k : ℝ) / (r k : ℝ) ^ 2 := by
      rw [le_div_iff₀ hr_sq_pos, ← Real.rpow_natCast (r k : ℝ) 2, ← Real.rpow_add (hr_pos k)]
      norm_num; exact (hS_bounds k).1
    have hS_sub_nt : |(s k : ℝ) / (r k : ℝ) ^ 2 - (n k : ℝ) ^ t| ≤ (r k : ℝ) ^ (-2 : ℝ) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hR_neg2_le := inv_rpow_le_two_mul_of_rpow_le 2 (2 * (1 - t) / 3) (hr_pos k) (hn_pos k)
      (by positivity) (by linarith) (by rw [h1addα]; field_simp [ht_sub.ne']) (hn_upper_two k)
    rw [show -(2 * (1 - t) / 3) = (2 * t - 2) / 3 by ring] at hR_neg2_le
    have hnt_ge1 : (1 : ℝ) ≤ (n k : ℝ) ^ t := Real.one_le_rpow (hn_ge1 k) ht0.le
    have hR_neg2_le1 : (r k : ℝ) ^ (-2 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg (hr_pos k).le, inv_le_one_iff₀]
      exact Or.inr (Real.one_le_rpow (hr1 k) (by norm_num))
    have hS_div_le : (s k : ℝ) / (r k : ℝ) ^ 2 ≤ 2 * (n k : ℝ) ^ t := by linarith
    have hR_neg2_mul :
        (r k : ℝ) ^ (-2 : ℝ) ≤ 2 * (n k : ℝ) ^ t * (n k : ℝ) ^ ((2 * t - 2) / 3) :=
      hR_neg2_le.trans (by
        have : 0 ≤ (n k : ℝ) ^ ((2 * t - 2) / 3) := Real.rpow_nonneg (hn_pos k).le _; nlinarith)
    have htay := two_mul_one_sub_cos_taylor (by have := hr4 k; omega : 1 ≤ r k)
    let δ : ℝ := 2 * (1 - Real.cos (2 * Real.pi / (r k : ℝ))) - 4 * Real.pi ^ 2 / (r k : ℝ) ^ 2
    have hδ_abs : |δ| ≤ 2 ^ 5 * Real.pi ^ 4 / (24 * (r k : ℝ) ^ 4) := by
      dsimp [δ]; rw [abs_sub_comm]; exact abs_le.mpr ⟨by linarith [htay.1], htay.2.le⟩
    rw [algebraicConnectivity_lexCycleEmpty (hr4 k) (hs1 k),
      show 2 * (s k : ℝ) * (1 - Real.cos (2 * Real.pi / (r k : ℝ))) -
          4 * Real.pi ^ 2 * (n k : ℝ) ^ t =
        4 * Real.pi ^ 2 * ((s k : ℝ) / (r k : ℝ) ^ 2 - (n k : ℝ) ^ t) + (s k : ℝ) * δ by
        dsimp [δ]; field_simp [(hr_pos k).ne']; ring]
    have htri := abs_add_le
      (4 * Real.pi ^ 2 * ((s k : ℝ) / (r k : ℝ) ^ 2 - (n k : ℝ) ^ t)) ((s k : ℝ) * δ)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2),
      abs_mul, abs_of_nonneg hS_nn] at htri
    have hterm1 : 4 * Real.pi ^ 2 * |(s k : ℝ) / (r k : ℝ) ^ 2 - (n k : ℝ) ^ t| ≤
        (8 * Real.pi ^ 2) * (n k : ℝ) ^ t * (n k : ℝ) ^ ((2 * t - 2) / 3) :=
      (mul_le_mul_of_nonneg_left (hS_sub_nt.trans hR_neg2_mul) (by positivity)).trans_eq (by ring)
    have hterm2 : (s k : ℝ) * |δ| ≤
        (16 / 3 * Real.pi ^ 4) * (n k : ℝ) ^ t * (n k : ℝ) ^ ((2 * t - 2) / 3) := by
      have h1 : (s k : ℝ) * |δ| ≤
          (4 / 3 * Real.pi ^ 4) * ((s k : ℝ) / (r k : ℝ) ^ 2) * (r k : ℝ) ^ (-2 : ℝ) :=
        (mul_le_mul_of_nonneg_left hδ_abs hS_nn).trans_eq
          (by rw [← hR_neg2]; field_simp [(hr_pos k).ne']; ring)
      have h2 : (4 / 3 * Real.pi ^ 4) * ((s k : ℝ) / (r k : ℝ) ^ 2) * (r k : ℝ) ^ (-2 : ℝ) ≤
          (4 / 3 * Real.pi ^ 4) * (2 * (n k : ℝ) ^ t) * (2 * (n k : ℝ) ^ ((2 * t - 2) / 3)) := by
        gcongr
      linarith [h1, h2]
    exact htri.trans (by dsimp [C₂]; linarith [hterm1, hterm2])
  exact ⟨C₁, C₂, by norm_num, by positivity,
    hconn, hreg, htend, hdiam_upper, hdiam_lower, hgap_bound⟩

/-- Repaired square-root family (`t = 1 / 2`): taking `r k = 2 * (k + 2)` and `s k = (r k) ^ 5`
so `n k = (2 * (k + 2)) ^ 6` yields connected `(2 * s k)`-regular graphs with exact diameter
`(1 / 2) * n ^ (1 / 6)` and algebraic connectivity `4 * π ^ 2 * √n + O(√n * n ^ (-1 / 3))`. -/
theorem exists_lexCycleEmpty_sqrt_family :
    let r : ℕ → ℕ := fun k ↦ 2 * (k + 2)
    let s : ℕ → ℕ := fun k ↦ (r k) ^ 5
    let n : ℕ → ℕ := fun k ↦ Fintype.card (Fin (r k) × Fin (s k))
    ∃ C : ℝ, 0 < C ∧
      (∀ k, (lexCycleEmpty (r k) (s k)).Connected) ∧
      (∀ k, (lexCycleEmpty (r k) (s k)).IsRegularOfDegree (2 * s k)) ∧
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
      (∀ k, ((lexCycleEmpty (r k) (s k)).diam : ℝ) = (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 6)) ∧
      (∀ k, |(lexCycleEmpty (r k) (s k)).algebraicConnectivity -
          4 * Real.pi ^ 2 * Real.sqrt (n k)| ≤
          C * Real.sqrt (n k) * (n k : ℝ) ^ (-(1 : ℝ) / 3)) := by
  intro r s n
  let C : ℝ := 4 / 3 * Real.pi ^ 4
  have hr4 : ∀ k, 4 ≤ r k := fun k ↦ by dsimp [r]; omega
  have hs1 : ∀ k, 1 ≤ s k := fun k ↦ Nat.one_le_pow _ _ (by dsimp [r]; omega)
  obtain ⟨hr_pos, hconn, hreg, htend, hdiam_r⟩ := lexCycleEmpty_seq_basic
    hr4 hs1 (fun k ↦ by dsimp [r]; omega) (fun _ ↦ rfl) (fun k ↦ by dsimp [r]; omega)
  have hn_eq : ∀ k, (n k : ℝ) = (r k : ℝ) ^ 6 := fun k ↦ by
    dsimp [n, s]; rw [card_lexCycleEmpty]; push_cast; ring
  have hsqrt_eq : ∀ k, Real.sqrt (n k : ℝ) = (r k : ℝ) ^ 3 := fun k ↦ by
    rw [hn_eq k, show (r k : ℝ) ^ 6 = ((r k : ℝ) ^ 3) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg (Nat.cast_nonneg _) 3)]
  have hdiam_eq : ∀ k, ((lexCycleEmpty (r k) (s k)).diam : ℝ) =
      (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 6) := fun k ↦ by
    have hpow : (n k : ℝ) ^ ((1 : ℝ) / 6) = (r k : ℝ) := by
      rw [hn_eq k, ← Real.rpow_natCast (r k : ℝ) 6, ← Real.rpow_mul (hr_pos k).le]; norm_num
    rw [hdiam_r k, hpow]; ring
  have hgap_bound : ∀ k,
      |(lexCycleEmpty (r k) (s k)).algebraicConnectivity -
          4 * Real.pi ^ 2 * Real.sqrt (n k)| ≤
        C * Real.sqrt (n k) * (n k : ℝ) ^ (-(1 : ℝ) / 3) := fun k ↦ by
    have hs_cast : (s k : ℝ) = (r k : ℝ) ^ 5 := by dsimp [s]; push_cast; rfl
    have htay := two_mul_one_sub_cos_taylor (by have := hr4 k; omega : 1 ≤ r k)
    have hδ_abs :
        |2 * (1 - Real.cos (2 * Real.pi / (r k : ℝ))) - 4 * Real.pi ^ 2 / (r k : ℝ) ^ 2| ≤
          2 ^ 5 * Real.pi ^ 4 / (24 * (r k : ℝ) ^ 4) := by
      rw [abs_sub_comm]; exact abs_le.mpr ⟨by linarith [htay.1], htay.2.le⟩
    have hid :
        (lexCycleEmpty (r k) (s k)).algebraicConnectivity - 4 * Real.pi ^ 2 * Real.sqrt (n k) =
          (s k : ℝ) *
            (2 * (1 - Real.cos (2 * Real.pi / (r k : ℝ))) - 4 * Real.pi ^ 2 / (r k : ℝ) ^ 2) := by
      rw [algebraicConnectivity_lexCycleEmpty (hr4 k) (hs1 k), hsqrt_eq k, hs_cast]
      field_simp [(hr_pos k).ne']
    have hrhs :
        C * Real.sqrt (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 3) =
          (s k : ℝ) * (2 ^ 5 * Real.pi ^ 4 / (24 * (r k : ℝ) ^ 4)) := by
      have hneg : (n k : ℝ) ^ (-(1 : ℝ) / 3) = 1 / (r k : ℝ) ^ 2 := by
        rw [hn_eq k, ← Real.rpow_natCast (r k : ℝ) 6, ← Real.rpow_mul (hr_pos k).le,
          show ((6 : ℕ) : ℝ) * (-(1 : ℝ) / 3) = (-2 : ℝ) by norm_num,
          Real.rpow_neg (hr_pos k).le, inv_eq_one_div,
          show (r k : ℝ) ^ (2 : ℝ) = (r k : ℝ) ^ 2 by norm_cast]
      rw [hsqrt_eq k, hneg, hs_cast]; dsimp [C]; field_simp [(hr_pos k).ne']; ring
    rw [hid, hrhs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (s k) : (0 : ℝ) ≤ _)]
    exact mul_le_mul_of_nonneg_left hδ_abs (Nat.cast_nonneg _)
  exact ⟨C, by positivity, hconn, hreg, htend, hdiam_eq, hgap_bound⟩

end AsymptoticFamilies

end Papers.arxiv_2107_14421

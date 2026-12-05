module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.LeftReservation
public import Papers.arxiv_2111_09250.Pseudocalibration

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ribbon Splitting & Middle-Intersection Depth Bound (`appendix-decomposition.tex`)

Exact algebraic formalization of Section 6.2 (`psdness.tex:386-465`) and Appendix C
(`appendix-decomposition.tex:1-197`) of `arXiv:2111.09250`:

- `Ribbon.midEdges`, `Ribbon.subMatrix`, and `ribbonCoeff` (`λ_R`) with proper-composition
  multiplicativity.
- `Ribbon.splitLeft` / `Ribbon.splitRight`: canonical factoring `L = L₂ ∘ G` of an intersecting
  left ribbon along `lmvs L.simpleGraph L.A (L.B ∪ (I ∩ L.V))`, together with:
  - `splitByIntersect_isLeft` (`appendix-decomposition.tex:136-142`),
  - `comp_isLeft_of_properlyComposable` (proper composition of left ribbons is left),
  - `splitByIntersect_strict_bd` (`|G.A| > |L.B|` whenever `L` intersects `I` outside `L.B`),
  - `factoring_ignores_indicators` (`lem:factoring-ignores-indicators`),
  - `splitByIntersect_unique` (`appendix-decomposition.tex:154-158`).
- `middleIntChain_bd_increase` and `decompI_eq_zero_of_gt` (`appendix-decomposition.tex:189-196`):
  exact termination within `2 * D_SoS` rounds.
- `full_ribbon_decomposition` (`lem:fullribbondecomposition`, `psdness.tex:423-465`):
  exact identity expressing `renormalizedMomentMatrix` as
  `L_mat * (∑_{j=0}^{2 d} (-1)^j F_j) * L_matᵀ + truncVert + truncEdge`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Mid-edges, restricted ribbon matrices, and ribbon coefficients `λ_R` -/

namespace Ribbon

/-- **Definition (`psdness.tex:450`)**:
mid-edges `E_mid(R)` of a ribbon `R`, i.e., distinct edges of `R` not wholly contained in `R.A`,
not wholly contained in `R.B`, and not incident to any vertex in `R.A ∩ R.B`. -/
@[expose]
def midEdges {n : ℕ} (R : Ribbon n) : Finset (NonDiagEdge n) :=
  R.edgeSupport.filter fun e ↦
    (¬ ∀ x ∈ e.1, x ∈ R.A) ∧ (¬ ∀ x ∈ e.1, x ∈ R.B) ∧ ∀ x ∈ e.1, x ∉ R.A ∩ R.B

/-- Formula for `Ribbon.midEdges`. -/
theorem midEdges_eq {n : ℕ} (R : Ribbon n) :
    R.midEdges = R.edgeSupport.filter fun e ↦
      (¬ ∀ x ∈ e.1, x ∈ R.A) ∧ (¬ ∀ x ∈ e.1, x ∈ R.B) ∧ ∀ x ∈ e.1, x ∉ R.A ∩ R.B := rfl

/-- Ribbon matrix restricted to `SubsetsLe n d`, matching `renormalizedMomentMatrix`. -/
@[expose]
noncomputable def subMatrix {n : ℕ} (d : ℕ) (p : ℝ) (R : Ribbon n)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  Matrix.of fun I J ↦ R.matrix p ω I.1 J.1

/-- Entry formula for `Ribbon.subMatrix`. -/
theorem subMatrix_apply {n d : ℕ} (p : ℝ) (R : Ribbon n) (ω : NonDiagEdge n → Bool)
    (I J : SubsetsLe n d) :
    R.subMatrix d p ω I J =
      if I.1 = R.A ∧ J.1 = R.B then pBiasedCharMultiset p R.E ω else 0 := by
  simp [subMatrix, Ribbon.matrix_apply]

/-- Transposing a ribbon transposes its restricted matrix. -/
theorem subMatrix_transpose {n d : ℕ} (p : ℝ) (R : Ribbon n) (ω : NonDiagEdge n → Bool) :
    R.transpose.subMatrix d p ω = (R.subMatrix d p ω)ᵀ := by
  ext I J
  simp [subMatrix, Ribbon.matrix_transpose]

/-- Product of restricted ribbon matrices equals the restricted matrix of the composition when
`R.B = S.A` and `|R.B| ≤ d`. -/
theorem subMatrix_mul_eq_comp {n d : ℕ} (p : ℝ) (R S : Ribbon n) (h : R.B = S.A)
    (hBd : R.B.card ≤ d) (ω : NonDiagEdge n → Bool) :
    R.subMatrix d p ω * S.subMatrix d p ω = (R.comp S h).subMatrix d p ω := by
  ext I J
  simp only [Matrix.mul_apply, subMatrix_apply, Ribbon.comp_E, Ribbon.comp_A,
    Ribbon.comp_B]
  let K₀ : SubsetsLe n d := ⟨R.B, hBd⟩
  rw [Finset.sum_eq_single K₀]
  · simp only [K₀, h, and_true, true_and]
    by_cases hI : I.1 = R.A
    · by_cases hJ : J.1 = S.B
      · simp [hI, hJ, pBiasedCharMultiset_add]
      · simp [hI, hJ]
    · simp [hI]
  · intro K _ hKne
    have hKB : K.1 ≠ R.B := fun heq ↦ hKne (Subtype.ext heq)
    have : ¬ (I.1 = R.A ∧ K.1 = R.B) := fun hc ↦ hKB hc.2
    simp [this]
  · intro hmem
    exact (hmem (Finset.mem_univ K₀)).elim

/-- Product of restricted ribbon matrices vanishes whenever `R.B ≠ S.A`. -/
theorem subMatrix_mul_eq_zero_of_ne {n d : ℕ} (p : ℝ) (R S : Ribbon n) (h : R.B ≠ S.A)
    (ω : NonDiagEdge n → Bool) :
    R.subMatrix d p ω * S.subMatrix d p ω = 0 := by
  ext I J
  simp only [Matrix.mul_apply, subMatrix_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun K _ ↦ ?_
  by_cases hK : K.1 = R.B
  · simp [hK, h]
  · simp [hK]

/-- Proper composition of proper ribbons is proper whenever `R` has no edges inside `R.B`. -/
theorem comp_isProper_of_properlyComposable {n : ℕ} {R S : Ribbon n}
    (hR : R.IsProper) (hS : S.IsProper) (hcomp : R.ProperlyComposable S)
    (hnoB : ∀ e ∈ R.E, ¬ ∀ x ∈ e.1, x ∈ R.B) :
    (R.comp S hcomp.1).IsProper := by
  rw [isProper_iff] at hR hS ⊢
  simp only [comp]
  rw [Multiset.nodup_add]
  refine ⟨hR, hS, ?_⟩
  rw [Multiset.disjoint_left]
  intro e heR heS
  refine hnoB e heR fun x hx ↦ ?_
  have hxR : x ∈ R.V := R.hE e heR x hx
  have hxS : x ∈ S.V := S.hE e heS x hx
  exact hcomp.2 ▸ Finset.mem_inter.mpr ⟨hxR, hxS⟩

end Ribbon

/-- **Definition (`pseudocalibration.tex:244-247`, `psdness.tex:426`)**:
renormalized ribbon coefficient
`λ_R = (k / n)^{|V(R)| - (|A_R| + |B_R|) / 2} · (√(p / (1 - p)))^{|E(R)|}`. -/
@[expose]
noncomputable def ribbonCoeff {n : ℕ} (k p : ℝ) (R : Ribbon n) : ℝ :=
  (k / n) ^ ((R.V.card : ℝ) - ((R.A.card + R.B.card : ℕ) : ℝ) / 2) *
    (Real.sqrt (p / (1 - p))) ^ R.E.card

/-- Formula for `ribbonCoeff`. -/
theorem ribbonCoeff_eq {n : ℕ} (k p : ℝ) (R : Ribbon n) :
    ribbonCoeff k p R = (k / n) ^ ((R.V.card : ℝ) - ((R.A.card + R.B.card : ℕ) : ℝ) / 2) *
      (Real.sqrt (p / (1 - p))) ^ R.E.card := rfl

/-- Nonnegativity of `ribbonCoeff` when `0 ≤ k`. -/
theorem ribbonCoeff_nonneg {n : ℕ} {k p : ℝ} (hk : 0 ≤ k) (R : Ribbon n) :
    0 ≤ ribbonCoeff k p R := by
  unfold ribbonCoeff
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg hk (Nat.cast_nonneg n)) _)
    (pow_nonneg (Real.sqrt_nonneg _) _)

/-- Transposing a ribbon preserves `ribbonCoeff`. -/
@[simp]
theorem ribbonCoeff_transpose {n : ℕ} (k p : ℝ) (R : Ribbon n) :
    ribbonCoeff k p R.transpose = ribbonCoeff k p R := by
  simp only [ribbonCoeff, Ribbon.transpose_V, Ribbon.transpose_E, Ribbon.transpose_A,
    Ribbon.transpose_B, add_comm]

/-- Multiplicativity of `ribbonCoeff` under proper composition (`lem:coefficient-factor`). -/
theorem ribbonCoeff_proper_comp {n : ℕ} {k p : ℝ} (hkn : 0 < k / n)
    {R S : Ribbon n} (hcomp : R.ProperlyComposable S) :
    ribbonCoeff k p (R.comp S hcomp.1) = ribbonCoeff k p R * ribbonCoeff k p S := by
  unfold ribbonCoeff
  have hV : (R.V ∪ S.V).card + R.B.card = R.V.card + S.V.card := by
    have h := Finset.card_union_add_card_inter R.V S.V
    rw [hcomp.2] at h; exact h
  have hE : (R.E + S.E).card = R.E.card + S.E.card := Multiset.card_add R.E S.E
  have hVR : ((R.V ∪ S.V).card : ℝ) = (R.V.card : ℝ) + (S.V.card : ℝ) - (R.B.card : ℝ) := by
    have : ((R.V ∪ S.V).card : ℝ) + (R.B.card : ℝ) = (R.V.card : ℝ) + (S.V.card : ℝ) := by
      exact_mod_cast hV
    linarith
  have hSA : S.A.card = R.B.card := by rw [hcomp.1]
  have hexp : ((R.V.card : ℝ) - ((R.A.card + R.B.card : ℕ) : ℝ) / 2) +
      ((S.V.card : ℝ) - ((S.A.card + S.B.card : ℕ) : ℝ) / 2) =
      (((R.comp S hcomp.1).V.card : ℝ) -
        (((R.comp S hcomp.1).A.card + (R.comp S hcomp.1).B.card : ℕ) : ℝ) / 2) := by
    simp only [Ribbon.comp_V, Ribbon.comp_A, Ribbon.comp_B]
    rw [hVR, hSA]; push_cast; ring
  calc (k / n) ^ (((R.comp S hcomp.1).V.card : ℝ) -
        (((R.comp S hcomp.1).A.card + (R.comp S hcomp.1).B.card : ℕ) : ℝ) / 2) *
        (Real.sqrt (p / (1 - p))) ^ (R.comp S hcomp.1).E.card
      = (k / n) ^ (((R.V.card : ℝ) - ((R.A.card + R.B.card : ℕ) : ℝ) / 2) +
          ((S.V.card : ℝ) - ((S.A.card + S.B.card : ℕ) : ℝ) / 2)) *
          (Real.sqrt (p / (1 - p))) ^ (R.E.card + S.E.card) := by
        rw [← hexp]; simp only [Ribbon.comp_E, hE]
    _ = _ := by rw [Real.rpow_add hkn, pow_add]; ring

/-! ### Splitting an intersecting left ribbon (`appendix-decomposition.tex:130-196`) -/

namespace Ribbon

/-- Helper: transporting the right endpoint of a walk preserves its support. -/
private lemma walk_eqRec_support_right {V : Type*} {G : SimpleGraph V} {x y z : V}
    (h : y = z) (p : G.Walk x y) : (h ▸ p).support = p.support := by
  subst h; rfl

/-- Helper: transporting the left endpoint of a walk preserves its support. -/
private lemma walk_eqRec_support_left {V : Type*} {G : SimpleGraph V} {x y z : V}
    (h : x = y) (p : G.Walk x z) : (h ▸ p).support = p.support := by
  subst h; rfl

/-- Helper: suffix of a walk after its last visit to a set `S`, so `q.support.tail` avoids `S`. -/
private lemma walk_last_hit_tail {V : Type*} {G : SimpleGraph V} {S : Finset V} {a b : V}
    (w : G.Walk a b) (h : ∃ s ∈ w.support, s ∈ S) :
    ∃ s ∈ S, ∃ q : G.Walk s b,
      (∀ x ∈ q.support, x ∈ w.support) ∧ ∀ x ∈ q.support.tail, x ∉ S := by
  induction w with
  | @nil u =>
    obtain ⟨s, hs, hsS⟩ := h
    have hsu : s = u := by simpa using hs
    subst hsu
    exact ⟨s, hsS, SimpleGraph.Walk.nil, fun x hx ↦ hx, fun x hx ↦ by simp at hx⟩
  | @cons u z v huz p ih =>
    by_cases hp : ∃ s ∈ p.support, s ∈ S
    · obtain ⟨s, hsS, q, hqsub, hqno⟩ := ih hp
      exact ⟨s, hsS, q, fun x hx ↦ List.mem_cons_of_mem u (hqsub x hx), hqno⟩
    · push Not at hp
      obtain ⟨s, hs, hsS⟩ := h
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact ⟨s, hsS, SimpleGraph.Walk.cons huz p, fun _ hx ↦ hx,
          fun x hx ↦ hp x (by simpa using hx)⟩
      · exact (hp s hs' hsS).elim

/-- Helper: if `q : G.Walk s b` has `q.support.tail` avoiding `S` and `x ∈ q.support.tail`, then
there is a walk from `x` to `b` avoiding `S` completely. -/
private lemma walk_drop_from_tail_avoid {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {s b x : V}
    (q : G.Walk s b) (htail : ∀ y ∈ q.support.tail, y ∉ S) (hx : x ∈ q.support.tail) :
    ∃ r : G.Walk x b, ∀ y ∈ r.support, y ∉ S := by
  classical
  cases q with
  | nil => simp at hx
  | @cons _ z _ _ p =>
    have hx' : x ∈ p.support := by simpa using hx
    refine ⟨p.dropUntil x hx', fun y hy ↦ htail y ?_⟩
    simpa using SimpleGraph.Walk.support_dropUntil_subset_support p hx' hy

/-- Helper: any walk in a properly composable composition `L₂ ∘ G` starting in `L₂.V` and ending
in `G.V` must pass through `L₂.B`. -/
private lemma walk_cross_proper_comp {n : ℕ} {L₂ G : Ribbon n} (hcomp : L₂.ProperlyComposable G)
    {a b : Fin n} (w : (L₂.comp G hcomp.1).simpleGraph.Walk a b)
    (ha : a ∈ L₂.V) (hb : b ∈ G.V) :
    ∃ s ∈ w.support, s ∈ L₂.B := by
  induction w with
  | @nil u =>
    exact ⟨u, SimpleGraph.Walk.start_mem_support _, hcomp.2 ▸ Finset.mem_inter.mpr ⟨ha, hb⟩⟩
  | @cons u z v huz p ih =>
    by_cases huB : u ∈ L₂.B
    · exact ⟨u, SimpleGraph.Walk.start_mem_support _, huB⟩
    · have hzL₂ : z ∈ L₂.V := by
        obtain ⟨hne, hmem⟩ := simpleGraph_adj.mp huz
        simp only [Ribbon.comp_E,
          Multiset.mem_add] at hmem
        rcases hmem with hL₂ | hG
        · exact L₂.hE _ hL₂ z (Sym2.mem_mk_right u z)
        · have huG : u ∈ G.V := G.hE _ hG u (Sym2.mem_mk_left u z)
          exact (huB (hcomp.2 ▸ Finset.mem_inter.mpr ⟨ha, huG⟩)).elim
      obtain ⟨s, hs, hsB⟩ := ih hzL₂ hb
      exact ⟨s, List.mem_cons_of_mem u hs, hsB⟩

/-- Helper: any walk in a properly composable `L₂ ∘ G` starting in `L₂.V` and avoiding `L₂.B`
stays in `L₂` (lifting to `L₂.simpleGraph`). -/
private lemma walk_lift_left_of_proper_comp {n : ℕ} {L₂ G : Ribbon n}
    (hcomp : L₂.ProperlyComposable G) {a b : Fin n}
    (w : (L₂.comp G hcomp.1).simpleGraph.Walk a b) (ha : a ∈ L₂.V)
    (hnoB : ∀ x ∈ w.support, x ∉ L₂.B) :
    ∃ q : L₂.simpleGraph.Walk a b, q.support = w.support := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons u z v huz p ih =>
    have huB : u ∉ L₂.B := hnoB u (SimpleGraph.Walk.start_mem_support _)
    obtain ⟨hne, hmem⟩ := simpleGraph_adj.mp huz
    simp only [Ribbon.comp_E, Multiset.mem_add] at hmem
    have huze : ⟨s(u, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ L₂.E := by
      rcases hmem with hL₂ | hG
      · exact hL₂
      · exact (huB (hcomp.2 ▸ Finset.mem_inter.mpr ⟨ha, G.hE _ hG u (Sym2.mem_mk_left u z)⟩)).elim
    have huzL₂ : L₂.simpleGraph.Adj u z := simpleGraph_adj.mpr ⟨hne, huze⟩
    have hzL₂ : z ∈ L₂.V := L₂.hE _ huze z (Sym2.mem_mk_right u z)
    obtain ⟨q, hq⟩ := ih hzL₂ fun x hx ↦ hnoB x (List.mem_cons_of_mem u hx)
    exact ⟨SimpleGraph.Walk.cons huzL₂ q, by simp [hq]⟩

/-- Ribbon obtained from `L` by enlarging the right boundary to `L.B ∪ (I ∩ L.V)`. -/
@[expose]
def augRight {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) : Ribbon n where
  V := L.V
  E := L.E
  A := L.A
  B := L.B ∪ (I ∩ L.V)
  hA := L.hA
  hB := Finset.union_subset L.hB Finset.inter_subset_right
  hE := L.hE

/-- Underlying simple graph of `L.augRight I` equals `L.simpleGraph`. -/
@[simp]
theorem augRight_simpleGraph {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.augRight I).simpleGraph = L.simpleGraph := by
  ext a b
  simp [Ribbon.simpleGraph_adj, augRight]

/-- Leftmost MVS of `L.augRight I` in terms of `L.simpleGraph`. -/
theorem augRight_lmvs {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.augRight I).lmvs = Papers.arxiv_2111_09250.lmvs L.simpleGraph L.A (L.B ∪ (I ∩ L.V)) := by
  rw [Ribbon.lmvs_eq, augRight_simpleGraph]; rfl

/-- Left factor `L₂` in the intersection split `L = L₂ ∘ G` (`appendix-decomposition.tex:132`). -/
noncomputable def splitLeft {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) : Ribbon n :=
  (L.augRight I).leftPart

/-- Right factor `G` in the intersection split `L = L₂ ∘ G` (`appendix-decomposition.tex:132`). -/
noncomputable def splitRight {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) : Ribbon n := by
  classical
  let B' := (L.augRight I).lmvs
  let RL := reachableAvoiding L.simpleGraph L.A B'
  exact
    { V := (L.V \ RL) ∪ B'
      E := L.E.filter fun e ↦ ∀ x ∈ e.1, x ∉ RL
      A := B'
      B := L.B
      hA := Finset.subset_union_right
      hB := fun b hb ↦ by
        by_cases hb' : b ∈ B'
        · exact Finset.mem_union_right _ hb'
        · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨L.hB hb, ?_⟩)
          have hsep : IsVertexSep L.simpleGraph L.A (L.B ∪ (I ∩ L.V)) B' := by
            simpa [B', augRight_lmvs] using
              (isLeftmostMVS_lmvs L.simpleGraph L.A (L.B ∪ (I ∩ L.V))).1.1
          exact Finset.disjoint_left.mp (disjoint_reachableAvoiding_of_isVertexSep hsep).symm
            (Finset.mem_union_left _ hb)
      hE := fun e he v hv ↦ by
        obtain ⟨heL, hno⟩ := Multiset.mem_filter.mp he
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨L.hE e heL v hv, hno v hv⟩) }

/-- Right boundary of `L.splitLeft I` is `(L.augRight I).lmvs`. -/
theorem splitLeft_B {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.splitLeft I).B = (L.augRight I).lmvs := by
  simp [splitLeft, Ribbon.leftPart_B]

/-- Left boundary of `L.splitRight I` is `(L.augRight I).lmvs`. -/
theorem splitRight_A {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.splitRight I).A = (L.augRight I).lmvs := by
  simp [splitRight]

/-- Boundary matching `(L.splitLeft I).B = (L.splitRight I).A`. -/
theorem splitLeft_B_eq_splitRight_A {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.splitLeft I).B = (L.splitRight I).A := by
  rw [splitLeft_B, splitRight_A]

/-- Left boundary of `L.splitLeft I` is `L.A`. -/
theorem splitLeft_A {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.splitLeft I).A = L.A := by
  simp [splitLeft, Ribbon.leftPart_A,
    augRight]

/-- Vertex set of `L.splitLeft I`. -/
theorem splitLeft_V {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.splitLeft I).V =
      reachableAvoiding L.simpleGraph L.A (L.augRight I).lmvs ∪ (L.augRight I).lmvs := by
  simp only [splitLeft, Ribbon.leftPart_V,
    Ribbon.leftVerts_eq, augRight_simpleGraph]; rfl

/-- Edge multiset of `L.splitLeft I`. -/
theorem splitLeft_E {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.splitLeft I).E =
      L.E.filter fun e ↦
        ∃ x ∈ e.1, x ∈ reachableAvoiding L.simpleGraph L.A (L.augRight I).lmvs := by
  classical
  simp only [splitLeft,
    Ribbon.leftPart_E, augRight_simpleGraph]
  exact Multiset.filter_congr fun _ _ ↦ Iff.rfl

/-- Vertex set of `L.splitRight I`. -/
theorem splitRight_V {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.splitRight I).V =
      (L.V \ reachableAvoiding L.simpleGraph L.A (L.augRight I).lmvs) ∪ (L.augRight I).lmvs := by
  simp [splitRight]

/-- Edge multiset of `L.splitRight I`. -/
theorem splitRight_E {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.splitRight I).E =
      L.E.filter fun e ↦
        ∀ x ∈ e.1, x ∉ reachableAvoiding L.simpleGraph L.A (L.augRight I).lmvs := by
  classical
  simp only [splitRight]

/-- Right boundary of `L.splitRight I` is `L.B`. -/
theorem splitRight_B {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.splitRight I).B = L.B := by
  simp [splitRight]

/-- `L.splitLeft I` and `L.splitRight I` are properly composable. -/
theorem splitByIntersect_properlyComposable {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.splitLeft I).ProperlyComposable (L.splitRight I) := by
  refine ⟨splitLeft_B_eq_splitRight_A L I, ?_⟩
  rw [splitLeft_V, splitRight_V, splitLeft_B]
  set B' := (L.augRight I).lmvs
  set RL := reachableAvoiding L.simpleGraph L.A B'
  ext x
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨hxRL | hxB', ⟨_, hxnotRL⟩ | hxB'2⟩
    · exact (hxnotRL hxRL).elim
    · exact hxB'2
    · exact hxB'
    · exact hxB'
  · intro hxB'
    exact ⟨Or.inr hxB', Or.inr hxB'⟩

/-- Composing `L.splitLeft I` and `L.splitRight I` recovers `L` exactly. -/
theorem splitByIntersect_comp {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    (L.splitLeft I).comp (L.splitRight I) (splitLeft_B_eq_splitRight_A L I) = L := by
  classical
  set B' := (L.augRight I).lmvs
  set RL := reachableAvoiding L.simpleGraph L.A B'
  have hB'_sub : B' ⊆ L.V := lmvs_subset_V (L.augRight I)
  have hRL_sub : RL ⊆ L.V := fun x hx ↦ by
    obtain ⟨a, ha, w, _⟩ := mem_reachableAvoiding.mp hx
    exact walk_mem_V L (L.hA ha) w x w.end_mem_support
  ext x
  · simp only [Ribbon.comp_V, splitLeft_V,
    splitRight_V, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hxRL | hxB') | ⟨hxV, _⟩ | hxB')
      · exact hRL_sub hxRL
      · exact hB'_sub hxB'
      · exact hxV
      · exact hB'_sub hxB'
    · intro hxV
      by_cases hxRL : x ∈ RL
      · exact Or.inl (Or.inl hxRL)
      · exact Or.inr (Or.inl ⟨hxV, hxRL⟩)
  · simp only [Ribbon.comp_E, splitLeft_E,
    splitRight_E, Multiset.count_add, Multiset.count_filter]
    by_cases h : ∃ y ∈ x.1, y ∈ reachableAvoiding L.simpleGraph L.A (L.augRight I).lmvs
    · have h' : ¬ ∀ y ∈ x.1, y ∉ reachableAvoiding L.simpleGraph L.A (L.augRight I).lmvs := by
        push Not; exact h
      rw [ite_eq_left h, ite_eq_right h', add_zero]
    · have h' : ∀ y ∈ x.1, y ∉ reachableAvoiding L.simpleGraph L.A (L.augRight I).lmvs := by
        push Not at h; exact h
      rw [ite_eq_right h, ite_eq_left h', zero_add]
  · simp [splitLeft_A]
  · simp [splitRight_B]

/-- Helper: any walk in `L` avoiding `RL` lifts directly to `(L.splitRight I).simpleGraph`. -/
private lemma walk_lift_splitRight {n : ℕ} (L : Ribbon n) (I : Finset (Fin n))
    {u v : Fin n} (p : L.simpleGraph.Walk u v)
    (hno : ∀ x ∈ p.support, x ∉ reachableAvoiding L.simpleGraph L.A (L.augRight I).lmvs) :
    ∃ q : (L.splitRight I).simpleGraph.Walk u v, q.support = p.support := by
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b c hab p' ih =>
    have ha : a ∉ reachableAvoiding L.simpleGraph L.A (L.augRight I).lmvs :=
      hno a (SimpleGraph.Walk.start_mem_support _)
    have hb : b ∉ reachableAvoiding L.simpleGraph L.A (L.augRight I).lmvs :=
      hno b (by simp [SimpleGraph.Walk.support_cons])
    have hab' : (L.splitRight I).simpleGraph.Adj a b := by
      rw [simpleGraph_adj] at hab ⊢
      refine ⟨hab.1, ?_⟩
      rw [splitRight_E]
      refine Multiset.mem_filter.mpr ⟨hab.2, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ha
      · exact hb
    obtain ⟨q, hq⟩ := ih fun x hx ↦ hno x (List.mem_cons_of_mem a hx)
    exact ⟨SimpleGraph.Walk.cons hab' q, by simp [hq]⟩

/-- Helper: if `q` starts in `B'`, its tail avoids `B'`, and `b` is not reachable from `A`
avoiding `B'`, then every vertex of `q` is outside `reachableAvoiding G A B'`. -/
private lemma walk_no_reachableAvoiding_of_tail {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A B' : Finset V} {s b : V} (hsB' : s ∈ B') (hb_no : b ∉ reachableAvoiding G A B')
    (q : G.Walk s b) (hqtail : ∀ x ∈ q.support.tail, x ∉ B') :
    ∀ x ∈ q.support, x ∉ reachableAvoiding G A B' := by
  classical
  intro x hx hxRL
  cases q with
  | nil =>
    have hxs : x = s := by simpa using hx
    exact notMem_of_mem_reachableAvoiding (hxs ▸ hxRL) hsB'
  | @cons _ z _ hsz p =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxp
    · exact notMem_of_mem_reachableAvoiding hxRL hsB'
    · obtain ⟨a', ha', p₁, hp₁⟩ := mem_reachableAvoiding.mp hxRL
      obtain ⟨p₂, hp₂⟩ := walk_drop_from_tail_avoid (SimpleGraph.Walk.cons hsz p) hqtail
        (by simpa using hxp)
      exact hb_no (mem_reachableAvoiding.mpr ⟨a', ha', p₁.append p₂, fun y hy ↦ by
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hy
        rcases hy with hy1 | hy2
        · exact hp₁ y hy1
        · exact hp₂ y (List.mem_of_mem_tail hy2)⟩)

/-- **Claim (`appendix-decomposition.tex:136-142`)**:
for any left ribbon `L` and any vertex set `I`, both `L.splitLeft I` and `L.splitRight I` are left
ribbons. -/
theorem splitByIntersect_isLeft {n : ℕ} {L : Ribbon n} (hL : L.IsLeft) (I : Finset (Fin n)) :
    (L.splitLeft I).IsLeft ∧ (L.splitRight I).IsLeft := by
  classical
  have hL₂ : (L.splitLeft I).IsLeft :=
    leftPart_isLeft (R := L.augRight I) ((isProper_iff (R := L.augRight I)).mpr
      ((isProper_iff (R := L)).mp hL.1))
  refine ⟨hL₂, ?_⟩
  set B' := (L.augRight I).lmvs
  set RL := reachableAvoiding L.simpleGraph L.A B'
  have hB'_sep : IsVertexSep L.simpleGraph L.A (L.B ∪ (I ∩ L.V)) B' := by
    simpa [B', augRight_lmvs] using (isLeftmostMVS_lmvs L.simpleGraph L.A (L.B ∪ (I ∩ L.V))).1.1
  have hG_sub_V : (L.splitRight I).V ⊆ L.V := by
    rw [splitRight_V]
    exact Finset.union_subset Finset.sdiff_subset (lmvs_subset_V (L.augRight I))
  have hG_le_L : ∀ {x y : Fin n},
      (L.splitRight I).simpleGraph.Adj x y → L.simpleGraph.Adj x y := by
    intro x y h
    rw [simpleGraph_adj] at h ⊢
    rw [splitRight_E] at h
    exact ⟨h.1, (Multiset.mem_filter.mp h.2).1⟩
  have hsep_to_L : ∀ S : Finset (Fin n),
      IsVertexSep (L.splitRight I).simpleGraph B' L.B S → IsVertexSep L.simpleGraph L.A L.B S := by
    intro S hSsep a ha b hb w
    obtain ⟨s, hsB', q, hqsub, hqtail⟩ :=
      walk_last_hit_tail w (hB'_sep a ha b (Finset.mem_union_left _ hb) w)
    have hb_no : b ∉ RL :=
      Finset.disjoint_left.mp (disjoint_reachableAvoiding_of_isVertexSep hB'_sep).symm
        (Finset.mem_union_left _ hb)
    have hq_noRL := walk_no_reachableAvoiding_of_tail hsB' hb_no q hqtail
    obtain ⟨q', hq'supp⟩ := walk_lift_splitRight L I q hq_noRL
    obtain ⟨x, hx, hxS⟩ := hSsep s hsB' b hb q'
    exact ⟨x, hqsub x (hq'supp ▸ hx), hxS⟩
  have hmvs_eq : mvsCard (L.splitRight I).simpleGraph B' L.B = L.B.card := by
    apply le_antisymm
    · exact mvsCard_le_right _ _ _
    · obtain ⟨S, hSsep, hScard⟩ := exists_mvs (L.splitRight I).simpleGraph B' L.B
      have hSsepL : IsVertexSep L.simpleGraph L.A L.B S := hsep_to_L S hSsep
      have hBmvs : L.B.card = mvsCard L.simpleGraph L.A L.B := ((hL.2.1 L.B L.hB).mpr rfl).2
      rw [← hScard, hBmvs]
      exact mvsCard_le_card hSsepL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isProper_iff, splitRight_E]
    exact Multiset.Nodup.filter _ (isProper_iff.mp hL.1)
  · intro S hSV
    rw [splitRight_A, splitRight_B]
    constructor
    · intro ⟨hSsep, hScard⟩
      rw [hmvs_eq] at hScard
      have hSsepL : IsVertexSep L.simpleGraph L.A L.B S := hsep_to_L S hSsep
      have hBmvs : L.B.card = mvsCard L.simpleGraph L.A L.B := ((hL.2.1 L.B L.hB).mpr rfl).2
      exact (hL.2.1 S (hSV.trans hG_sub_V)).mp ⟨hSsepL, hScard.trans hBmvs⟩
    · rintro rfl
      exact ⟨isVertexSep_right _ _ _, hmvs_eq.symm⟩
  · intro e he hall
    rw [splitRight_E] at he
    rw [splitRight_B] at hall
    exact hL.2.2.1 e (Multiset.mem_filter.mp he).1 hall
  · intro x hxV hxnotB
    rw [splitRight_V] at hxV
    rw [splitRight_B] at hxnotB ⊢
    rw [splitRight_A]
    by_cases hxB' : x ∈ B'
    · exact sdiff_subset_reachableAvoiding _ _ _ (Finset.mem_sdiff.mpr ⟨hxB', hxnotB⟩)
    · have hxL : x ∈ L.V ∧ x ∉ RL := by
        rcases Finset.mem_union.mp hxV with h | h
        · exact Finset.mem_sdiff.mp h
        · exact (hxB' h).elim
      have hx_reach : x ∈ reachableAvoiding L.simpleGraph L.A L.B :=
        hL.2.2.2 x hxL.1 hxnotB
      obtain ⟨a, haA, w, hw_noB⟩ := mem_reachableAvoiding.mp hx_reach
      have hhitB' : ∃ s ∈ w.support, s ∈ B' := by
        by_contra hnoB'
        push Not at hnoB'
        exact hxL.2 (mem_reachableAvoiding.mpr ⟨a, haA, w, hnoB'⟩)
      obtain ⟨s, hsB', q, hqsub, hqtail⟩ := walk_last_hit_tail w hhitB'
      have hq_noRL := walk_no_reachableAvoiding_of_tail hsB' hxL.2 q hqtail
      obtain ⟨q', hq'supp⟩ := walk_lift_splitRight L I q hq_noRL
      exact mem_reachableAvoiding.mpr ⟨s, hsB', q', fun y hy ↦ hw_noB y (hqsub y (hq'supp ▸ hy))⟩

/-- `G.A` is an MVS of `G = L.splitRight I` between `G.A` and `G.B ∪ I`. -/
theorem splitByIntersect_mvs {n : ℕ} (L : Ribbon n) (I : Finset (Fin n)) :
    let G := L.splitRight I
    IsMinVertexSep G.simpleGraph G.A (G.B ∪ I) G.A := by
  classical
  intro G
  set B' := (L.augRight I).lmvs
  set RL := reachableAvoiding L.simpleGraph L.A B'
  have hB'_mvs : IsMinVertexSep L.simpleGraph L.A (L.B ∪ (I ∩ L.V)) B' := by
    simpa [B', augRight_lmvs] using (isLeftmostMVS_lmvs L.simpleGraph L.A (L.B ∪ (I ∩ L.V))).1
  have hA_eq : G.A = B' := splitRight_A L I
  have hB_eq : G.B = L.B := splitRight_B L I
  rw [hA_eq, hB_eq]
  refine ⟨isVertexSep_left _ _ _, le_antisymm ?_ (mvsCard_le_left _ _ _)⟩
  obtain ⟨S, hSsep, hScard⟩ := exists_mvs G.simpleGraph B' (L.B ∪ I)
  have hSsepL : IsVertexSep L.simpleGraph L.A (L.B ∪ (I ∩ L.V)) S := by
    intro a ha b hb w
    obtain ⟨s, hsB', q, hqsub, hqtail⟩ := walk_last_hit_tail w (hB'_mvs.1 a ha b hb w)
    have hb_no : b ∉ RL :=
      Finset.disjoint_left.mp (disjoint_reachableAvoiding_of_isVertexSep hB'_mvs.1).symm hb
    have hq_noRL := walk_no_reachableAvoiding_of_tail hsB' hb_no q hqtail
    obtain ⟨q', hq'supp⟩ := walk_lift_splitRight L I q hq_noRL
    have hb' : b ∈ L.B ∪ I := by
      rcases Finset.mem_union.mp hb with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp h).1
    obtain ⟨x, hx, hxS⟩ := hSsep s hsB' b hb' q'
    exact ⟨x, hqsub x (hq'supp ▸ hx), hxS⟩
  rw [← hScard, hB'_mvs.2]
  exact mvsCard_le_card hSsepL

/-- Whenever `L.IsLeft` and `(L.V \ L.B) ∩ I` is nonempty, splitting strictly increases the
boundary size: `|L.B| < |(L.splitRight I).A|`. -/
theorem splitByIntersect_strict_bd {n : ℕ} {L : Ribbon n} (hL : L.IsLeft) {I : Finset (Fin n)}
    (hne : ((L.V \ L.B) ∩ I).Nonempty) :
    L.B.card < (L.splitRight I).A.card := by
  classical
  rw [splitRight_A]
  set B' := (L.augRight I).lmvs
  have hB'_mvs : IsMinVertexSep L.simpleGraph L.A (L.B ∪ (I ∩ L.V)) B' := by
    simpa [B', augRight_lmvs] using (isLeftmostMVS_lmvs L.simpleGraph L.A (L.B ∪ (I ∩ L.V))).1
  have hB'_sub : B' ⊆ L.V := lmvs_subset_V (L.augRight I)
  have hB'_sep_LB : IsVertexSep L.simpleGraph L.A L.B B' := fun a ha b hb w ↦
    hB'_mvs.1 a ha b (Finset.mem_union_left _ hb) w
  have hBmvs : L.B.card = mvsCard L.simpleGraph L.A L.B := ((hL.2.1 L.B L.hB).mpr rfl).2
  have hle : L.B.card ≤ B'.card := hBmvs ▸ mvsCard_le_card hB'_sep_LB
  have hne_B : B' ≠ L.B := by
    intro hEq
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hvDiff, hvI⟩ := Finset.mem_inter.mp hv
    obtain ⟨hvV, hvnotB⟩ := Finset.mem_sdiff.mp hvDiff
    obtain ⟨a, haA, w, hw_noB⟩ := mem_reachableAvoiding.mp (hL.2.2.2 v hvV hvnotB)
    obtain ⟨x, hx, hxB'⟩ :=
      hB'_mvs.1 a haA v (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvI, hvV⟩)) w
    exact hw_noB x hx (hEq ▸ hxB')
  have hlt : L.B.card ≠ B'.card := fun hcard ↦ by
    have hB'mvs_LB : IsMinVertexSep L.simpleGraph L.A L.B B' :=
      ⟨hB'_sep_LB, hcard.symm.trans hBmvs⟩
    exact hne_B ((hL.2.1 B' hB'_sub).mp hB'mvs_LB)
  omega

/-- Proper composition of two left ribbons is a left ribbon. -/
theorem comp_isLeft_of_properlyComposable {n : ℕ} {L₂ G : Ribbon n}
    (hL₂ : L₂.IsLeft) (hG : G.IsLeft) (hcomp : L₂.ProperlyComposable G) :
    (L₂.comp G hcomp.1).IsLeft := by
  classical
  set L := L₂.comp G hcomp.1
  have hL₂_le : ∀ {x y : Fin n}, L₂.simpleGraph.Adj x y → L.simpleGraph.Adj x y := fun h ↦ by
    rw [simpleGraph_adj] at h ⊢
    exact ⟨h.1, Multiset.mem_add.mpr (Or.inl h.2)⟩
  have hG_le : ∀ {x y : Fin n}, G.simpleGraph.Adj x y → L.simpleGraph.Adj x y := fun h ↦ by
    rw [simpleGraph_adj] at h ⊢
    exact ⟨h.1, Multiset.mem_add.mpr (Or.inr h.2)⟩
  -- Build `|L₂.B|` disjoint paths in `L₂` from `L₂.A` to `L₂.B`, and `|G.B|` disjoint paths in `G`
  -- from `G.A = L₂.B` to `G.B`
  have hmvsL₂ : mvsCard L₂.simpleGraph L₂.A L₂.B = L₂.B.card :=
    ((hL₂.2.1 L₂.B L₂.hB).mpr rfl).2.symm
  have hmvsG : mvsCard G.simpleGraph G.A G.B = G.B.card :=
    ((hG.2.1 G.B G.hB).mpr rfl).2.symm
  obtain ⟨a₁, b₁, P₁, ha₁, hb₁, _, _, hdisj₁⟩ := mvsCard_eq_menger L₂.simpleGraph L₂.A L₂.B
  obtain ⟨a₂, b₂, P₂, ha₂, hb₂, _, _, hdisj₂⟩ := mvsCard_eq_menger G.simpleGraph G.A G.B
  have hb₁_inj : Function.Injective b₁ := fun i j hij ↦ by
    by_contra hne
    have hmem : b₁ i ∈ (P₁ j).support := by rw [hij]; exact (P₁ j).end_mem_support
    exact List.disjoint_left.mp (hdisj₁ hne) (P₁ i).end_mem_support hmem
  have hb₁_surj : ∀ u ∈ L₂.B, ∃ i, b₁ i = u := by
    have himg : Finset.univ.image b₁ = L₂.B :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hb₁ i)
        (by rw [Finset.card_image_of_injective _ hb₁_inj, Finset.card_univ, Fintype.card_fin,
            hmvsL₂])
    intro u hu
    rw [← himg] at hu
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
    exact ⟨i, hi⟩
  -- Every `u ∈ L₂.B` has a path in `L₂` from `L₂.A` to `u` meeting `L₂.B` ONLY at `u`!
  have hL₂_path_to : ∀ u ∈ L₂.B, ∃ a ∈ L₂.A, ∃ q : L₂.simpleGraph.Walk a u,
      ∀ x ∈ q.support, x ∈ L₂.B → x = u := by
    intro u hu
    obtain ⟨i, hi⟩ := hb₁_surj u hu
    refine ⟨a₁ i, ha₁ i, hi ▸ P₁ i, fun x hx hxB ↦ ?_⟩
    have hx' : x ∈ (P₁ i).support := by subst hi; exact hx
    obtain ⟨j, hj⟩ := hb₁_surj x hxB
    by_contra hxu
    have hij : i ≠ j := fun h ↦ hxu (by rw [← hj, ← h, hi])
    exact List.disjoint_left.mp (hdisj₁ hij) hx' (hj ▸ (P₁ j).end_mem_support)
  -- Concatenate `|G.B|` disjoint paths in `L` from `L.A` to `L.B`
  have hmvsL : mvsCard L.simpleGraph L.A L.B = G.B.card := by
    apply le_antisymm
    · exact mvsCard_le_right _ _ _
    · obtain ⟨S, hSsep, hScard⟩ := exists_mvs L.simpleGraph L.A L.B
      let idx : Fin (mvsCard G.simpleGraph G.A G.B) → Fin (mvsCard L₂.simpleGraph L₂.A L₂.B) :=
        fun j ↦ Classical.choose (hb₁_surj (a₂ j) (hcomp.1.symm ▸ ha₂ j))
      have hidx_eq : ∀ j, b₁ (idx j) = a₂ j := fun j ↦
        Classical.choose_spec (hb₁_surj (a₂ j) (hcomp.1.symm ▸ ha₂ j))
      have hidx_inj : Function.Injective idx := fun j₁ j₂ heq ↦ by
        by_contra hne
        have ha_eq : a₂ j₁ = a₂ j₂ := by rw [← hidx_eq j₁, ← hidx_eq j₂, heq]
        have hmem : a₂ j₁ ∈ (P₂ j₂).support := by rw [ha_eq]; exact (P₂ j₂).start_mem_support
        exact List.disjoint_left.mp (hdisj₂ hne) (P₂ j₁).start_mem_support hmem
      let Q : ∀ j : Fin (mvsCard G.simpleGraph G.A G.B),
          L.simpleGraph.Walk (a₁ (idx j)) (b₂ j) := fun j ↦
        ((hidx_eq j ▸ P₁ (idx j)).map ⟨id, fun h ↦ hL₂_le h⟩).append
          ((P₂ j).map ⟨id, fun h ↦ hG_le h⟩)
      have hQ_disj : Pairwise fun j₁ j₂ ↦ (Q j₁).support.Disjoint (Q j₂).support := by
        intro j₁ j₂ hne
        refine List.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        have hsupp : ∀ j, ∀ y ∈ (Q j).support,
            y ∈ (P₁ (idx j)).support ∨ y ∈ (P₂ j).support := fun j y hy ↦ by
          dsimp only [Q] at hy
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hy
          rcases hy with h1 | h2
          · rw [SimpleGraph.Walk.support_map, List.mem_map] at h1
            obtain ⟨z, hz, rfl⟩ := h1
            exact Or.inl (by rwa [walk_eqRec_support_right] at hz)
          · have h2' := List.mem_of_mem_tail h2
            rw [SimpleGraph.Walk.support_map, List.mem_map] at h2'
            obtain ⟨z, hz, rfl⟩ := h2'
            exact Or.inr hz
        have hcross : ∀ j₁ j₂, j₁ ≠ j₂ →
            x ∈ (P₁ (idx j₁)).support → x ∈ (P₂ j₂).support → False := fun j₁ j₂ hne h1 h2 ↦ by
          have hxB : x ∈ L₂.B := hcomp.2 ▸ Finset.mem_inter.mpr
            ⟨walk_mem_V L₂ (L₂.hA (ha₁ (idx j₁))) (P₁ (idx j₁)) x h1,
             walk_mem_V G (G.hA (ha₂ j₂)) (P₂ j₂) x h2⟩
          obtain ⟨i₀, hi₀⟩ := hb₁_surj x hxB
          have h1eq : i₀ = idx j₁ := by
            by_contra hc; exact List.disjoint_left.mp (hdisj₁ hc) (hi₀ ▸ (P₁ i₀).end_mem_support) h1
          have hx_eq : x = a₂ j₁ := by rw [← hidx_eq j₁, ← h1eq, hi₀]
          exact List.disjoint_left.mp (hdisj₂ hne) (hx_eq ▸ (P₂ j₁).start_mem_support) h2
        rcases hsupp j₁ x hx₁ with h1 | h1 <;> rcases hsupp j₂ x hx₂ with h2 | h2
        · exact List.disjoint_left.mp (hdisj₁ (hidx_inj.ne hne)) h1 h2
        · exact hcross j₁ j₂ hne h1 h2
        · exact hcross j₂ j₁ hne.symm h2 h1
        · exact List.disjoint_left.mp (hdisj₂ hne) h1 h2
      have hle := SimpleGraph.card_le_card_of_forall_exists_mem_support
        (fun j ↦ ha₁ (idx j)) hb₂ hQ_disj hSsep
      simpa [hScard, hmvsG] using hle
  refine ⟨comp_isProper_of_properlyComposable hL₂.1 hG.1 hcomp hL₂.2.2.1, ?_, ?_, ?_⟩
  · -- Unique MVS is `G.B`
    intro S hSV
    change IsMinVertexSep L.simpleGraph L₂.A G.B S ↔ S = G.B
    constructor
    · intro ⟨hSsep, hScard⟩
      change mvsCard L.simpleGraph L₂.A G.B = G.B.card at hmvsL
      rw [hmvsL] at hScard
      let W := L₂.B ∩ reachableAvoiding L₂.simpleGraph L₂.A (S ∩ L₂.V)
      let Z := L₂.B \ W
      have hW_disj_Z : Disjoint W Z := Finset.disjoint_sdiff
      have hWZ : W ∪ Z = L₂.B := Finset.union_sdiff_of_subset Finset.inter_subset_left
      have hSL₂_sep : IsVertexSep L₂.simpleGraph L₂.A L₂.B ((S ∩ L₂.V) ∪ W) := by
        intro a ha b hb w
        by_cases hhit : ∃ x ∈ w.support, x ∈ S ∩ L₂.V
        · obtain ⟨x, hx, hxS⟩ := hhit
          exact ⟨x, hx, Finset.mem_union_left _ hxS⟩
        · push Not at hhit
          exact ⟨b, w.end_mem_support,
            Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb,
              mem_reachableAvoiding.mpr ⟨a, ha, w, hhit⟩⟩)⟩
      have hSL₂_disj_W : Disjoint (S ∩ L₂.V) W := by
        rw [Finset.disjoint_left]
        intro x hxS hxW
        exact notMem_of_mem_reachableAvoiding (Finset.mem_inter.mp hxW).2 hxS
      have hSL₂_card : L₂.B.card ≤ (S ∩ L₂.V).card + W.card := by
        have h1 := mvsCard_le_card hSL₂_sep
        rw [hmvsL₂, Finset.card_union_of_disjoint hSL₂_disj_W] at h1
        exact h1
      have hWZ_card : W.card + Z.card = L₂.B.card := by
        rw [← Finset.card_union_of_disjoint hW_disj_Z, hWZ]
      have hZ_le_SL₂ : Z.card ≤ (S ∩ L₂.V).card := by omega
      -- `S' = (S ∩ (G.V \ L₂.B)) ∪ Z` separates `G.A = L₂.B` from `G.B` in `G`
      let S' := (S ∩ (G.V \ L₂.B)) ∪ Z
      have hS'_sub : S' ⊆ G.V :=
        Finset.union_subset (Finset.inter_subset_right.trans Finset.sdiff_subset)
          (Finset.sdiff_subset.trans (hcomp.1.symm ▸ G.hA))
      have hS'_sep : IsVertexSep G.simpleGraph G.A G.B S' := by
        intro u hu b hb w
        have huB : u ∈ L₂.B := hcomp.1 ▸ hu
        by_cases huZ : u ∈ Z
        · exact ⟨u, w.start_mem_support, Finset.mem_union_right _ huZ⟩
        · have huW : u ∈ W := by
            by_contra hnotW
            exact huZ (Finset.mem_sdiff.mpr ⟨huB, hnotW⟩)
          obtain ⟨a, haA, p₁, hp₁⟩ := mem_reachableAvoiding.mp (Finset.mem_inter.mp huW).2
          let wFull := (p₁.map ⟨id, fun h ↦ hL₂_le h⟩).append (w.map ⟨id, fun h ↦ hG_le h⟩)
          obtain ⟨x, hx, hxS⟩ := hSsep a haA b hb wFull
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
          rcases hx with hx1 | hx2
          · rw [SimpleGraph.Walk.support_map, List.mem_map] at hx1
            obtain ⟨y, hy, rfl⟩ := hx1
            have hyV : y ∈ L₂.V := walk_mem_V L₂ (L₂.hA haA) p₁ y hy
            exact (hp₁ y hy (Finset.mem_inter.mpr ⟨hxS, hyV⟩)).elim
          · have hx2' := List.mem_of_mem_tail hx2
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hx2'
            obtain ⟨y, hy, rfl⟩ := hx2'
            have hyG : y ∈ G.V := walk_mem_V G (G.hA hu) w y hy
            by_cases hyB : y ∈ L₂.B
            · have hynotW : y ∉ W := fun hyW ↦
                notMem_of_mem_reachableAvoiding (Finset.mem_inter.mp hyW).2
                  (Finset.mem_inter.mpr ⟨hxS, L₂.hB hyB⟩)
              exact ⟨y, hy, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyB, hynotW⟩)⟩
            · exact ⟨y, hy,
                Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxS, Finset.mem_sdiff.mpr ⟨hyG,
                  hyB⟩⟩)⟩
      have hS_split : (S ∩ (G.V \ L₂.B)).card + (S ∩ L₂.V).card = S.card := by
        have hdisj : Disjoint (S ∩ (G.V \ L₂.B)) (S ∩ L₂.V) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          have hxG : x ∈ G.V := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).1
          have hxnotB : x ∉ L₂.B := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
          have hxL₂ : x ∈ L₂.V := (Finset.mem_inter.mp h2).2
          exact hxnotB (hcomp.2 ▸ Finset.mem_inter.mpr ⟨hxL₂, hxG⟩)
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨hxS, _⟩ | ⟨hxS, _⟩) <;> exact hxS
        · intro hxS
          have hxV : x ∈ L₂.V ∪ G.V := hSV hxS
          by_cases hxL₂ : x ∈ L₂.V
          · exact Or.inr ⟨hxS, hxL₂⟩
          · rcases Finset.mem_union.mp hxV with h | hxG
            · exact (hxL₂ h).elim
            · exact Or.inl ⟨hxS, hxG, fun hxB ↦ hxL₂ (L₂.hB hxB)⟩
      have hS'_union : S'.card ≤ (S ∩ (G.V \ L₂.B)).card + Z.card := Finset.card_union_le _ _
      have hS'_card_le : S'.card ≤ S.card := by
        calc S'.card ≤ (S ∩ (G.V \ L₂.B)).card + Z.card := hS'_union
          _ ≤ (S ∩ (G.V \ L₂.B)).card + (S ∩ L₂.V).card := Nat.add_le_add_left hZ_le_SL₂ _
          _ = S.card := hS_split
      have hS'_mvs_ge : G.B.card ≤ S'.card := hmvsG ▸ mvsCard_le_card hS'_sep
      have hS'_card : S'.card = G.B.card := le_antisymm (hS'_card_le.trans_eq hScard) hS'_mvs_ge
      have hS'_eq : S' = G.B := (hG.2.1 S' hS'_sub).mp ⟨hS'_sep, hS'_card.trans hmvsG.symm⟩
      have hSL₂_eq_card : ((S ∩ L₂.V) ∪ W).card = L₂.B.card := by
        rw [Finset.card_union_of_disjoint hSL₂_disj_W]; omega
      have hSL₂W_eq : (S ∩ L₂.V) ∪ W = L₂.B :=
        (hL₂.2.1 ((S ∩ L₂.V) ∪ W)
          (Finset.union_subset Finset.inter_subset_right (Finset.inter_subset_left.trans L₂.hB))).mp
          ⟨hSL₂_sep, hSL₂_eq_card.trans hmvsL₂.symm⟩
      have hSL₂_eq_Z : S ∩ L₂.V = Z := by
        ext x
        simp only [Z, Finset.mem_sdiff]
        constructor
        · intro hx
          refine ⟨hSL₂W_eq ▸ Finset.mem_union_left _ hx, fun hxW ↦
            Finset.disjoint_left.mp hSL₂_disj_W hx hxW⟩
        · intro ⟨hxB, hnotW⟩
          rw [← hSL₂W_eq] at hxB
          exact (Finset.mem_union.mp hxB).resolve_right hnotW
      have hS_eq_S' : S = S' := by
        ext x
        simp only [S', Finset.mem_union, ← hSL₂_eq_Z, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · intro hxS
          by_cases hxL₂ : x ∈ L₂.V
          · exact Or.inr ⟨hxS, hxL₂⟩
          · have hxG : x ∈ G.V := (Finset.mem_union.mp (hSV hxS)).resolve_left hxL₂
            exact Or.inl ⟨hxS, hxG, fun hxB ↦ hxL₂ (L₂.hB hxB)⟩
        · rintro (⟨hxS, _⟩ | ⟨hxS, _⟩) <;> exact hxS
      exact hS_eq_S'.trans hS'_eq
    · rintro rfl
      exact ⟨isVertexSep_right _ _ _, hmvsL.symm⟩
  · -- No edges inside `G.B`
    intro e he hall
    simp only [L, Ribbon.comp_E, Ribbon.comp_B,
      Multiset.mem_add] at he hall
    rcases he with heL₂ | heG
    · refine hL₂.2.2.1 e heL₂ fun x hx ↦ ?_
      exact hcomp.2 ▸ Finset.mem_inter.mpr ⟨L₂.hE e heL₂ x hx, G.hB (hall x hx)⟩
    · exact hG.2.2.1 e heG hall
  · -- Every `x ∈ L.V \ L.B` reaches `L.A` avoiding `L.B`
    intro x hxV hxnotB
    change x ∈ L₂.V ∪ G.V at hxV
    change x ∉ G.B at hxnotB
    change x ∈ reachableAvoiding L.simpleGraph L₂.A G.B
    by_cases hxL₂ : x ∈ L₂.V \ L₂.B
    · obtain ⟨hxL₂V, hxnotB₂⟩ := Finset.mem_sdiff.mp hxL₂
      obtain ⟨a, haA, w, hw_noB₂⟩ := mem_reachableAvoiding.mp (hL₂.2.2.2 x hxL₂V hxnotB₂)
      refine mem_reachableAvoiding.mpr ⟨a, haA, w.map ⟨id, fun h ↦ hL₂_le h⟩, fun y hy hyGB ↦ ?_⟩
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have hzL₂V : z ∈ L₂.V := walk_mem_V L₂ (L₂.hA haA) w z hz
      exact hw_noB₂ z hz (hcomp.2 ▸ Finset.mem_inter.mpr ⟨hzL₂V, G.hB hyGB⟩)
    · have hxG : x ∈ G.V := by
        rcases Finset.mem_union.mp hxV with h | h
        · have hxB₂ : x ∈ L₂.B := by
            by_contra hnot; exact hxL₂ (Finset.mem_sdiff.mpr ⟨h, hnot⟩)
          exact G.hA (hcomp.1 ▸ hxB₂)
        · exact h
      obtain ⟨u, huGA, wG, hwG_noB⟩ := mem_reachableAvoiding.mp (hG.2.2.2 x hxG hxnotB)
      have hunotGB : u ∉ G.B := hwG_noB u wG.start_mem_support
      obtain ⟨a, haA, wL, hwL_only⟩ := hL₂_path_to u (hcomp.1 ▸ huGA)
      refine mem_reachableAvoiding.mpr ⟨a, haA,
        (wL.map ⟨id, fun h ↦ hL₂_le h⟩).append (wG.map ⟨id, fun h ↦ hG_le h⟩), fun y hy hyGB ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hy
      rcases hy with hy1 | hy2
      · rw [SimpleGraph.Walk.support_map, List.mem_map] at hy1
        obtain ⟨z, hz, rfl⟩ := hy1
        have hzL₂V : z ∈ L₂.V := walk_mem_V L₂ (L₂.hA haA) wL z hz
        have hzB₂ : z ∈ L₂.B := hcomp.2 ▸ Finset.mem_inter.mpr ⟨hzL₂V, G.hB hyGB⟩
        exact hunotGB (hwL_only z hz hzB₂ ▸ hyGB)
      · have hy2' := List.mem_of_mem_tail hy2
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hy2'
        obtain ⟨z, hz, rfl⟩ := hy2'
        exact hwG_noB z hz hyGB

/-- **Lemma (`lem:factoring-ignores-indicators`, `appendix-decomposition.tex:144-151`)**:
the leftmost MVS `lmvs L.simpleGraph L.A (L.B ∪ (I ∩ L.V))` (and hence the vertex partition of
`L.splitLeft I` and `L.splitRight I`) depends only on `L.V, L.A, L.B, I` and the mid-edges of `L`
— it is completely oblivious to edges wholly inside `L.A`, wholly inside `L.B`, or incident to
`L.A ∩ L.B`. -/
theorem factoring_ignores_indicators {n : ℕ} {L₁ L₂ : Ribbon n}
    (hV : L₁.V = L₂.V) (hA : L₁.A = L₂.A) (hB : L₁.B = L₂.B)
    (hmid : ∀ e : NonDiagEdge n,
      (¬ ∀ x ∈ e.1, x ∈ L₁.A) → (¬ ∀ x ∈ e.1, x ∈ L₁.B) → (∀ x ∈ e.1, x ∉ L₁.A ∩ L₁.B) →
      (e ∈ L₁.E ↔ e ∈ L₂.E))
    (I : Finset (Fin n)) :
    (L₁.augRight I).lmvs = (L₂.augRight I).lmvs ∧
    (L₁.splitLeft I).V = (L₂.splitLeft I).V ∧
    (L₁.splitRight I).V = (L₂.splitRight I).V := by
  classical
  let Target := L₁.B ∪ (I ∩ L₁.V)
  have hTarget_eq : L₂.B ∪ (I ∩ L₂.V) = Target := by rw [← hB, ← hV]
  -- Show any walk in `L₁` from `L₁.A` to `Target` avoiding `S` trims to a mid-edge walk in `L₂`!
  have hsep_imp : ∀ {R₁ R₂ : Ribbon n},
      R₁.V = R₂.V → R₁.A = R₂.A → R₁.B = R₂.B →
      (∀ e : NonDiagEdge n,
        (¬ ∀ x ∈ e.1, x ∈ R₁.A) → (¬ ∀ x ∈ e.1, x ∈ R₁.B) → (∀ x ∈ e.1, x ∉ R₁.A ∩ R₁.B) →
        (e ∈ R₁.E → e ∈ R₂.E)) →
      ∀ (T S : Finset (Fin n)), R₁.B ⊆ T →
        IsVertexSep R₂.simpleGraph R₁.A T S → IsVertexSep R₁.simpleGraph R₁.A T S := by
    intro R₁ R₂ _ _ _ hmid_dir T S hBT hS₂ a ha b hb w
    by_contra hnoS
    push Not at hnoS
    -- Take last visit to `R₁.A`, then work on `q₁.toPath`!
    obtain ⟨a', ha'A, q₁, hq₁sub, hq₁tail⟩ :=
      walk_last_hit_tail w ⟨a, w.start_mem_support, ha⟩
    let hq₁p := q₁.toPath
    have hq₁p_noS : ∀ x ∈ hq₁p.1.support, x ∉ S := fun x hx ↦
      hnoS x (hq₁sub x (SimpleGraph.Walk.support_toPath_subset_support q₁ hx))
    have hq₁p_tail : ∀ x ∈ hq₁p.1.support.tail, x ∉ R₁.A := fun x hx ↦ by
      have hne : x ≠ a' := by
        have hnd := hq₁p.2.support_nodup
        cases hsupp : hq₁p.1.support with
        | nil => exact (SimpleGraph.Walk.support_ne_nil _ hsupp).elim
        | cons u rest =>
          have hu : u = a' := by
            have := SimpleGraph.Walk.head_support hq₁p.1
            simpa [hsupp] using this
          rw [hsupp] at hnd hx
          exact fun heq ↦ (List.nodup_cons.mp hnd).1 (hu ▸ heq ▸ hx)
      have hx_in : x ∈ q₁.support := SimpleGraph.Walk.support_toPath_subset_support q₁
        (List.mem_of_mem_tail hx)
      cases q₁ with
      | nil => exact (hne (by simpa using hx_in)).elim
      | cons _ p =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx_in
        exact hq₁tail x (by simpa using hx_in.resolve_left hne)
    obtain ⟨b₂, hb₂T, q₃, _q₃rest, hq₃noT, hq₃sub, _⟩ :=
      walk_first_hit hq₁p.1 ⟨b, hq₁p.1.end_mem_support, hb⟩
    let q₃p := q₃.toPath
    have hq₃p_noS : ∀ x ∈ q₃p.1.support, x ∉ S := fun x hx ↦
      hq₁p_noS x (hq₃sub x (SimpleGraph.Walk.support_toPath_subset_support q₃ hx))
    have hlift_p : ∀ {r t : Fin n} (p' : R₁.simpleGraph.Walk r t), p'.IsPath →
        (∀ x ∈ p'.support, x ≠ r → x ∉ R₁.A) →
        (∀ x ∈ p'.support, x ≠ t → x ∉ T) →
        ∃ q' : R₂.simpleGraph.Walk r t, q'.support = p'.support := by
      intro r t p'
      induction p' with
      | nil => intro _ _ _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons x y c hxy tail iht =>
        intro hp hnoA hnoT
        have hxnot_tail : x ∉ tail.support := (List.nodup_cons.mp hp.support_nodup).1
        have hxc : x ≠ c := fun heq ↦ hxnot_tail (heq ▸ tail.end_mem_support)
        have hxy_ne : y ≠ x := hxy.ne.symm
        have hxnotT : x ∉ T := hnoT x (SimpleGraph.Walk.start_mem_support _) hxc
        have hynotA : y ∉ R₁.A := hnoA y (by simp [SimpleGraph.Walk.support_cons]) hxy_ne
        have hxnotB : x ∉ R₁.B := fun hxB ↦ hxnotT (hBT hxB)
        obtain ⟨hne, hmem⟩ := simpleGraph_adj.mp hxy
        have hmem₂ : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ R₂.E := by
          refine hmid_dir _ ?_ ?_ ?_ hmem
          · intro hall; exact hynotA (hall y (Sym2.mem_mk_right x y))
          · intro hall; exact hxnotB (hall x (Sym2.mem_mk_left x y))
          · intro z hz
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact fun h ↦ hxnotB (Finset.mem_inter.mp h).2
            · exact fun h ↦ hynotA (Finset.mem_inter.mp h).1
        obtain ⟨q', hq'⟩ := iht hp.of_cons
          (fun z hz _ ↦ hnoA z (List.mem_cons_of_mem x hz) (fun hzx ↦ hxnot_tail (hzx ▸ hz)))
          (fun z hz hzc ↦ hnoT z (List.mem_cons_of_mem x hz) hzc)
        exact ⟨SimpleGraph.Walk.cons (simpleGraph_adj.mpr ⟨hne, hmem₂⟩) q', by simp [hq']⟩
    obtain ⟨r, hr⟩ := hlift_p q₃p.1 q₃p.2
      (fun x hx hxa ↦ by
        have hx1 : x ∈ hq₁p.1.support :=
          hq₃sub x (SimpleGraph.Walk.support_toPath_subset_support q₃ hx)
        cases hsupp : hq₁p.1.support with
        | nil => exact (SimpleGraph.Walk.support_ne_nil _ hsupp).elim
        | cons u rest =>
          have hu : u = a' := by
            have := SimpleGraph.Walk.head_support hq₁p.1
            simpa [hsupp] using this
          rw [hsupp, List.mem_cons] at hx1
          exact hq₁p_tail x (by rw [hsupp]; exact hx1.resolve_left (hu ▸ hxa)))
      (fun x hx hxb ↦ hq₃noT x (SimpleGraph.Walk.support_toPath_subset_support q₃ hx) hxb)
    obtain ⟨x, hx, hxS⟩ := hS₂ a' ha'A b₂ hb₂T r
    exact hq₃p_noS x (hr ▸ hx) hxS
  -- Deduce `IsVertexSep` equivalence for ANY `T ⊇ L₁.B` and ANY `S`!
  have hsep_iff : ∀ T S : Finset (Fin n), L₁.B ⊆ T →
      (IsVertexSep L₁.simpleGraph L₁.A T S ↔ IsVertexSep L₂.simpleGraph L₁.A T S) := by
    intro T S hBT
    constructor
    · intro h1
      rw [hA] at h1 ⊢
      exact hsep_imp hV.symm hA.symm hB.symm
        (fun e he1 he2 he3 he ↦ (hmid e (hA ▸ he1) (hB ▸ he2) (hA ▸ hB ▸ he3)).mpr he)
        T S (hB ▸ hBT) h1
    · exact hsep_imp hV hA hB (fun e he1 he2 he3 he ↦ (hmid e he1 he2 he3).mp he) T S hBT
  have hmvs_eq : mvsCard L₁.simpleGraph L₁.A Target = mvsCard L₂.simpleGraph L₁.A Target := by
    apply le_antisymm
    · obtain ⟨S, hSsep, hScard⟩ := exists_mvs L₂.simpleGraph L₁.A Target
      exact (mvsCard_le_card ((hsep_iff Target S Finset.subset_union_left).mpr hSsep)).trans_eq
        hScard
    · obtain ⟨S, hSsep, hScard⟩ := exists_mvs L₁.simpleGraph L₁.A Target
      exact (mvsCard_le_card ((hsep_iff Target S Finset.subset_union_left).mp hSsep)).trans_eq
        hScard
  have hMVS_iff : ∀ S : Finset (Fin n),
      IsMinVertexSep L₁.simpleGraph L₁.A Target S ↔ IsMinVertexSep L₂.simpleGraph L₁.A Target S :=
    fun S ↦ by simp only [isMinVertexSep_iff, hsep_iff Target S Finset.subset_union_left, hmvs_eq]
  have hsep_mvs_iff : ∀ {S₀ S : Finset (Fin n)},
      IsVertexSep L₁.simpleGraph L₁.A Target S₀ →
      (IsVertexSep L₁.simpleGraph L₁.A S S₀ ↔ IsVertexSep L₂.simpleGraph L₁.A S S₀) := by
    intro S₀ S hS₀_sep
    have hAB_S₀ : L₁.A ∩ L₁.B ⊆ S₀ :=
      (Finset.inter_subset_inter Subset.rfl Finset.subset_union_left).trans
        (inter_subset_of_isVertexSep hS₀_sep)
    have hS₀_sep₂ : IsVertexSep L₂.simpleGraph L₁.A Target S₀ :=
      (hsep_iff Target S₀ Finset.subset_union_left).mp hS₀_sep
    have hdir : ∀ {R₁ R₂ : Ribbon n},
        R₁.A = R₂.A → R₁.B = R₂.B →
        (∀ e : NonDiagEdge n,
          (¬ ∀ x ∈ e.1, x ∈ R₁.A) → (¬ ∀ x ∈ e.1, x ∈ R₁.B) → (∀ x ∈ e.1, x ∉ R₁.A ∩ R₁.B) →
          (e ∈ R₁.E → e ∈ R₂.E)) →
        IsVertexSep R₁.simpleGraph R₁.A Target S₀ →
        R₁.B ⊆ Target →
        IsVertexSep R₂.simpleGraph R₁.A S S₀ → IsVertexSep R₁.simpleGraph R₁.A S S₀ := by
      intro R₁ R₂ _ _ hmid_d hS₀R₁ hBT hS₂ a ha b hb w
      by_contra hnoS₀
      push Not at hnoS₀
      obtain ⟨a', ha'A, q₁, hq₁sub, hq₁tail⟩ :=
        walk_last_hit_tail w ⟨a, w.start_mem_support, ha⟩
      let q₁p := q₁.toPath
      have hq₁p_noS₀ : ∀ x ∈ q₁p.1.support, x ∉ S₀ := fun x hx ↦
        hnoS₀ x (hq₁sub x (SimpleGraph.Walk.support_toPath_subset_support q₁ hx))
      -- Every vertex of `q₁p` is NOT in `R₁.B` (otherwise `a' → x` avoids `S₀`, contradicting
      -- `hS₀R₁`!)
      have hq₁p_noB : ∀ x ∈ q₁p.1.support, x ∉ R₁.B := fun x hx hxB ↦ by
        obtain ⟨y, hy, hyS₀⟩ := hS₀R₁ a' ha'A x (hBT hxB) (q₁p.1.takeUntil x hx)
        exact hq₁p_noS₀ y (SimpleGraph.Walk.support_takeUntil_subset_support _ hx hy) hyS₀
      have hlift : ∀ {r t : Fin n} (p' : R₁.simpleGraph.Walk r t), p'.IsPath →
          (∀ x ∈ p'.support, x ≠ r → x ∉ R₁.A) →
          (∀ x ∈ p'.support, x ∉ R₁.B) →
          ∃ q' : R₂.simpleGraph.Walk r t, q'.support = p'.support := by
        intro r t p'
        induction p' with
        | nil => intro _ _ _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
        | @cons x y c hxy tail iht =>
          intro hp hnoA hnoB
          have hxnot_tail : x ∉ tail.support := (List.nodup_cons.mp hp.support_nodup).1
          have hynotA : y ∉ R₁.A := hnoA y (by simp [SimpleGraph.Walk.support_cons]) hxy.ne.symm
          have hxnotB : x ∉ R₁.B := hnoB x (SimpleGraph.Walk.start_mem_support _)
          have hynotB : y ∉ R₁.B := hnoB y (by simp [SimpleGraph.Walk.support_cons])
          obtain ⟨hne, hmem⟩ := simpleGraph_adj.mp hxy
          have hmem₂ : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ R₂.E := by
            refine hmid_d _ ?_ ?_ ?_ hmem
            · intro hall; exact hynotA (hall y (Sym2.mem_mk_right x y))
            · intro hall; exact hxnotB (hall x (Sym2.mem_mk_left x y))
            · intro z hz
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact fun h ↦ hxnotB (Finset.mem_inter.mp h).2
              · exact fun h ↦ hynotB (Finset.mem_inter.mp h).2
          obtain ⟨q', hq'⟩ := iht hp.of_cons
            (fun z hz _ ↦ hnoA z (List.mem_cons_of_mem x hz) (fun hzx ↦ hxnot_tail (hzx ▸ hz)))
            (fun z hz ↦ hnoB z (List.mem_cons_of_mem x hz))
          exact ⟨SimpleGraph.Walk.cons (simpleGraph_adj.mpr ⟨hne, hmem₂⟩) q', by simp [hq']⟩
      obtain ⟨r, hr⟩ := hlift q₁p.1 q₁p.2
        (fun x hx hxa ↦ by
          have hx1 : x ∈ q₁.support := SimpleGraph.Walk.support_toPath_subset_support q₁ hx
          cases q₁ with
          | nil => exact (hxa (by simpa using hx1)).elim
          | cons _ p =>
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx1
            exact hq₁tail x (by simpa using hx1.resolve_left hxa))
        hq₁p_noB
      obtain ⟨x, hx, hxS₀⟩ := hS₂ a' ha'A b hb r
      exact hq₁p_noS₀ x (hr ▸ hx) hxS₀
    constructor
    · intro h1
      rw [hA] at h1 ⊢
      exact hdir hA.symm hB.symm
        (fun e he1 he2 he3 he ↦ (hmid e (hA ▸ he1) (hB ▸ he2) (hA ▸ hB ▸ he3)).mpr he)
        (hA ▸ hS₀_sep₂) (hB ▸ Finset.subset_union_left) h1
    · exact hdir hA hB (fun e he1 he2 he3 he ↦ (hmid e he1 he2 he3).mp he)
        hS₀_sep Finset.subset_union_left
  have hlmvs_eq : (L₁.augRight I).lmvs = (L₂.augRight I).lmvs := by
    have hL₁_lmvs : IsLeftmostMVS L₁.simpleGraph L₁.A Target (L₁.augRight I).lmvs := by
      simpa [Target, augRight_lmvs] using isLeftmostMVS_lmvs L₁.simpleGraph L₁.A Target
    have hL₂_lmvs : IsLeftmostMVS L₂.simpleGraph L₁.A Target (L₂.augRight I).lmvs := by
      have := isLeftmostMVS_lmvs L₂.simpleGraph L₂.A (L₂.B ∪ (I ∩ L₂.V))
      rw [← augRight_lmvs] at this
      rwa [← hA, hTarget_eq] at this
    have h1_in_2 : IsLeftmostMVS L₂.simpleGraph L₁.A Target (L₁.augRight I).lmvs := by
      refine ⟨(hMVS_iff _).mp hL₁_lmvs.1, fun S hS ↦ ?_⟩
      exact (hsep_mvs_iff hL₁_lmvs.1.1).mp (hL₁_lmvs.2 S ((hMVS_iff S).mpr hS))
    exact eq_of_isLeftmostMVS h1_in_2 hL₂_lmvs
  -- Also `reachableAvoiding` from `L₁.A` avoiding `B'` is identical!
  have hRL_eq : reachableAvoiding L₁.simpleGraph L₁.A (L₁.augRight I).lmvs =
      reachableAvoiding L₂.simpleGraph L₂.A (L₂.augRight I).lmvs := by
    rw [← hA, ← hlmvs_eq]
    set B' := (L₁.augRight I).lmvs
    have hB'_sep : IsVertexSep L₁.simpleGraph L₁.A Target B' := by
      simpa [B', Target, augRight_lmvs] using (isLeftmostMVS_lmvs L₁.simpleGraph L₁.A Target).1.1
    ext x
    simp only [mem_reachableAvoiding]
    have hiff := hsep_mvs_iff (S := {x}) hB'_sep
    constructor
    · intro ⟨a, ha, w, hw⟩
      by_contra hnot
      have hsep₂ : IsVertexSep L₂.simpleGraph L₁.A {x} B' := fun u hu v hv p ↦ by
        by_contra hno
        push Not at hno
        exact hnot ⟨u, hu, (Finset.mem_singleton.mp hv) ▸ p,
          fun y hy ↦ hno y (by rwa [walk_eqRec_support_right] at hy)⟩
      obtain ⟨y, hy, hyB'⟩ := (hiff.mpr hsep₂) a ha x (Finset.mem_singleton_self x) w
      exact hw y hy hyB'
    · intro ⟨a, ha, w, hw⟩
      by_contra hnot
      have hsep₁ : IsVertexSep L₁.simpleGraph L₁.A {x} B' := fun u hu v hv p ↦ by
        by_contra hno
        push Not at hno
        exact hnot ⟨u, hu, (Finset.mem_singleton.mp hv) ▸ p,
          fun y hy ↦ hno y (by rwa [walk_eqRec_support_right] at hy)⟩
      obtain ⟨y, hy, hyB'⟩ := (hiff.mp hsep₁) a ha x (Finset.mem_singleton_self x) w
      exact hw y hy hyB'
  refine ⟨hlmvs_eq, ?_, ?_⟩
  · rw [splitLeft_V, splitLeft_V, hRL_eq, hlmvs_eq]
  · rw [splitRight_V, splitRight_V, hV, hRL_eq, hlmvs_eq]

/-- **Uniqueness of intersection splitting (`appendix-decomposition.tex:154-158`)**:
if `L = L₂ ∘ G` properly with `L₂.IsLeft`, `G.IsLeft`, `IsMinVertexSep G.simpleGraph G.A (G.B ∪ I)`
at `G.A`, and `Disjoint (L₂.V \ L₂.B) I`, then `L₂ = L.splitLeft I` and `G = L.splitRight I`. -/
theorem splitByIntersect_unique {n : ℕ} {L L₂ G : Ribbon n} {I : Finset (Fin n)}
    (hL₂ : L₂.IsLeft) (_hG : G.IsLeft) (hcomp : L₂.ProperlyComposable G)
    (heq : L₂.comp G hcomp.1 = L)
    (hGmvs : IsMinVertexSep G.simpleGraph G.A (G.B ∪ I) G.A)
    (hdisjI : Disjoint (L₂.V \ L₂.B) I) :
    L₂ = L.splitLeft I ∧ G = L.splitRight I := by
  classical
  subst heq
  set L := L₂.comp G hcomp.1
  set Target := L.B ∪ (I ∩ L.V)
  have hL₂_le : ∀ {x y : Fin n}, L₂.simpleGraph.Adj x y → L.simpleGraph.Adj x y := fun h ↦ by
    rw [simpleGraph_adj] at h ⊢
    exact ⟨h.1, Multiset.mem_add.mpr (Or.inl h.2)⟩
  have hG_le : ∀ {x y : Fin n}, G.simpleGraph.Adj x y → L.simpleGraph.Adj x y := fun h ↦ by
    rw [simpleGraph_adj] at h ⊢
    exact ⟨h.1, Multiset.mem_add.mpr (Or.inr h.2)⟩
  have hTarget_G : Target ⊆ G.V := by
    intro x hx
    rcases Finset.mem_union.mp hx with hB | hIL
    · exact G.hB hB
    · obtain ⟨hxI, hxV⟩ := Finset.mem_inter.mp hIL
      rcases Finset.mem_union.mp hxV with hxL₂ | hxG
      · by_cases hxB : x ∈ L₂.B
        · exact G.hA (hcomp.1 ▸ hxB)
        · exact (Finset.disjoint_left.mp hdisjI (Finset.mem_sdiff.mpr ⟨hxL₂, hxB⟩) hxI).elim
      · exact hxG
  have hsep_B : IsVertexSep L.simpleGraph L.A Target L₂.B := fun a ha b hb w ↦
    walk_cross_proper_comp hcomp w (L₂.hA ha) (hTarget_G hb)
  -- Build `k = L₂.B.card` vertex-disjoint concatenated paths from `L.A` to `Target`!
  set k := L₂.B.card
  have hmvsL₂ : mvsCard L₂.simpleGraph L₂.A L₂.B = k := ((hL₂.2.1 L₂.B L₂.hB).mpr rfl).2.symm
  have hmvsG : mvsCard G.simpleGraph G.A (G.B ∪ I) = k := by
    rw [← hGmvs.2, ← hcomp.1]
  obtain ⟨a₁, b₁, P₁, ha₁, hb₁, _, _, hdisj₁⟩ := mvsCard_eq_menger L₂.simpleGraph L₂.A L₂.B
  obtain ⟨a₂, b₂, P₂, ha₂, hb₂, _, _, hdisj₂⟩ := mvsCard_eq_menger G.simpleGraph G.A (G.B ∪ I)
  have hb₁_inj : Function.Injective b₁ := fun i j hij ↦ by
    by_contra hne
    have hmem : b₁ i ∈ (P₁ j).support := by rw [hij]; exact (P₁ j).end_mem_support
    exact List.disjoint_left.mp (hdisj₁ hne) (P₁ i).end_mem_support hmem
  have hb₁_surj : ∀ u ∈ L₂.B, ∃ i, b₁ i = u := by
    have himg : Finset.univ.image b₁ = L₂.B :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hb₁ i)
        (by rw [Finset.card_image_of_injective _ hb₁_inj, Finset.card_univ, Fintype.card_fin,
            hmvsL₂])
    intro u hu; rw [← himg] at hu; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu; exact ⟨i, hi⟩
  have ha₂_inj : Function.Injective a₂ := fun i j hij ↦ by
    by_contra hne
    have hmem : a₂ i ∈ (P₂ j).support := by rw [hij]; exact (P₂ j).start_mem_support
    exact List.disjoint_left.mp (hdisj₂ hne) (P₂ i).start_mem_support hmem
  have ha₂_surj : ∀ u ∈ L₂.B, ∃ j, a₂ j = u := by
    have himg : Finset.univ.image a₂ = L₂.B :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hcomp.1 ▸ ha₂ j)
        (by rw [Finset.card_image_of_injective _ ha₂_inj, Finset.card_univ, Fintype.card_fin,
            hmvsG])
    intro u hu; rw [← himg] at hu; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu; exact ⟨j, hj⟩
  let eFin := finCongr hmvsL₂
  let idx₁ : Fin k → Fin (mvsCard L₂.simpleGraph L₂.A L₂.B) := eFin.symm
  let idx₂ : Fin k → Fin (mvsCard G.simpleGraph G.A (G.B ∪ I)) :=
    fun i ↦ Classical.choose (ha₂_surj (b₁ (idx₁ i)) (hb₁ (idx₁ i)))
  have hmatch : ∀ i : Fin k, a₂ (idx₂ i) = b₁ (idx₁ i) := fun i ↦
    Classical.choose_spec (ha₂_surj (b₁ (idx₁ i)) (hb₁ (idx₁ i)))
  have hidx₂_inj : Function.Injective idx₂ := fun i j heq ↦ by
    have h1 : b₁ (idx₁ i) = b₁ (idx₁ j) := by rw [← hmatch i, ← hmatch j, heq]
    exact eFin.symm.injective (hb₁_inj h1)
  have hb₂_target : ∀ i : Fin k, b₂ (idx₂ i) ∈ Target := fun i ↦ by
    have hmem := hb₂ (idx₂ i)
    have hvG : b₂ (idx₂ i) ∈ G.V :=
      walk_mem_V G (G.hA (ha₂ (idx₂ i))) (P₂ (idx₂ i)) _ (P₂ (idx₂ i)).end_mem_support
    rcases Finset.mem_union.mp hmem with hB | hI
    · exact Finset.mem_union_left _ hB
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hI, Finset.mem_union_right _ hvG⟩)
  let Q : ∀ i : Fin k, L.simpleGraph.Walk (a₁ (idx₁ i)) (b₂ (idx₂ i)) := fun i ↦
    ((P₁ (idx₁ i)).map ⟨id, fun h ↦ hL₂_le h⟩).append
      (((hmatch i) ▸ P₂ (idx₂ i)).map ⟨id, fun h ↦ hG_le h⟩)
  have hQ_supp : ∀ i x, x ∈ (Q i).support →
      x ∈ (P₁ (idx₁ i)).support ∨ x ∈ (P₂ (idx₂ i)).support := fun i x hx ↦ by
    dsimp only [Q] at hx
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
    rcases hx with h1 | h2
    · rw [SimpleGraph.Walk.support_map, List.mem_map] at h1
      obtain ⟨z, hz, rfl⟩ := h1; exact Or.inl hz
    · have h2' := List.mem_of_mem_tail h2
      rw [SimpleGraph.Walk.support_map, List.mem_map] at h2'
      obtain ⟨z, hz, rfl⟩ := h2'
      exact Or.inr (by rwa [walk_eqRec_support_left] at hz)
  have hQ_disj : Pairwise fun i j ↦ (Q i).support.Disjoint (Q j).support := by
    intro i j hne
    refine List.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hcross : ∀ i j, i ≠ j → x ∈ (P₁ (idx₁ i)).support → x ∈ (P₂ (idx₂ j)).support → False :=
      fun i j hne h1 h2 ↦ by
        have hxB : x ∈ L₂.B := hcomp.2 ▸ Finset.mem_inter.mpr
          ⟨walk_mem_V L₂ (L₂.hA (ha₁ (idx₁ i))) (P₁ (idx₁ i)) x h1,
           walk_mem_V G (G.hA (ha₂ (idx₂ j))) (P₂ (idx₂ j)) x h2⟩
        obtain ⟨i₀, hi₀⟩ := hb₁_surj x hxB
        have hi_eq : i₀ = idx₁ i := by
          by_contra hc; exact List.disjoint_left.mp (hdisj₁ hc) (hi₀ ▸ (P₁ i₀).end_mem_support) h1
        have hx_eq : x = a₂ (idx₂ i) := by rw [hmatch i, ← hi_eq, hi₀]
        exact List.disjoint_left.mp (hdisj₂ (hidx₂_inj.ne hne))
          (hx_eq ▸ (P₂ (idx₂ i)).start_mem_support) h2
    rcases hQ_supp i x hx₁ with h1 | h1 <;> rcases hQ_supp j x hx₂ with h2 | h2
    · exact List.disjoint_left.mp (hdisj₁ (eFin.symm.injective.ne hne)) h1 h2
    · exact hcross i j hne h1 h2
    · exact hcross j i hne.symm h2 h1
    · exact List.disjoint_left.mp (hdisj₂ (hidx₂_inj.ne hne)) h1 h2
  -- Hence `L₂.B` is an MVS of `(L.A, Target)` in `L`!
  have hmvsL : mvsCard L.simpleGraph L.A Target = k := by
    apply le_antisymm
    · exact mvsCard_le_card hsep_B
    · obtain ⟨S, hSsep, hScard⟩ := exists_mvs L.simpleGraph L.A Target
      have hle := SimpleGraph.card_le_card_of_forall_exists_mem_support
        (fun i ↦ ha₁ (idx₁ i)) hb₂_target hQ_disj hSsep
      simpa [hScard] using hle
  -- Now prove `IsLeftmostMVS L.simpleGraph L.A Target L₂.B`!
  have hB_lmvs : IsLeftmostMVS L.simpleGraph L.A Target L₂.B := by
    refine ⟨⟨hsep_B, hmvsL.symm⟩, fun S hSmvs ↦ ?_⟩
    have hScard : S.card = k := hSmvs.2.trans hmvsL
    -- Each `Q i` meets `S` in at least one point `s i`; since `|S| = k` and `Q i` are disjoint,
    -- `S = univ.image s` and `Q i` meets `S` ONLY at `s i`!
    have hex_s : ∀ i : Fin k, ∃ s ∈ S, s ∈ (Q i).support := fun i ↦ by
      obtain ⟨x, hx, hxS⟩ := hSmvs.1 (a₁ (idx₁ i)) (ha₁ (idx₁ i)) (b₂ (idx₂ i)) (hb₂_target i) (Q i)
      exact ⟨x, hxS, hx⟩
    let s : Fin k → Fin n := fun i ↦ Classical.choose (hex_s i)
    have hs_S : ∀ i, s i ∈ S := fun i ↦ (Classical.choose_spec (hex_s i)).1
    have hs_Q : ∀ i, s i ∈ (Q i).support := fun i ↦ (Classical.choose_spec (hex_s i)).2
    have hs_inj : Function.Injective s := fun i j hij ↦ by
      by_contra hne
      exact List.disjoint_left.mp (hQ_disj hne) (hs_Q i) (hij ▸ hs_Q j)
    have hS_eq_img : Finset.univ.image s = S :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hs_S i)
        (by rw [Finset.card_image_of_injective _ hs_inj, Finset.card_univ, Fintype.card_fin,
          hScard])
    have hQ_only_s : ∀ i x, x ∈ (Q i).support → x ∈ S → x = s i := fun i x hxQ hxS ↦ by
      rw [← hS_eq_img] at hxS
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxS
      by_contra hne
      have hij : i ≠ j := fun h ↦ hne (congrArg s h.symm)
      exact List.disjoint_left.mp (hQ_disj hij) hxQ (hs_Q j)
    -- Construct `U = (S ∩ L₂.V) ∪ (reachableAvoiding L L.A S ∩ L₂.B)` inside `L₂.V`
    let R_S := reachableAvoiding L.simpleGraph L.A S
    let U := (S ∩ L₂.V) ∪ (R_S ∩ L₂.B)
    have hU_sub : U ⊆ L₂.V :=
      Finset.union_subset Finset.inter_subset_right (Finset.inter_subset_right.trans L₂.hB)
    have hU_sep : IsVertexSep L₂.simpleGraph L₂.A L₂.B U := by
      intro a ha b hb w
      by_cases hhit : ∃ x ∈ w.support, x ∈ S
      · obtain ⟨x, hx, hxS⟩ := hhit
        exact ⟨x, hx, Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hxS, walk_mem_V L₂ (L₂.hA ha) w x hx⟩)⟩
      · push Not at hhit
        have hbR : b ∈ R_S := mem_reachableAvoiding.mpr ⟨a, ha, w.map ⟨id, fun h ↦ hL₂_le h⟩,
          fun y hy ↦ by
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hy
            obtain ⟨z, hz, rfl⟩ := hy; exact hhit z hz⟩
        exact ⟨b, w.end_mem_support, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hbR, hb⟩)⟩
    -- Show `U ⊆ univ.image (fun i ↦ if s i ∈ L₂.V then s i else b₁ (idx₁ i))`, so `|U| ≤ k`!
    have hU_img : U ⊆ Finset.univ.image (fun i : Fin k ↦ if s i ∈ L₂.V then s i else b₁ (idx₁ i))
      := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxS | hxR
      · obtain ⟨hxS', hxL₂V⟩ := Finset.mem_inter.mp hxS
        rw [← hS_eq_img] at hxS'
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS'
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [hxL₂V]⟩
      · obtain ⟨hxRS, hxB⟩ := Finset.mem_inter.mp hxR
        obtain ⟨i₀, hi₀⟩ := hb₁_surj x hxB
        let i : Fin k := eFin i₀
        have hi_eq : b₁ (idx₁ i) = x := by simp [idx₁, i, hi₀]
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        by_cases hsiL₂ : s i ∈ L₂.V
        · -- Contradiction! If `s i ∈ L₂.V`, then `b₁ (idx₁ i) = x` cannot be in `R_S`!
          exfalso
          by_cases hsix : s i = x
          · exact notMem_of_mem_reachableAvoiding hxRS (hsix ▸ hs_S i)
          · -- Since `s i ≠ x = a₂ (idx₂ i)` and `s i ∈ L₂.V`, `s i ∉ (P₂ (idx₂ i)).support`!
            have hsi_notP₂ : ∀ y ∈ (P₂ (idx₂ i)).support, y ∉ S := fun y hy hyS ↦ by
              have hyQ : y ∈ (Q i).support := by
                dsimp only [Q]
                rw [SimpleGraph.Walk.support_append, List.mem_append]
                refine Or.inr ?_
                have hmem_map : y ∈ (((hmatch i) ▸ P₂ (idx₂ i)).map ⟨id,
                  fun h ↦ hG_le h⟩).support := by
                  rw [SimpleGraph.Walk.support_map, List.mem_map]
                  exact ⟨y, by rwa [walk_eqRec_support_left], rfl⟩
                -- Wait: if `y = b₁ (idx₁ i) = x`, then `y ∈ S` contradicts `x ∈ R_S`!
                cases hwalk : (((hmatch i) ▸ P₂ (idx₂ i)).map ⟨id, fun h ↦ hG_le h⟩).support with
                | nil => exact (SimpleGraph.Walk.support_ne_nil _ hwalk).elim
                | cons u rest =>
                  rw [hwalk, List.mem_cons] at hmem_map
                  rcases hmem_map with rfl | hrest
                  · have hu : y = b₁ (idx₁ i) := by
                      have := SimpleGraph.Walk.head_support
                        (((hmatch i) ▸ P₂ (idx₂ i)).map ⟨id, fun h ↦ hG_le h⟩)
                      simpa [hwalk] using this
                    exact (notMem_of_mem_reachableAvoiding hxRS (hi_eq ▸ hu ▸ hyS)).elim
                  · exact hrest
              have hy_eq : y = s i := hQ_only_s i y hyQ hyS
              have hyG : y ∈ G.V := walk_mem_V G (G.hA (ha₂ (idx₂ i))) (P₂ (idx₂ i)) y hy
              have hyB : y ∈ L₂.B := hcomp.2 ▸ Finset.mem_inter.mpr ⟨hy_eq ▸ hsiL₂, hyG⟩
              obtain ⟨j, hj⟩ := ha₂_surj y hyB
              have hj_eq : j = idx₂ i := by
                by_contra hc
                exact List.disjoint_left.mp (hdisj₂ hc) (hj ▸ (P₂ j).start_mem_support) hy
              exact hsix (hy_eq.symm.trans (hj.symm.trans (hj_eq ▸ (hmatch i).trans hi_eq)))
            obtain ⟨a, haA, wA, hwA⟩ := mem_reachableAvoiding.mp hxRS
            let wG := ((hmatch i).trans hi_eq ▸ P₂ (idx₂ i)).map ⟨id, fun h ↦ hG_le h⟩
            obtain ⟨z, hz, hzS⟩ := hSmvs.1 a haA (b₂ (idx₂ i)) (hb₂_target i) (wA.append wG)
            rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
            rcases hz with hz1 | hz2
            · exact hwA z hz1 hzS
            · have hz2' := List.mem_of_mem_tail hz2
              dsimp only [wG] at hz2'
              rw [SimpleGraph.Walk.support_map, List.mem_map] at hz2'
              obtain ⟨y, hy, rfl⟩ := hz2'
              exact hsi_notP₂ y (by rwa [walk_eqRec_support_left] at hy) hzS
        · simp [hsiL₂, hi_eq]
    have hU_card : U.card ≤ k :=
      (Finset.card_le_card hU_img).trans (Finset.card_image_le.trans_eq (by simp))
    have hU_mvs : IsMinVertexSep L₂.simpleGraph L₂.A L₂.B U :=
      ⟨hU_sep, le_antisymm (hU_card.trans hmvsL₂.symm.le) (mvsCard_le_card hU_sep)⟩
    have hU_eq_B : U = L₂.B := (hL₂.2.1 U hU_sub).mp hU_mvs
    -- Hence `S ∩ L₂.V ⊆ L₂.B`, so every walk in `L` from `L.A` to `S` must hit `L₂.B`!
    intro a ha s hs w
    have hsV : s ∈ L.V :=
      walk_mem_V L (Finset.mem_union_left _ (L₂.hA ha)) w s w.end_mem_support
    have hsG : s ∈ G.V := by
      rcases Finset.mem_union.mp hsV with hsL₂ | hsG
      · have hsB : s ∈ L₂.B := hU_eq_B ▸ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hs, hsL₂⟩)
        exact G.hA (hcomp.1 ▸ hsB)
      · exact hsG
    exact walk_cross_proper_comp hcomp w (L₂.hA ha) hsG
  -- By uniqueness of LMVS, `L₂.B = (L.augRight I).lmvs`!
  have hB_eq_lmvs : L₂.B = (L.augRight I).lmvs := by
    rw [augRight_lmvs]
    exact eq_lmvs_of_isLeftmostMVS hB_lmvs
  -- And `reachableAvoiding L.simpleGraph L.A L₂.B = L₂.V \ L₂.B`!
  have hRL_eq : reachableAvoiding L.simpleGraph L.A (L.augRight I).lmvs = L₂.V \ L₂.B := by
    rw [← hB_eq_lmvs]
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · intro hx
      obtain ⟨a, haA, w, hw_noB⟩ := mem_reachableAvoiding.mp hx
      obtain ⟨q, hq⟩ := walk_lift_left_of_proper_comp hcomp w (L₂.hA haA) hw_noB
      exact ⟨walk_mem_V L₂ (L₂.hA haA) q x q.end_mem_support, hw_noB x w.end_mem_support⟩
    · intro ⟨hxV, hxnotB⟩
      obtain ⟨a, haA, w, hw_noB⟩ := mem_reachableAvoiding.mp (hL₂.2.2.2 x hxV hxnotB)
      refine mem_reachableAvoiding.mpr ⟨a, haA, w.map ⟨id, fun h ↦ hL₂_le h⟩, fun y hy ↦ ?_⟩
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact hw_noB z hz
  -- Deduce `L₂ = L.splitLeft I` and `G = L.splitRight I`!
  have hL₂_diff : ∀ e ∈ L₂.E, ∃ y ∈ e.1, y ∈ L₂.V \ L₂.B := fun e he ↦ by
    by_contra hno; push Not at hno
    exact hL₂.2.2.1 e he fun y hy ↦ by_contra fun hb ↦
      hno y hy (Finset.mem_sdiff.mpr ⟨L₂.hE e he y hy, hb⟩)
  have hG_not_diff : ∀ e ∈ G.E, ∀ y ∈ e.1, y ∉ L₂.V \ L₂.B := fun e he y hy hd ↦
    (Finset.mem_sdiff.mp hd).2
      (hcomp.2 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hd).1, G.hE e he y hy⟩)
  constructor
  · ext x
    · rw [splitLeft_V, hRL_eq, ← hB_eq_lmvs, Finset.sdiff_union_of_subset L₂.hB]
    · rw [splitLeft_E, hRL_eq]; simp only [L, Ribbon.comp_E, Multiset.filter_add]
      rw [Multiset.filter_eq_self.mpr hL₂_diff,
        Multiset.filter_eq_nil.mpr fun e he ⟨y, hy, hd⟩ ↦ hG_not_diff e he y hy hd, add_zero]
    · rw [splitLeft_A]; rfl
    · rw [splitLeft_B, ← hB_eq_lmvs]
  · ext x
    · rw [splitRight_V, hRL_eq, ← hB_eq_lmvs]
      simp only [L, Ribbon.comp_V, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hxG; by_cases hxB : x ∈ L₂.B
        · exact Or.inr hxB
        · exact Or.inl ⟨Or.inr hxG, fun h ↦ hxB (hcomp.2 ▸ Finset.mem_inter.mpr ⟨h.1, hxG⟩)⟩
      · rintro (⟨hxL₂ | hxG, hnot⟩ | hxB)
        · by_cases hxB : x ∈ L₂.B
          · exact G.hA (hcomp.1 ▸ hxB)
          · exact (hnot ⟨hxL₂, hxB⟩).elim
        · exact hxG
        · exact G.hA (hcomp.1 ▸ hxB)
    · rw [splitRight_E, hRL_eq]; simp only [L, Ribbon.comp_E, Multiset.filter_add]
      rw [Multiset.filter_eq_nil.mpr fun e he hall ↦ let ⟨y, hy, hd⟩ := hL₂_diff e he; hall y hy hd,
        Multiset.filter_eq_self.mpr hG_not_diff, zero_add]
    · rw [splitRight_A, ← hB_eq_lmvs, hcomp.1]
    · rw [splitRight_B]; rfl

end Ribbon

/-! ### Termination of middle-intersection chains (`appendix-decomposition.tex:189-196`) -/

/-- **One-step boundary growth**: in any middle intersection `(G, T, G')`, the boundary sum
strictly increases: `|T.A| + |T.B| + 1 ≤ |G.A| + |G'.A|`. -/
theorem middleIntersection_strict_bd {n : ℕ} {G T G' : Ribbon n}
    (hmid : IsMiddleIntersectionRibbon G T G') :
    T.A.card + T.B.card + 1 ≤ G.A.card + G'.A.card := by
  classical
  rcases hmid with ⟨hG, hG', h1, h2, hGmvs, hG'mvs, hne⟩
  have hge_of_left : ∀ {R : Ribbon n}, R.IsLeft → R.B.card ≤ R.A.card := fun {R} hR ↦
    ((hR.2.1 R.B R.hB).mpr rfl).2 ▸ mvsCard_le_card (isVertexSep_left _ _ _)
  have hGA_ge := hge_of_left hG; have hG'A_ge := hge_of_left hG'
  have hstrict : ∀ {L : Ribbon n} {I : Finset (Fin n)}, L.IsLeft →
      IsMinVertexSep L.simpleGraph L.A (L.B ∪ I) L.A → ((L.V \ L.B) ∩ I).Nonempty →
      L.B.card < L.A.card := fun {L I} hL _ hneI ↦ by
    have hB_mvs : L.B.card = mvsCard L.simpleGraph L.A L.B := ((hL.2.1 L.B L.hB).mpr rfl).2
    have hle : L.B.card ≤ L.A.card := hB_mvs ▸ mvsCard_le_left _ _ _
    have hneAB : L.A ≠ L.B := fun hEq ↦ by
      obtain ⟨v, hv⟩ := hneI; obtain ⟨hvV, hvnotB⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1
      obtain ⟨a, haA, w, hw_noB⟩ := mem_reachableAvoiding.mp (hL.2.2.2 v hvV hvnotB)
      exact hw_noB a w.start_mem_support (hEq ▸ haA)
    have : L.B.card ≠ L.A.card := fun hc ↦
      hneAB ((hL.2.1 L.A L.hA).mp ⟨isVertexSep_left _ _ _, hc.symm.trans hB_mvs⟩)
    omega
  rw [← h1, h2]
  rcases hne with ⟨v, hv⟩ | ⟨v, hv⟩
  · have := hstrict hG hGmvs ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hv⟩⟩; omega
  · have := hstrict hG' hG'mvs ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hv⟩⟩; omega

/-- **Proposition (`appendix-decomposition.tex:189-196`)**:
in any depth-`k` middle-intersection chain `c : MiddleIntChain T₀ k TP`, the boundary sum grows by
at least `k`: `|T₀.A| + |T₀.B| + k ≤ |TP.A| + |TP.B|`. -/
theorem middleIntChain_bd_increase {n : ℕ} {T₀ TP : Ribbon n} {k : ℕ}
    (c : MiddleIntChain T₀ k TP) : T₀.A.card + T₀.B.card + k ≤ TP.A.card + TP.B.card := by
  induction c with
  | base => omega
  | @step _ _ _ _ _ hmid ih =>
    have := middleIntersection_strict_bd hmid
    rw [middleIntersectionRibbon_A, middleIntersectionRibbon_B]; omega

/-- Depth bound (`appendix-decomposition.tex:189-196`): any middle-intersection chain with
`|TP.A| ≤ d` and `|TP.B| ≤ d` has depth `k ≤ 2 * d`. -/
theorem middleIntChain_depth_le {n d : ℕ} {T₀ TP : Ribbon n} {k : ℕ}
    (c : MiddleIntChain T₀ k TP) (hA : TP.A.card ≤ d) (hB : TP.B.card ≤ d) : k ≤ 2 * d := by
  have := middleIntChain_bd_increase c; omega

end Papers.arxiv_2111_09250

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Coarse selectors of
   graphs", arXiv:2104.10654, https://arxiv.org/abs/2104.10654. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Papers.arxiv_2104_10654.GraphCoarse

/-!
# Tournament Propagation and Section 2 Selector Claims (Claims 1--3)

Closed vertex balls (`SimpleGraph.metricBall` from
`PaperLib.Combinatorics.SimpleGraph.MetricBall`), geodesic vertex paths, the tournament
relation `a ≺_f b`, the minimal `d_H ≤ 1` modulus `r`, and Claims 1--3 from Igor Protasov,
*Coarse selectors of graphs* (`arXiv:2104.10654`), Section 2, formalized in Lean with standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2104_10654.mem_metricBall_iff_dist_le`,
  `Papers.arxiv_2104_10654.notMem_metricBall_iff_lt_dist`,
  `Papers.arxiv_2104_10654.IsGeodesicVertexPath`,
  `Papers.arxiv_2104_10654.exists_isGeodesicVertexPath`: closed vertex balls and geodesic paths.
- `Papers.arxiv_2104_10654.twoSelectorPair`, `Papers.arxiv_2104_10654.twoSelectorRel`,
  `Papers.arxiv_2104_10654.twoSelectorModulus`: unordered pairs, tournament relation, and minimal
  modulus of a coarse `2`-selector.
- `Papers.arxiv_2104_10654.twoSelectorRel_of_dist_le_of_notMem_metricBall`: Claim 1
  (bounded-step propagation outside `B(v, p + r)`).
- `Papers.arxiv_2104_10654.dist_le_add_twoSelectorModulus_of_geodesicVertexPath`: Claim 2
  (nearest-point distance bound along a bounded-step chain).
- `Papers.arxiv_2104_10654.le_or_le_add_of_twoSelectorModulus_le`,
  `Papers.arxiv_2104_10654.le_or_sub_le_of_twoSelectorModulus_le`,
  `Papers.arxiv_2104_10654.le_or_le_add_of_ball_two_mul_disjoint`,
  `Papers.arxiv_2104_10654.claim3_counterexample_of_lt_modulus`: Claim 3 (endpoint-window
  localization for `r ≤ p`, doubled-radius repair for arbitrary `0 < p`, and counterexample for
  `p < r`).

## Source correspondence

- Paper: Igor Protasov, *Coarse selectors of graphs*, `arXiv:2104.10654` (`main.tex`).
- Section 2 (`main.tex:272-300`): `twoSelectorPair`, `twoSelectorRel`, `twoSelectorModulus`,
  `IsGeodesicVertexPath`, `SimpleGraph.metricBall`.
- Section 2, Claim 1 (`main.tex:306-310`):
  `twoSelectorRel_of_dist_le_of_notMem_metricBall`.
- Section 2, Claim 2 (`main.tex:322-349`):
  `dist_le_add_twoSelectorModulus_of_geodesicVertexPath`.
- Section 2, Claim 3 (`main.tex:369-381`): `le_or_le_add_of_twoSelectorModulus_le`,
  `le_or_sub_le_of_twoSelectorModulus_le`, `le_or_le_add_of_ball_two_mul_disjoint`,
  `claim3_counterexample_of_lt_modulus`.

## Formalization notes

1. **Endpoint ball radius vs. step bound in Section 2, Claim 3 (`main.tex:369-381`)**: Claim 3
   states endpoint ball disjointness with radius `p + r` without requiring `r ≤ p`. Along a
   geodesic `w_0, ..., w_t` from `v` to a nearest chain vertex `z_j`, meeting `B(z_0, r)` implies
   `d(z_0, z_j) ≤ 2r`, contradicting `z_j ∉ B(z_0, p + r)` when `r ≤ p` (as in Section 2's
   choice `p = 2r + 1`, proved in `le_or_le_add_of_twoSelectorModulus_le` and
   `le_or_sub_le_of_twoSelectorModulus_le`), whereas for `p < r` a geodesic can enter `B(z_0, r)`
   with `p + r < d(z_0, z_j) ≤ 2r` (`claim3_counterexample_of_lt_modulus`); doubling the endpoint
   ball radius to `2(p + r)` restores the bound for all `0 < p`
   (`le_or_le_add_of_ball_two_mul_disjoint`).
-/

@[expose] public section

namespace Papers.arxiv_2104_10654

open Set CoarseSpace SimpleGraph
open scoped NNReal ENNReal Papers.arxiv_2104_10654

private lemma nat_chain {P : ℕ → Prop} (h0 : P 0) : ∀ {k : ℕ}, (∀ i < k, P i → P (i + 1)) → P k
  | 0, _ => h0
  | k + 1, hs => hs k (Nat.lt_succ_self k) (nat_chain h0 fun i hi ↦ hs i (Nat.lt_succ_of_lt hi))

section BallsAndGeodesicPaths

variable {V : Type*}

/-- Membership in `Γ.metricBall v m` on a connected simple graph holds iff `Γ.dist v u ≤ m`. -/
theorem mem_metricBall_iff_dist_le {Γ : SimpleGraph V} [hconn : Fact Γ.Connected]
    {v u : V} {m : ℕ} : u ∈ Γ.metricBall v m ↔ Γ.dist v u ≤ m := by
  rw [SimpleGraph.mem_metricBall_iff, ← (hconn.out v u).coe_dist_eq_edist, Nat.cast_le]

/-- Non-membership in `Γ.metricBall v m` on a connected simple graph holds iff
`m < Γ.dist v u`. -/
theorem notMem_metricBall_iff_lt_dist {Γ : SimpleGraph V} [hconn : Fact Γ.Connected]
    {v u : V} {m : ℕ} : u ∉ Γ.metricBall v m ↔ m < Γ.dist v u := by
  rw [mem_metricBall_iff_dist_le, not_le]

/-- Geodesic vertex path of length `m`: `Γ.dist (u 0) (u m) = m` and unit steps. -/
def IsGeodesicVertexPath (Γ : SimpleGraph V) (u : ℕ → V) (m : ℕ) : Prop :=
  Γ.dist (u 0) (u m) = m ∧ ∀ i < m, Γ.dist (u i) (u (i + 1)) = 1

/-- Definitional unfolding of `IsGeodesicVertexPath`. -/
theorem isGeodesicVertexPath_def (Γ : SimpleGraph V) (u : ℕ → V) (m : ℕ) :
    IsGeodesicVertexPath Γ u m ↔
      Γ.dist (u 0) (u m) = m ∧ ∀ i < m, Γ.dist (u i) (u (i + 1)) = 1 := .rfl

/-- Consecutive vertices along a geodesic vertex path are adjacent. -/
theorem IsGeodesicVertexPath.adj {Γ : SimpleGraph V} {u : ℕ → V} {m : ℕ}
    (hu : IsGeodesicVertexPath Γ u m) {i : ℕ} (hi : i < m) : Γ.Adj (u i) (u (i + 1)) :=
  dist_eq_one_iff_adj.mp (hu.2 i hi)

private lemma edist_le_of_isGeodesicVertexPath {Γ : SimpleGraph V} {u : ℕ → V} {m : ℕ}
    (hu : IsGeodesicVertexPath Γ u m) (a : ℕ) :
    ∀ d : ℕ, a + d ≤ m → Γ.edist (u a) (u (a + d)) ≤ d
  | 0, _ => by simp
  | d + 1, had => by
    have ih := edist_le_of_isGeodesicVertexPath hu a d (by omega)
    have hstep : Γ.edist (u (a + d)) (u (a + (d + 1))) = 1 := by
      rw [← Nat.add_assoc]
      exact edist_eq_one_iff_adj.mpr (hu.adj (by omega))
    exact SimpleGraph.edist_triangle.trans (by rw [hstep, Nat.cast_add, Nat.cast_one]; gcongr)

/-- Along a geodesic vertex path `u` of length `m`, `Γ.dist (u i) (u j) = j - i`. -/
theorem IsGeodesicVertexPath.dist_eq {Γ : SimpleGraph V} {u : ℕ → V} {m : ℕ}
    (hu : IsGeodesicVertexPath Γ u m) ⦃i j : ℕ⦄ (hij : i ≤ j) (hjm : j ≤ m) :
    Γ.dist (u i) (u j) = j - i := by
  have he : ∀ a b, a ≤ b → b ≤ m → Γ.edist (u a) (u b) ≤ ((b - a : ℕ) : ℕ∞) := fun a b hab _ ↦ by
    simpa only [Nat.add_sub_of_le hab] using
      edist_le_of_isGeodesicVertexPath hu a (b - a) (by omega)
  have hco : ∀ a b, a ≤ b → b ≤ m → Γ.edist (u a) (u b) = (Γ.dist (u a) (u b) : ℕ∞) :=
    fun a b hab hbm ↦ (edist_ne_top_iff_reachable.mp
      ((he a b hab hbm).trans_lt (ENat.natCast_lt_top _)).ne).coe_dist_eq_edist.symm
  have hdist : ∀ a b, a ≤ b → b ≤ m → Γ.dist (u a) (u b) ≤ b - a :=
    fun a b hab hbm ↦ Nat.cast_le.mp (hco a b hab hbm ▸ he a b hab hbm)
  have hd₁ : Γ.dist (u 0) (u i) ≤ i := by simpa using hdist 0 i (Nat.zero_le i) (hij.trans hjm)
  have hd₂ := hdist i j hij hjm
  have hd₃ := hdist j m hjm le_rfl
  have htri := Nat.cast_le.mp (calc (m : ℕ∞)
    _ = Γ.edist (u 0) (u m) := by rw [hco 0 m (Nat.zero_le m) le_rfl, hu.1]
    _ ≤ (Γ.edist (u 0) (u i) + Γ.edist (u i) (u j)) + Γ.edist (u j) (u m) :=
      SimpleGraph.edist_triangle.trans (add_le_add SimpleGraph.edist_triangle le_rfl)
    _ = ((Γ.dist (u 0) (u i) + Γ.dist (u i) (u j) + Γ.dist (u j) (u m) : ℕ) : ℕ∞) := by
      rw [hco 0 i (Nat.zero_le i) (hij.trans hjm), hco i j hij hjm, hco j m hjm le_rfl]; norm_cast)
  omega

/-- Initial segment of length `k ≤ m` of a geodesic vertex path of length `m`. -/
theorem IsGeodesicVertexPath.take {Γ : SimpleGraph V} {u : ℕ → V} {m k : ℕ}
    (hu : IsGeodesicVertexPath Γ u m) (hkm : k ≤ m) : IsGeodesicVertexPath Γ u k :=
  ⟨by simpa using hu.dist_eq (Nat.zero_le k) hkm, fun i hik ↦ hu.2 i (hik.trans_le hkm)⟩

/-- Reversal `i ↦ u (m - i)` of a geodesic vertex path of length `m`. -/
theorem IsGeodesicVertexPath.reverse {Γ : SimpleGraph V} {u : ℕ → V} {m : ℕ}
    (hu : IsGeodesicVertexPath Γ u m) : IsGeodesicVertexPath Γ (fun i ↦ u (m - i)) m :=
  ⟨by simpa [Γ.dist_comm] using hu.1, fun i hi ↦ by
    dsimp only
    rw [show m - i = m - (i + 1) + 1 by omega, Γ.dist_comm]
    exact hu.2 (m - (i + 1)) (by omega)⟩

/-- Existence of a geodesic vertex path between any two vertices of a connected simple graph. -/
theorem exists_isGeodesicVertexPath {Γ : SimpleGraph V} [hconn : Fact Γ.Connected] (a b : V) :
    ∃ u : ℕ → V, u 0 = a ∧ u (Γ.dist a b) = b ∧ IsGeodesicVertexPath Γ u (Γ.dist a b) :=
  let ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist a b
  ⟨p.getVert, p.getVert_zero, hp ▸ p.getVert_length,
    by rw [p.getVert_zero, ← hp, p.getVert_length, hp],
    fun i hi ↦ dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (hp ▸ hi))⟩

end BallsAndGeodesicPaths

section TournamentAndClaims

variable {V : Type*}

/-- Unordered `2`-element subset `{a, b} ∈ [Γ]^2` in `pairFamily` (`a ≠ b`). -/
def twoSelectorPair (Γ : SimpleGraph V) {a b : V} (hab : a ≠ b) : pairFamily Γ.WithGraphDist :=
  ⟨NonemptySet.pair (.ofVert a) (.ofVert b),
    pair_mem_pairFamily_iff.mpr fun h ↦ hab (congrArg WithGraphDist.toVert h)⟩

/-- Definitional unfolding of `twoSelectorPair`. -/
theorem twoSelectorPair_def (Γ : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    twoSelectorPair Γ hab = ⟨NonemptySet.pair (.ofVert a) (.ofVert b),
      pair_mem_pairFamily_iff.mpr fun h ↦ hab (congrArg WithGraphDist.toVert h)⟩ := rfl

@[simp, grind =] theorem coe_twoSelectorPair (Γ : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    ((twoSelectorPair Γ hab).1 : Set Γ.WithGraphDist) = {.ofVert a, .ofVert b} := rfl

/-- Symmetry of `twoSelectorPair` under swapping the two distinct vertices. -/
theorem twoSelectorPair_comm (Γ : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    twoSelectorPair Γ hab = twoSelectorPair Γ hab.symm :=
  Subtype.ext (NonemptySet.pair_comm (WithGraphDist.ofVert (Γ := Γ) a) (.ofVert b))

/-- Tournament relation `a ≺_f b` holding when `a ≠ b` and `f({a, b}) = a`. -/
def twoSelectorRel (Γ : SimpleGraph V)
    (f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist) (a b : V) : Prop :=
  ∃ hab : a ≠ b, (f (twoSelectorPair Γ hab)).toVert = a

/-- Definitional unfolding of `twoSelectorRel`. -/
theorem twoSelectorRel_def (Γ : SimpleGraph V)
    (f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist) (a b : V) :
    twoSelectorRel Γ f a b ↔ ∃ hab : a ≠ b, (f (twoSelectorPair Γ hab)).toVert = a := .rfl

@[simp] theorem not_twoSelectorRel_self (Γ : SimpleGraph V)
    (f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist) (a : V) : ¬ twoSelectorRel Γ f a a :=
  fun ⟨h, _⟩ ↦ h rfl

/-- `twoSelectorRel Γ f a b` implies `a ≠ b`. -/
theorem twoSelectorRel_ne {Γ : SimpleGraph V} {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}
    {a b : V} (h : twoSelectorRel Γ f a b) : a ≠ b := h.1

/-- Characterization of `twoSelectorRel` for a given proof `hab : a ≠ b`. -/
theorem twoSelectorRel_iff_of_ne {Γ : SimpleGraph V}
    {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist} {a b : V} (hab : a ≠ b) :
    twoSelectorRel Γ f a b ↔ (f (twoSelectorPair Γ hab)).toVert = a :=
  ⟨(·.2), (⟨hab, ·⟩)⟩

/-- Asymmetry of `twoSelectorRel`: `a ≺_f b` and `b ≺_f a` cannot both hold. -/
theorem twoSelectorRel_asymm {Γ : SimpleGraph V} {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}
    {a b : V} (hab : twoSelectorRel Γ f a b) (hba : twoSelectorRel Γ f b a) : False := by
  rcases hab with ⟨hne, ha⟩
  rcases hba with ⟨_, hb⟩
  exact hne ((twoSelectorPair_comm Γ hne ▸ ha).symm.trans hb)

/-- Moving one endpoint of `{a, b}` by distance at most `1` changes `d_H` by at most `1`. -/
theorem hausdorffEDist_twoSelectorPair_le_one {Γ : SimpleGraph V} [Fact Γ.Connected] {a b c : V}
    (hab : a ≠ b) (hcb : c ≠ b) (hac : Γ.dist a c ≤ 1) :
    Metric.hausdorffEDist ((twoSelectorPair Γ hab).1 : Set Γ.WithGraphDist)
      ((twoSelectorPair Γ hcb).1 : Set Γ.WithGraphDist) ≤ 1 := by
  rw [coe_twoSelectorPair, coe_twoSelectorPair]
  have hed : EDist.edist (WithGraphDist.ofVert (Γ := Γ) a) (.ofVert c) ≤ 1 := by
    rw [edist_dist, dist_withGraphDist, realDist_def]
    exact (ENNReal.ofReal_le_ofReal ((Nat.cast_le (α := ℝ)).mpr hac)).trans_eq (by simp)
  refine Metric.hausdorffEDist_le_of_mem_edist (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · exact (Set.mem_insert_iff.mp hx).elim (fun h ↦ ⟨.ofVert c, Set.mem_insert _ _, h ▸ hed⟩)
      fun h ↦ ⟨.ofVert b, Set.mem_insert_of_mem _ (Set.mem_singleton _),
        by simp [Set.mem_singleton_iff.mp h]⟩
  · exact (Set.mem_insert_iff.mp hy).elim
      (fun h ↦ ⟨.ofVert a, Set.mem_insert _ _, by rw [h, PseudoEMetricSpace.edist_comm]; exact hed⟩)
      fun h ↦ ⟨.ofVert b, Set.mem_insert_of_mem _ (Set.mem_singleton _),
        by simp [Set.mem_singleton_iff.mp h]⟩

section WithSelector

variable {Γ : SimpleGraph V} [hconn : Fact Γ.Connected]
  {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}

/-- Totality of `twoSelectorRel` on distinct vertices for any coarse `2`-selector `f`. -/
theorem twoSelectorRel_or_symm (hf : IsSelector (pairFamily Γ.WithGraphDist) f) {a b : V}
    (hab : a ≠ b) : twoSelectorRel Γ f a b ∨ twoSelectorRel Γ f b a := by
  have hmem := hf.mem (twoSelectorPair Γ hab)
  rw [coe_twoSelectorPair, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  exact hmem.imp (fun ha ↦ ⟨hab, congrArg WithGraphDist.toVert ha⟩)
    (fun hb ↦ ⟨hab.symm, twoSelectorPair_comm Γ hab ▸ congrArg WithGraphDist.toVert hb⟩)

/-- On distinct vertices `a ≠ b`, `¬ twoSelectorRel Γ f a b` holds iff `twoSelectorRel Γ f b a`. -/
theorem not_twoSelectorRel_iff_of_ne (hf : IsSelector (pairFamily Γ.WithGraphDist) f) {a b : V}
    (hab : a ≠ b) : ¬ twoSelectorRel Γ f a b ↔ twoSelectorRel Γ f b a :=
  ⟨(twoSelectorRel_or_symm hf hab).resolve_left, fun hba hab' ↦ twoSelectorRel_asymm hab' hba⟩

/-- Existence of a natural modulus bounding `Γ.dist (f A).toVert (f B).toVert` for `d_H ≤ 1`. -/
theorem exists_twoSelector_modulus (hf : IsSelector (pairFamily Γ.WithGraphDist) f) :
    ∃ r : ℕ, ∀ A B : pairFamily Γ.WithGraphDist,
      Metric.hausdorffEDist (A.1 : Set Γ.WithGraphDist) (B.1 : Set Γ.WithGraphDist) ≤ 1 →
        Γ.dist (f A).toVert (f B).toVert ≤ r := by
  let U : SetRel (pairFamily Γ.WithGraphDist) (pairFamily Γ.WithGraphDist) :=
    {p | Metric.hausdorffEDist (p.1.1 : Set Γ.WithGraphDist) (p.2.1 : Set Γ.WithGraphDist) ≤ 1}
  have hU : IsControlled U := isControlled_subtype_iff.mpr
    ((@isControlled_nonemptySet_ofPseudoMetricSpace_iff_hausdorffEDist Γ.WithGraphDist _ _).mpr
      ⟨1, by rintro _ ⟨⟨A, B⟩, hp, rfl⟩; exact hp⟩)
  obtain ⟨r, hr⟩ := isControlled_withGraphDist_iff.mp (hf.isBornologous hU)
  exact ⟨r, fun A B hAB ↦ hr (f A, f B) ⟨(A, B), hAB, rfl⟩⟩

/-- Minimal natural modulus `r` bounding `Γ.dist (f A).toVert (f B).toVert` when `d_H ≤ 1`. -/
noncomputable def twoSelectorModulus (hf : IsSelector (pairFamily Γ.WithGraphDist) f) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_twoSelector_modulus hf)

/-- Definitional unfolding of `twoSelectorModulus`. -/
theorem twoSelectorModulus_def (hf : IsSelector (pairFamily Γ.WithGraphDist) f) :
    twoSelectorModulus hf =
      @Nat.find _ (Classical.decPred _) (exists_twoSelector_modulus hf) := rfl

section WithModulus

variable (hf : IsSelector (pairFamily Γ.WithGraphDist) f)

/-- Bound `Γ.dist (f A).toVert (f B).toVert ≤ twoSelectorModulus hf` for `d_H(A, B) ≤ 1`. -/
theorem dist_apply_le_twoSelectorModulus {A B : pairFamily Γ.WithGraphDist}
    (hAB : Metric.hausdorffEDist (A.1 : Set Γ.WithGraphDist) (B.1 : Set Γ.WithGraphDist) ≤ 1) :
    Γ.dist (f A).toVert (f B).toVert ≤ twoSelectorModulus hf :=
  @Nat.find_spec _ (Classical.decPred _) (exists_twoSelector_modulus hf) A B hAB

/-- Minimality characterization of `twoSelectorModulus`. -/
theorem twoSelectorModulus_le_iff {k : ℕ} : twoSelectorModulus hf ≤ k ↔
    ∀ A B : pairFamily Γ.WithGraphDist,
      Metric.hausdorffEDist (A.1 : Set Γ.WithGraphDist) (B.1 : Set Γ.WithGraphDist) ≤ 1 →
        Γ.dist (f A).toVert (f B).toVert ≤ k :=
  ⟨fun h A B hAB ↦ (dist_apply_le_twoSelectorModulus hf (A := A) (B := B) hAB).trans h,
    fun hk ↦ @Nat.find_min' _ (Classical.decPred _) (exists_twoSelector_modulus hf) _ hk⟩

/-- Moving `a` to `c` (`Γ.dist a c ≤ 1`) changes `f` by at most `twoSelectorModulus hf`. -/
theorem dist_twoSelectorPair_le_twoSelectorModulus {a b c : V} (hab : a ≠ b) (hcb : c ≠ b)
    (hac : Γ.dist a c ≤ 1) :
    Γ.dist (f (twoSelectorPair Γ hab)).toVert (f (twoSelectorPair Γ hcb)).toVert ≤
      twoSelectorModulus hf :=
  dist_apply_le_twoSelectorModulus hf (hausdorffEDist_twoSelectorPair_le_one hab hcb hac)

/-- One-step left tournament propagation outside `Γ.metricBall v r`. -/
theorem twoSelectorRel_step_left {r : ℕ} (hr : twoSelectorModulus hf ≤ r) {v a c : V}
    (hac : Γ.dist a c ≤ 1) (ha : a ∉ Γ.metricBall v r) (hcv : c ≠ v)
    (hav : twoSelectorRel Γ f a v) : twoSelectorRel Γ f c v := by
  refine (twoSelectorRel_or_symm hf hcv).resolve_right fun hvc_rel ↦ ?_
  rcases hav with ⟨hav_ne, hfa⟩
  have hfc : (f (twoSelectorPair Γ hcv)).toVert = v :=
    twoSelectorPair_comm Γ hcv ▸ (twoSelectorRel_iff_of_ne hcv.symm).mp hvc_rel
  have hd := (dist_twoSelectorPair_le_twoSelectorModulus hf hav_ne hcv hac).trans hr
  rw [hfa, hfc, Γ.dist_comm] at hd
  exact ha (mem_metricBall_iff_dist_le.mpr hd)

/-- One-step right tournament propagation outside `Γ.metricBall v r`. -/
theorem twoSelectorRel_step_right {r : ℕ} (hr : twoSelectorModulus hf ≤ r) {v a c : V}
    (hac : Γ.dist a c ≤ 1) (hc : c ∉ Γ.metricBall v r) (hva : twoSelectorRel Γ f v a) :
    twoSelectorRel Γ f v c := by
  have hcv : c ≠ v := fun h ↦ hc (h ▸ Γ.self_mem_metricBall v r)
  refine (twoSelectorRel_or_symm hf hcv.symm).resolve_right fun hcv_rel ↦ ?_
  rcases hva with ⟨hva_ne, hfa⟩
  have hfa' : (f (twoSelectorPair Γ hva_ne.symm)).toVert = v :=
    (twoSelectorPair_comm Γ hva_ne).symm ▸ hfa
  have hd := (dist_twoSelectorPair_le_twoSelectorModulus hf hva_ne.symm hcv hac).trans hr
  rw [hfa', (twoSelectorRel_iff_of_ne hcv).mp hcv_rel] at hd
  exact hc (mem_metricBall_iff_dist_le.mpr hd)

/-- Walk propagation of `u 0 ≺_f v → u k ≺_f v` outside `Γ.metricBall v r`. -/
theorem twoSelectorRel_walk_left {r k : ℕ} (hr : twoSelectorModulus hf ≤ r) {v : V} {u : ℕ → V}
    (hstep : ∀ i < k, Γ.dist (u i) (u (i + 1)) ≤ 1) (hball : ∀ i ≤ k, u i ∉ Γ.metricBall v r)
    (h0 : twoSelectorRel Γ f (u 0) v) : twoSelectorRel Γ f (u k) v :=
  nat_chain (P := fun i ↦ twoSelectorRel Γ f (u i) v) h0 fun i hi ↦
    twoSelectorRel_step_left hf hr (hstep i hi) (hball i hi.le)
      fun h ↦ hball (i + 1) (Nat.succ_le_of_lt hi) (h ▸ Γ.self_mem_metricBall v r)

/-- Walk propagation of `v ≺_f u 0 → v ≺_f u k` outside `Γ.metricBall v r`. -/
theorem twoSelectorRel_walk_right {r k : ℕ} (hr : twoSelectorModulus hf ≤ r) {v : V} {u : ℕ → V}
    (hstep : ∀ i < k, Γ.dist (u i) (u (i + 1)) ≤ 1) (hball : ∀ i ≤ k, u i ∉ Γ.metricBall v r)
    (h0 : twoSelectorRel Γ f v (u 0)) : twoSelectorRel Γ f v (u k) :=
  nat_chain (P := fun i ↦ twoSelectorRel Γ f v (u i)) h0 fun i hi ↦
    twoSelectorRel_step_right hf hr (hstep i hi) (hball (i + 1) (Nat.succ_le_of_lt hi))

end WithModulus

private lemma geodesic_notMem_ball_of_start_notMem {r p : ℕ} {v a b : V} {u : ℕ → V}
    (hu0 : u 0 = a) (hugeo : IsGeodesicVertexPath Γ u (Γ.dist a b)) (hab : Γ.dist a b ≤ p)
    (ha : a ∉ Γ.metricBall v (p + r)) {i : ℕ} (hi : i ≤ Γ.dist a b) :
    u i ∉ Γ.metricBall v r := by
  rw [notMem_metricBall_iff_lt_dist] at ha ⊢
  have htri := hconn.out.dist_triangle (u := v) (v := u i) (w := a)
  have hd_ui : Γ.dist (u i) a ≤ p := by
    rw [Γ.dist_comm, ← hu0, hugeo.dist_eq (Nat.zero_le i) hi]
    omega
  omega

private lemma geodesic_notMem_ball_of_endpoints_notMem {r p : ℕ} (hp : 0 < p) {v a b : V}
    {u : ℕ → V} (hu0 : u 0 = a) (huk : u (Γ.dist a b) = b)
    (hugeo : IsGeodesicVertexPath Γ u (Γ.dist a b)) (hab : Γ.dist a b ≤ p)
    (ha : a ∉ Γ.metricBall v (p + r)) (hb : b ∉ Γ.metricBall v (p + r)) {i : ℕ}
    (hi : i ≤ Γ.dist a b) : u i ∉ Γ.metricBall v r :=
  (eq_or_lt_of_le hi).elim (fun h ↦ h ▸ huk.symm ▸ fun hmem ↦
    hb (metricBall_mono ((Nat.le_add_left r 1).trans (Nat.add_le_add_right hp r)) hmem))
    fun _ ↦ geodesic_notMem_ball_of_start_notMem hu0 hugeo hab ha hi

private lemma dist_le_two_mul_of_geodesic_mem_ball {R s : ℕ} {v x y : V} {w : ℕ → V}
    (hw_geo : IsGeodesicVertexPath Γ w (Γ.dist v x)) (hw0 : w 0 = v) (hwt : w (Γ.dist v x) = x)
    (hvxy : Γ.dist v x ≤ Γ.dist v y) (hs : s ≤ Γ.dist v x) (hmem : w s ∈ Γ.metricBall y R) :
    Γ.dist y x ≤ 2 * R := by
  rw [mem_metricBall_iff_dist_le] at hmem
  have hvw : Γ.dist v (w s) = s := by simpa [hw0] using hw_geo.dist_eq (Nat.zero_le s) hs
  have hwx : Γ.dist (w s) x = Γ.dist v x - s := by simpa [hwt] using hw_geo.dist_eq hs le_rfl
  have htri₁ := hconn.out.dist_triangle (u := v) (v := w s) (w := y)
  have htri₂ := hconn.out.dist_triangle (u := y) (v := w s) (w := x)
  rw [Γ.dist_comm (u := w s) (v := y), hvw] at htri₁
  omega

section Claims

variable (hf : IsSelector (pairFamily Γ.WithGraphDist) f)

/-- Parameterized bounded-step left propagation outside `Γ.metricBall v (p + r)`. -/
theorem twoSelectorRel_of_dist_le_of_notMem_metricBall_of_le {r p : ℕ}
    (hr : twoSelectorModulus hf ≤ r) {v a b : V} (hab : Γ.dist a b ≤ p)
    (ha : a ∉ Γ.metricBall v (p + r)) (hav : twoSelectorRel Γ f a v) :
    twoSelectorRel Γ f b v :=
  let ⟨u, hu0, huk, hugeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) a b
  huk ▸ twoSelectorRel_walk_left hf hr (u := u) (fun i hi ↦ (hugeo.2 i hi).le)
    (fun _ hi ↦ geodesic_notMem_ball_of_start_notMem hu0 hugeo hab ha hi) (hu0 ▸ hav)

/-- Parameterized bounded-step right propagation outside `Γ.metricBall v (p + r)`. -/
theorem twoSelectorRel_right_of_dist_le_of_notMem_metricBall_of_le {r p : ℕ}
    (hr : twoSelectorModulus hf ≤ r) {v a b : V} (hab : Γ.dist a b ≤ p)
    (ha : a ∉ Γ.metricBall v (p + r)) (hva : twoSelectorRel Γ f v a) :
    twoSelectorRel Γ f v b :=
  let ⟨u, hu0, huk, hugeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) a b
  huk ▸ twoSelectorRel_walk_right hf hr (u := u) (fun i hi ↦ (hugeo.2 i hi).le)
    (fun _ hi ↦ geodesic_notMem_ball_of_start_notMem hu0 hugeo hab ha hi) (hu0 ▸ hva)

/-- Chain propagation of `z 0 ≺_f v → z m ≺_f v` outside `B(v, p + r)`. -/
theorem twoSelectorRel_seq_left_of_le {r p m : ℕ} (hr : twoSelectorModulus hf ≤ r) {v : V}
    {z : ℕ → V} (hstep : ∀ i < m, Γ.dist (z i) (z (i + 1)) ≤ p)
    (hball : ∀ i ≤ m, z i ∉ Γ.metricBall v (p + r)) (h0 : twoSelectorRel Γ f (z 0) v) :
    twoSelectorRel Γ f (z m) v :=
  nat_chain (P := fun i ↦ twoSelectorRel Γ f (z i) v) h0 fun i hi ↦
    twoSelectorRel_of_dist_le_of_notMem_metricBall_of_le hf hr (hstep i hi) (hball i hi.le)

/-- Chain propagation of `v ≺_f z 0 → v ≺_f z m` outside `B(v, p + r)`. -/
theorem twoSelectorRel_seq_right_of_le {r p m : ℕ} (hr : twoSelectorModulus hf ≤ r) {v : V}
    {z : ℕ → V} (hstep : ∀ i < m, Γ.dist (z i) (z (i + 1)) ≤ p)
    (hball : ∀ i ≤ m, z i ∉ Γ.metricBall v (p + r)) (h0 : twoSelectorRel Γ f v (z 0)) :
    twoSelectorRel Γ f v (z m) :=
  nat_chain (P := fun i ↦ twoSelectorRel Γ f v (z i)) h0 fun i hi ↦
    twoSelectorRel_right_of_dist_le_of_notMem_metricBall_of_le hf hr (hstep i hi)
      (hball i hi.le)

/-- **Section 2, Claim 1**: if `p > 0`, `Γ.dist a b ≤ p`, `a, b ∉ B(v, p + r)`, and `a ≺_f v`,
then `b ≺_f v`. -/
theorem twoSelectorRel_of_dist_le_of_notMem_metricBall {v a b : V} {p : ℕ} (hp : 0 < p)
    (hab : Γ.dist a b ≤ p) (ha : a ∉ Γ.metricBall v (p + twoSelectorModulus hf))
    (hb : b ∉ Γ.metricBall v (p + twoSelectorModulus hf)) (hav : twoSelectorRel Γ f a v) :
    twoSelectorRel Γ f b v :=
  let ⟨u, hu0, huk, hugeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) a b
  huk ▸ twoSelectorRel_walk_left hf le_rfl (u := u) (fun i hi ↦ (hugeo.2 i hi).le)
    (fun _ hi ↦ geodesic_notMem_ball_of_endpoints_notMem hp hu0 huk hugeo hab ha hb hi) (hu0 ▸ hav)

/-- Right-handed counterpart of Claim 1 outside `B(v, p + twoSelectorModulus hf)`. -/
theorem twoSelectorRel_right_of_dist_le_of_notMem_metricBall {v a b : V} {p : ℕ} (hp : 0 < p)
    (hab : Γ.dist a b ≤ p) (ha : a ∉ Γ.metricBall v (p + twoSelectorModulus hf))
    (hb : b ∉ Γ.metricBall v (p + twoSelectorModulus hf)) (hva : twoSelectorRel Γ f v a) :
    twoSelectorRel Γ f v b :=
  let ⟨u, hu0, huk, hugeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) a b
  huk ▸ twoSelectorRel_walk_right hf le_rfl (u := u) (fun i hi ↦ (hugeo.2 i hi).le)
    (fun _ hi ↦ geodesic_notMem_ball_of_endpoints_notMem hp hu0 huk hugeo hab ha hb hi) (hu0 ▸ hva)

/-- Parameterized nearest-point upper bound along a bounded-step vertex sequence. -/
theorem dist_le_add_of_geodesicVertexPath_of_le {r p k m t : ℕ} {v : V} {z w : ℕ → V}
    (hr : twoSelectorModulus hf ≤ r) (hp : 0 < p) (hkm : k ≤ m)
    (hz_step : ∀ i < m, Γ.dist (z i) (z (i + 1)) ≤ p)
    (hv_min : ∀ i ≤ m, Γ.dist v (z k) ≤ Γ.dist v (z i)) (hw_geo : IsGeodesicVertexPath Γ w t)
    (hw0 : w 0 = v) (hwt : w t = z k) (h1 : ∀ i, k ≤ i → i ≤ m → p + r < Γ.dist (z 0) (z i))
    (h2 : ∀ i ≤ k, p + r < Γ.dist (z m) (z i)) (h3 : ∀ s ≤ t, w s ∉ Γ.metricBall (z 0) r)
    (h4 : ∀ s ≤ t, w s ∉ Γ.metricBall (z m) r) : Γ.dist v (z k) ≤ p + r := by
  by_contra! hgt
  have hz_v : ∀ i ≤ m, z i ∉ Γ.metricBall v (p + r) := fun i hi ↦
    notMem_metricBall_iff_lt_dist.mpr (hgt.trans_le (hv_min i hi))
  have hz0_ne : z 0 ≠ v := fun h ↦ hz_v 0 (Nat.zero_le m)
    (metricBall_mono ((Nat.le_add_right 0 r).trans (Nat.add_le_add_right hp.le r))
      (h ▸ Γ.self_mem_metricBall v 0))
  have hw_step : ∀ s < t, Γ.dist (w s) (w (s + 1)) ≤ 1 := fun s hs ↦ (hw_geo.2 s hs).le
  have ht_step : ∀ j < m - k, Γ.dist (z (k + j)) (z (k + (j + 1))) ≤ p := fun j hj ↦ by
    rw [← Nat.add_assoc]; exact hz_step (k + j) (by omega)
  have ht_z0 : ∀ j ≤ m - k, z (k + j) ∉ Γ.metricBall (z 0) (p + r) := fun j hj ↦
    notMem_metricBall_iff_lt_dist.mpr (h1 (k + j) (Nat.le_add_right k j) (by omega))
  have hr_step : ∀ j < k, Γ.dist (z (k - j)) (z (k - (j + 1))) ≤ p := fun j hj ↦ by
    rw [show k - j = k - (j + 1) + 1 by omega, Γ.dist_comm]; exact hz_step (k - (j + 1)) (by omega)
  have hr_zm : ∀ j ≤ k, z (k - j) ∉ Γ.metricBall (z m) (p + r) := fun j _ ↦
    notMem_metricBall_iff_lt_dist.mpr (h2 (k - j) (Nat.sub_le k j))
  rcases twoSelectorRel_or_symm hf hz0_ne with hz0v | hvz0
  · have hzm_v := twoSelectorRel_seq_left_of_le hf hr hz_step hz_v hz0v
    have hz0_zk := hwt ▸ twoSelectorRel_walk_right hf hr hw_step h3 (hw0 ▸ hz0v)
    have hzm_zk := hwt ▸ twoSelectorRel_walk_right hf hr hw_step h4 (hw0 ▸ hzm_v)
    exact twoSelectorRel_asymm
      (Nat.add_sub_of_le hkm ▸ twoSelectorRel_seq_right_of_le hf hr (z := fun j ↦ z (k + j))
        ht_step ht_z0 (by simpa using hz0_zk))
      (Nat.sub_self k ▸ twoSelectorRel_seq_right_of_le hf hr (z := fun j ↦ z (k - j))
        hr_step hr_zm (by simpa using hzm_zk))
  · have hv_zm := twoSelectorRel_seq_right_of_le hf hr hz_step hz_v hvz0
    have hzk_z0 := hwt ▸ twoSelectorRel_walk_left hf hr hw_step h3 (hw0 ▸ hvz0)
    have hzk_zm := hwt ▸ twoSelectorRel_walk_left hf hr hw_step h4 (hw0 ▸ hv_zm)
    exact twoSelectorRel_asymm
      (Nat.sub_self k ▸ twoSelectorRel_seq_left_of_le hf hr (z := fun j ↦ z (k - j))
        hr_step hr_zm (by simpa using hzk_zm))
      (Nat.add_sub_of_le hkm ▸ twoSelectorRel_seq_left_of_le hf hr (z := fun j ↦ z (k + j))
        ht_step ht_z0 (by simpa using hzk_z0))

/-- **Section 2, Claim 2**: nearest-point upper bound along a bounded-step vertex sequence. -/
theorem dist_le_add_twoSelectorModulus_of_geodesicVertexPath {p k m t : ℕ} {v : V} {z w : ℕ → V}
    (hp : 0 < p) (hkm : k ≤ m) (hz_step : ∀ i < m, Γ.dist (z i) (z (i + 1)) ≤ p)
    (hv_min : ∀ i ≤ m, Γ.dist v (z k) ≤ Γ.dist v (z i)) (hw_geo : IsGeodesicVertexPath Γ w t)
    (hw0 : w 0 = v) (hwt : w t = z k)
    (h1 : ∀ i, k ≤ i → i ≤ m → p + twoSelectorModulus hf < Γ.dist (z 0) (z i))
    (h2 : ∀ i ≤ k, p + twoSelectorModulus hf < Γ.dist (z m) (z i))
    (h3 : ∀ s ≤ t, w s ∉ Γ.metricBall (z 0) (p + twoSelectorModulus hf))
    (h4 : ∀ s ≤ t, w s ∉ Γ.metricBall (z m) (p + twoSelectorModulus hf)) :
    Γ.dist v (z k) ≤ p + twoSelectorModulus hf :=
  let hle := Nat.le_add_left (twoSelectorModulus hf) p
  dist_le_add_of_geodesicVertexPath_of_le hf le_rfl hp hkm hz_step hv_min hw_geo hw0 hwt h1 h2
    (fun s hs hmem ↦ h3 s hs (metricBall_mono hle hmem))
    (fun s hs hmem ↦ h4 s hs (metricBall_mono hle hmem))

/-- Parameterized endpoint-window localization under `r ≤ p` and `0 < p` (`q = 2 * (r + p) + 1`). -/
theorem le_or_le_add_of_le {r p j m : ℕ} {v : V} {z : ℕ → V} (hr : twoSelectorModulus hf ≤ r)
    (hrp : r ≤ p) (hp : 0 < p) (hjm : j ≤ m) (hz_step : ∀ i < m, Γ.dist (z i) (z (i + 1)) ≤ p)
    (hv_min : ∀ i ≤ m, Γ.dist v (z j) ≤ Γ.dist v (z i)) (hv_far : p + r < Γ.dist v (z j))
    (hz0_disj : ∀ i, (2 * (r + p) + 1) + 1 ≤ i → i ≤ m →
      z i ∉ Γ.metricBall (z 0) (p + r))
    (hzm_disj : ∀ i, i + (2 * (r + p) + 1) ≤ m → z i ∉ Γ.metricBall (z m) (p + r)) :
    j ≤ 2 * (r + p) + 1 ∨ m ≤ j + (2 * (r + p) + 1) := by
  by_contra! hmid
  rcases hmid with ⟨hqj, hjqm⟩
  obtain ⟨w, hw0, hwt, hw_geo⟩ := exists_isGeodesicVertexPath (Γ := Γ) v (z j)
  have h2r : 2 * r ≤ p + r := Nat.two_mul r ▸ Nat.add_le_add_right hrp r
  exact (hv_far.trans_le (dist_le_add_of_geodesicVertexPath_of_le hf hr hp hjm hz_step hv_min
    hw_geo hw0 hwt (fun i _ him ↦ notMem_metricBall_iff_lt_dist.mp (hz0_disj i (by omega) him))
    (fun i _ ↦ notMem_metricBall_iff_lt_dist.mp (hzm_disj i (by omega)))
    (fun _ hs hmem ↦ hz0_disj j hqj hjm
      (mem_metricBall_iff_dist_le.mpr ((dist_le_two_mul_of_geodesic_mem_ball hw_geo hw0 hwt
        (hv_min 0 (Nat.zero_le m)) hs hmem).trans h2r)))
    (fun _ hs hmem ↦ hzm_disj j (by omega)
      (mem_metricBall_iff_dist_le.mpr ((dist_le_two_mul_of_geodesic_mem_ball hw_geo hw0 hwt
        (hv_min m le_rfl) hs hmem).trans h2r))))).false

/-- Guarded-subtraction form of `le_or_le_add_of_le` when `2 * (r + p) + 1 ≤ m`. -/
theorem le_or_sub_le_of_le {r p j m : ℕ} {v : V} {z : ℕ → V} (hr : twoSelectorModulus hf ≤ r)
    (hrp : r ≤ p) (hp : 0 < p) (hqm : 2 * (r + p) + 1 ≤ m) (hjm : j ≤ m)
    (hz_step : ∀ i < m, Γ.dist (z i) (z (i + 1)) ≤ p)
    (hv_min : ∀ i ≤ m, Γ.dist v (z j) ≤ Γ.dist v (z i)) (hv_far : p + r < Γ.dist v (z j))
    (hz0_disj : ∀ i, (2 * (r + p) + 1) + 1 ≤ i → i ≤ m →
      z i ∉ Γ.metricBall (z 0) (p + r))
    (hzm_disj : ∀ i ≤ m - (2 * (r + p) + 1), z i ∉ Γ.metricBall (z m) (p + r)) :
    j ≤ 2 * (r + p) + 1 ∨ m - (2 * (r + p) + 1) ≤ j :=
  (le_or_le_add_of_le hf hr hrp hp hjm hz_step hv_min hv_far hz0_disj
    (fun i hi ↦ hzm_disj i ((Nat.le_sub_iff_add_le hqm).mpr hi))).imp id Nat.sub_le_of_le_add

/-- **Section 2, Claim 3** (for `r ≤ p`, including `p = 2r + 1`): endpoint-window localization
for `r = twoSelectorModulus hf`. -/
theorem le_or_le_add_of_twoSelectorModulus_le {p j m : ℕ} {v : V} {z : ℕ → V}
    (hrp : twoSelectorModulus hf ≤ p) (hp : 0 < p) (hjm : j ≤ m)
    (hz_step : ∀ i < m, Γ.dist (z i) (z (i + 1)) ≤ p)
    (hv_min : ∀ i ≤ m, Γ.dist v (z j) ≤ Γ.dist v (z i))
    (hv_far : p + twoSelectorModulus hf < Γ.dist v (z j))
    (hz0_disj : ∀ i, (2 * (twoSelectorModulus hf + p) + 1) + 1 ≤ i → i ≤ m →
      z i ∉ Γ.metricBall (z 0) (p + twoSelectorModulus hf))
    (hzm_disj : ∀ i, i + (2 * (twoSelectorModulus hf + p) + 1) ≤ m →
      z i ∉ Γ.metricBall (z m) (p + twoSelectorModulus hf)) :
    j ≤ 2 * (twoSelectorModulus hf + p) + 1 ∨ m ≤ j + (2 * (twoSelectorModulus hf + p) + 1) :=
  le_or_le_add_of_le hf le_rfl hrp hp hjm hz_step hv_min hv_far hz0_disj hzm_disj

/-- Guarded-subtraction corollary of Claim 3 under `q ≤ m`, concluding `j ≤ q` or `m - q ≤ j`. -/
theorem le_or_sub_le_of_twoSelectorModulus_le {p j m : ℕ} {v : V} {z : ℕ → V}
    (hrp : twoSelectorModulus hf ≤ p) (hp : 0 < p) (hqm : 2 * (twoSelectorModulus hf + p) + 1 ≤ m)
    (hjm : j ≤ m) (hz_step : ∀ i < m, Γ.dist (z i) (z (i + 1)) ≤ p)
    (hv_min : ∀ i ≤ m, Γ.dist v (z j) ≤ Γ.dist v (z i))
    (hv_far : p + twoSelectorModulus hf < Γ.dist v (z j))
    (hz0_disj : ∀ i, (2 * (twoSelectorModulus hf + p) + 1) + 1 ≤ i → i ≤ m →
      z i ∉ Γ.metricBall (z 0) (p + twoSelectorModulus hf))
    (hzm_disj : ∀ i ≤ m - (2 * (twoSelectorModulus hf + p) + 1),
      z i ∉ Γ.metricBall (z m) (p + twoSelectorModulus hf)) :
    j ≤ 2 * (twoSelectorModulus hf + p) + 1 ∨ m - (2 * (twoSelectorModulus hf + p) + 1) ≤ j :=
  le_or_sub_le_of_le hf le_rfl hrp hp hqm hjm hz_step hv_min hv_far hz0_disj hzm_disj

/-- Parameterized doubled-radius endpoint-window localization valid for all `0 < p`. -/
theorem le_or_le_add_of_ball_two_mul_disjoint_of_le {r p j m : ℕ} {v : V} {z : ℕ → V}
    (hr : twoSelectorModulus hf ≤ r) (hp : 0 < p) (hjm : j ≤ m)
    (hz_step : ∀ i < m, Γ.dist (z i) (z (i + 1)) ≤ p)
    (hv_min : ∀ i ≤ m, Γ.dist v (z j) ≤ Γ.dist v (z i)) (hv_far : p + r < Γ.dist v (z j))
    (hz0_disj : ∀ i, (2 * (r + p) + 1) + 1 ≤ i → i ≤ m →
      z i ∉ Γ.metricBall (z 0) (2 * (p + r)))
    (hzm_disj : ∀ i, i + (2 * (r + p) + 1) ≤ m → z i ∉ Γ.metricBall (z m) (2 * (p + r))) :
    j ≤ 2 * (r + p) + 1 ∨ m ≤ j + (2 * (r + p) + 1) := by
  by_contra! hmid
  rcases hmid with ⟨hqj, hjqm⟩
  obtain ⟨w, hw0, hwt, hw_geo⟩ := exists_isGeodesicVertexPath (Γ := Γ) v (z j)
  have hle := Nat.le_of_succ_le (show p + r + 1 ≤ 2 * (p + r) by linarith [hp])
  exact (hv_far.trans_le (dist_le_add_of_geodesicVertexPath_of_le hf hr hp hjm hz_step hv_min
    hw_geo hw0 hwt
    (fun i _ him ↦
      lt_of_le_of_lt hle (notMem_metricBall_iff_lt_dist.mp (hz0_disj i (by omega) him)))
    (fun i _ ↦ lt_of_le_of_lt hle (notMem_metricBall_iff_lt_dist.mp (hzm_disj i (by omega))))
    (fun _ hs hmem ↦ hz0_disj j hqj hjm (mem_metricBall_iff_dist_le.mpr
      (dist_le_two_mul_of_geodesic_mem_ball hw_geo hw0 hwt
        (hv_min 0 (Nat.zero_le m)) hs (metricBall_mono (Nat.le_add_left r p) hmem))))
    (fun _ hs hmem ↦ hzm_disj j (by omega) (mem_metricBall_iff_dist_le.mpr
      (dist_le_two_mul_of_geodesic_mem_ball hw_geo hw0 hwt
        (hv_min m le_rfl) hs (metricBall_mono (Nat.le_add_left r p) hmem)))))).false

/-- Doubled-radius endpoint-window localization valid for all `0 < p` without `r ≤ p`. -/
theorem le_or_le_add_of_ball_two_mul_disjoint {p j m : ℕ} {v : V} {z : ℕ → V} (hp : 0 < p)
    (hjm : j ≤ m) (hz_step : ∀ i < m, Γ.dist (z i) (z (i + 1)) ≤ p)
    (hv_min : ∀ i ≤ m, Γ.dist v (z j) ≤ Γ.dist v (z i))
    (hv_far : p + twoSelectorModulus hf < Γ.dist v (z j))
    (hz0_disj : ∀ i, (2 * (twoSelectorModulus hf + p) + 1) + 1 ≤ i → i ≤ m →
      z i ∉ Γ.metricBall (z 0) (2 * (p + twoSelectorModulus hf)))
    (hzm_disj : ∀ i, i + (2 * (twoSelectorModulus hf + p) + 1) ≤ m →
      z i ∉ Γ.metricBall (z m) (2 * (p + twoSelectorModulus hf))) :
    j ≤ 2 * (twoSelectorModulus hf + p) + 1 ∨ m ≤ j + (2 * (twoSelectorModulus hf + p) + 1) :=
  le_or_le_add_of_ball_two_mul_disjoint_of_le hf le_rfl hp hjm hz_step hv_min hv_far
    hz0_disj hzm_disj

end Claims

end WithSelector

end TournamentAndClaims

end Papers.arxiv_2104_10654

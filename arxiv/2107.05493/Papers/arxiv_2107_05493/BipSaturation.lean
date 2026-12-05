module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Magaud, "Integrating an Automated
   Prover for Projective Geometry as a New Tactic in the Coq Proof Assistant", arXiv:2107.05493,
   https://arxiv.org/abs/2107.05493, DOI: https://doi.org/10.4204/EPTCS.336.4. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05493.RankSpace

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Coq-to-Bip Statement Translation, `solve_using`, and Rank-Interval Saturation

This module formalizes the automated proving pipeline described in Sections 2–4 and
Appendix B (`main.tex:186-332, 452-511`) of Nicolas Magaud, *Integrating an Automated Prover
for Projective Geometry as a New Tactic in the Coq Proof Assistant* (`arXiv:2107.05493`,
PxTP 2021):

1. Formal representation of rank-equality goals (`CoqRankGoal`) and canonicalized prover
   inputs (`BipProblem`), together with statement translation (`translateGoal`) and the
   reordering soundness theorem (`solve_using_sound`, `main.tex:213-223, 290-324`).
2. Individual matroid rank-interval inference rules (`rule_5`, monotonicity, submodularity;
   `main.tex:191-195, 499-501`).
3. The `Bip` rank-interval saturation algorithm (`initTable`, `satStep`, `saturate`) on the
   powerset inclusion lattice of a finite point configuration, with proofs of rule soundness,
   unconditional termination at an exact fixed point, and end-to-end tactic soundness
   (`bip_prover_sound`, `bip_tactic_sound`).

## Main definitions

- `Papers.arxiv_2107_05493.RankConstraint`, `CoqRankGoal`, `BipConstraint`, `BipProblem`:
  source rank-equality goals and canonicalized `Bip` input/output problems.
- `Papers.arxiv_2107_05493.translateGoal`: harvests rank-equality hypotheses, drops
  non-rank hypotheses, and canonicalizes point lists into context introduction order.
- `Papers.arxiv_2107_05493.RankInterval`, `RankTable`, `initTable`, `satStep`, `saturate`:
  computable rank-interval saturation engine over `Finset (Fin n)`.

## Main results

- `Papers.arxiv_2107_05493.solve_using_sound`: validity of a reordered/canonicalized
  `BipProblem` implies validity of the original `CoqRankGoal` (`main.tex:311-324`).
- `Papers.arxiv_2107_05493.rule_5`: monotonicity lower-bound rule (`main.tex:500-501`).
- `Papers.arxiv_2107_05493.saturate_isFixedPoint`: `saturate P` unconditionally terminates at
  an exact fixed point of `satStep`.
- `Papers.arxiv_2107_05493.saturate_sound`: every rank interval in `saturate P` is sound
  with respect to every `ProjectiveRankSpace3D` model satisfying `P.hyps`.
- `Papers.arxiv_2107_05493.bip_prover_sound` and `bip_tactic_sound`: if rank-interval
  saturation pins the conclusion interval to `[k, k]`, the translated problem and original goal
  hold in every `ProjectiveRankSpace3D`.
-/

public section

namespace Papers.arxiv_2107_05493

/-! ### 1. Rank-Equality Goals, Translation, and `solve_using` (`main.tex:208-332`) -/

section Translation

/-- A raw rank-equality constraint `rk(pts) = val` over `n` point variables (`main.tex:216-217`),
preserving list order and possible duplicates as written in a Coq statement. -/
@[ext]
structure RankConstraint (n : ℕ) where
  /-- Point indices in the order written in the source statement. -/
  pts : List (Fin n)
  /-- Expected rank value. -/
  val : ℕ
  deriving DecidableEq

/-- A source proof goal over `n` point variables (`main.tex:213-223`), consisting of an
arbitrary extra-hypothesis domain `extraDomain : Set (Fin n → Point)` (dropped during
translation), harvested rank-equality hypotheses `rankHyps`, and a rank-equality conclusion
`concl`. -/
structure CoqRankGoal (Point : Type*) (n : ℕ) where
  /-- Admissible point assignments satisfying arbitrary non-rank hypotheses in the context
  (dropped by the translator). -/
  extraDomain : Set (Fin n → Point)
  /-- Harvested hypotheses of the form `rk(e) = k`. -/
  rankHyps : List (RankConstraint n)
  /-- Target conclusion `rk(g) = k`. -/
  concl : RankConstraint n

/-- Validity of a `CoqRankGoal` in a list matroid `M`. -/
def CoqRankGoal.Valid {Point : Type*} {n : ℕ} (M : ListMatroid Point)
    (G : CoqRankGoal Point n) : Prop :=
  ∀ env : Fin n → Point,
    env ∈ G.extraDomain →
    (∀ c ∈ G.rankHyps, M.rk (c.pts.map env) = c.val) →
    M.rk (G.concl.pts.map env) = G.concl.val

/-- Canonical list representation of a subset `A : Finset (Fin n)`, ordered strictly according
to the context introduction order `0 < 1 < ... < n - 1` (`main.tex:291-294, 315-316`). -/
def canonicalList {n : ℕ} (A : Finset (Fin n)) : List (Fin n) :=
  A.sort (· ≤ ·)

/-- Membership characterization of `canonicalList`. -/
@[simp]
lemma mem_canonicalList {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    i ∈ canonicalList A ↔ i ∈ A :=
  Finset.mem_sort (· ≤ ·)

/-- Length of `canonicalList A` equals `A.card`. -/
@[simp]
lemma length_canonicalList {n : ℕ} (A : Finset (Fin n)) :
    (canonicalList A).length = A.card :=
  Finset.length_sort (· ≤ ·)

/-- `canonicalList ∅ = []`. -/
@[simp]
lemma canonicalList_empty {n : ℕ} : canonicalList (∅ : Finset (Fin n)) = [] := by
  simp [canonicalList]

/-- Mapping an environment over any list `pts` is `EquivList`-equivalent to mapping over the
canonicalized list `canonicalList pts.toFinset`. -/
lemma equivList_map_canonicalList {Point : Type*} {n : ℕ} (env : Fin n → Point)
    (pts : List (Fin n)) :
    EquivList (pts.map env) ((canonicalList pts.toFinset).map env) := by
  rw [equivList_iff]
  intro x
  simp only [List.mem_map, mem_canonicalList, List.mem_toFinset]

/-- In any `ListMatroid`, reordering points to `canonicalList` preserves rank (`main.tex:312-319`).
-/
theorem rk_map_eq_rk_canonicalList {Point : Type*} {n : ℕ} (M : ListMatroid Point)
    (env : Fin n → Point) (pts : List (Fin n)) :
    M.rk (pts.map env) = M.rk ((canonicalList pts.toFinset).map env) :=
  M.rk_compat _ _ (equivList_map_canonicalList env pts)

/-- Evaluating `M.rk` on `(canonicalList A).map env` equals evaluating on `pts.map env` for any
list `pts` with `pts.toFinset = A`. -/
theorem rk_map_canonicalList_eq {Point : Type*} {n : ℕ} (M : ListMatroid Point)
    (env : Fin n → Point) {A : Finset (Fin n)} {pts : List (Fin n)} (h : pts.toFinset = A) :
    M.rk ((canonicalList A).map env) = M.rk (pts.map env) := by
  rw [← h]
  exact (rk_map_eq_rk_canonicalList M env pts).symm

/-- A canonicalized rank-equality constraint `rk(pts) = val` in `Bip` input/output format,
identifying point sets with `Finset (Fin n)` (`main.tex:248-255, 290-306`). -/
@[ext]
structure BipConstraint (n : ℕ) where
  /-- Canonical set of point indices (ordered by `canonicalList`). -/
  pts : Finset (Fin n)
  /-- Expected rank value. -/
  val : ℕ
  deriving DecidableEq

/-- A canonicalized `Bip` prover problem over `n` points (`main.tex:240-258`). -/
@[ext]
structure BipProblem (n : ℕ) where
  /-- Canonicalized rank-equality hypotheses. -/
  hyps : List (BipConstraint n)
  /-- Canonicalized rank-equality conclusion. -/
  concl : BipConstraint n
  deriving DecidableEq

/-- Predicate asserting that an assignment `env : Fin n → Point` satisfies all hypotheses of a
`BipProblem` in a list matroid `M`. -/
def BipProblem.SatisfiesHyps {Point : Type*} {n : ℕ} (M : ListMatroid Point)
    (env : Fin n → Point) (P : BipProblem n) : Prop :=
  ∀ c ∈ P.hyps, M.rk ((canonicalList c.pts).map env) = c.val

/-- Characterization of `BipProblem.SatisfiesHyps`. -/
lemma BipProblem.satisfiesHyps_iff {Point : Type*} {n : ℕ} {M : ListMatroid Point}
    {env : Fin n → Point} {P : BipProblem n} :
    P.SatisfiesHyps M env ↔ ∀ c ∈ P.hyps, M.rk ((canonicalList c.pts).map env) = c.val :=
  Iff.rfl

/-- Validity of a `BipProblem` in a list matroid `M`. -/
def BipProblem.Valid {Point : Type*} {n : ℕ} (M : ListMatroid Point)
    (P : BipProblem n) : Prop :=
  ∀ env : Fin n → Point,
    P.SatisfiesHyps M env →
    M.rk ((canonicalList P.concl.pts).map env) = P.concl.val

/-- Characterization of `BipProblem.Valid`. -/
lemma BipProblem.valid_iff {Point : Type*} {n : ℕ} {M : ListMatroid Point}
    {P : BipProblem n} :
    P.Valid M ↔
      ∀ env : Fin n → Point,
        P.SatisfiesHyps M env →
        M.rk ((canonicalList P.concl.pts).map env) = P.concl.val :=
  Iff.rfl

/-- Translation of a `CoqRankGoal` into a canonical `BipProblem` (`main.tex:213-223`): drops
all non-rank hypotheses and canonicalizes every point list to its `Finset` of point indices. -/
def translateGoal {Point : Type*} {n : ℕ} (G : CoqRankGoal Point n) : BipProblem n where
  hyps := G.rankHyps.map fun c ↦ ⟨c.pts.toFinset, c.val⟩
  concl := ⟨G.concl.pts.toFinset, G.concl.val⟩

/-- Hypotheses list of `translateGoal G`. -/
@[simp]
lemma translateGoal_hyps {Point : Type*} {n : ℕ} (G : CoqRankGoal Point n) :
    (translateGoal G).hyps = G.rankHyps.map fun c ↦ ⟨c.pts.toFinset, c.val⟩ := by
  rfl

/-- Conclusion constraint of `translateGoal G`. -/
@[simp]
lemma translateGoal_concl {Point : Type*} {n : ℕ} (G : CoqRankGoal Point n) :
    (translateGoal G).concl = ⟨G.concl.pts.toFinset, G.concl.val⟩ := by
  rfl

/-- Soundness of the `solve_using` point-and-hypothesis reordering step (`main.tex:311-324`):
if a canonicalized `BipProblem` `P` is valid in `M`, every hypothesis of `P` matches some
rank hypothesis of `G` up to point reordering, and `P.concl` matches `G.concl` up to point
reordering, then `G` is valid in `M`. -/
theorem solve_using_sound {Point : Type*} {n : ℕ} {M : ListMatroid Point}
    {G : CoqRankGoal Point n} {P : BipProblem n}
    (hhyps : ∀ c ∈ P.hyps, ∃ c' ∈ G.rankHyps, c'.pts.toFinset = c.pts ∧ c'.val = c.val)
    (hconcl_pts : G.concl.pts.toFinset = P.concl.pts)
    (hconcl_val : G.concl.val = P.concl.val)
    (hP : P.Valid M) :
    G.Valid M := by
  intro env _ hGrank
  have hPenv : P.SatisfiesHyps M env := by
    intro c hc
    obtain ⟨c', hc'G, hpts, hval⟩ := hhyps c hc
    have hr := hGrank c' hc'G
    rw [rk_map_eq_rk_canonicalList M env c'.pts, hpts, hval] at hr
    exact hr
  have hres := hP env hPenv
  rw [rk_map_eq_rk_canonicalList M env G.concl.pts, hconcl_pts, hconcl_val]
  exact hres

/-- Soundness of `translateGoal`: validity of `translateGoal G` implies validity of `G`. -/
theorem translateGoal_sound {Point : Type*} {n : ℕ} {M : ListMatroid Point}
    {G : CoqRankGoal Point n} (hT : (translateGoal G).Valid M) :
    G.Valid M := by
  refine solve_using_sound (P := translateGoal G) ?_ rfl rfl hT
  intro c hc
  simp only [translateGoal, List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  exact ⟨c', hc', rfl, rfl⟩

/-- When a `CoqRankGoal` has no non-rank hypotheses (`extraDomain = Set.univ`), `translateGoal`
is both sound and complete (`G` is valid iff `translateGoal G` is valid). -/
theorem translateGoal_valid_iff_of_no_extra {Point : Type*} {n : ℕ} {M : ListMatroid Point}
    {G : CoqRankGoal Point n} (hno : G.extraDomain = Set.univ) :
    G.Valid M ↔ (translateGoal G).Valid M := by
  refine ⟨fun hG env hP ↦ ?_, translateGoal_sound⟩
  have hGrank : ∀ c ∈ G.rankHyps, M.rk (c.pts.map env) = c.val := by
    intro c hc
    rw [rk_map_eq_rk_canonicalList M env c.pts]
    exact hP ⟨c.pts.toFinset, c.val⟩ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hres := hG env (hno ▸ Set.mem_univ env) hGrank
  rw [rk_map_eq_rk_canonicalList M env G.concl.pts] at hres
  exact hres

end Translation

/-! ### 2. Individual Matroid Rewrite Rules (`main.tex:191-195, 499-501`) -/

section RewriteRules

variable {Point : Type*}

/-- Monotonicity lower-bound rule `rule_5` from `pprove_ex2.v` (`main.tex:500-501`):
if `m₁ ≤ rk X`, `m₂ ≤ m₁`, and `X ⊆ Y`, then `m₂ ≤ rk Y`. -/
theorem rule_5 (M : ListMatroid Point) (X Y : List Point) (m₁ m₂ : ℕ)
    (hX : m₁ ≤ M.rk X) (hcomp : m₂ ≤ m₁) (hincl : X ⊆ Y) :
    m₂ ≤ M.rk Y :=
  (hcomp.trans hX).trans (M.matroid2 X Y hincl)

/-- Monotonicity upper-bound rule: if `rk Y ≤ M₁`, `M₁ ≤ M₂`, and `X ⊆ Y`, then `rk X ≤ M₂`. -/
theorem rule_mono_max (M : ListMatroid Point) (X Y : List Point) (M₁ M₂ : ℕ)
    (hY : M.rk Y ≤ M₁) (hcomp : M₁ ≤ M₂) (hincl : X ⊆ Y) :
    M.rk X ≤ M₂ :=
  ((M.matroid2 X Y hincl).trans hY).trans hcomp

/-- Submodularity lower-bound rule: lower bounds on `X ++ Y` and `X ∩ Y` together with an upper
bound on `Y` yield a lower bound on `X`. -/
theorem rule_submod_min (M : ListMatroid Point) (X Y Z : List Point) (mU mI MY : ℕ)
    (hZ : ∀ a : Point, a ∈ Z ↔ a ∈ X ∧ a ∈ Y)
    (hU : mU ≤ M.rk (X ++ Y)) (hI : mI ≤ M.rk Z) (hY : M.rk Y ≤ MY) :
    mU + mI - MY ≤ M.rk X := by
  have hsub := M.matroid3 X Y Z hZ
  omega

/-- Submodularity upper-bound rule for unions: upper bounds on `X` and `Y` together with a lower
bound on `X ∩ Y` yield an upper bound on `X ++ Y`. -/
theorem rule_submod_max_union (M : ListMatroid Point) (X Y Z : List Point) (MX MY mI : ℕ)
    (hZ : ∀ a : Point, a ∈ Z ↔ a ∈ X ∧ a ∈ Y)
    (hX : M.rk X ≤ MX) (hY : M.rk Y ≤ MY) (hI : mI ≤ M.rk Z) :
    M.rk (X ++ Y) ≤ MX + MY - mI := by
  have hsub := M.matroid3 X Y Z hZ
  omega

/-- Submodularity upper-bound rule for intersections: upper bounds on `X` and `Y` together with
a lower bound on `X ++ Y` yield an upper bound on `X ∩ Y`. -/
theorem rule_submod_max_inter (M : ListMatroid Point) (X Y Z : List Point) (MX MY mU : ℕ)
    (hZ : ∀ a : Point, a ∈ Z ↔ a ∈ X ∧ a ∈ Y)
    (hX : M.rk X ≤ MX) (hY : M.rk Y ≤ MY) (hU : mU ≤ M.rk (X ++ Y)) :
    M.rk Z ≤ MX + MY - mU := by
  have hsub := M.matroid3 X Y Z hZ
  omega

end RewriteRules

/-! ### 3. The `Bip` Rank-Interval Saturation Engine (`main.tex:186-201`) -/

section Saturation

/-- A rank interval `[lo, hi]` attached to a subset of the point powerset in `Bip`
(`main.tex:188-195`). -/
@[ext]
structure RankInterval where
  /-- Lower bound on the rank. -/
  lo : ℕ
  /-- Upper bound on the rank. -/
  hi : ℕ
  deriving DecidableEq

/-- Soundness of a `RankInterval` with respect to an actual rank value `v : ℕ`. -/
def RankInterval.Sound (v : ℕ) (I : RankInterval) : Prop :=
  I.lo ≤ v ∧ v ≤ I.hi

/-- Tightening an interval with an exact rank equality `rk = k`. -/
def RankInterval.intersectEq (I : RankInterval) (k : ℕ) : RankInterval :=
  ⟨max I.lo k, min I.hi k⟩

/-- Soundness of `RankInterval.intersectEq`. -/
lemma RankInterval.Sound.intersectEq {v k : ℕ} {I : RankInterval}
    (hI : I.Sound v) (hk : v = k) : (I.intersectEq k).Sound v := by
  subst hk
  exact ⟨max_le hI.1 le_rfl, le_min hI.2 le_rfl⟩

/-- A valuation of the powerset inclusion lattice `Finset (Fin n)` by rank intervals
(`main.tex:188-195`). -/
abbrev RankTable (n : ℕ) := Finset (Fin n) → RankInterval

/-- Soundness of a `RankTable n` with respect to a `ProjectiveRankSpace3D` model `S` and point
assignment `env : Fin n → Point`. -/
def RankTable.Sound {Point : Type*} {n : ℕ} (S : ProjectiveRankSpace3D Point)
    (env : Fin n → Point) (T : RankTable n) : Prop :=
  ∀ A : Finset (Fin n), (T A).Sound (S.rk ((canonicalList A).map env))

/-- Initial base valuation before applying problem hypotheses (`main.tex:189-191`):
`∅` has interval `[0, 0]`, and every nonempty subset `A` has interval `[1, min |A| 4]`. -/
def baseTable (n : ℕ) : RankTable n :=
  fun A ↦ if A = ∅ then ⟨0, 0⟩ else ⟨1, min A.card 4⟩

/-- Apply a single hypothesis `(A, k)` to a `RankTable`. -/
def applyHyp {n : ℕ} (T : RankTable n) (c : BipConstraint n) : RankTable n :=
  fun A ↦ if A = c.pts then (T A).intersectEq c.val else T A

/-- Initial `RankTable` for a `BipProblem n`: starts from `baseTable n` and incorporates all
hypotheses in `P.hyps`. -/
def initTable {n : ℕ} (P : BipProblem n) : RankTable n :=
  P.hyps.foldl applyHyp (baseTable n)

/-- `baseTable n` is sound in every `ProjectiveRankSpace3D` under every point assignment. -/
theorem baseTable_sound {Point : Type*} {n : ℕ} (S : ProjectiveRankSpace3D Point)
    (env : Fin n → Point) : (baseTable n).Sound S env := by
  intro A
  unfold baseTable
  by_cases hA : A = ∅
  · subst hA
    simp [RankInterval.Sound]
  · simp only [hA, ↓reduceIte, RankInterval.Sound]
    have hne : (canonicalList A).map env ≠ [] := by
      intro hnil
      have hlen := congr_arg List.length hnil
      simp only [List.length_map, length_canonicalList, List.length_nil,
        Finset.card_eq_zero] at hlen
      exact hA hlen
    refine ⟨S.rk_pos_of_ne_nil hne, le_min ?_ (S.rk_upper_dim _)⟩
    have hcard := S.matroid1_b ((canonicalList A).map env)
    simpa only [List.length_map, length_canonicalList] using hcard

private lemma foldl_applyHyp_sound {Point : Type*} {n : ℕ} (S : ProjectiveRankSpace3D Point)
    (env : Fin n → Point) (hs : List (BipConstraint n)) (T : RankTable n)
    (hT : T.Sound S env)
    (hhs : ∀ c ∈ hs, S.rk ((canonicalList c.pts).map env) = c.val) :
    (hs.foldl applyHyp T).Sound S env := by
  induction hs generalizing T with
  | nil => exact hT
  | cons c cs ih =>
    simp only [List.foldl_cons]
    refine ih (applyHyp T c) ?_ (fun c' hc' ↦ hhs c' (List.mem_cons_of_mem c hc'))
    intro A
    unfold applyHyp
    by_cases hAc : A = c.pts
    · subst hAc
      simp only [↓reduceIte]
      exact (hT c.pts).intersectEq (hhs c List.mem_cons_self)
    · simp only [hAc, ↓reduceIte]
      exact hT A

/-- `initTable P` is sound whenever `env` satisfies all hypotheses of `P`. -/
theorem initTable_sound {Point : Type*} {n : ℕ} {S : ProjectiveRankSpace3D Point}
    {env : Fin n → Point} {P : BipProblem n}
    (hhyps : P.SatisfiesHyps S.toListMatroid env) :
    (initTable P).Sound S env :=
  foldl_applyHyp_sound S env P.hyps (baseTable n) (baseTable_sound S env) hhyps

private lemma foldl_applyHyp_tightens {n : ℕ} (hs : List (BipConstraint n)) (T : RankTable n)
    (A : Finset (Fin n)) :
    (T A).lo ≤ (hs.foldl applyHyp T A).lo ∧ (hs.foldl applyHyp T A).hi ≤ (T A).hi := by
  induction hs generalizing T with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hstep : (T A).lo ≤ (applyHyp T c A).lo ∧ (applyHyp T c A).hi ≤ (T A).hi := by
      unfold applyHyp
      by_cases hAc : A = c.pts
      · simp [hAc, RankInterval.intersectEq]
      · simp [hAc]
    have hrest := ih (applyHyp T c)
    exact ⟨hstep.1.trans hrest.1, hrest.2.trans hstep.2⟩

private lemma foldl_applyHyp_mem {n : ℕ} (hs : List (BipConstraint n)) (T : RankTable n)
    {c : BipConstraint n} (hc : c ∈ hs) :
    c.val ≤ (hs.foldl applyHyp T c.pts).lo ∧ (hs.foldl applyHyp T c.pts).hi ≤ c.val := by
  induction hs generalizing T with
  | nil => cases hc
  | cons c' cs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | hmem
    · have hcur : c.val ≤ (applyHyp T c c.pts).lo ∧ (applyHyp T c c.pts).hi ≤ c.val := by
        simp [applyHyp, RankInterval.intersectEq]
      have hrest := foldl_applyHyp_tightens cs (applyHyp T c) c.pts
      exact ⟨hcur.1.trans hrest.1, hrest.2.trans hcur.2⟩
    · exact ih (applyHyp T c') hmem

/-- Every hypothesis `c ∈ P.hyps` enforces `c.val ≤ (initTable P c.pts).lo`. -/
theorem le_initTable_lo_of_mem_hyps {n : ℕ} {P : BipProblem n} {c : BipConstraint n}
    (hc : c ∈ P.hyps) : c.val ≤ (initTable P c.pts).lo :=
  (foldl_applyHyp_mem P.hyps (baseTable n) hc).1

/-- Every hypothesis `c ∈ P.hyps` enforces `(initTable P c.pts).hi ≤ c.val`. -/
theorem initTable_hi_le_of_mem_hyps {n : ℕ} {P : BipProblem n} {c : BipConstraint n}
    (hc : c ∈ P.hyps) : (initTable P c.pts).hi ≤ c.val :=
  (foldl_applyHyp_mem P.hyps (baseTable n) hc).2

/-- Every subset `A` satisfies `(initTable P A).hi ≤ A.card`. -/
theorem initTable_hi_le_card {n : ℕ} (P : BipProblem n) (A : Finset (Fin n)) :
    (initTable P A).hi ≤ A.card := by
  have h1 := (foldl_applyHyp_tightens P.hyps (baseTable n) A).2
  refine h1.trans ?_
  unfold baseTable
  by_cases hA : A = ∅
  · subst hA; simp
  · simp [hA]

/-- Every nonempty subset `A` satisfies `1 ≤ (initTable P A).lo`. -/
theorem le_initTable_lo_of_nonempty {n : ℕ} (P : BipProblem n) {A : Finset (Fin n)}
    (hA : A.Nonempty) : 1 ≤ (initTable P A).lo := by
  have h1 := (foldl_applyHyp_tightens P.hyps (baseTable n) A).1
  refine le_trans ?_ h1
  unfold baseTable
  simp [hA.ne_empty]

/-- One lower-bound tightening pass for subset `A` using monotonicity (`rule_5`) and
submodularity (`rule_submod_min`), capped at `5` (above the 3D upper bound `4`) so potential
termination holds unconditionally even on inconsistent inputs. -/
def stepLo {n : ℕ} (T : RankTable n) (A : Finset (Fin n)) : ℕ :=
  let raw := Finset.univ.sup fun B : Finset (Fin n) ↦
    max (if B ⊆ A then (T B).lo else 0)
        ((T (A ∪ B)).lo + (T (A ∩ B)).lo - (T B).hi)
  max (T A).lo (min raw 5)

/-- One upper-bound tightening pass for subset `A` using monotonicity (`rule_mono_max`) and
submodularity for unions (`rule_submod_max_union`) and intersections (`rule_submod_max_inter`). -/
def stepHi {n : ℕ} (T : RankTable n) (A : Finset (Fin n)) : ℕ :=
  let hMono := Finset.univ.fold min (T A).hi fun B : Finset (Fin n) ↦
    if A ⊆ B then (T B).hi else (T A).hi
  let hUnion := A.powerset.fold min hMono fun X ↦
    A.powerset.fold min hMono fun Y ↦
      if X ∪ Y = A then (T X).hi + (T Y).hi - (T (X ∩ Y)).lo else hMono
  let hInter := Aᶜ.powerset.fold min hUnion fun S ↦
    Aᶜ.powerset.fold min hUnion fun U ↦
      (T (A ∪ S)).hi + (T (A ∪ U)).hi - (T (A ∪ S ∪ U)).lo
  hInter

/-- One full saturation pass of `Bip` over the powerset inclusion lattice (`main.tex:191-195`). -/
def satStep {n : ℕ} (T : RankTable n) : RankTable n :=
  fun A ↦ ⟨stepLo T A, stepHi T A⟩

private lemma rk_canonicalList_mono {Point : Type*} {n : ℕ} (M : ListMatroid Point)
    (env : Fin n → Point) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    M.rk ((canonicalList A).map env) ≤ M.rk ((canonicalList B).map env) := by
  refine M.matroid2 _ _ ?_
  intro x hx
  simp only [List.mem_map, mem_canonicalList] at hx ⊢
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨i, hAB hi, rfl⟩

private lemma rk_canonicalList_submod {Point : Type*} {n : ℕ} (M : ListMatroid Point)
    (env : Fin n → Point) (A B : Finset (Fin n)) :
    M.rk ((canonicalList (A ∪ B)).map env) + M.rk ((canonicalList (A ∩ B)).map env) ≤
      M.rk ((canonicalList A).map env) + M.rk ((canonicalList B).map env) := by
  classical
  have hU : M.rk ((canonicalList (A ∪ B)).map env) =
      M.rk ((canonicalList A).map env ++ (canonicalList B).map env) := by
    refine M.rk_eq_of_mem_iff fun x ↦ ?_
    simp only [List.mem_map, mem_canonicalList, Finset.mem_union, List.mem_append]
    constructor
    · rintro ⟨i, hiA | hiB, rfl⟩
      · exact Or.inl ⟨i, hiA, rfl⟩
      · exact Or.inr ⟨i, hiB, rfl⟩
    · rintro (⟨i, hiA, rfl⟩ | ⟨i, hiB, rfl⟩)
      · exact ⟨i, Or.inl hiA, rfl⟩
      · exact ⟨i, Or.inr hiB, rfl⟩
  have hI : M.rk ((canonicalList (A ∩ B)).map env) ≤
      M.rk (listInter ((canonicalList A).map env) ((canonicalList B).map env)) := by
    refine M.matroid2 _ _ ?_
    intro x hx
    simp only [List.mem_map, mem_canonicalList, Finset.mem_inter, mem_listInter] at hx ⊢
    obtain ⟨i, ⟨hiA, hiB⟩, rfl⟩ := hx
    exact ⟨⟨i, hiA, rfl⟩, ⟨i, hiB, rfl⟩⟩
  have hsub := M.matroid3_listInter ((canonicalList A).map env) ((canonicalList B).map env)
  omega

private lemma le_finset_fold_min {α : Type*} (s : Finset α) (init : ℕ) (f : α → ℕ) (v : ℕ)
    (hinit : v ≤ init) (hf : ∀ x ∈ s, v ≤ f x) :
    v ≤ s.fold min init f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hinit
  | @insert a s has ih =>
    rw [Finset.fold_insert has]
    exact le_min (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

private lemma finset_fold_min_le_init {α : Type*} (s : Finset α) (init : ℕ) (f : α → ℕ) :
    s.fold min init f ≤ init := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.fold_insert has]
    exact (min_le_right _ _).trans ih

private lemma finset_fold_min_le_of_mem {α : Type*} (s : Finset α) (init : ℕ) (f : α → ℕ)
    {x : α} (hx : x ∈ s) :
    s.fold min init f ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty x hx).elim
  | @insert a s has ih =>
    rw [Finset.fold_insert has]
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hxs)

/-- `satStep` monotonically tightens every interval (`lo` non-decreasing, `hi` non-increasing). -/
theorem satStep_tightens {n : ℕ} (T : RankTable n) (A : Finset (Fin n)) :
    (T A).lo ≤ (satStep T A).lo ∧ (satStep T A).hi ≤ (T A).hi := by
  refine ⟨le_max_left _ _, ?_⟩
  change stepHi T A ≤ (T A).hi
  unfold stepHi
  refine (finset_fold_min_le_init _ _ _).trans ?_
  refine (finset_fold_min_le_init _ _ _).trans ?_
  exact finset_fold_min_le_init _ _ _

/-- Monotonicity lower-bound firing lemma for `satStep`: if `B ⊆ A`, then
`min (T B).lo 5 ≤ (satStep T A).lo`. -/
theorem satStep_lo_ge_mono {n : ℕ} (T : RankTable n) {A B : Finset (Fin n)}
    (hBA : B ⊆ A) : min (T B).lo 5 ≤ (satStep T A).lo := by
  change min (T B).lo 5 ≤ stepLo T A
  unfold stepLo
  refine le_trans ?_ (le_max_right _ _)
  refine min_le_min_right 5 ?_
  have hle :
      max (if B ⊆ A then (T B).lo else 0) ((T (A ∪ B)).lo + (T (A ∩ B)).lo - (T B).hi) ≤
        Finset.univ.sup fun B' : Finset (Fin n) ↦
          max (if B' ⊆ A then (T B').lo else 0)
            ((T (A ∪ B')).lo + (T (A ∩ B')).lo - (T B').hi) :=
    Finset.le_sup (f := fun B' : Finset (Fin n) ↦
      max (if B' ⊆ A then (T B').lo else 0)
        ((T (A ∪ B')).lo + (T (A ∩ B')).lo - (T B').hi)) (Finset.mem_univ B)
  have hleft : (T B).lo ≤
      max (if B ⊆ A then (T B).lo else 0) ((T (A ∪ B)).lo + (T (A ∩ B)).lo - (T B).hi) := by
    simp [hBA]
  exact hleft.trans hle

/-- Submodularity lower-bound firing lemma for `satStep`: for any `A, B`,
`min ((T (A ∪ B)).lo + (T (A ∩ B)).lo - (T B).hi) 5 ≤ (satStep T A).lo`. -/
theorem satStep_lo_ge_submod {n : ℕ} (T : RankTable n) (A B : Finset (Fin n)) :
    min ((T (A ∪ B)).lo + (T (A ∩ B)).lo - (T B).hi) 5 ≤ (satStep T A).lo := by
  change min ((T (A ∪ B)).lo + (T (A ∩ B)).lo - (T B).hi) 5 ≤ stepLo T A
  unfold stepLo
  refine le_trans ?_ (le_max_right _ _)
  refine min_le_min_right 5 ?_
  have hle :
      max (if B ⊆ A then (T B).lo else 0) ((T (A ∪ B)).lo + (T (A ∩ B)).lo - (T B).hi) ≤
        Finset.univ.sup fun B' : Finset (Fin n) ↦
          max (if B' ⊆ A then (T B').lo else 0)
            ((T (A ∪ B')).lo + (T (A ∩ B')).lo - (T B').hi) :=
    Finset.le_sup (f := fun B' : Finset (Fin n) ↦
      max (if B' ⊆ A then (T B').lo else 0)
        ((T (A ∪ B')).lo + (T (A ∩ B')).lo - (T B').hi)) (Finset.mem_univ B)
  exact (le_max_right _ _).trans hle

/-- `satStep` preserves soundness with respect to every `ProjectiveRankSpace3D` model. -/
theorem satStep_sound {Point : Type*} {n : ℕ} {S : ProjectiveRankSpace3D Point}
    {env : Fin n → Point} {T : RankTable n} (hT : T.Sound S env) :
    (satStep T).Sound S env := by
  intro A
  constructor
  · change stepLo T A ≤ S.rk ((canonicalList A).map env)
    unfold stepLo
    refine max_le (hT A).1 ?_
    refine (min_le_left _ 5).trans ?_
    refine Finset.sup_le fun B _ ↦ max_le ?_ ?_
    · by_cases hBA : B ⊆ A
      · simp only [hBA, ↓reduceIte]
        exact (hT B).1.trans (rk_canonicalList_mono S.toListMatroid env hBA)
      · simp only [hBA, ↓reduceIte]
        exact Nat.zero_le _
    · have hsub := rk_canonicalList_submod S.toListMatroid env A B
      have hU := (hT (A ∪ B)).1
      have hI := (hT (A ∩ B)).1
      have hB := (hT B).2
      omega
  · change S.rk ((canonicalList A).map env) ≤ stepHi T A
    unfold stepHi
    let mMono := Finset.univ.fold min (T A).hi fun B : Finset (Fin n) ↦
      if A ⊆ B then (T B).hi else (T A).hi
    have hMono : S.rk ((canonicalList A).map env) ≤ mMono := by
      refine le_finset_fold_min _ _ _ _ (hT A).2 fun B _ ↦ ?_
      by_cases hAB : A ⊆ B
      · simp only [hAB, ↓reduceIte]
        exact (rk_canonicalList_mono S.toListMatroid env hAB).trans (hT B).2
      · simp only [hAB, ↓reduceIte]
        exact (hT A).2
    let mUnion := A.powerset.fold min mMono fun X ↦
      A.powerset.fold min mMono fun Y ↦
        if X ∪ Y = A then (T X).hi + (T Y).hi - (T (X ∩ Y)).lo else mMono
    have hUnion : S.rk ((canonicalList A).map env) ≤ mUnion := by
      refine le_finset_fold_min _ _ _ _ hMono fun X _ ↦ ?_
      refine le_finset_fold_min _ _ _ _ hMono fun Y _ ↦ ?_
      by_cases hXY : X ∪ Y = A
      · simp only [hXY, ↓reduceIte]
        have hsub := rk_canonicalList_submod S.toListMatroid env X Y
        rw [hXY] at hsub
        have hX := (hT X).2
        have hY := (hT Y).2
        have hI := (hT (X ∩ Y)).1
        omega
      · simp only [hXY, ↓reduceIte]
        exact hMono
    refine le_finset_fold_min _ _ _ _ hUnion fun S₁ _ ↦ ?_
    refine le_finset_fold_min _ _ _ _ hUnion fun U₁ _ ↦ ?_
    have hsub := rk_canonicalList_submod S.toListMatroid env (A ∪ S₁) (A ∪ U₁)
    have hunion_eq : (A ∪ S₁) ∪ (A ∪ U₁) = A ∪ S₁ ∪ U₁ := by
      ext i; simp only [Finset.mem_union]; tauto
    have hinter_sup : A ⊆ (A ∪ S₁) ∩ (A ∪ U₁) := by
      intro i hi; simp [hi]
    have hA_le := rk_canonicalList_mono S.toListMatroid env hinter_sup
    rw [hunion_eq] at hsub
    have hX := (hT (A ∪ S₁)).2
    have hY := (hT (A ∪ U₁)).2
    have hU := (hT (A ∪ S₁ ∪ U₁)).1
    omega

/-- Potential function on `RankTable n` measuring remaining tightening capacity. -/
def tableMeasure {n : ℕ} (T : RankTable n) : ℕ :=
  ∑ A : Finset (Fin n), ((5 - min (T A).lo 5) + (T A).hi)

private lemma stepLo_eq_of_ge_five {n : ℕ} (T : RankTable n) (A : Finset (Fin n))
    (h5 : 5 ≤ (T A).lo) : stepLo T A = (T A).lo := by
  unfold stepLo
  exact max_eq_left ((min_le_right _ 5).trans h5)

private lemma stepLo_le_five_of_le_five {n : ℕ} (T : RankTable n) (A : Finset (Fin n))
    (h5 : (T A).lo ≤ 5) : stepLo T A ≤ 5 := by
  unfold stepLo
  exact max_le h5 (min_le_right _ 5)

/-- Any strict progress of `satStep` strictly decreases `tableMeasure`. -/
theorem tableMeasure_satStep_lt_of_ne {n : ℕ} {T : RankTable n} (hne : satStep T ≠ T) :
    tableMeasure (satStep T) < tableMeasure T := by
  have hex : ∃ A : Finset (Fin n), satStep T A ≠ T A := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨A₀, hA₀⟩ := hex
  refine Finset.sum_lt_sum (fun A _ ↦ ?_) ⟨A₀, Finset.mem_univ A₀, ?_⟩
  · obtain ⟨hlo, hhi⟩ := satStep_tightens T A
    have hmin : min (T A).lo 5 ≤ min (satStep T A).lo 5 := min_le_min_right 5 hlo
    omega
  · obtain ⟨hlo, hhi⟩ := satStep_tightens T A₀
    have hne_or : (T A₀).lo < (satStep T A₀).lo ∨ (satStep T A₀).hi < (T A₀).hi := by
      by_contra hboth
      push Not at hboth
      apply hA₀
      ext
      · exact le_antisymm hboth.1 hlo
      · exact le_antisymm hhi hboth.2
    rcases hne_or with hlo_lt | hhi_lt
    · have hlt5 : (T A₀).lo < 5 := by
        by_contra hge
        push Not at hge
        have heq := stepLo_eq_of_ge_five T A₀ hge
        change (T A₀).lo < stepLo T A₀ at hlo_lt
        omega
      have hle5 : (satStep T A₀).lo ≤ 5 := stepLo_le_five_of_le_five T A₀ (le_of_lt hlt5)
      have hmin_lt : min (T A₀).lo 5 < min (satStep T A₀).lo 5 := by omega
      omega
    · have hmin : min (T A₀).lo 5 ≤ min (satStep T A₀).lo 5 := min_le_min_right 5 hlo
      omega

private lemma iterate_fixed_point_of_measure {α : Type*} (f : α → α) (μ : α → ℕ)
    (hdec : ∀ x, f x ≠ x → μ (f x) < μ x) :
    ∀ k x, μ x ≤ k → f (f^[k] x) = f^[k] x := by
  intro k
  induction k with
  | zero =>
    intro x hμ
    by_contra hne
    have hlt := hdec x hne
    omega
  | succ k ih =>
    intro x hμ
    by_cases hfx : f x = x
    · have hiter : ∀ m, f^[m] x = x := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, hfx, ihm]
      rw [hiter (k + 1), hfx]
    · have hlt := hdec x hfx
      rw [Function.iterate_succ_apply]
      exact ih (f x) (by omega)

/-- Full saturation of a `BipProblem n`: iterates `satStep` starting from `initTable P` until
the guaranteed fixed-point bound `tableMeasure (initTable P)`. -/
def saturate {n : ℕ} (P : BipProblem n) : RankTable n :=
  satStep^[tableMeasure (initTable P)] (initTable P)

/-- Unconditional termination theorem: `saturate P` is an exact fixed point of `satStep`
(`main.tex:193-196`). -/
theorem saturate_isFixedPoint {n : ℕ} (P : BipProblem n) :
    satStep (saturate P) = saturate P :=
  iterate_fixed_point_of_measure satStep tableMeasure
    (fun _ hne ↦ tableMeasure_satStep_lt_of_ne hne)
    (tableMeasure (initTable P)) (initTable P) le_rfl

/-- Iterating `satStep` any number of steps preserves soundness. -/
theorem satStep_iterate_sound {Point : Type*} {n : ℕ} {S : ProjectiveRankSpace3D Point}
    {env : Fin n → Point} {T : RankTable n} (hT : T.Sound S env) (k : ℕ) :
    (satStep^[k] T).Sound S env := by
  induction k generalizing T with
  | zero => exact hT
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (satStep_sound hT)

/-- Soundness of full saturation `saturate P` (`main.tex:191-196`). -/
theorem saturate_sound {Point : Type*} {n : ℕ} {S : ProjectiveRankSpace3D Point}
    {env : Fin n → Point} {P : BipProblem n}
    (hhyps : P.SatisfiesHyps S.toListMatroid env) :
    (saturate P).Sound S env :=
  satStep_iterate_sound (initTable_sound hhyps) (tableMeasure (initTable P))

/-- Iterating `satStep` tightens intervals monotonically. -/
theorem satStep_iterate_tightens {n : ℕ} (T : RankTable n) (k : ℕ) (A : Finset (Fin n)) :
    (T A).lo ≤ (satStep^[k] T A).lo ∧ (satStep^[k] T A).hi ≤ (T A).hi := by
  induction k generalizing T with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 := satStep_tightens T A
    have h2 := ih (satStep T)
    exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- Full saturation `saturate P` is at least as tight as any bounded iteration
`satStep^[k] (initTable P)`. -/
theorem saturate_tighter_than_iterate {n : ℕ} (P : BipProblem n) (k : ℕ) (A : Finset (Fin n)) :
    (satStep^[k] (initTable P) A).lo ≤ (saturate P A).lo ∧
      (saturate P A).hi ≤ (satStep^[k] (initTable P) A).hi := by
  let m := tableMeasure (initTable P)
  by_cases hkm : k ≤ m
  · have hsplit : saturate P = satStep^[m - k] (satStep^[k] (initTable P)) := by
      unfold saturate
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkm]
    rw [hsplit]
    exact satStep_iterate_tightens (satStep^[k] (initTable P)) (m - k) A
  · push Not at hkm
    have hfix : ∀ d, satStep^[d] (saturate P) = saturate P := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ihd =>
        rw [Function.iterate_succ_apply, saturate_isFixedPoint P, ihd]
    have hsplit : satStep^[k] (initTable P) = saturate P := by
      have hk : k = (k - m) + m := by omega
      rw [hk, Function.iterate_add_apply]
      exact hfix (k - m)
    rw [hsplit]
    exact ⟨le_rfl, le_rfl⟩

/-- Computable certificate check: after `steps` saturation passes, the rank interval of
`P.concl.pts` forces exact rank `P.concl.val`. -/
def bipProverCertifies {n : ℕ} (P : BipProblem n) (steps : ℕ) : Bool :=
  let I := satStep^[steps] (initTable P) P.concl.pts
  decide (P.concl.val ≤ I.lo ∧ I.hi ≤ P.concl.val)

/-- Constructor lemma for `bipProverCertifies`. -/
theorem bipProverCertifies_of_bounds {n : ℕ} {P : BipProblem n} {steps : ℕ}
    (hlo : P.concl.val ≤ (satStep^[steps] (initTable P) P.concl.pts).lo)
    (hhi : (satStep^[steps] (initTable P) P.concl.pts).hi ≤ P.concl.val) :
    bipProverCertifies P steps = true := by
  unfold bipProverCertifies
  simp only [decide_eq_true_eq]
  exact ⟨hlo, hhi⟩

/-- If `bipProverCertifies P steps = true` for any `steps`, then full saturation `saturate P`
also certifies `P`. -/
theorem bipProverCertifies_saturate_of_steps {n : ℕ} (P : BipProblem n) (steps : ℕ)
    (hcert : bipProverCertifies P steps = true) :
    bipProverCertifies P (tableMeasure (initTable P)) = true := by
  unfold bipProverCertifies at hcert ⊢
  simp only [decide_eq_true_eq] at hcert ⊢
  have htight := saturate_tighter_than_iterate P steps P.concl.pts
  exact ⟨hcert.1.trans htight.1, htight.2.trans hcert.2⟩

/-- End-to-end soundness of bounded `Bip` rank-interval saturation: if `bipProverCertifies P
steps = true`, then `P` holds in every 3D projective rank space (`main.tex:186-201`). -/
theorem bip_prover_sound_steps {Point : Type*} {n : ℕ} (S : ProjectiveRankSpace3D Point)
    {P : BipProblem n} (steps : ℕ) (hcert : bipProverCertifies P steps = true) :
    P.Valid S.toListMatroid := by
  intro env hhyps
  have hsound := satStep_iterate_sound (initTable_sound hhyps) steps P.concl.pts
  unfold bipProverCertifies at hcert
  simp only [decide_eq_true_eq] at hcert
  exact le_antisymm (hsound.2.trans hcert.2) (hcert.1.trans hsound.1)

/-- End-to-end soundness of full saturation `saturate P`. -/
theorem bip_prover_sound {Point : Type*} {n : ℕ} (S : ProjectiveRankSpace3D Point)
    {P : BipProblem n} (hcert : bipProverCertifies P (tableMeasure (initTable P)) = true) :
    P.Valid S.toListMatroid :=
  bip_prover_sound_steps S (tableMeasure (initTable P)) hcert

/-- End-to-end soundness of the entire `pprove` Coq-to-Bip-to-Coq pipeline (`main.tex:208-332`):
translating `G` via `translateGoal`, certifying it by `Bip` rank-interval saturation, and
replaying via `solve_using_sound` proves `G.Valid S.toListMatroid`. -/
theorem bip_tactic_sound {Point : Type*} {n : ℕ} (S : ProjectiveRankSpace3D Point)
    {G : CoqRankGoal Point n} (steps : ℕ)
    (hcert : bipProverCertifies (translateGoal G) steps = true) :
    G.Valid S.toListMatroid :=
  translateGoal_sound (bip_prover_sound_steps S steps hcert)

end Saturation

end Papers.arxiv_2107_05493

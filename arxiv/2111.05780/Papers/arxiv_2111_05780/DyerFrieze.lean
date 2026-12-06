module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
public import CslibFrontier.Computability.PCP.Approximation.KCenter
public import Papers.arxiv_2111_05780.Hardness2GBST

import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD

/-!
# NP-Hardness and Inapproximability of $k$-PBST (Section 4, Theorem 7 & Corollary 2)

This module formalizes Section 4 (**Theorem 7**, `main.tex:407-414`, and
**Corollary 2**, `main.tex:418-421`) of Biniaz, Maheshwari, and Smid
(`arXiv:2111.05780`), together with an unconditional proof of the cited balanced connected
$k$-partition NP-hardness theorem of Dyer and Frieze (1985) directly from
`Cslib.Complexity.ThreeExactCover_npComplete` (using only standard Lean axioms):

* `IsEncodedPBSTInstance`, `IsEncodedMetricPBSTInstance`, `IsFeasibleEncodedPBST`,
  `pbstOutputBottleneckNat`: encoded finite-graph model for $k$-PBST (`n ≥ 3`).
* `dfReduce` and `dfReduceGuarded`: polynomial-time Dyer–Frieze reduction from `ThreeExactCover`
  to balanced connected $k$-partition (and $\{0, 1, W\}$ $k$-PBST) for every fixed `k ≥ 2`.
* `metricPBSTDecision_npHard`: deciding whether a metric $k$-PBST instance admits a $k$-partition
  of bottleneck at most `1` is `NP`-hard for every `k ≥ 2`.
* `P_eq_NP_of_metric_kPBST_approx` (**Theorem 7**, and optimality of the
  factor `2` in **Theorem 8** for `k = 2, 3`): unless `P = NP`, no polynomial-time algorithm
  approximates metric $k$-PBST by any factor `ρ < 2`.
* `P_eq_NP_of_nonmetric_kPBST_approx` (**Corollary 2**): unless
  `P = NP`, no polynomial-time algorithm approximates non-metric $k$-PBST within any constant
  factor `c`.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Encoded $k$-PBST model (`n ≥ 3`, `main.tex:402`) -/

/-- Binary encoding of a $k$-PBST output: a list of `k` trees `(verts, edges)`. -/
abbrev encPBSTOutput : List (List ℕ × List (ℕ × ℕ)) ↪ List Bool :=
  encList encGBSTOutput

/-- A valid encoded (non-metric) $k$-PBST instance: a symmetric zero-diagonal weight matrix `D`
on `k * n` points with `n ≥ 3` (`main.tex:402`). -/
def IsEncodedPBSTInstance (k : ℕ) (D : List (List ℕ)) : Prop :=
  IsSymmetricDistMatrix D ∧ ∃ n : ℕ, 3 ≤ n ∧ D.length = k * n

/-- A valid encoded **metric** $k$-PBST instance (`D` additionally satisfies the triangle
inequality via `KCenter.IsInstance D`). -/
def IsEncodedMetricPBSTInstance (k : ℕ) (D : List (List ℕ)) : Prop :=
  KCenter.IsInstance D ∧ ∃ n : ℕ, 3 ≤ n ∧ D.length = k * n

/-- Characterization of `IsEncodedMetricPBSTInstance`. -/
theorem isEncodedMetricPBSTInstance_iff {k : ℕ} {D : List (List ℕ)} :
    IsEncodedMetricPBSTInstance k D ↔
      KCenter.IsInstance D ∧ ∃ n : ℕ, 3 ≤ n ∧ D.length = k * n :=
  Iff.rfl

/-- Feasibility of a $k$-PBST output `parts` on `D`: `k` pairwise disjoint trees on equal-size
subsets partitioning `Fin D.length`. -/
def IsFeasibleEncodedPBST (k : ℕ) (D : List (List ℕ))
    (parts : List (List ℕ × List (ℕ × ℕ))) : Prop :=
  parts.length = k ∧
    (∀ i : Fin parts.length,
      (edgeListGraph D parts[i].1 parts[i].2).IsTree) ∧
    (∀ i : Fin parts.length,
      (selectedVerts D parts[i].1).card * k = D.length) ∧
    Pairwise fun i j : Fin parts.length =>
      Disjoint (selectedVerts D parts[i].1) (selectedVerts D parts[j].1)

/-- Characterization of `IsFeasibleEncodedPBST`. -/
theorem isFeasibleEncodedPBST_iff {k : ℕ} {D : List (List ℕ)}
    {parts : List (List ℕ × List (ℕ × ℕ))} :
    IsFeasibleEncodedPBST k D parts ↔
      parts.length = k ∧
        (∀ i : Fin parts.length, (edgeListGraph D parts[i].1 parts[i].2).IsTree) ∧
        (∀ i : Fin parts.length, (selectedVerts D parts[i].1).card * k = D.length) ∧
        Pairwise fun i j : Fin parts.length =>
          Disjoint (selectedVerts D parts[i].1) (selectedVerts D parts[j].1) :=
  Iff.rfl

/-- Bottleneck weight (in `ℕ`) of a $k$-PBST output `parts` on `D`. -/
noncomputable def pbstOutputBottleneckNat (D : List (List ℕ))
    (parts : List (List ℕ × List (ℕ × ℕ))) : ℕ := by
  classical
  exact Finset.univ.sup fun i : Fin parts.length =>
    graphBottleneckNat D (edgeListGraph D parts[i].1 parts[i].2)

theorem pbstOutputBottleneckNat_le_iff {D : List (List ℕ)}
    {parts : List (List ℕ × List (ℕ × ℕ))} {B : ℕ} :
    pbstOutputBottleneckNat D parts ≤ B ↔
      ∀ i : Fin parts.length,
        graphBottleneckNat D (edgeListGraph D parts[i].1 parts[i].2) ≤ B := by
  classical
  simp [pbstOutputBottleneckNat]

/-- Decision version of metric $k$-PBST: metric $k$-PBST instances admitting a feasible
$k$-partition of bottleneck at most `1` (equivalently, Dyer–Frieze balanced connected $k$-partition
on the unit-edge graph). -/
def MetricPBSTDecision (k : ℕ) : Set (List (List ℕ)) :=
  {D | IsEncodedMetricPBSTInstance k D ∧
    ∃ parts, IsFeasibleEncodedPBST k D parts ∧ pbstOutputBottleneckNat D parts ≤ 1}

/-- Membership characterization for `MetricPBSTDecision`. -/
theorem mem_metricPBSTDecision {k : ℕ} {D : List (List ℕ)} :
    D ∈ MetricPBSTDecision k ↔
      IsEncodedMetricPBSTInstance k D ∧
        ∃ parts, IsFeasibleEncodedPBST k D parts ∧ pbstOutputBottleneckNat D parts ≤ 1 :=
  Iff.rfl

/-! ### Dyer & Frieze (1985) reduction from `ThreeExactCover` -/

/-- Exact division by `3` computed via unary range filtering (`div3Unary (3 * q) = q`). -/
@[expose] def div3Unary (n : ℕ) : ℕ :=
  ((List.range (n + 1)).filter fun i => decide (3 * i = n)).headD 0

/-- `div3Unary (3 * q) = q`. -/
theorem div3Unary_three_mul (q : ℕ) : div3Unary (3 * q) = q := by
  have hfilt : ((List.range (3 * q + 1)).filter fun i => decide (3 * i = 3 * q)) = [q] := by
    have hmem : ∀ i, i ∈ (List.range (3 * q + 1)).filter (fun i => decide (3 * i = 3 * q)) ↔
        i = q := by
      intro i
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h⟩; omega
      · rintro rfl; exact ⟨by omega, rfl⟩
    have hnd : ((List.range (3 * q + 1)).filter fun i => decide (3 * i = 3 * q)).Nodup :=
      List.nodup_range.filter _
    cases hl : ((List.range (3 * q + 1)).filter fun i => decide (3 * i = 3 * q)) with
    | nil =>
      have := (hmem q).mpr rfl
      rw [hl] at this
      simp at this
    | cons a t =>
      have ha : a = q := (hmem a).mp (by rw [hl]; simp)
      subst ha
      cases t with
      | nil => rfl
      | cons b t' =>
        have hb : b = a := (hmem b).mp (by rw [hl]; simp)
        rw [hl, List.nodup_cons] at hnd
        exact absurd (hb ▸ List.mem_cons_self) hnd.1
  rw [div3Unary, hfilt]
  rfl

private theorem three_mul_div3Unary_eq_iff (n : ℕ) : 3 * div3Unary n = n ↔ 3 ∣ n := by
  constructor
  · intro h; exact ⟨div3Unary n, h.symm⟩
  · rintro ⟨q, rfl⟩; rw [div3Unary_three_mul]

/-- Deduplicated element universe `U` of a 3XC instance `C`. -/
@[expose] def dfUniverse (C : List (List ℕ)) : List ℕ :=
  C.flatten.eraseDupsBy fun a b => decide (a = b)

theorem mem_dfUniverse {C : List (List ℕ)} {u : ℕ} : u ∈ dfUniverse C ↔ u ∈ C.flatten :=
  List.mem_eraseDupsBy_eq

/-- Syntactic validity test for a 3XC triple: length `3` with pairwise distinct elements. -/
@[expose] def dfIsTriple (S : List ℕ) : Bool :=
  decide (S.length = 3) && decide (S.getD 0 0 ≠ S.getD 1 0) &&
    decide (S.getD 0 0 ≠ S.getD 2 0) && decide (S.getD 1 0 ≠ S.getD 2 0)

/-- `dfIsTriple` characterizes 3-element duplicate-free lists. -/
theorem dfIsTriple_iff (S : List ℕ) : dfIsTriple S = true ↔ S.length = 3 ∧ S.Nodup := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩
  all_goals simp [dfIsTriple, List.nodup_cons, and_assoc, and_left_comm, and_comm]

/-- Well-formedness guard for non-empty 3XC instances: every set is a distinct triple,
`3 ∣ |U|`, `1 ≤ |U| / 3 ≤ |C|`. -/
@[expose] def dfWellFormed (C : List (List ℕ)) : Bool :=
  let uLen := (dfUniverse C).length
  let q := div3Unary uLen
  (C.all dfIsTriple) && decide (3 * q = uLen) && decide (1 ≤ q) && decide (q ≤ C.length)

theorem dfWellFormed_iff (C : List (List ℕ)) :
    dfWellFormed C = true ↔
      C.all dfIsTriple = true ∧
      3 * div3Unary (dfUniverse C).length = (dfUniverse C).length ∧
      1 ≤ div3Unary (dfUniverse C).length ∧
      div3Unary (dfUniverse C).length ≤ C.length := by
  simp only [dfWellFormed, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Structured vertex tags `((kind, idx), sub)` for the Dyer–Frieze graph on `k * M` vertices:
* `(0, 0, 0)`: hub `a`
* `(1, i, 0)` (`i < m`): `m` leaves of `a`
* `(2, 0, 0)`: hub `b`
* `(3, i, 0)` (`i < B`): `B = 2q + 3q(m + 1)` leaves of `b`
* `(4, j, 0)` (`j < m`): set vertices `s_j`
* `(5, r, 0)` (`r < 3q`): element vertices `x_r`
* `(6, r, d)` (`r < 3q, d < m`): `m` leaves of `x_r`
* `(7, t, 0)` (`t < k - 2`): extra hubs `c_t`
* `(8, t, d)` (`t < k - 2, d < M - 1`): `M - 1` leaves of `c_t`. -/
@[expose] def dfTags (k : ℕ) (C : List (List ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  let m := C.length
  let q := div3Unary (dfUniverse C).length
  let B := 2 * q + 3 * q * (m + 1)
  let M := 1 + m + q + 3 * q * (m + 1)
  [((0, 0), 0)] ++
  ((List.range m).map fun i => ((1, i), 0)) ++
  [((2, 0), 0)] ++
  ((List.range B).map fun i => ((3, i), 0)) ++
  ((List.range m).map fun j => ((4, j), 0)) ++
  ((List.range (3 * q)).map fun r => ((5, r), 0)) ++
  ((List.range (3 * q)).flatMap fun r => (List.range m).map fun d => ((6, r), d)) ++
  ((List.range (k - 2)).map fun t => ((7, t), 0)) ++
  ((List.range (k - 2)).flatMap fun t => (List.range (M - 1)).map fun d => ((8, t), d))

/-- Directed adjacency test on Dyer–Frieze vertex tags. -/
@[expose] def dfAdjDir (C : List (List ℕ)) (t₁ t₂ : (ℕ × ℕ) × ℕ) : Bool :=
  let U := dfUniverse C
  (decide (t₁.1.1 = 0) && (decide (t₂.1.1 = 1) || decide (t₂.1.1 = 4))) ||
  (decide (t₁.1.1 = 2) &&
    (decide (t₂.1.1 = 3) || decide (t₂.1.1 = 4) || decide (t₂.1.1 = 7))) ||
  (decide (t₁.1.1 = 5) && decide (t₂.1.1 = 6) && decide (t₁.1.2 = t₂.1.2)) ||
  (decide (t₁.1.1 = 5) && decide (t₂.1.1 = 4) &&
    decide (U.getD t₁.1.2 0 ∈ C.getD t₂.1.2 [])) ||
  (decide (t₁.1.1 = 7) && decide (t₂.1.1 = 8) && decide (t₁.1.2 = t₂.1.2))

/-- Weight entry between two tags with off-edge weight `W`. -/
@[expose] def dfEntry (W : ℕ) (C : List (List ℕ)) (t₁ t₂ : (ℕ × ℕ) × ℕ) : ℕ :=
  if t₁ = t₂ then 0 else if dfAdjDir C t₁ t₂ || dfAdjDir C t₂ t₁ then 1 else W

/-- Raw Dyer–Frieze `{0, 1, W}` distance matrix on `dfTags k C`. -/
@[expose] def dfReduceRaw (k W : ℕ) (C : List (List ℕ)) : List (List ℕ) :=
  let tags := dfTags k C
  tags.map fun t₁ => tags.map fun t₂ => dfEntry W C t₁ t₂

/-- Fixed valid YES-instance on `3 * k` vertices: `k` disjoint triangles (`n = 3`). -/
@[expose] def dfYesInstance (k W : ℕ) : List (List ℕ) :=
  let verts := (List.range k).flatMap fun c => (List.range 3).map fun j => (c, j)
  verts.map fun u => verts.map fun v => if u = v then 0 else if u.1 = v.1 then 1 else W

/-- Fixed valid NO-instance on `3 * k` vertices: all distinct pairs have distance `W` (`n = 3`). -/
@[expose] def dfNoInstance (k W : ℕ) : List (List ℕ) :=
  (List.range (3 * k)).map fun u => (List.range (3 * k)).map fun v => if u = v then 0 else W

/-- Guarded Dyer–Frieze reduction from `ThreeExactCover` to $k$-PBST (`k ≥ 2`, `W ≥ 2`). -/
@[expose] def dfReduce (k W : ℕ) (C : List (List ℕ)) : List (List ℕ) :=
  if C.isEmpty then dfYesInstance k W
  else if dfWellFormed C then dfReduceRaw k W C
  else dfNoInstance k W

theorem idxOf_zero_dfTags (k : ℕ) (C : List (List ℕ)) :
    (dfTags k C).idxOf ((0, 0), 0) = 0 := by
  simp only [dfTags, List.cons_append, List.idxOf_cons_self]

theorem dfEntry_lt_of_ne {W : ℕ} {C : List (List ℕ)} {t₁ t₂ : (ℕ × ℕ) × ℕ}
    (hne : t₁ ≠ t₂) (hlt : dfEntry W C t₁ t₂ < W) :
    dfAdjDir C t₁ t₂ = true ∨ dfAdjDir C t₂ t₁ = true := by
  rw [dfEntry, ite_eq_right hne] at hlt
  by_contra hnot
  push Not at hnot
  have h1 : dfAdjDir C t₁ t₂ = false := Bool.eq_false_iff.mpr hnot.1
  have h2 : dfAdjDir C t₂ t₁ = false := Bool.eq_false_iff.mpr hnot.2
  rw [h1, h2] at hlt
  simp at hlt

theorem dfAdjDir_kind_one_left (C : List (List ℕ)) (j : ℕ) (t : (ℕ × ℕ) × ℕ) :
    dfAdjDir C ((1, j), 0) t = false := by
  simp [dfAdjDir]

theorem dfAdjDir_kind_one_right {C : List (List ℕ)} {j : ℕ} {t : (ℕ × ℕ) × ℕ}
    (h : dfAdjDir C t ((1, j), 0) = true) : t.1.1 = 0 := by
  simp only [dfAdjDir, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  grind

theorem dfAdjDir_kind_three_left (C : List (List ℕ)) (j : ℕ) (t : (ℕ × ℕ) × ℕ) :
    dfAdjDir C ((3, j), 0) t = false := by
  simp [dfAdjDir]

theorem dfAdjDir_kind_three_right {C : List (List ℕ)} {j : ℕ} {t : (ℕ × ℕ) × ℕ}
    (h : dfAdjDir C t ((3, j), 0) = true) : t.1.1 = 2 := by
  simp only [dfAdjDir, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  grind

theorem dfAdjDir_of_fst_eq_six {C : List (List ℕ)} {t₁ t₂ : (ℕ × ℕ) × ℕ} (h6 : t₁.1.1 = 6) :
    dfAdjDir C t₁ t₂ = false := by
  simp [dfAdjDir, h6]

theorem dfAdjDir_of_snd_eq_six {C : List (List ℕ)} {t₁ t₂ : (ℕ × ℕ) × ℕ} (h6 : t₂.1.1 = 6)
    (h : dfAdjDir C t₁ t₂ = true) : t₁.1.1 = 5 ∧ t₁.1.2 = t₂.1.2 := by
  simp only [dfAdjDir, h6, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  grind

theorem dfAdjDir_kind_eight_left (C : List (List ℕ)) (t d : ℕ) (t₂ : (ℕ × ℕ) × ℕ) :
    dfAdjDir C ((8, t), d) t₂ = false := by
  simp [dfAdjDir]

theorem dfAdjDir_kind_eight_right {C : List (List ℕ)} {t d : ℕ} {t₁ : (ℕ × ℕ) × ℕ}
    (h : dfAdjDir C t₁ ((8, t), d) = true) : t₁.1.1 = 7 ∧ t₁.1.2 = t := by
  simp only [dfAdjDir, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  grind

theorem dfAdjDir_kind_five_right (C : List (List ℕ)) (r : ℕ) (t : (ℕ × ℕ) × ℕ) :
    dfAdjDir C t ((5, r), 0) = false := by
  simp [dfAdjDir]

theorem dfAdjDir_kind_five_left {C : List (List ℕ)} {r : ℕ} {t : (ℕ × ℕ) × ℕ}
    (h : dfAdjDir C ((5, r), 0) t = true) :
    (t.1.1 = 6 ∧ r = t.1.2) ∨ (t.1.1 = 4 ∧ (dfUniverse C).getD r 0 ∈ C.getD t.1.2 []) := by
  simp only [dfAdjDir, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · grind
  · grind
  · exact Or.inl ⟨h.1.2, h.2⟩
  · exact Or.inr ⟨h.1.2, h.2⟩
  · grind

theorem dfReduce_nil (k W : ℕ) : dfReduce k W [] = dfYesInstance k W := by
  simp [dfReduce]

theorem dfReduce_of_wellFormed {k W : ℕ} {C : List (List ℕ)}
    (hne : C.isEmpty = false) (hwf : dfWellFormed C = true) :
    dfReduce k W C = dfReduceRaw k W C := by
  simp [dfReduce, hne, hwf]

theorem dfReduce_of_not_wellFormed {k W : ℕ} {C : List (List ℕ)}
    (hne : C.isEmpty = false) (hwf : dfWellFormed C = false) :
    dfReduce k W C = dfNoInstance k W := by
  simp [dfReduce, hne, hwf]

/-! ### Basic properties of `dfTags`, `dfReduceRaw`, `dfYesInstance`, and `dfNoInstance` -/

/-- Length of `dfTags k C` equals `k * M`. -/
theorem length_dfTags {k : ℕ} (hk : 2 ≤ k) (C : List (List ℕ)) :
    (dfTags k C).length =
      k * (1 + C.length + div3Unary (dfUniverse C).length +
        3 * div3Unary (dfUniverse C).length * (C.length + 1)) := by
  set m := C.length
  set q := div3Unary (dfUniverse C).length
  set M := 1 + m + q + 3 * q * (m + 1)
  have hM : 1 ≤ M := by omega
  have hflat1 :
      ((List.range (3 * q)).flatMap fun r =>
        (List.range m).map fun d => ((6, r), d)).length = 3 * q * m := by
    rw [List.length_flatMap]
    simp [List.map_const', List.sum_replicate]
  have hflat2 :
      ((List.range (k - 2)).flatMap fun t =>
        (List.range (M - 1)).map fun d => ((8, t), d)).length = (k - 2) * (M - 1) := by
    rw [List.length_flatMap]
    simp [List.map_const', List.sum_replicate]
  dsimp only [dfTags]
  have hm_eq : C.length = m := rfl
  have hq_eq : div3Unary (dfUniverse C).length = q := rfl
  have hM_def : 1 + m + q + 3 * q * (m + 1) = M := rfl
  rw [hm_eq, hq_eq, hM_def]
  simp only [List.length_append, List.length_singleton, List.length_map,
    List.length_range, hflat1, hflat2]
  have hk_eq : k = 2 + (k - 2) := by omega
  have hM_eq : M = 1 + (M - 1) := by omega
  have h1 : (k - 2) + (k - 2) * (M - 1) = (k - 2) * M := by
    calc (k - 2) + (k - 2) * (M - 1) = (k - 2) * (1 + (M - 1)) := by ring
      _ = (k - 2) * M := by rw [← hM_eq]
  have h2 : 2 * M + (k - 2) * M = k * M := by
    calc 2 * M + (k - 2) * M = (2 + (k - 2)) * M := by ring
      _ = k * M := by rw [← hk_eq]
  have h3 : 1 + m + 1 + (2 * q + 3 * q * (m + 1)) + m + 3 * q + 3 * q * m = 2 * M := by
    dsimp only [M]; ring
  omega

/-- All vertex tags in `dfTags k C` are pairwise distinct. -/
theorem nodup_dfTags (k : ℕ) (C : List (List ℕ)) : (dfTags k C).Nodup := by
  have hlt_append : ∀ {l₁ l₂ : List ((ℕ × ℕ) × ℕ)} (b : ℕ),
      l₁.Nodup → (∀ x ∈ l₁, x.1.1 < b) → l₂.Nodup → (∀ x ∈ l₂, x.1.1 = b) →
      (l₁ ++ l₂).Nodup ∧ ∀ x ∈ l₁ ++ l₂, x.1.1 < b + 1 := by
    intro l₁ l₂ b h1 hb1 h2 hb2
    refine ⟨List.nodup_append.mpr ⟨h1, h2, fun x hx y hy hEq => ?_⟩, fun x hx => ?_⟩
    · have := hb1 x hx; have := hb2 y hy; rw [hEq] at *; omega
    · rcases List.mem_append.mp hx with h | h
      · have := hb1 x h; omega
      · have := hb2 x h; omega
  have hmap_nd : ∀ {f : ℕ → (ℕ × ℕ) × ℕ} (hf : Function.Injective f) {l : List ℕ},
      l.Nodup → (l.map f).Nodup := fun {_} hf {_} hl => List.Nodup.map hf hl
  have hflat_nd : ∀ (a n₁ n₂ : ℕ),
      ((List.range n₁).flatMap fun r => (List.range n₂).map fun d => ((a, r), d)).Nodup := by
    intro a n₁ n₂
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => hmap_nd (fun x y h => by injection h) List.nodup_range, ?_⟩
    refine List.Pairwise.imp_of_mem (fun {r₁ r₂} _ _ hne x hx₁ hx₂ => ?_) List.nodup_range
    obtain ⟨d₁, _, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨d₂, _, hEq⟩ := List.mem_map.mp hx₂
    injection hEq with h1 _
    injection h1 with _ h2
    exact hne h2.symm
  have hmap_k : ∀ (a n : ℕ), ∀ x ∈ (List.range n).map (fun i => ((a, i), 0)), x.1.1 = a := by
    intro a n x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
  have hflat_k : ∀ (a n₁ n₂ : ℕ),
      ∀ x ∈ (List.range n₁).flatMap (fun r => (List.range n₂).map fun d => ((a, r), d)),
        x.1.1 = a := by
    intro a n₁ n₂ x hx
    obtain ⟨_, _, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx'
    rfl
  dsimp only [dfTags]
  let m := C.length
  let q := div3Unary (dfUniverse C).length
  let B := 2 * q + 3 * q * (m + 1)
  let M := 1 + m + q + 3 * q * (m + 1)
  have s0 : ([((0, 0), 0)] : List ((ℕ × ℕ) × ℕ)).Nodup ∧
      ∀ x ∈ ([((0, 0), 0)] : List ((ℕ × ℕ) × ℕ)), x.1.1 < 1 :=
    ⟨List.nodup_singleton _, fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; decide⟩
  have s1 := hlt_append 1 s0.1 s0.2
    (hmap_nd (fun _ _ h => by injection h with h1; injection h1) List.nodup_range) (hmap_k 1 m)
  have s2 := hlt_append 2 s1.1 s1.2 (List.nodup_singleton ((2, 0), 0))
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; rfl)
  have s3 := hlt_append 3 s2.1 s2.2
    (hmap_nd (fun _ _ h => by injection h with h1; injection h1) List.nodup_range) (hmap_k 3 B)
  have s4 := hlt_append 4 s3.1 s3.2
    (hmap_nd (fun _ _ h => by injection h with h1; injection h1) List.nodup_range) (hmap_k 4 m)
  have s5 := hlt_append 5 s4.1 s4.2
    (hmap_nd (fun _ _ h => by injection h with h1; injection h1) List.nodup_range)
    (hmap_k 5 (3 * q))
  have s6 := hlt_append 6 s5.1 s5.2 (hflat_nd 6 (3 * q) m) (hflat_k 6 (3 * q) m)
  have s7 := hlt_append 7 s6.1 s6.2
    (hmap_nd (fun _ _ h => by injection h with h1; injection h1) List.nodup_range)
    (hmap_k 7 (k - 2))
  have s8 := hlt_append 8 s7.1 s7.2 (hflat_nd 8 (k - 2) (M - 1)) (hflat_k 8 (k - 2) (M - 1))
  exact s8.1

/-- Entry `(i, j)` of `dfReduceRaw k W C` equals `dfEntry` on the corresponding tags. -/
theorem dist_dfReduceRaw (k W : ℕ) (C : List (List ℕ)) {i j : ℕ}
    (hi : i < (dfTags k C).length) (hj : j < (dfTags k C).length) :
    TSP.dist (dfReduceRaw k W C) i j = dfEntry W C (dfTags k C)[i] (dfTags k C)[j] := by
  simp only [dfReduceRaw, TSP.dist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]

private theorem dfEntry_symm (W : ℕ) (C : List (List ℕ)) (t₁ t₂ : (ℕ × ℕ) × ℕ) :
    dfEntry W C t₁ t₂ = dfEntry W C t₂ t₁ := by
  simp only [dfEntry]
  by_cases h : t₁ = t₂
  · subst h; simp
  · have h' : t₂ ≠ t₁ := Ne.symm h
    simp only [h, h', ↓reduceIte, Bool.or_comm]

theorem isEncodedPBSTInstance_dfReduceRaw {k : ℕ} (hk : 2 ≤ k) (W : ℕ) (C : List (List ℕ))
    (hwf : dfWellFormed C = true) :
    IsEncodedPBSTInstance k (dfReduceRaw k W C) := by
  have hlen : (dfReduceRaw k W C).length = (dfTags k C).length := List.length_map _
  have htags := length_dfTags hk C
  simp only [dfWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
  refine ⟨⟨?_, ?_, ?_⟩, 1 + C.length + div3Unary (dfUniverse C).length +
      3 * div3Unary (dfUniverse C).length * (C.length + 1), by omega, by rw [hlen, htags]⟩
  · intro row hrow
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hrow
    simp [dfReduceRaw]
  · intro i hi
    rw [hlen] at hi
    rw [dist_dfReduceRaw k W C hi hi, dfEntry]
    simp
  · intro i hi j hj
    rw [hlen] at hi hj
    rw [dist_dfReduceRaw k W C hi hj, dist_dfReduceRaw k W C hj hi, dfEntry_symm]

theorem isEncodedMetricPBSTInstance_dfReduceRaw {k : ℕ} (hk : 2 ≤ k) (C : List (List ℕ))
    (hwf : dfWellFormed C = true) :
    IsEncodedMetricPBSTInstance k (dfReduceRaw k 2 C) := by
  have hbase := isEncodedPBSTInstance_dfReduceRaw hk 2 C hwf
  refine ⟨⟨hbase.1.length_row, hbase.1.dist_self, ⟨hbase.1.symm, ?_⟩⟩, hbase.2⟩
  intro i hi j hj l hl
  have hlen : (dfReduceRaw k 2 C).length = (dfTags k C).length := List.length_map _
  rw [hlen] at hi hj hl
  rw [dist_dfReduceRaw k 2 C hi hl, dist_dfReduceRaw k 2 C hi hj, dist_dfReduceRaw k 2 C hj hl]
  simp only [dfEntry]
  by_cases hil : (dfTags k C)[i] = (dfTags k C)[l]
  · rw [ite_eq_left hil]; omega
  · rw [ite_eq_right hil]
    by_cases hij : (dfTags k C)[i] = (dfTags k C)[j]
    · rw [ite_eq_left hij, ← hij, ite_eq_right hil]; omega
    · by_cases hjl : (dfTags k C)[j] = (dfTags k C)[l]
      · rw [ite_eq_left hjl, ← hjl, ite_eq_right hij]; omega
      · rw [ite_eq_right hij, ite_eq_right hjl]
        split_ifs <;> omega

private def dfYesVerts (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun c => (List.range 3).map fun j => (c, j)

private theorem length_dfYesVerts (k : ℕ) : (dfYesVerts k).length = k * 3 := by
  dsimp only [dfYesVerts]; rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate]

private theorem dist_dfYesInstance (k W : ℕ) {i j : ℕ}
    (hi : i < (dfYesVerts k).length) (hj : j < (dfYesVerts k).length) :
    TSP.dist (dfYesInstance k W) i j =
      if (dfYesVerts k)[i] = (dfYesVerts k)[j] then 0
      else if (dfYesVerts k)[i].1 = (dfYesVerts k)[j].1 then 1 else W := by
  have hdef : dfYesInstance k W = (dfYesVerts k).map fun u => (dfYesVerts k).map fun v =>
      if u = v then 0 else if u.1 = v.1 then 1 else W := rfl
  simp only [TSP.dist, hdef, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]

private theorem dfYesVerts_getElem (k c j : ℕ) (hc : c < k) (hj : j < 3) :
    (dfYesVerts k)[3 * c + j]'(by rw [length_dfYesVerts]; omega) = (c, j) := by
  induction k generalizing c with
  | zero => omega
  | succ k' ih =>
    have hstep : dfYesVerts (k' + 1) =
        dfYesVerts k' ++ (List.range 3).map (fun j => (k', j)) := by
      simp [dfYesVerts, List.range_succ]
    have hlen1 : (dfYesVerts k').length = k' * 3 := length_dfYesVerts k'
    have hidx : (dfYesVerts (k' + 1))[3 * c + j]'(by rw [length_dfYesVerts]; omega) =
        (dfYesVerts k' ++ (List.range 3).map (fun j => (k', j)))[3 * c + j]'(by
          rw [← hstep, length_dfYesVerts]; omega) := by
      simp [hstep]
    rw [hidx]
    by_cases hck : c < k'
    · rw [List.getElem_append_left (by omega)]
      exact ih c hck
    · have hEq : c = k' := by omega
      subst hEq
      rw [List.getElem_append_right (by omega)]
      have hsub : 3 * c + j - (dfYesVerts c).length = j := by omega
      simp [hsub]

theorem isEncodedPBSTInstance_dfYesInstance {k : ℕ} (_hk : 2 ≤ k) (W : ℕ) :
    IsEncodedPBSTInstance k (dfYesInstance k W) := by
  have hvlen : (dfYesVerts k).length = k * 3 := length_dfYesVerts k
  have hlen : (dfYesInstance k W).length = k * 3 := by
    simp only [dfYesInstance, List.length_map]; exact hvlen
  refine ⟨⟨?_, ?_, ?_⟩, 3, le_rfl, hlen⟩
  · intro row hrow
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hrow
    simp [dfYesInstance]
  · intro i hi
    have hi' : i < (dfYesVerts k).length := by omega
    rw [dist_dfYesInstance k W hi' hi']; simp
  · intro i hi j hj
    have hi' : i < (dfYesVerts k).length := by omega
    have hj' : j < (dfYesVerts k).length := by omega
    rw [dist_dfYesInstance k W hi' hj', dist_dfYesInstance k W hj' hi']
    by_cases h : (dfYesVerts k)[i] = (dfYesVerts k)[j]
    · rw [h]
    · have h' : (dfYesVerts k)[j] ≠ (dfYesVerts k)[i] := Ne.symm h
      rw [ite_eq_right h, ite_eq_right h']
      by_cases h1 : (dfYesVerts k)[i].1 = (dfYesVerts k)[j].1
      · rw [ite_eq_left h1, ite_eq_left h1.symm]
      · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]

theorem isEncodedMetricPBSTInstance_dfYesInstance {k : ℕ} (hk : 2 ≤ k) :
    IsEncodedMetricPBSTInstance k (dfYesInstance k 2) := by
  have hbase := isEncodedPBSTInstance_dfYesInstance hk 2
  refine ⟨⟨hbase.1.length_row, hbase.1.dist_self, ⟨hbase.1.symm, ?_⟩⟩, hbase.2⟩
  have hlen : (dfYesInstance k 2).length = (dfYesVerts k).length := List.length_map _
  intro i hi j hj l hl
  rw [hlen] at hi hj hl
  rw [dist_dfYesInstance k 2 hi hl, dist_dfYesInstance k 2 hi hj, dist_dfYesInstance k 2 hj hl]
  by_cases hil : (dfYesVerts k)[i] = (dfYesVerts k)[l]
  · rw [ite_eq_left hil]; omega
  · rw [ite_eq_right hil]
    by_cases hij : (dfYesVerts k)[i] = (dfYesVerts k)[j]
    · rw [ite_eq_left hij, ← hij, ite_eq_right hil]; omega
    · by_cases hjl : (dfYesVerts k)[j] = (dfYesVerts k)[l]
      · rw [ite_eq_left hjl, ← hjl, ite_eq_right hij]; omega
      · rw [ite_eq_right hij, ite_eq_right hjl]; split_ifs <;> omega

theorem isEncodedPBSTInstance_dfNoInstance {k : ℕ} (_hk : 2 ≤ k) (W : ℕ) :
    IsEncodedPBSTInstance k (dfNoInstance k W) := by
  have hlen : (dfNoInstance k W).length = 3 * k := by simp [dfNoInstance]
  refine ⟨⟨?_, ?_, ?_⟩, 3, le_rfl, by omega⟩
  · intro row hrow
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hrow
    simp [dfNoInstance]
  · intro i hi
    rw [hlen] at hi
    simp [dfNoInstance, TSP.dist, List.getD_eq_getElem?_getD, List.getElem?_range hi]
  · intro i hi j hj
    rw [hlen] at hi hj
    simp only [dfNoInstance, TSP.dist, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem isEncodedMetricPBSTInstance_dfNoInstance {k : ℕ} (hk : 2 ≤ k) :
    IsEncodedMetricPBSTInstance k (dfNoInstance k 2) := by
  have hbase := isEncodedPBSTInstance_dfNoInstance hk 2
  refine ⟨⟨hbase.1.length_row, hbase.1.dist_self, ⟨hbase.1.symm, ?_⟩⟩, hbase.2⟩
  have hlen : (dfNoInstance k 2).length = 3 * k := by simp [dfNoInstance]
  intro i hi j hj l hl
  rw [hlen] at hi hj hl
  simp only [dfNoInstance, TSP.dist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj, List.getElem?_range hl, Option.map_some,
    Option.getD_some]
  by_cases hil : i = l
  · rw [ite_eq_left hil]; omega
  · rw [ite_eq_right hil]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_right hil]
    · by_cases hjl : j = l
      · subst hjl; rw [ite_eq_left rfl, ite_eq_right hij]
      · rw [ite_eq_right hij, ite_eq_right hjl]; omega

theorem isEncodedMetricPBSTInstance_dfReduce {k : ℕ} (hk : 2 ≤ k) (C : List (List ℕ)) :
    IsEncodedMetricPBSTInstance k (dfReduce k 2 C) := by
  unfold dfReduce
  split_ifs with h1 h2
  · exact isEncodedMetricPBSTInstance_dfYesInstance hk
  · exact isEncodedMetricPBSTInstance_dfReduceRaw hk C h2
  · exact isEncodedMetricPBSTInstance_dfNoInstance hk

theorem exists_feasible_dfYesInstance {k : ℕ} (hk : 1 ≤ k) (W : ℕ) :
    ∃ parts, IsFeasibleEncodedPBST k (dfYesInstance k W) parts ∧
      pbstOutputBottleneckNat (dfYesInstance k W) parts ≤ 1 := by
  have hvlen : (dfYesVerts k).length = k * 3 := length_dfYesVerts k
  have hlen : (dfYesInstance k W).length = k * 3 := by
    simp only [dfYesInstance, List.length_map]; exact hvlen
  let parts : List (List ℕ × List (ℕ × ℕ)) :=
    (List.range k).map fun c =>
      ([3 * c, 3 * c + 1, 3 * c + 2], [(3 * c, 3 * c + 1), (3 * c + 1, 3 * c + 2)])
  have hplen : parts.length = k := by simp [parts]
  have hparts_fst : ∀ (i : Fin parts.length),
      parts[i].1 = [3 * i.1, 3 * i.1 + 1, 3 * i.1 + 2] := fun i => by simp [parts]
  have hparts_snd : ∀ (i : Fin parts.length),
      parts[i].2 = [(3 * i.1, 3 * i.1 + 1), (3 * i.1 + 1, 3 * i.1 + 2)] := fun i => by simp [parts]
  have hsel : ∀ (i : Fin parts.length),
      selectedVerts (dfYesInstance k W) parts[i].1 =
        {⟨3 * i.1, by omega⟩, ⟨3 * i.1 + 1, by omega⟩, ⟨3 * i.1 + 2, by omega⟩} := by
    intro i
    ext x
    rw [mem_selectedVerts, hparts_fst i]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
  refine ⟨parts, ⟨hplen, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    let S := selectedVerts (dfYesInstance k W) parts[i].1
    have h0S : (⟨3 * i.1, by omega⟩ : Fin (dfYesInstance k W).length) ∈ S := by
      dsimp only [S]; rw [hsel i]; simp
    have h1S : (⟨3 * i.1 + 1, by omega⟩ : Fin (dfYesInstance k W).length) ∈ S := by
      dsimp only [S]; rw [hsel i]; simp
    let par : S → S := fun x =>
      if (x.1 : ℕ) = 3 * i.1 then ⟨⟨3 * i.1, by omega⟩, h0S⟩
      else if (x.1 : ℕ) = 3 * i.1 + 1 then ⟨⟨3 * i.1, by omega⟩, h0S⟩
      else ⟨⟨3 * i.1 + 1, by omega⟩, h1S⟩
    let rk : S → ℕ := fun x => (x.1 : ℕ) - 3 * i.1
    have hmemS : ∀ x : S, (x.1 : ℕ) = 3 * i.1 ∨ (x.1 : ℕ) = 3 * i.1 + 1 ∨
        (x.1 : ℕ) = 3 * i.1 + 2 := by
      intro x
      have hx : x.1.1 ∈ [3 * i.1, 3 * i.1 + 1, 3 * i.1 + 2] :=
        hparts_fst i ▸ mem_selectedVerts.mp x.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx
    have hpt : (SimpleGraph.parentGraph par).IsTree := by
      refine isTree_parentGraph_of_rank_lt ⟨⟨3 * i.1, by omega⟩, h0S⟩ par rk
        (by simp [par]) ?_
      intro x hx
      have hx0 : (x.1 : ℕ) ≠ 3 * i.1 := fun h => hx (Subtype.ext (Fin.ext h))
      rcases hmemS x with h | h | h
      · exact absurd h hx0
      · simp only [par, rk, h, ↓reduceIte, show 3 * i.1 + 1 ≠ 3 * i.1 by omega]; omega
      · simp only [par, rk, h, ↓reduceIte, show 3 * i.1 + 2 ≠ 3 * i.1 by omega,
          show 3 * i.1 + 2 ≠ 3 * i.1 + 1 by omega]; omega
    have hEq : edgeListGraph (dfYesInstance k W) parts[i].1 parts[i].2 =
        SimpleGraph.parentGraph par := by
      ext x y
      rw [edgeListGraph_adj, SimpleGraph.parentGraph_adj, hparts_snd i]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rcases hmemS x with hx | hx | hx <;> rcases hmemS y with hy | hy | hy
      all_goals
        simp only [par, Subtype.ext_iff, Fin.ext_iff, hx, hy,
          show 3 * i.1 + 1 ≠ 3 * i.1 by omega, show 3 * i.1 + 2 ≠ 3 * i.1 by omega,
          show 3 * i.1 + 2 ≠ 3 * i.1 + 1 by omega, ↓reduceIte]
        grind
    rw [hEq]; exact hpt
  · intro i
    rw [hsel i, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton, hlen]
    ring
  · intro i j hij
    rw [hsel i, hsel j, Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxi hxj
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    omega
  · rw [pbstOutputBottleneckNat_le_iff]
    intro i
    rw [graphBottleneckNat_le_iff]
    intro x y _
    have hx : x.1.1 ∈ [3 * i.1, 3 * i.1 + 1, 3 * i.1 + 2] :=
      hparts_fst i ▸ mem_selectedVerts.mp x.2
    have hy : y.1.1 ∈ [3 * i.1, 3 * i.1 + 1, 3 * i.1 + 2] :=
      hparts_fst i ▸ mem_selectedVerts.mp y.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have hi_lt : i.1 < k := by omega
    have hxv : (dfYesVerts k)[x.1.1]'(by omega) = (i.1, x.1.1 - 3 * i.1) := by
      rcases hx with h | h | h
      · simpa [h] using dfYesVerts_getElem k i.1 0 hi_lt (by omega)
      · simpa [h] using dfYesVerts_getElem k i.1 1 hi_lt (by omega)
      · simpa [h] using dfYesVerts_getElem k i.1 2 hi_lt (by omega)
    have hyv : (dfYesVerts k)[y.1.1]'(by omega) = (i.1, y.1.1 - 3 * i.1) := by
      rcases hy with h | h | h
      · simpa [h] using dfYesVerts_getElem k i.1 0 hi_lt (by omega)
      · simpa [h] using dfYesVerts_getElem k i.1 1 hi_lt (by omega)
      · simpa [h] using dfYesVerts_getElem k i.1 2 hi_lt (by omega)
    have hxlt : x.1.1 < (dfYesVerts k).length := by omega
    have hylt : y.1.1 < (dfYesVerts k).length := by omega
    rw [TSP.finDist, dist_dfYesInstance k W hxlt hylt, hxv, hyv]
    split_ifs <;> omega

theorem dfNoInstance_not_bottleneck_lt {k W : ℕ} (hk : 2 ≤ k) (_hW : 2 ≤ W)
    {parts : List (List ℕ × List (ℕ × ℕ))}
    (hfeas : IsFeasibleEncodedPBST k (dfNoInstance k W) parts) :
    W ≤ pbstOutputBottleneckNat (dfNoInstance k W) parts := by
  have hplen := hfeas.1
  have hlen : (dfNoInstance k W).length = 3 * k := by simp [dfNoInstance]
  let i0 : Fin parts.length := ⟨0, by omega⟩
  have hcard : (selectedVerts (dfNoInstance k W) parts[i0].1).card = 3 := by
    have hc := (hfeas.2.2.1 i0).trans hlen
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 <
    (selectedVerts (dfNoInstance k W) parts[i0].1).card)
  obtain ⟨p⟩ := (hfeas.2.1 i0).connected ⟨x, hx⟩ ⟨y, hy⟩
  generalize hs : (⟨x, hx⟩ : selectedVerts (dfNoInstance k W) parts[i0].1) = s at p
  generalize ht : (⟨y, hy⟩ : selectedVerts (dfNoInstance k W) parts[i0].1) = t at p
  cases p with
  | nil => exact absurd (congrArg Subtype.val (hs.trans ht.symm)) hxy
  | @cons _ b c hab _ =>
    have hle1 : TSP.finDist (dfNoInstance k W) s.1 b.1 ≤
        graphBottleneckNat (dfNoInstance k W) (edgeListGraph (dfNoInstance k W) parts[i0].1
          parts[i0].2) :=
      graphBottleneckNat_le_iff.mp le_rfl s b hab
    have hle2 : graphBottleneckNat (dfNoInstance k W)
        (edgeListGraph (dfNoInstance k W) parts[i0].1 parts[i0].2) ≤
        pbstOutputBottleneckNat (dfNoInstance k W) parts :=
      pbstOutputBottleneckNat_le_iff.mp le_rfl i0
    have hne : s.1.1 ≠ b.1.1 := fun h => hab.ne (Subtype.ext (Fin.ext h))
    have ha_lt : s.1.1 < 3 * k := hlen ▸ s.1.2
    have hb_lt : b.1.1 < 3 * k := hlen ▸ b.1.2
    have hdist : TSP.finDist (dfNoInstance k W) s.1 b.1 = W := by
      simp [TSP.finDist, dfNoInstance, TSP.dist, List.getD_eq_getElem?_getD,
        List.getElem?_range ha_lt, List.getElem?_range hb_lt, hne]
    omega

/-! ### Correctness of Dyer–Frieze (1985) reduction (`ThreeExactCover` ↔ bottleneck-`1` $k$-PBST) -/

private def dfTagPart (chosen : ℕ → Bool) (t : (ℕ × ℕ) × ℕ) : ℕ :=
  match t.1.1 with
  | 0 | 1 | 5 | 6 => 0
  | 2 | 3 => 1
  | 4 => if chosen t.1.2 then 0 else 1
  | _ => 2 + t.1.2

private def dfTagParent (chosen : ℕ → Bool) (owner : ℕ → ℕ) (t : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ :=
  match t.1.1 with
  | 0 | 1 => ((0, 0), 0)
  | 2 | 3 => ((2, 0), 0)
  | 4 => if chosen t.1.2 then ((0, 0), 0) else ((2, 0), 0)
  | 5 => ((4, owner t.1.2), 0)
  | 6 => ((5, t.1.2), 0)
  | _ => ((7, t.1.2), 0)

private def dfTagRank (t : (ℕ × ℕ) × ℕ) : ℕ :=
  match t.1.1 with
  | 0 | 2 | 7 => 0
  | 1 | 3 | 4 | 8 => 1
  | 5 => 2
  | _ => 3

/-- Exact membership characterization for the vertex tag list `dfTags k C`. -/
theorem mem_dfTags_iff (k : ℕ) (C : List (List ℕ)) (t : (ℕ × ℕ) × ℕ) :
    t ∈ dfTags k C ↔
      let m := C.length
      let q := div3Unary (dfUniverse C).length
      let B := 2 * q + 3 * q * (m + 1)
      let M := 1 + m + q + 3 * q * (m + 1)
      t = ((0, 0), 0) ∨
      (t.1.1 = 1 ∧ t.1.2 < m ∧ t.2 = 0) ∨
      t = ((2, 0), 0) ∨
      (t.1.1 = 3 ∧ t.1.2 < B ∧ t.2 = 0) ∨
      (t.1.1 = 4 ∧ t.1.2 < m ∧ t.2 = 0) ∨
      (t.1.1 = 5 ∧ t.1.2 < 3 * q ∧ t.2 = 0) ∨
      (t.1.1 = 6 ∧ t.1.2 < 3 * q ∧ t.2 < m) ∨
      (t.1.1 = 7 ∧ t.1.2 < k - 2 ∧ t.2 = 0) ∨
      (t.1.1 = 8 ∧ t.1.2 < k - 2 ∧ t.2 < M - 1) := by
  rcases t with ⟨⟨a, b⟩, d⟩
  simp only [dfTags, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap,
    List.mem_range, Prod.mk.injEq]
  constructor
  · intro h
    rcases h with (((((((h | ⟨i, hi, ⟨rfl, rfl⟩, rfl⟩) | h) | ⟨i, hi, ⟨rfl, rfl⟩, rfl⟩) |
      ⟨j, hj, ⟨rfl, rfl⟩, rfl⟩) | ⟨r, hr, ⟨rfl, rfl⟩, rfl⟩) |
      ⟨r, hr, d', hd', ⟨rfl, rfl⟩, rfl⟩) | ⟨t, ht, ⟨rfl, rfl⟩, rfl⟩) |
      ⟨t, ht, d', hd', ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, hi, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hj, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr, hd'⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ht, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ht, hd'⟩)))))))
  · rintro (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨rfl, hb, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨rfl, hb, rfl⟩ |
      ⟨rfl, hb, rfl⟩ | ⟨rfl, hb, rfl⟩ | ⟨rfl, hb, hd⟩ | ⟨rfl, hb, rfl⟩ | ⟨rfl, hb, hd⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inr ⟨b, hb, ⟨rfl, rfl⟩, rfl⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨b, hb, ⟨rfl, rfl⟩, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨b, hb, ⟨rfl, rfl⟩, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨b, hb, ⟨rfl, rfl⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨b, hb, d, hd, ⟨rfl, rfl⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨b, hb, ⟨rfl, rfl⟩, rfl⟩)
    · exact Or.inr ⟨b, hb, d, hd, ⟨rfl, rfl⟩, rfl⟩

private theorem dfTagPart_filter_card {k : ℕ} (hk : 2 ≤ k) (C : List (List ℕ))
    (chosenIdx : Finset (Fin C.length)) (chosenBool : ℕ → Bool)
    (hchosenBool_iff : ∀ j (hj : j < C.length),
      chosenBool j = true ↔ (⟨j, hj⟩ : Fin C.length) ∈ chosenIdx)
    (hchosen_card : chosenIdx.card = div3Unary (dfUniverse C).length)
    (hq_le_m : div3Unary (dfUniverse C).length ≤ C.length)
    {c : ℕ} (hc : c < k) :
    ((dfTags k C).toFinset.filter fun t => dfTagPart chosenBool t = c).card =
      1 + C.length + div3Unary (dfUniverse C).length +
        3 * div3Unary (dfUniverse C).length * (C.length + 1) := by
  classical
  let m := C.length
  let q := div3Unary (dfUniverse C).length
  let B := 2 * q + 3 * q * (m + 1)
  let M := 1 + m + q + 3 * q * (m + 1)
  change ((dfTags k C).toFinset.filter fun t => dfTagPart chosenBool t = c).card = M
  have hmem_tags := mem_dfTags_iff k C
  by_cases hi0 : c = 0
  · let S0 : Finset ((ℕ × ℕ) × ℕ) :=
      {((0, 0), 0)} ∪
      ((Finset.range m).image fun j => ((1, j), 0)) ∪
      (chosenIdx.image fun j : Fin m => ((4, j.1), 0)) ∪
      ((Finset.range (3 * q)).image fun r => ((5, r), 0)) ∪
      ((Finset.range (3 * q) ×ˢ Finset.range m).image fun p => ((6, p.1), p.2))
    have hEq0 : (dfTags k C).toFinset.filter (fun t => dfTagPart chosenBool t = c) = S0 := by
      ext t
      simp only [Finset.mem_filter, List.mem_toFinset, hmem_tags, S0, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_range, Finset.mem_product, hi0]
      constructor
      · rintro ⟨ht, hpt⟩
        rcases ht with rfl | ⟨h1, hb, h2⟩ | rfl | ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ |
            ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨t.1.2, hb,
            Prod.ext (Prod.ext h1.symm rfl) h2.symm⟩)))
        · simp [dfTagPart] at hpt
        · simp [dfTagPart, h1] at hpt
        · simp only [dfTagPart, h1] at hpt
          cases hcb : chosenBool t.1.2
          · rw [hcb] at hpt; simp at hpt
          · exact Or.inl (Or.inl (Or.inr ⟨⟨t.1.2, hb⟩, (hchosenBool_iff _ hb).mp hcb,
              Prod.ext (Prod.ext h1.symm rfl) h2.symm⟩))
        · exact Or.inl (Or.inr ⟨t.1.2, hb, Prod.ext (Prod.ext h1.symm rfl) h2.symm⟩)
        · exact Or.inr ⟨(t.1.2, t.2), ⟨hb, h2⟩, Prod.ext (Prod.ext h1.symm rfl) rfl⟩
        · simp [dfTagPart, h1] at hpt
        · simp [dfTagPart, h1] at hpt
      · rintro ((((rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨⟨r, d⟩, ⟨hr, hd⟩, rfl⟩)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, hj, rfl⟩), rfl⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, j.2, rfl⟩)))), by
            simp [dfTagPart, (hchosenBool_iff j.1 j.2).mpr hj]⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr, rfl⟩))))), rfl⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr, hd⟩)))))), rfl⟩
    rw [hEq0]
    have hc1 : (((Finset.range m).image fun j => ((1, j), 0)) : Finset _).card = m := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h with h1; injection h1),
        Finset.card_range]
    have hc2 : (chosenIdx.image fun j : Fin m => ((4, j.1), 0)).card = q := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by
        injection h with h1; injection h1 with _ h2; exact Fin.ext h2), hchosen_card]
    have hc3 : (((Finset.range (3 * q)).image fun r => ((5, r), 0)) : Finset _).card = 3 * q := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h with h1; injection h1),
        Finset.card_range]
    have hc4 : (((Finset.range (3 * q) ×ˢ Finset.range m).image
        fun p => ((6, p.1), p.2)) : Finset _).card = 3 * q * m := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        injection h with h1 h2; injection h1 with _ h3; exact Prod.ext h3 h2),
        Finset.card_product, Finset.card_range, Finset.card_range]
    dsimp only [S0]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_singleton,
      hc1, hc2, hc3, hc4]
    · dsimp only [M]; ring
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_singleton, Finset.mem_image] at h1 h2
      subst h1; obtain ⟨_, _, h⟩ := h2; simp at h
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at h1 h2
      rcases h1 with rfl | ⟨_, _, rfl⟩ <;> obtain ⟨_, _, h⟩ := h2 <;> simp at h
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at h1 h2
      rcases h1 with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> obtain ⟨_, _, h⟩ := h2 <;> simp at h
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at h1 h2
      rcases h1 with ((rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        obtain ⟨_, _, h⟩ := h2 <;> simp at h
  · by_cases hi1 : c = 1
    · let S1 : Finset ((ℕ × ℕ) × ℕ) :=
        {((2, 0), 0)} ∪
        ((Finset.range B).image fun j => ((3, j), 0)) ∪
        ((Finset.univ \ chosenIdx).image fun j : Fin m => ((4, j.1), 0))
      have hEq1 : (dfTags k C).toFinset.filter (fun t => dfTagPart chosenBool t = c) = S1 := by
        ext t
        simp only [Finset.mem_filter, List.mem_toFinset, hmem_tags, S1, Finset.mem_union,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_range, Finset.mem_sdiff,
          Finset.mem_univ, true_and, hi1]
        constructor
        · rintro ⟨ht, hpt⟩
          rcases ht with rfl | ⟨h1, hb, h2⟩ | rfl | ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ |
              ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩
          · simp [dfTagPart] at hpt
          · simp [dfTagPart, h1] at hpt
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr ⟨t.1.2, hb, Prod.ext (Prod.ext h1.symm rfl) h2.symm⟩)
          · simp only [dfTagPart, h1] at hpt
            cases hcb : chosenBool t.1.2
            · refine Or.inr ⟨⟨t.1.2, hb⟩, ?_, Prod.ext (Prod.ext h1.symm rfl) h2.symm⟩
              intro hm
              have htr := (hchosenBool_iff t.1.2 hb).mpr hm
              rw [hcb] at htr; simp at htr
            · rw [hcb] at hpt; simp at hpt
          · simp [dfTagPart, h1] at hpt
          · simp [dfTagPart, h1] at hpt
          · simp [dfTagPart, h1] at hpt; omega
          · simp [dfTagPart, h1] at hpt; omega
        · rintro ((rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hj, rfl⟩))), rfl⟩
          · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, j.2, rfl⟩)))), ?_⟩
            have hcb : chosenBool j.1 = false := by
              cases h : chosenBool j.1
              · rfl
              · exact absurd ((hchosenBool_iff j.1 j.2).mp h) hj
            simp [dfTagPart, hcb]
      rw [hEq1]
      have hc1 : (((Finset.range B).image fun j => ((3, j), 0)) : Finset _).card = B := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h with h1; injection h1),
          Finset.card_range]
      have hc2 : ((Finset.univ \ chosenIdx).image fun j : Fin m => ((4, j.1), 0)).card =
          m - q := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by
          injection h with h1; injection h1 with _ h2; exact Fin.ext h2),
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hchosen_card]
      dsimp only [S1]
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_singleton,
        hc1, hc2]
      · dsimp only [B, M]; omega
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_singleton, Finset.mem_image] at h1 h2
        subst h1; obtain ⟨_, _, h⟩ := h2; simp at h
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at h1 h2
        rcases h1 with rfl | ⟨_, _, rfl⟩ <;> obtain ⟨_, _, h⟩ := h2 <;> simp at h
    · set t0 := c - 2
      have ht0 : t0 < k - 2 := by omega
      let St : Finset ((ℕ × ℕ) × ℕ) :=
        {((7, t0), 0)} ∪ ((Finset.range (M - 1)).image fun d => ((8, t0), d))
      have hEqt : (dfTags k C).toFinset.filter (fun t => dfTagPart chosenBool t = c) = St := by
        ext t
        simp only [Finset.mem_filter, List.mem_toFinset, hmem_tags, St, Finset.mem_union,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨ht, hpt⟩
          rcases ht with rfl | ⟨h1, hb, h2⟩ | rfl | ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ |
              ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩
          · simp [dfTagPart] at hpt; omega
          · simp [dfTagPart, h1] at hpt; omega
          · simp [dfTagPart] at hpt; omega
          · simp [dfTagPart, h1] at hpt; omega
          · simp only [dfTagPart, h1] at hpt
            cases hcb : chosenBool t.1.2 <;> (rw [hcb] at hpt; simp at hpt; omega)
          · simp [dfTagPart, h1] at hpt; omega
          · simp [dfTagPart, h1] at hpt; omega
          · simp only [dfTagPart, h1] at hpt
            have ht0_eq : t.1.2 = t0 := by omega
            exact Or.inl (Prod.ext (Prod.ext h1 ht0_eq) h2)
          · simp only [dfTagPart, h1] at hpt
            have ht0_eq : t.1.2 = t0 := by omega
            exact Or.inr ⟨t.2, h2, Prod.ext (Prod.ext h1.symm ht0_eq.symm) rfl⟩
        · rintro (rfl | ⟨d, hd, rfl⟩)
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨rfl, ht0, rfl⟩))))))),
              by simp only [dfTagPart]; omega⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr ⟨rfl, ht0, hd⟩))))))),
              by simp only [dfTagPart]; omega⟩
      rw [hEqt]
      have hc1 : (((Finset.range (M - 1)).image fun d => ((8, t0), d)) : Finset _).card =
          M - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_range]
      dsimp only [St]
      rw [Finset.card_union_of_disjoint, Finset.card_singleton, hc1]
      · dsimp only [M]; omega
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_singleton, Finset.mem_image] at h1 h2
        subst h1; obtain ⟨_, _, h⟩ := h2; simp at h

private def dfRootTag (c : ℕ) : (ℕ × ℕ) × ℕ :=
  if c = 0 then ((0, 0), 0) else if c = 1 then ((2, 0), 0) else ((7, c - 2), 0)

private theorem dfTagParent_props {k : ℕ} (C : List (List ℕ))
    (chosenBool : ℕ → Bool) (owner : ℕ → ℕ)
    (howner_lt : ∀ r < 3 * div3Unary (dfUniverse C).length, owner r < C.length)
    (howner_cb : ∀ r < 3 * div3Unary (dfUniverse C).length, chosenBool (owner r) = true)
    (howner_mem : ∀ r < 3 * div3Unary (dfUniverse C).length,
      (dfUniverse C).getD r 0 ∈ C.getD (owner r) []) :
    (∀ t ∈ dfTags k C, dfTagParent chosenBool owner t ∈ dfTags k C) ∧
    (∀ t ∈ dfTags k C,
      dfTagPart chosenBool (dfTagParent chosenBool owner t) = dfTagPart chosenBool t) ∧
    (∀ t ∈ dfTags k C, dfTagParent chosenBool owner t ≠ t →
      dfAdjDir C t (dfTagParent chosenBool owner t) = true ∨
        dfAdjDir C (dfTagParent chosenBool owner t) t = true) ∧
    (∀ t ∈ dfTags k C, dfTagParent chosenBool owner t ≠ t →
      dfTagRank (dfTagParent chosenBool owner t) < dfTagRank t) ∧
    (∀ c < k, dfRootTag c ∈ dfTags k C ∧
      dfTagPart chosenBool (dfRootTag c) = c ∧
      dfTagParent chosenBool owner (dfRootTag c) = dfRootTag c) ∧
    (∀ {c : ℕ} {t : (ℕ × ℕ) × ℕ}, c < k → t ∈ dfTags k C →
      dfTagPart chosenBool t = c → dfTagParent chosenBool owner t = t → t = dfRootTag c) := by
  have hmem := mem_dfTags_iff k C
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases (hmem t).mp ht with rfl | ⟨h1, hb, _⟩ | rfl | ⟨h1, hb, _⟩ | ⟨h1, hb, _⟩ |
        ⟨h1, hb, _⟩ | ⟨h1, hb, _⟩ | ⟨h1, hb, _⟩ | ⟨h1, hb, _⟩
    · exact (hmem _).mpr (Or.inl rfl)
    · simp only [dfTagParent, h1]; exact (hmem _).mpr (Or.inl rfl)
    · exact (hmem _).mpr (Or.inr (Or.inr (Or.inl rfl)))
    · simp only [dfTagParent, h1]; exact (hmem _).mpr (Or.inr (Or.inr (Or.inl rfl)))
    · simp only [dfTagParent, h1]
      cases chosenBool t.1.2
      · exact (hmem _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · exact (hmem _).mpr (Or.inl rfl)
    · simp only [dfTagParent, h1]
      exact (hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, howner_lt _ hb, rfl⟩)))))
    · simp only [dfTagParent, h1]
      exact (hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb, rfl⟩))))))
    · simp only [dfTagParent, h1]
      exact (hmem _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb, rfl⟩))))))))
    · simp only [dfTagParent, h1]
      exact (hmem _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb, rfl⟩))))))))
  · intro t ht
    rcases (hmem t).mp ht with rfl | ⟨h1, hb, _⟩ | rfl | ⟨h1, hb, _⟩ | ⟨h1, hb, _⟩ |
        ⟨h1, hb, _⟩ | ⟨h1, hb, _⟩ | ⟨h1, hb, _⟩ | ⟨h1, hb, _⟩
    · rfl
    · simp [dfTagParent, dfTagPart, h1]
    · rfl
    · simp [dfTagParent, dfTagPart, h1]
    · simp only [dfTagParent, dfTagPart, h1]
      cases chosenBool t.1.2 <;> rfl
    · simp only [dfTagParent, dfTagPart, h1, howner_cb _ hb, ↓reduceIte]
    · simp [dfTagParent, dfTagPart, h1]
    · simp [dfTagParent, dfTagPart, h1]
    · simp [dfTagParent, dfTagPart, h1]
  · intro t ht hne
    rcases (hmem t).mp ht with rfl | ⟨h1, hb, h2⟩ | rfl | ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ |
        ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩
    · exact absurd rfl hne
    · right; simp [dfTagParent, dfAdjDir, h1]
    · exact absurd rfl hne
    · right; simp [dfTagParent, dfAdjDir, h1]
    · simp only [dfTagParent, h1]
      cases chosenBool t.1.2 <;> (right; simp [dfAdjDir, h1])
    · left
      simp only [dfTagParent, dfAdjDir, h1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inl (Or.inr ⟨⟨trivial, trivial⟩, howner_mem _ hb⟩)
    · right; simp [dfTagParent, dfAdjDir, h1]
    · simp only [dfTagParent, h1] at hne
      rcases t with ⟨⟨a, b⟩, d⟩; simp only at h1 h2 hne; subst h1; subst h2; exact absurd rfl hne
    · right; simp [dfTagParent, dfAdjDir, h1]
  · intro t ht hne
    rcases (hmem t).mp ht with rfl | ⟨h1, _, h2⟩ | rfl | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ |
        ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
    · exact absurd rfl hne
    · simp [dfTagParent, dfTagRank, h1]
    · exact absurd rfl hne
    · simp [dfTagParent, dfTagRank, h1]
    · simp only [dfTagParent, dfTagRank, h1]
      cases chosenBool t.1.2 <;> decide
    · simp [dfTagParent, dfTagRank, h1]
    · simp [dfTagParent, dfTagRank, h1]
    · simp only [dfTagParent, h1] at hne
      rcases t with ⟨⟨a, b⟩, d⟩; simp only at h1 h2 hne; subst h1; subst h2; exact absurd rfl hne
    · simp [dfTagParent, dfTagRank, h1]
  · intro c hc
    dsimp only [dfRootTag]
    split_ifs with h0 h1
    · subst h0; exact ⟨(hmem _).mpr (Or.inl rfl), rfl, rfl⟩
    · subst h1; exact ⟨(hmem _).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl, rfl⟩
    · refine ⟨(hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, by dsimp only; omega, rfl⟩)))))))), ?_, rfl⟩
      simp only [dfTagPart]; omega
  · intro c t _ ht hpc hfix
    rcases (hmem t).mp ht with rfl | ⟨h1, _, h2⟩ | rfl | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ |
        ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
    · simp only [dfTagPart] at hpc; subst hpc; rfl
    · simp only [dfTagParent, h1] at hfix; rw [← hfix] at h1; simp at h1
    · simp only [dfTagPart] at hpc; subst hpc; rfl
    · simp only [dfTagParent, h1] at hfix; rw [← hfix] at h1; simp at h1
    · simp only [dfTagParent, h1] at hfix
      cases hcb : chosenBool t.1.2
      · rw [hcb] at hfix; simp only [Bool.false_eq_true, ↓reduceIte] at hfix
        rw [← hfix] at h1; simp at h1
      · rw [hcb] at hfix; simp only [↓reduceIte] at hfix
        rw [← hfix] at h1; simp at h1
    · simp only [dfTagParent, h1] at hfix; rw [← hfix] at h1; simp at h1
    · simp only [dfTagParent, h1] at hfix; rw [← hfix] at h1; simp at h1
    · simp only [dfTagPart, h1] at hpc
      rcases t with ⟨⟨a, b⟩, d⟩; simp only at h1 h2 hpc; subst h1; subst h2; subst hpc
      simp only [dfRootTag, show 2 + b ≠ 0 by omega, show 2 + b ≠ 1 by omega, ↓reduceIte]
      have : 2 + b - 2 = b := by omega
      rw [this]
    · simp only [dfTagParent, h1] at hfix; rw [← hfix] at h1; simp at h1

/-- Forward direction: if `C ∈ ThreeExactCover` and `dfWellFormed C = true`, then
`dfReduceRaw k W C` admits a feasible $k$-PBST solution of bottleneck at most `1`. -/
theorem exists_feasible_dfReduceRaw_of_mem {k W : ℕ} (hk : 2 ≤ k) {C : List (List ℕ)}
    (hwf : dfWellFormed C = true) (hmem : C ∈ ThreeExactCover) :
    ∃ parts, IsFeasibleEncodedPBST k (dfReduceRaw k W C) parts ∧
      pbstOutputBottleneckNat (dfReduceRaw k W C) parts ≤ 1 := by
  classical
  obtain ⟨htriples, Dcov, hDsub, hDexact⟩ := hmem
  set U := dfUniverse C
  set m := C.length
  set q := div3Unary U.length
  set M := 1 + m + q + 3 * q * (m + 1)
  set tags := dfTags k C
  have hwf' := hwf
  simp only [dfWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf'
  have hU_len : 3 * q = U.length := hwf'.1.1.2
  have hq_le_m : q ≤ m := hwf'.2
  have hnd_tags : tags.Nodup := nodup_dfTags k C
  have hlen_tags : tags.length = k * M := length_dfTags hk C
  have hlen_D : (dfReduceRaw k W C).length = tags.length := List.length_map _
  let chosenIdx : Finset (Fin m) :=
    Dcov.attach.image fun S => ⟨C.idxOf S.1, List.idxOf_lt_length_of_mem (hDsub S.1 S.2)⟩
  have hchosen_get : ∀ S : Dcov,
      C[C.idxOf S.1]'(List.idxOf_lt_length_of_mem (hDsub S.1 S.2)) = S.1 := fun S =>
    List.getElem_idxOf _
  have hchosen_card : chosenIdx.card = Dcov.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro S₁ S₂ hEq
      have h1 := hchosen_get S₁
      have h2 := hchosen_get S₂
      have hi : C.idxOf S₁.1 = C.idxOf S₂.1 := congrArg Fin.val hEq
      exact Subtype.ext (by rw [← h1, ← h2]; congr 1)
  have hDcov_card : Dcov.card = q := by
    have hsum : ∑ S ∈ Dcov, S.toFinset.card = U.toFinset.card := by
      have hbi : Dcov.biUnion List.toFinset = U.toFinset := by
        ext u
        simp only [Finset.mem_biUnion, List.mem_toFinset, U, dfUniverse, List.mem_eraseDupsBy_eq]
        constructor
        · rintro ⟨S, hSD, huS⟩
          exact List.mem_flatten.mpr ⟨S, hDsub S hSD, huS⟩
        · intro hu
          obtain ⟨S, hS⟩ := Finset.card_eq_one.mp (hDexact u hu)
          have hS' : S ∈ Dcov.filter (u ∈ ·) := hS ▸ Finset.mem_singleton_self S
          exact ⟨S, (Finset.mem_filter.mp hS').1, (Finset.mem_filter.mp hS').2⟩
      rw [← hbi, Finset.card_biUnion]
      intro S₁ h1 S₂ h2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [List.mem_toFinset] at hu1 hu2
      have hflat : u ∈ C.flatten := List.mem_flatten.mpr ⟨S₁, hDsub S₁ h1, hu1⟩
      have hc1 := Finset.card_le_one.mp (hDexact u hflat).le S₁
        (Finset.mem_filter.mpr ⟨h1, hu1⟩) S₂ (Finset.mem_filter.mpr ⟨h2, hu2⟩)
      exact hne hc1
    have h3 : ∑ S ∈ Dcov, S.toFinset.card = 3 * Dcov.card := by
      have h3' : ∀ S ∈ Dcov, S.toFinset.card = 3 := fun S hS => by
        have ht := htriples S (hDsub S hS)
        rw [List.toFinset_card_of_nodup ht.2, ht.1]
      rw [Finset.sum_congr rfl h3', Finset.sum_const, smul_eq_mul, mul_comm]
    have hU_nd : U.Nodup := List.nodup_eraseDupsBy_eq _
    rw [h3, List.toFinset_card_of_nodup hU_nd] at hsum
    omega
  have hchosen_cover : ∀ r < 3 * q, ∃ j ∈ chosenIdx, U.getD r 0 ∈ C.getD j.1 [] := by
    intro r hr
    have hr' : r < U.length := by omega
    have hu_flat : U[r] ∈ C.flatten := List.mem_eraseDupsBy_eq.mp (List.getElem_mem hr')
    obtain ⟨S, hS⟩ := Finset.card_eq_one.mp (hDexact U[r] hu_flat)
    have hS' : S ∈ Dcov.filter (U[r] ∈ ·) := hS ▸ Finset.mem_singleton_self S
    have hSD : S ∈ Dcov := (Finset.mem_filter.mp hS').1
    have huS : U[r] ∈ S := (Finset.mem_filter.mp hS').2
    let j : Fin m := ⟨C.idxOf S, List.idxOf_lt_length_of_mem (hDsub S hSD)⟩
    refine ⟨j, Finset.mem_image.mpr ⟨⟨S, hSD⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ j.2, List.getElem_idxOf]
    exact huS
  let chosenBool : ℕ → Bool := fun j =>
    if h : j < m then decide ((⟨j, h⟩ : Fin m) ∈ chosenIdx) else false
  have hchosenBool_iff : ∀ j (hj : j < m), chosenBool j = true ↔ (⟨j, hj⟩ : Fin m) ∈ chosenIdx :=
    fun j hj => by simp [chosenBool, hj]
  let elemOwner : ℕ → ℕ := fun r =>
    if h : r < 3 * q then (hchosen_cover r h).choose.1 else 0
  have howner_lt : ∀ r < 3 * div3Unary (dfUniverse C).length, elemOwner r < C.length := by
    intro r hr
    have hr' : r < 3 * q := hr
    simp only [elemOwner, hr', ↓reduceDIte]
    exact (hchosen_cover r hr').choose.2
  have howner_cb : ∀ r < 3 * div3Unary (dfUniverse C).length, chosenBool (elemOwner r) = true := by
    intro r hr
    have hr' : r < 3 * q := hr
    simp only [elemOwner, hr', ↓reduceDIte]
    exact (hchosenBool_iff _ (hchosen_cover r hr').choose.2).mpr (hchosen_cover r hr').choose_spec.1
  have howner_mem : ∀ r < 3 * div3Unary (dfUniverse C).length,
      (dfUniverse C).getD r 0 ∈ C.getD (elemOwner r) [] := by
    intro r hr
    have hr' : r < 3 * q := hr
    simp only [elemOwner, hr', ↓reduceDIte]
    exact (hchosen_cover r hr').choose_spec.2
  obtain ⟨hpar_mem, hpar_part, hpar_adj, hpar_rank, hroot_props, hfix_eq_root⟩ :=
    dfTagParent_props (k := k) C chosenBool elemOwner howner_lt howner_cb howner_mem
  let partVerts : ℕ → List ℕ := fun c =>
    (List.range tags.length).filter fun idx =>
      decide (dfTagPart chosenBool (tags.getD idx ((9, 0), 0)) = c)
  let partEdges : ℕ → List (ℕ × ℕ) := fun c =>
    (partVerts c).map fun idx =>
      (idx, tags.idxOf (dfTagParent chosenBool elemOwner (tags.getD idx ((9, 0), 0))))
  let parts : List (List ℕ × List (ℕ × ℕ)) :=
    (List.range k).map fun c => (partVerts c, partEdges c)
  have htag_in : ∀ idx (h : idx < tags.length), tags.getD idx ((9, 0), 0) = tags[idx] :=
    fun idx h => List.getD_eq_getElem _ _ h
  have hparts_fst : ∀ (i : Fin parts.length), parts[i].1 = partVerts i.1 :=
    fun i => by simp [parts]
  have hparts_snd : ∀ (i : Fin parts.length), parts[i].2 = partEdges i.1 :=
    fun i => by simp [parts]
  have hsel_mem : ∀ (i : Fin parts.length) (x : Fin (dfReduceRaw k W C).length),
      x ∈ selectedVerts (dfReduceRaw k W C) parts[i].1 ↔
        dfTagPart chosenBool (tags[x.1]'(Nat.lt_of_lt_of_eq x.2 hlen_D)) = i.1 := by
    intro i x
    have hxlt : x.1 < tags.length := Nat.lt_of_lt_of_eq x.2 hlen_D
    rw [mem_selectedVerts, hparts_fst i]
    simp only [partVerts, List.mem_filter, List.mem_range, decide_eq_true_eq,
      htag_in x.1 hxlt, hxlt, true_and]
  have hcard_part : ∀ (i : Fin parts.length),
      (selectedVerts (dfReduceRaw k W C) parts[i].1).card = M := by
    intro i
    have hi : i.1 < k := by simpa [parts] using i.2
    let f : Fin (dfReduceRaw k W C).length → (ℕ × ℕ) × ℕ :=
      fun x => tags[x.1]'(Nat.lt_of_lt_of_eq x.2 hlen_D)
    have hfinj : Function.Injective f := fun x y hEq =>
      Fin.ext ((List.Nodup.getElem_inj_iff hnd_tags).mp hEq)
    have himg : (selectedVerts (dfReduceRaw k W C) parts[i].1).image f =
        tags.toFinset.filter fun t => dfTagPart chosenBool t = i.1 := by
      ext t
      simp only [Finset.mem_image, hsel_mem, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨List.getElem_mem _, hx⟩
      · rintro ⟨ht, hpt⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
        exact ⟨⟨idx, Nat.lt_of_lt_of_eq hidx hlen_D.symm⟩, hpt, rfl⟩
    rw [← Finset.card_image_of_injective _ hfinj, himg]
    exact dfTagPart_filter_card hk C chosenIdx chosenBool hchosenBool_iff
      (hchosen_card.trans hDcov_card) hq_le_m hi
  refine ⟨parts, ⟨by simp [parts], ?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hi : i.1 < k := by simpa [parts] using i.2
    let S := selectedVerts (dfReduceRaw k W C) parts[i].1
    have hrt_lt : tags.idxOf (dfRootTag i.1) < (dfReduceRaw k W C).length := by
      rw [hlen_D]; exact List.idxOf_lt_length_of_mem (hroot_props i.1 hi).1
    have hrt_S : (⟨tags.idxOf (dfRootTag i.1), hrt_lt⟩ : Fin (dfReduceRaw k W C).length) ∈ S := by
      rw [hsel_mem, List.getElem_idxOf, (hroot_props i.1 hi).2.1]
    let par : S → S := fun x =>
      let t := tags[x.1.1]'(Nat.lt_of_lt_of_eq x.1.2 hlen_D)
      let p := dfTagParent chosenBool elemOwner t
      have hp_mem : p ∈ tags := hpar_mem t (List.getElem_mem _)
      have hp_lt : tags.idxOf p < (dfReduceRaw k W C).length := by
        rw [hlen_D]; exact List.idxOf_lt_length_of_mem hp_mem
      have hp_S : (⟨tags.idxOf p, hp_lt⟩ : Fin (dfReduceRaw k W C).length) ∈ S := by
        rw [hsel_mem, List.getElem_idxOf, hpar_part t (List.getElem_mem _),
          ← (hsel_mem i x.1).mp x.2]
      ⟨⟨tags.idxOf p, hp_lt⟩, hp_S⟩
    have hpar_val : ∀ a : S,
        (par a).1.1 =
          tags.idxOf (dfTagParent chosenBool elemOwner
            (tags[a.1.1]'(Nat.lt_of_lt_of_eq a.1.2 hlen_D))) := fun _ => rfl
    have hpt : (SimpleGraph.parentGraph par).IsTree := by
      refine isTree_parentGraph_of_rank_lt ⟨⟨tags.idxOf (dfRootTag i.1), hrt_lt⟩, hrt_S⟩ par
        (fun x => dfTagRank (tags[x.1.1]'(Nat.lt_of_lt_of_eq x.1.2 hlen_D))) ?_ ?_
      · apply Subtype.ext; apply Fin.ext
        rw [hpar_val]
        simp only [List.getElem_idxOf, (hroot_props i.1 hi).2.2]
      · intro x hx
        have hxlt : x.1.1 < tags.length := Nat.lt_of_lt_of_eq x.1.2 hlen_D
        have htx : dfTagParent chosenBool elemOwner tags[x.1.1] ≠ tags[x.1.1] := by
          intro hfix
          have hEq := hfix_eq_root hi (List.getElem_mem hxlt) ((hsel_mem i x.1).mp x.2) hfix
          apply hx; apply Subtype.ext; apply Fin.ext
          change x.1.1 = tags.idxOf (dfRootTag i.1)
          rw [← hEq]
          exact (hnd_tags.idxOf_getElem x.1.1 hxlt).symm
        have hget : tags[(par x).1.1]'(Nat.lt_of_lt_of_eq (par x).1.2 hlen_D) =
            dfTagParent chosenBool elemOwner tags[x.1.1] := by
          simp only [hpar_val, List.getElem_idxOf]
        rw [hget]
        exact hpar_rank _ (List.getElem_mem hxlt) htx
    have hEq : edgeListGraph (dfReduceRaw k W C) parts[i].1 parts[i].2 =
        SimpleGraph.parentGraph par := by
      ext x y
      rw [edgeListGraph_adj, SimpleGraph.parentGraph_adj, hparts_snd i]
      simp only [partEdges, List.mem_map, Prod.mk.injEq]
      have hmem_e : ∀ a b : S,
          (∃ idx ∈ partVerts i.1, idx = a.1.1 ∧
            tags.idxOf (dfTagParent chosenBool elemOwner (tags.getD idx ((9, 0), 0))) = b.1.1) ↔
            par a = b := by
        intro a b
        have ha_pv : a.1.1 ∈ partVerts i.1 := hparts_fst i ▸ mem_selectedVerts.mp a.2
        have halt : a.1.1 < tags.length := Nat.lt_of_lt_of_eq a.1.2 hlen_D
        constructor
        · rintro ⟨idx, _, rfl, hidx⟩
          apply Subtype.ext; apply Fin.ext
          rw [hpar_val a]
          rwa [htag_in a.1.1 halt] at hidx
        · intro h
          refine ⟨a.1.1, ha_pv, rfl, ?_⟩
          rw [htag_in a.1.1 halt, ← hpar_val a]
          exact congrArg (fun z : S => z.1.1) h
      simp only [hmem_e, eq_comm (a := par y)]
    rw [hEq]; exact hpt
  · intro i
    rw [hcard_part i, hlen_D, hlen_tags, mul_comm]
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [hsel_mem] at hxi hxj
    exact hij (Fin.ext (hxi.symm.trans hxj))
  · rw [pbstOutputBottleneckNat_le_iff]
    intro i
    rw [graphBottleneckNat_le_iff]
    intro x y hxy
    have hstep : ∀ a b : selectedVerts (dfReduceRaw k W C) parts[i].1,
        (a.1.1, b.1.1) ∈ parts[i].2 → a.1 ≠ b.1 →
        TSP.finDist (dfReduceRaw k W C) a.1 b.1 ≤ 1 := by
      intro a b hab hne
      rw [hparts_snd i] at hab
      simp only [partEdges, List.mem_map, Prod.mk.injEq] at hab
      obtain ⟨idx, _, rfl, hb_eq⟩ := hab
      have ha_lt : a.1.1 < tags.length := Nat.lt_of_lt_of_eq a.1.2 hlen_D
      have hb_lt : b.1.1 < tags.length := Nat.lt_of_lt_of_eq b.1.2 hlen_D
      have htb : tags[b.1.1] = dfTagParent chosenBool elemOwner tags[a.1.1] := by
        simp only [← hb_eq, htag_in a.1.1 ha_lt, List.getElem_idxOf]
      have htne : tags[a.1.1] ≠ tags[b.1.1] := fun h =>
        hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd_tags).mp h))
      have hadj := hpar_adj tags[a.1.1] (List.getElem_mem ha_lt) (by rw [← htb]; exact htne.symm)
      rw [← htb] at hadj
      dsimp only [tags] at hadj
      rw [TSP.finDist, dist_dfReduceRaw k W C ha_lt hb_lt, dfEntry, ite_eq_right htne]
      rcases hadj with h1 | h2
      · simp [h1]
      · simp [h2]
    rcases edgeListGraph_adj.mp hxy with ⟨hne, h1 | h2⟩
    · exact hstep x y h1 (fun h => hne (Subtype.ext h))
    · have h1 := hstep y x h2 (fun h => hne (Subtype.ext h.symm))
      have hsymm := (isEncodedPBSTInstance_dfReduceRaw hk W C hwf).1.symm x.1.1 x.1.2 y.1.1 y.1.2
      simpa [TSP.finDist, hsymm] using h1


end Papers.arxiv_2111_05780

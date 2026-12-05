module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Coarse selectors of
   graphs", arXiv:2104.10654, https://arxiv.org/abs/2104.10654. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2104_10654.SelectorClaims

/-!
# Inductive Two-Sided Ray Construction in Unbounded Graphs

Inductive construction of a coarsely dense subset `S = {c} ∪ A_∞ ∪ B_∞` from a coarse
`2`-selector on an unbounded connected graph (`main.tex:384-435`), formalized in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_10654.IsGeodesicVertexPath.twoSelectorRel_of_add_le`,
  `Papers.arxiv_2104_10654.IsGeodesicVertexPath.twoSelectorRel_rev_of_add_le`: monotonicity of
  `twoSelectorRel` at separation `≥ r + 1` along a geodesic vertex path.
- `Papers.arxiv_2104_10654.RayArm`, `Papers.arxiv_2104_10654.RayStage`,
  `Papers.arxiv_2104_10654.RayStage.exists_init`, `Papers.arxiv_2104_10654.exists_arm_splice`,
  `Papers.arxiv_2104_10654.RayStage.exists_step`: inductive arm and two-sided chain states
  maintaining unit-step tails and tournament orientation across `c`, splice lemma, and inductive
  extension step.

## Source correspondence

- Paper: Igor Protasov, *Coarse selectors of graphs*, `arXiv:2104.10654` (`main.tex`).
- Section 2 (`main.tex:384-433`): `RayArm`, `RayStage`, `RayStage.exists_init`,
  `exists_arm_splice`, `RayStage.exists_step`.
-/

public section

namespace Papers.arxiv_2104_10654

open Set CoarseSpace SimpleGraph
open scoped NNReal ENNReal Papers.arxiv_2104_10654

section GeodesicMonotonicity

variable {V : Type*} {Γ : SimpleGraph V} [hconn : Fact Γ.Connected]
  {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}

/-- Unboundedness of `Γ.WithGraphDist` yields vertices at arbitrary graph distance from `c`. -/
theorem exists_dist_gt_of_not_boundedSpace (hunb : ¬ BoundedSpace Γ.WithGraphDist) (c : V) (R : ℕ) :
    ∃ v : V, R < Γ.dist c v := by
  by_contra! hall
  exact hunb (boundedSpace_withGraphDist_iff.mpr ⟨c, R, hall⟩)

/-- Along a geodesic vertex path `g` of length `L`, if `g 0 ≺_f g (r + 1)` where
`twoSelectorModulus hf ≤ r`, then `g i ≺_f g j` for all `i + r + 1 ≤ j ≤ L`. -/
theorem IsGeodesicVertexPath.twoSelectorRel_of_add_le
    (hf : IsSelector (pairFamily Γ.WithGraphDist) f) {r L : ℕ}
    (hr : twoSelectorModulus hf ≤ r) {g : ℕ → V} (hgeo : IsGeodesicVertexPath Γ g L)
    (h0 : twoSelectorRel Γ f (g 0) (g (r + 1))) {i j : ℕ} (hij : i + r + 1 ≤ j) (hjL : j ≤ L) :
    twoSelectorRel Γ f (g i) (g j) := by
  have hdiag : ∀ k, k + r + 1 ≤ L → twoSelectorRel Γ f (g k) (g (k + r + 1)) := by
    intro k hkL
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hk1 : k + r + 1 ≤ L := by omega
      have h1 : twoSelectorRel Γ f (g k) (g (k + 1 + r + 1)) := by
        refine twoSelectorRel_step_right hf hr ?_ ?_ (ih hk1)
        · rw [show k + 1 + r + 1 = k + r + 1 + 1 by omega]
          exact (hgeo.2 (k + r + 1) (by omega)).le
        · rw [notMem_metricBall_iff_lt_dist, hgeo.dist_eq (by omega : k ≤ k + 1 + r + 1) hkL]
          omega
      refine twoSelectorRel_step_left hf hr (hgeo.2 k (by omega)).le ?_ ?_ h1
      · rw [notMem_metricBall_iff_lt_dist, Γ.dist_comm,
          hgeo.dist_eq (by omega : k ≤ k + 1 + r + 1) hkL]
        omega
      · intro heq
        have hd := hgeo.dist_eq (by omega : k + 1 ≤ k + 1 + r + 1) hkL
        rw [heq, Γ.dist_self] at hd
        omega
  have hbase := hdiag i (hij.trans hjL)
  let u : ℕ → V := fun t ↦ g (i + r + 1 + t)
  have hu := twoSelectorRel_walk_right hf hr (v := g i) (u := u) (k := j - (i + r + 1))
    (fun t ht ↦ by
      dsimp only [u]
      rw [show i + r + 1 + (t + 1) = i + r + 1 + t + 1 by omega]
      exact (hgeo.2 _ (by omega)).le)
    (fun t ht ↦ by
      rw [notMem_metricBall_iff_lt_dist]
      dsimp only [u]
      rw [hgeo.dist_eq (by omega : i ≤ i + r + 1 + t) (by omega)]
      omega)
    (by simpa [u] using hbase)
  have hidx : i + r + 1 + (j - (i + r + 1)) = j := by omega
  simpa [u, hidx] using hu

/-- Reverse orientation of `IsGeodesicVertexPath.twoSelectorRel_of_add_le`. -/
theorem IsGeodesicVertexPath.twoSelectorRel_rev_of_add_le
    (hf : IsSelector (pairFamily Γ.WithGraphDist) f) {r L : ℕ}
    (hr : twoSelectorModulus hf ≤ r) {g : ℕ → V} (hgeo : IsGeodesicVertexPath Γ g L)
    (h0 : twoSelectorRel Γ f (g (r + 1)) (g 0)) {i j : ℕ} (hij : i + r + 1 ≤ j) (hjL : j ≤ L) :
    twoSelectorRel Γ f (g j) (g i) := by
  have hdiag : ∀ k, k + r + 1 ≤ L → twoSelectorRel Γ f (g (k + r + 1)) (g k) := by
    intro k hkL
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hk1 : k + r + 1 ≤ L := by omega
      have h1 : twoSelectorRel Γ f (g (k + 1 + r + 1)) (g k) := by
        refine twoSelectorRel_step_left hf hr ?_ ?_ ?_ (ih hk1)
        · rw [show k + 1 + r + 1 = k + r + 1 + 1 by omega]
          exact (hgeo.2 (k + r + 1) (by omega)).le
        · rw [notMem_metricBall_iff_lt_dist, hgeo.dist_eq (by omega : k ≤ k + r + 1) hk1]
          omega
        · intro heq
          have hd := hgeo.dist_eq (by omega : k ≤ k + 1 + r + 1) hkL
          rw [heq, Γ.dist_self] at hd
          omega
      refine twoSelectorRel_step_right hf hr (hgeo.2 k (by omega)).le ?_ h1
      rw [notMem_metricBall_iff_lt_dist, Γ.dist_comm,
        hgeo.dist_eq (by omega : k + 1 ≤ k + 1 + r + 1) hkL]
      omega
  have hbase := hdiag i (hij.trans hjL)
  let u : ℕ → V := fun t ↦ g (i + r + 1 + t)
  have hu := twoSelectorRel_walk_left hf hr (v := g i) (u := u) (k := j - (i + r + 1))
    (fun t ht ↦ by
      dsimp only [u]
      rw [show i + r + 1 + (t + 1) = i + r + 1 + t + 1 by omega]
      exact (hgeo.2 _ (by omega)).le)
    (fun t ht ↦ by
      rw [notMem_metricBall_iff_lt_dist]
      dsimp only [u]
      rw [hgeo.dist_eq (by omega : i ≤ i + r + 1 + t) (by omega)]
      omega)
    (by simpa [u] using hbase)
  have hidx : i + r + 1 + (j - (i + r + 1)) = j := by omega
  simpa [u, hidx] using hu

end GeodesicMonotonicity

section InductiveArms

variable {V : Type*} {Γ : SimpleGraph V} [hconn : Fact Γ.Connected] {c : V} {r p : ℕ}

/-- One inductive ray arm rooted at `c` with `p`-bounded steps, radial distance
`Γ.dist c (a i) = i`, a unit-step prefix `[0, 3p + 1]`, and a unit-step geodesic tail
`[unitStart, len]` containing the `5p ± r` splice window. -/
structure RayArm (Γ : SimpleGraph V) (c : V) (r p : ℕ) where
  /-- Sequence of vertices along the ray arm, starting at `a 0 = c`. -/
  a : ℕ → V
  /-- Terminal index of the active finite arm segment `[0, len]`. -/
  len : ℕ
  /-- Starting index of the unit-step geodesic tail `[unitStart, len]`. -/
  unitStart : ℕ
  zero_eq : a 0 = c
  dist_origin : ∀ i ≤ len, Γ.dist c (a i) = i
  step_le : ∀ i < len, Γ.dist (a i) (a (i + 1)) ≤ p
  unit_prefix : ∀ i < 3 * p + 1, Γ.dist (a i) (a (i + 1)) = 1
  unit_tail : ∀ i, unitStart ≤ i → i < len → Γ.dist (a i) (a (i + 1)) = 1
  unit_window : unitStart + 5 * p + r ≤ len
  len_ge : 10 * p + 1 ≤ len

private lemma rayArm_splice_bounds (arm : RayArm Γ c r p) {v : ℕ → V} {n j : ℕ}
    (hv0 : v 0 = c) (hvgeo : IsGeodesicVertexPath Γ v n) (hjn : j ≤ n)
    (hball : v j ∈ Γ.metricBall (arm.a (arm.len - 5 * p)) r) :
    10 * p + 1 ≤ arm.len ∧
      Γ.dist c (v j) = j ∧
      Γ.dist c (arm.a (arm.len - 5 * p)) = arm.len - 5 * p ∧
      arm.len - 5 * p ≤ j + r ∧
      j ≤ arm.len - 5 * p + r := by
  have hlen := arm.len_ge
  have hdv : Γ.dist c (v j) = j := by simpa [hv0] using hvgeo.dist_eq (Nat.zero_le j) hjn
  have hda : Γ.dist c (arm.a (arm.len - 5 * p)) = arm.len - 5 * p :=
    arm.dist_origin (arm.len - 5 * p) (by omega)
  have hb : Γ.dist (arm.a (arm.len - 5 * p)) (v j) ≤ r := mem_metricBall_iff_dist_le.mp hball
  have ht1 := hconn.out.dist_triangle (u := c) (v := arm.a (arm.len - 5 * p)) (w := v j)
  have ht2 := hconn.out.dist_triangle (u := c) (v := v j) (w := arm.a (arm.len - 5 * p))
  rw [Γ.dist_comm (u := v j)] at ht2
  exact ⟨hlen, hdv, hda, by omega, by omega⟩

namespace RayArm

/-- Any two vertices in the unit-step tail `[unitStart, len]` of a `RayArm` are at exact index
distance. -/
theorem dist_eq_natAbs_sub (arm : RayArm Γ c r p) {i j : ℕ}
    (hi0 : arm.unitStart ≤ i) (hi : i ≤ arm.len) (hj0 : arm.unitStart ≤ j) (hj : j ≤ arm.len) :
    Γ.dist (arm.a i) (arm.a j) = ((i : ℤ) - (j : ℤ)).natAbs := by
  have hus : arm.unitStart ≤ arm.len := by
    have := arm.unit_window; omega
  let g : ℕ → V := fun t ↦ arm.a (arm.unitStart + t)
  have hstep : ∀ t < arm.len - arm.unitStart, Γ.dist (g t) (g (t + 1)) = 1 := by
    intro t ht
    dsimp only [g]
    rw [show arm.unitStart + (t + 1) = arm.unitStart + t + 1 by omega]
    exact arm.unit_tail (arm.unitStart + t) (by omega) (by omega)
  have hub : ∀ d ≤ arm.len - arm.unitStart, Γ.dist (g 0) (g d) ≤ d := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have htri := hconn.out.dist_triangle (u := g 0) (v := g d) (w := g (d + 1))
      have hs := hstep d (by omega)
      have ih' := ih (by omega)
      omega
  have hlb : arm.len - arm.unitStart ≤ Γ.dist (g 0) (g (arm.len - arm.unitStart)) := by
    have htri := hconn.out.dist_triangle (u := c) (v := arm.a arm.unitStart) (w := arm.a arm.len)
    have hd1 := arm.dist_origin arm.unitStart hus
    have hd2 := arm.dist_origin arm.len le_rfl
    have hidx : arm.unitStart + (arm.len - arm.unitStart) = arm.len := by omega
    dsimp only [g]
    rw [Nat.add_zero, hidx]
    omega
  have hgeo : IsGeodesicVertexPath Γ g (arm.len - arm.unitStart) :=
    ⟨le_antisymm (hub _ le_rfl) hlb, hstep⟩
  rcases le_total i j with hij | hji
  · have hd := hgeo.dist_eq (i := i - arm.unitStart) (j := j - arm.unitStart) (by omega) (by omega)
    have hi' : arm.unitStart + (i - arm.unitStart) = i := by omega
    have hj' : arm.unitStart + (j - arm.unitStart) = j := by omega
    dsimp only [g] at hd
    rw [hi', hj'] at hd
    omega
  · have hd := hgeo.dist_eq (i := j - arm.unitStart) (j := i - arm.unitStart) (by omega) (by omega)
    have hi' : arm.unitStart + (i - arm.unitStart) = i := by omega
    have hj' : arm.unitStart + (j - arm.unitStart) = j := by omega
    dsimp only [g] at hd
    rw [hi', hj', Γ.dist_comm] at hd
    omega

/-- Splicing a geodesic `v` of length `n ≥ arm.len + 6p + r + 1` at a vertex
`v j ∈ B(arm.a (arm.len - 5p), r)` extends `arm` while preserving `arm.a` on
`[0, arm.len - 5p - r]`. -/
def extend (arm : RayArm Γ c r p) (_hrp : r ≤ p) (hp : 2 * r + 1 ≤ p) {v : ℕ → V} {n j : ℕ}
    (hn : arm.len + 6 * p + r + 1 ≤ n) (hv0 : v 0 = c) (hvgeo : IsGeodesicVertexPath Γ v n)
    (hjn : j ≤ n) (hball : v j ∈ Γ.metricBall (arm.a (arm.len - 5 * p)) r) :
    RayArm Γ c r p where
  a := fun i ↦ if i ≤ j then arm.a i else v i
  len := n
  unitStart := j + 1
  zero_eq := by simp [arm.zero_eq]
  dist_origin := by
    obtain ⟨hlen, _, _, hj_lo, _⟩ := rayArm_splice_bounds arm hv0 hvgeo hjn hball
    intro i hin
    split_ifs with hij
    · exact arm.dist_origin i (by omega)
    · simpa [hv0] using hvgeo.dist_eq (Nat.zero_le i) hin
  step_le := by
    obtain ⟨hlen, _, _, hj_lo, hj_hi⟩ := rayArm_splice_bounds arm hv0 hvgeo hjn hball
    have huw := arm.unit_window
    have hb : Γ.dist (arm.a (arm.len - 5 * p)) (v j) ≤ r := mem_metricBall_iff_dist_le.mp hball
    have hdist_ja : Γ.dist (arm.a j) (arm.a (arm.len - 5 * p)) ≤ r := by
      have hd := arm.dist_eq_natAbs_sub (i := j) (j := arm.len - 5 * p)
        (by omega) (by omega) (by omega) (by omega)
      omega
    intro i hin
    by_cases hij : i < j
    · simp only [hij.le, Nat.succ_le_of_lt hij, ↓reduceIte]
      exact arm.step_le i (by omega)
    · by_cases heq : i = j
      · subst heq
        have hlt : ¬ i + 1 ≤ i := by omega
        simp only [le_rfl, hlt, ↓reduceIte]
        have hs1 := hconn.out.dist_triangle (u := arm.a i) (v := arm.a (arm.len - 5 * p)) (w := v i)
        have hs2 := hconn.out.dist_triangle (u := arm.a i) (v := v i) (w := v (i + 1))
        have hvstep := hvgeo.2 i (by omega)
        omega
      · have h1 : ¬ i ≤ j := by omega
        have h2 : ¬ i + 1 ≤ j := by omega
        simp only [h1, h2, ↓reduceIte]
        exact (hvgeo.2 i hin).le.trans (by omega)
  unit_prefix := by
    obtain ⟨hlen, _, _, hj_lo, _⟩ := rayArm_splice_bounds arm hv0 hvgeo hjn hball
    intro i hi
    have h1 : i ≤ j := by omega
    have h2 : i + 1 ≤ j := by omega
    simp only [h1, h2, ↓reduceIte]
    exact arm.unit_prefix i hi
  unit_tail := by
    intro i hji hin
    have h1 : ¬ i ≤ j := by omega
    have h2 : ¬ i + 1 ≤ j := by omega
    simp only [h1, h2, ↓reduceIte]
    exact hvgeo.2 i hin
  unit_window := by
    obtain ⟨_, _, _, _, hj_hi⟩ := rayArm_splice_bounds arm hv0 hvgeo hjn hball
    omega
  len_ge := by
    have := arm.len_ge; omega

/-- `extend` leaves the prefix `[0, arm.len - 5p - r]` unchanged. -/
theorem extend_apply_of_le (arm : RayArm Γ c r p) (hp : 2 * r + 1 ≤ p) {v : ℕ → V} {n j : ℕ}
    (hn : arm.len + 6 * p + r + 1 ≤ n) (hv0 : v 0 = c) (hvgeo : IsGeodesicVertexPath Γ v n)
    (hjn : j ≤ n) (hball : v j ∈ Γ.metricBall (arm.a (arm.len - 5 * p)) r)
    {i : ℕ} (hi : i ≤ arm.len - 5 * p - r) :
    (arm.extend (by omega) hp hn hv0 hvgeo hjn hball).a i = arm.a i := by
  obtain ⟨_, _, _, hj_lo, _⟩ := rayArm_splice_bounds arm hv0 hvgeo hjn hball
  have hij : i ≤ j := by omega
  simp only [extend, hij, ↓reduceIte]

/-- The extended arm has length `n`. -/
@[simp] theorem extend_len (arm : RayArm Γ c r p) (_hrp : r ≤ p) (hp : 2 * r + 1 ≤ p) {v : ℕ → V}
    {n j : ℕ} (hn : arm.len + 6 * p + r + 1 ≤ n) (hv0 : v 0 = c)
    (hvgeo : IsGeodesicVertexPath Γ v n) (hjn : j ≤ n)
    (hball : v j ∈ Γ.metricBall (arm.a (arm.len - 5 * p)) r) :
    (arm.extend _hrp hp hn hv0 hvgeo hjn hball).len = n := by simp [extend]

omit hconn in
/-- The unit-step prefix `[0, 3p + 1]` of a `RayArm` is a geodesic vertex path. -/
theorem prefix_isGeodesicVertexPath (arm : RayArm Γ c r p) :
    IsGeodesicVertexPath Γ arm.a (3 * p + 1) := by
  have hlen := arm.len_ge
  refine ⟨?_, arm.unit_prefix⟩
  rw [arm.zero_eq]
  exact arm.dist_origin (3 * p + 1) (by omega)

end RayArm

/-- `arm` is oriented outward from `c = arm.a 0` at separation `r + 1`. -/
def ArmOutward (Γ : SimpleGraph V) (f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist)
    (c : V) (r p : ℕ) (arm : RayArm Γ c r p) : Prop :=
  twoSelectorRel Γ f (arm.a 0) (arm.a (r + 1))

/-- Definitional unfolding of `ArmOutward`. -/
theorem armOutward_def (Γ : SimpleGraph V) (f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist)
    (c : V) (r p : ℕ) (arm : RayArm Γ c r p) :
    ArmOutward Γ f c r p arm ↔ twoSelectorRel Γ f (arm.a 0) (arm.a (r + 1)) := .rfl

/-- `arm` is oriented inward toward `c = arm.a 0` at separation `r + 1`. -/
def ArmInward (Γ : SimpleGraph V) (f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist)
    (c : V) (r p : ℕ) (arm : RayArm Γ c r p) : Prop :=
  twoSelectorRel Γ f (arm.a (r + 1)) (arm.a 0)

/-- Definitional unfolding of `ArmInward`. -/
theorem armInward_def (Γ : SimpleGraph V) (f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist)
    (c : V) (r p : ℕ) (arm : RayArm Γ c r p) :
    ArmInward Γ f c r p arm ↔ twoSelectorRel Γ f (arm.a (r + 1)) (arm.a 0) := .rfl

theorem ArmOutward.rel_of_le {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}
    (hf : IsSelector (pairFamily Γ.WithGraphDist) f) {c : V} {r p : ℕ} {arm : RayArm Γ c r p}
    (hout : ArmOutward Γ f c r p arm) (hr : twoSelectorModulus hf ≤ r)
    {i : ℕ} (hi1 : r + 1 ≤ i) (hi2 : i ≤ 3 * p + 1) :
    twoSelectorRel Γ f c (arm.a i) := by
  have h0 : twoSelectorRel Γ f (arm.a 0) (arm.a i) :=
    arm.prefix_isGeodesicVertexPath.twoSelectorRel_of_add_le hf hr hout (by omega) hi2
  rwa [arm.zero_eq] at h0

theorem ArmInward.rel_of_le {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}
    (hf : IsSelector (pairFamily Γ.WithGraphDist) f) {c : V} {r p : ℕ} {arm : RayArm Γ c r p}
    (hin : ArmInward Γ f c r p arm) (hr : twoSelectorModulus hf ≤ r)
    {i : ℕ} (hi1 : r + 1 ≤ i) (hi2 : i ≤ 3 * p + 1) :
    twoSelectorRel Γ f (arm.a i) c := by
  have h0 : twoSelectorRel Γ f (arm.a i) (arm.a 0) :=
    arm.prefix_isGeodesicVertexPath.twoSelectorRel_rev_of_add_le hf hr hin (by omega) hi2
  rwa [arm.zero_eq] at h0

/-- Extending an outward-oriented arm preserves `ArmOutward`, outward orientation on `[r + 1, n]`,
and outward tail monotonicity on `[arm'.unitStart, arm'.len]`. -/
theorem RayArm.extend_outward {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}
    (hf : IsSelector (pairFamily Γ.WithGraphDist) f) {c : V} {r p : ℕ}
    (arm : RayArm Γ c r p) (hr : twoSelectorModulus hf ≤ r) (hp : 2 * r + 1 ≤ p)
    (hout_all : ∀ i, r + 1 ≤ i → i ≤ arm.len → twoSelectorRel Γ f c (arm.a i))
    {v : ℕ → V} {n j : ℕ} (hn : arm.len + 6 * p + r + 1 ≤ n) (hv0 : v 0 = c)
    (hvgeo : IsGeodesicVertexPath Γ v n) (hjn : j ≤ n)
    (hball : v j ∈ Γ.metricBall (arm.a (arm.len - 5 * p)) r) :
    let arm' := arm.extend (by omega) hp hn hv0 hvgeo hjn hball
    ArmOutward Γ f c r p arm' ∧
      (∀ i, r + 1 ≤ i → i ≤ arm'.len → twoSelectorRel Γ f c (arm'.a i)) ∧
      (∀ i₁ i₂, arm'.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ arm'.len →
        twoSelectorRel Γ f (arm'.a i₁) (arm'.a i₂)) := by
  obtain ⟨hlen, hdv, hda, hj_lo, hj_hi⟩ := rayArm_splice_bounds arm hv0 hvgeo hjn hball
  have hb : Γ.dist (arm.a (arm.len - 5 * p)) (v j) ≤ r := mem_metricBall_iff_dist_le.mp hball
  have hw_out : twoSelectorRel Γ f c (arm.a (arm.len - 5 * p)) :=
    hout_all (arm.len - 5 * p) (by omega) (by omega)
  have hvj_out : twoSelectorRel Γ f c (v j) := by
    refine twoSelectorRel_right_of_dist_le_of_notMem_metricBall_of_le hf hr hb ?_ hw_out
    rw [notMem_metricBall_iff_lt_dist]; omega
  have hv_r1 : twoSelectorRel Γ f (v 0) (v (r + 1)) := by
    have hne : v 0 ≠ v (r + 1) := by
      intro heq
      have hd := hvgeo.dist_eq (Nat.zero_le (r + 1)) (by omega)
      rw [heq, Γ.dist_self] at hd; omega
    rcases twoSelectorRel_or_symm hf hne with h | h
    · exact h
    · exfalso
      have hvj_in : twoSelectorRel Γ f (v j) (v 0) :=
        hvgeo.twoSelectorRel_rev_of_add_le hf hr h (by omega) hjn
      rw [hv0] at hvj_in
      exact twoSelectorRel_asymm hvj_out hvj_in
  have hall : ∀ i, r + 1 ≤ i → i ≤ n →
      twoSelectorRel Γ f c ((arm.extend (by omega) hp hn hv0 hvgeo hjn hball).a i) := by
    intro i hi1 hin
    change twoSelectorRel Γ f c (if i ≤ j then arm.a i else v i)
    split_ifs with hij
    · exact hout_all i hi1 (by omega)
    · rw [← hv0]
      exact hvgeo.twoSelectorRel_of_add_le hf hr hv_r1 (by omega) hin
  have htail : ∀ i₁ i₂, (arm.extend (by omega) hp hn hv0 hvgeo hjn hball).unitStart ≤ i₁ →
      i₁ + r + 1 ≤ i₂ → i₂ ≤ n →
      twoSelectorRel Γ f ((arm.extend (by omega) hp hn hv0 hvgeo hjn hball).a i₁)
        ((arm.extend (by omega) hp hn hv0 hvgeo hjn hball).a i₂) := by
    intro i₁ i₂ hi1 hi12 hi2
    have h1 : ¬ i₁ ≤ j := by change j + 1 ≤ i₁ at hi1; omega
    have h2 : ¬ i₂ ≤ j := by change j + 1 ≤ i₁ at hi1; omega
    change twoSelectorRel Γ f (if i₁ ≤ j then arm.a i₁ else v i₁)
      (if i₂ ≤ j then arm.a i₂ else v i₂)
    simp only [h1, h2, ↓reduceIte]
    exact hvgeo.twoSelectorRel_of_add_le hf hr hv_r1 hi12 hi2
  refine ⟨?_, hall, htail⟩
  rw [armOutward_def, (arm.extend (by omega) hp hn hv0 hvgeo hjn hball).zero_eq]
  exact hall (r + 1) le_rfl (by omega)

/-- Extending an inward-oriented arm preserves `ArmInward`, inward orientation on `[r + 1, n]`,
and inward tail monotonicity on `[arm'.unitStart, arm'.len]`. -/
theorem RayArm.extend_inward {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}
    (hf : IsSelector (pairFamily Γ.WithGraphDist) f) {c : V} {r p : ℕ}
    (arm : RayArm Γ c r p) (hr : twoSelectorModulus hf ≤ r) (hp : 2 * r + 1 ≤ p)
    (hin_all : ∀ i, r + 1 ≤ i → i ≤ arm.len → twoSelectorRel Γ f (arm.a i) c)
    {v : ℕ → V} {n j : ℕ} (hn : arm.len + 6 * p + r + 1 ≤ n) (hv0 : v 0 = c)
    (hvgeo : IsGeodesicVertexPath Γ v n) (hjn : j ≤ n)
    (hball : v j ∈ Γ.metricBall (arm.a (arm.len - 5 * p)) r) :
    let arm' := arm.extend (by omega) hp hn hv0 hvgeo hjn hball
    ArmInward Γ f c r p arm' ∧
      (∀ i, r + 1 ≤ i → i ≤ arm'.len → twoSelectorRel Γ f (arm'.a i) c) ∧
      (∀ i₁ i₂, arm'.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ arm'.len →
        twoSelectorRel Γ f (arm'.a i₂) (arm'.a i₁)) := by
  obtain ⟨hlen, hdv, hda, hj_lo, hj_hi⟩ := rayArm_splice_bounds arm hv0 hvgeo hjn hball
  have hb : Γ.dist (arm.a (arm.len - 5 * p)) (v j) ≤ r := mem_metricBall_iff_dist_le.mp hball
  have hw_in : twoSelectorRel Γ f (arm.a (arm.len - 5 * p)) c :=
    hin_all (arm.len - 5 * p) (by omega) (by omega)
  have hvj_in : twoSelectorRel Γ f (v j) c := by
    refine twoSelectorRel_of_dist_le_of_notMem_metricBall_of_le hf hr hb ?_ hw_in
    rw [notMem_metricBall_iff_lt_dist]; omega
  have hv_r1 : twoSelectorRel Γ f (v (r + 1)) (v 0) := by
    have hne : v 0 ≠ v (r + 1) := by
      intro heq
      have hd := hvgeo.dist_eq (Nat.zero_le (r + 1)) (by omega)
      rw [heq, Γ.dist_self] at hd; omega
    rcases twoSelectorRel_or_symm hf hne with h | h
    · exfalso
      have hvj_out : twoSelectorRel Γ f (v 0) (v j) :=
        hvgeo.twoSelectorRel_of_add_le hf hr h (by omega) hjn
      rw [hv0] at hvj_out
      exact twoSelectorRel_asymm hvj_out hvj_in
    · exact h
  have hall : ∀ i, r + 1 ≤ i → i ≤ n →
      twoSelectorRel Γ f ((arm.extend (by omega) hp hn hv0 hvgeo hjn hball).a i) c := by
    intro i hi1 hin
    change twoSelectorRel Γ f (if i ≤ j then arm.a i else v i) c
    split_ifs with hij
    · exact hin_all i hi1 (by omega)
    · rw [← hv0]
      exact hvgeo.twoSelectorRel_rev_of_add_le hf hr hv_r1 (by omega) hin
  have htail : ∀ i₁ i₂, (arm.extend (by omega) hp hn hv0 hvgeo hjn hball).unitStart ≤ i₁ →
      i₁ + r + 1 ≤ i₂ → i₂ ≤ n →
      twoSelectorRel Γ f ((arm.extend (by omega) hp hn hv0 hvgeo hjn hball).a i₂)
        ((arm.extend (by omega) hp hn hv0 hvgeo hjn hball).a i₁) := by
    intro i₁ i₂ hi1 hi12 hi2
    have h1 : ¬ i₁ ≤ j := by change j + 1 ≤ i₁ at hi1; omega
    have h2 : ¬ i₂ ≤ j := by change j + 1 ≤ i₁ at hi1; omega
    change twoSelectorRel Γ f (if i₂ ≤ j then arm.a i₂ else v i₂)
      (if i₁ ≤ j then arm.a i₁ else v i₁)
    simp only [h1, h2, ↓reduceIte]
    exact hvgeo.twoSelectorRel_rev_of_add_le hf hr hv_r1 hi12 hi2
  refine ⟨?_, hall, htail⟩
  rw [armInward_def, (arm.extend (by omega) hp hn hv0 hvgeo hjn hball).zero_eq]
  exact hall (r + 1) le_rfl (by omega)

/-- Inductive two-sided chain state `P_k` centered at `c` (`main.tex:389-423`). -/
structure RayStage (Γ : SimpleGraph V)
    (f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist) (c : V) (r p : ℕ) where
  /-- First finite ray arm rooted at `c`. -/
  armA : RayArm Γ c r p
  /-- Second finite ray arm rooted at `c`. -/
  armB : RayArm Γ c r p
  opposed : (ArmOutward Γ f c r p armA ∧ ArmInward Γ f c r p armB) ∨
    (ArmInward Γ f c r p armA ∧ ArmOutward Γ f c r p armB)
  outwardA : ArmOutward Γ f c r p armA →
    ∀ i, r + 1 ≤ i → i ≤ armA.len → twoSelectorRel Γ f c (armA.a i)
  inwardA : ArmInward Γ f c r p armA →
    ∀ i, r + 1 ≤ i → i ≤ armA.len → twoSelectorRel Γ f (armA.a i) c
  tailOutwardA : ArmOutward Γ f c r p armA →
    ∀ i₁ i₂, armA.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ armA.len →
      twoSelectorRel Γ f (armA.a i₁) (armA.a i₂)
  tailInwardA : ArmInward Γ f c r p armA →
    ∀ i₁ i₂, armA.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ armA.len →
      twoSelectorRel Γ f (armA.a i₂) (armA.a i₁)
  outwardB : ArmOutward Γ f c r p armB →
    ∀ i, r + 1 ≤ i → i ≤ armB.len → twoSelectorRel Γ f c (armB.a i)
  inwardB : ArmInward Γ f c r p armB →
    ∀ i, r + 1 ≤ i → i ≤ armB.len → twoSelectorRel Γ f (armB.a i) c
  tailOutwardB : ArmOutward Γ f c r p armB →
    ∀ i₁ i₂, armB.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ armB.len →
      twoSelectorRel Γ f (armB.a i₁) (armB.a i₂)
  tailInwardB : ArmInward Γ f c r p armB →
    ∀ i₁ i₂, armB.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ armB.len →
      twoSelectorRel Γ f (armB.a i₂) (armB.a i₁)
  arms_disjoint_prefix : ∀ i, 0 < i → i ≤ r → armA.a i ≠ armB.a i

/-- Opposing orientations across `c` prevent the tails `[4p, len]` of `armA` and `armB` from
approaching within distance `3p` (`main.tex:425-432`). -/
theorem RayStage.dist_armB_armA_gt {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}
    (hf : IsSelector (pairFamily Γ.WithGraphDist) f) {c : V} {r p : ℕ}
    (st : RayStage Γ f c r p) (hr : twoSelectorModulus hf ≤ r) (hp : 2 * r + 1 ≤ p)
    {i k : ℕ} (hi0 : 4 * p ≤ i) (hi : i ≤ st.armA.len)
    (hk0 : 4 * p ≤ k) (hk : k ≤ st.armB.len) :
    3 * p < Γ.dist (st.armB.a k) (st.armA.a i) := by
  by_contra! hle
  set d := Γ.dist (st.armB.a k) (st.armA.a i)
  obtain ⟨g, hg0, hgd, hgeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) (st.armB.a k) (st.armA.a i)
  have hnot_ball : ∀ t ≤ d, g t ∉ Γ.metricBall c r := by
    intro t ht
    rw [notMem_metricBall_iff_lt_dist]
    have hgt : Γ.dist (st.armB.a k) (g t) = t := by
      simpa [hg0] using hgeo.dist_eq (Nat.zero_le t) ht
    have hcb : Γ.dist c (st.armB.a k) = k := st.armB.dist_origin k hk
    have htri := hconn.out.dist_triangle (u := c) (v := g t) (w := st.armB.a k)
    rw [Γ.dist_comm (u := g t)] at htri
    omega
  rcases st.opposed with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have h1 := st.outwardA hA i (by omega) hi
    have h2 : twoSelectorRel Γ f (g 0) c := by
      rw [hg0]; exact st.inwardB hB k (by omega) hk
    have h3 : twoSelectorRel Γ f (g d) c :=
      twoSelectorRel_walk_left hf hr (fun t ht ↦ (hgeo.2 t ht).le)
        (fun t ht ↦ hnot_ball t (by omega)) h2
    rw [hgd] at h3
    exact twoSelectorRel_asymm h1 h3
  · have h1 := st.inwardA hA i (by omega) hi
    have h2 : twoSelectorRel Γ f c (g 0) := by
      rw [hg0]; exact st.outwardB hB k (by omega) hk
    have h3 : twoSelectorRel Γ f c (g d) :=
      twoSelectorRel_walk_right hf hr (fun t ht ↦ (hgeo.2 t ht).le)
        (fun t ht ↦ hnot_ball t (by omega)) h2
    rw [hgd] at h3
    exact twoSelectorRel_asymm h3 h1

/-- Base stage `P_0` constructed by bisecting a geodesic path of length `18p + 2`
(`main.tex:386-391`). -/
theorem RayStage.exists_init (hunb : ¬ BoundedSpace Γ.WithGraphDist)
    {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}
    (hf : IsSelector (pairFamily Γ.WithGraphDist) f) :
    ∃ c : V, Nonempty (RayStage Γ f c (twoSelectorModulus hf) (2 * twoSelectorModulus hf + 1)) := by
  set r := twoSelectorModulus hf
  set p := 2 * r + 1
  obtain ⟨x₀⟩ := hconn.out.nonempty
  obtain ⟨y, hy⟩ := exists_dist_gt_of_not_boundedSpace hunb x₀ (20 * p + 2)
  obtain ⟨g, _, _, hgeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) x₀ y
  set L := Γ.dist x₀ y
  have hL : 20 * p + 2 ≤ L := by omega
  set m := 10 * p + 1
  set c := g m
  let armA : RayArm Γ c r p := {
    a := fun i ↦ g (m + i)
    len := m
    unitStart := 0
    zero_eq := by simp [c]
    dist_origin := fun i hi ↦ by
      simpa [c] using hgeo.dist_eq (by omega : m ≤ m + i) (by omega)
    step_le := fun i hi ↦ by
      rw [show m + (i + 1) = m + i + 1 by omega]
      exact (hgeo.2 (m + i) (by omega)).le.trans (by omega)
    unit_prefix := fun i hi ↦ by
      rw [show m + (i + 1) = m + i + 1 by omega]
      exact hgeo.2 (m + i) (by omega)
    unit_tail := fun i _ hi ↦ by
      rw [show m + (i + 1) = m + i + 1 by omega]
      exact hgeo.2 (m + i) (by omega)
    unit_window := by omega
    len_ge := by omega
  }
  let armB : RayArm Γ c r p := {
    a := fun k ↦ g (m - k)
    len := m
    unitStart := 0
    zero_eq := by simp [c]
    dist_origin := fun k hk ↦ by
      have hd := hgeo.dist_eq (by omega : m - k ≤ m) (by omega)
      rw [Γ.dist_comm] at hd
      dsimp only [c]; omega
    step_le := fun k hk ↦ by
      have hs := hgeo.2 (m - (k + 1)) (by omega)
      rw [show m - (k + 1) + 1 = m - k by omega, Γ.dist_comm] at hs
      exact hs.le.trans (by omega)
    unit_prefix := fun k hk ↦ by
      have hs := hgeo.2 (m - (k + 1)) (by omega)
      rw [show m - (k + 1) + 1 = m - k by omega, Γ.dist_comm] at hs
      exact hs
    unit_tail := fun k _ hk ↦ by
      have hs := hgeo.2 (m - (k + 1)) (by omega)
      rw [show m - (k + 1) + 1 = m - k by omega, Γ.dist_comm] at hs
      exact hs
    unit_window := by omega
    len_ge := by omega
  }
  let gA : IsGeodesicVertexPath Γ armA.a m := ⟨by
    simpa [armA] using hgeo.dist_eq (by omega : m ≤ m + m) (by omega),
    fun i hi ↦ by
      dsimp only [armA]; rw [show m + (i + 1) = m + i + 1 by omega]
      exact hgeo.2 (m + i) (by omega)⟩
  let gB : IsGeodesicVertexPath Γ armB.a m := ⟨by
    have hd := hgeo.dist_eq (Nat.zero_le m) (by omega)
    dsimp only [armB]; rw [Nat.sub_zero, Nat.sub_self, Γ.dist_comm]; omega,
    fun k hk ↦ by
      dsimp only [armB]
      have hs := hgeo.2 (m - (k + 1)) (by omega)
      rw [show m - (k + 1) + 1 = m - k by omega, Γ.dist_comm] at hs
      exact hs⟩
  let hmid : ℕ → V := fun t ↦ g (m - (r + 1) + t)
  have hhmid : IsGeodesicVertexPath Γ hmid (2 * (r + 1)) := ⟨by
    have hd := hgeo.dist_eq (by omega : m - (r + 1) ≤ m - (r + 1) + 2 * (r + 1)) (by omega)
    dsimp only [hmid]; rw [Nat.add_zero]; omega,
    fun t ht ↦ by
      dsimp only [hmid]; rw [show m - (r + 1) + (t + 1) = m - (r + 1) + t + 1 by omega]
      exact hgeo.2 (m - (r + 1) + t) (by omega)⟩
  have hmid_0 : hmid 0 = armB.a (r + 1) := by dsimp only [hmid, armB]; congr 1
  have hmid_mid : hmid (r + 1) = c := by dsimp only [hmid, c]; congr 1; omega
  have hmid_end : hmid (2 * (r + 1)) = armA.a (r + 1) := by
    dsimp only [hmid, armA]; congr 1; omega
  have hopp : (ArmOutward Γ f c r p armA ∧ ArmInward Γ f c r p armB) ∨
      (ArmInward Γ f c r p armA ∧ ArmOutward Γ f c r p armB) := by
    have hneA : armA.a 0 ≠ armA.a (r + 1) := by
      intro heq
      have hd := gA.dist_eq (Nat.zero_le (r + 1)) (by omega)
      rw [heq, Γ.dist_self] at hd; omega
    have hneB : armB.a 0 ≠ armB.a (r + 1) := by
      intro heq
      have hd := gB.dist_eq (Nat.zero_le (r + 1)) (by omega)
      rw [heq, Γ.dist_self] at hd; omega
    rcases twoSelectorRel_or_symm hf hneA with hA | hA
    · refine Or.inl ⟨hA, ?_⟩
      rcases twoSelectorRel_or_symm hf hneB with hB | hB
      · exfalso
        have hB' : twoSelectorRel Γ f (hmid (r + 1)) (hmid 0) := by
          simpa [hmid_mid, hmid_0, ← armB.zero_eq] using hB
        have hA' : twoSelectorRel Γ f (armA.a (r + 1)) (armA.a 0) := by
          simpa [hmid_end, hmid_mid, ← armA.zero_eq] using
            hhmid.twoSelectorRel_rev_of_add_le hf le_rfl hB' (i := r + 1) (by omega) le_rfl
        exact twoSelectorRel_asymm hA hA'
      · exact hB
    · refine Or.inr ⟨hA, ?_⟩
      rcases twoSelectorRel_or_symm hf hneB with hB | hB
      · exact hB
      · exfalso
        have hB' : twoSelectorRel Γ f (hmid 0) (hmid (r + 1)) := by
          simpa [hmid_0, hmid_mid, ← armB.zero_eq] using hB
        have hA' : twoSelectorRel Γ f (armA.a 0) (armA.a (r + 1)) := by
          simpa [hmid_mid, hmid_end, ← armA.zero_eq] using
            hhmid.twoSelectorRel_of_add_le hf le_rfl hB' (i := r + 1) (by omega) le_rfl
        exact twoSelectorRel_asymm hA' hA
  refine ⟨c, ⟨{
    armA := armA
    armB := armB
    opposed := hopp
    outwardA := fun hA i hi1 hi2 ↦ by
      have h0 := gA.twoSelectorRel_of_add_le hf le_rfl hA (i := 0) (by omega) (hi2.trans_eq rfl)
      rwa [armA.zero_eq] at h0
    inwardA := fun hA i hi1 hi2 ↦ by
      have h0 := gA.twoSelectorRel_rev_of_add_le hf le_rfl hA (i := 0) (by omega) (hi2.trans_eq rfl)
      rwa [armA.zero_eq] at h0
    tailOutwardA := fun hA i₁ i₂ _ hi12 hi2 ↦
      gA.twoSelectorRel_of_add_le hf le_rfl hA hi12 hi2
    tailInwardA := fun hA i₁ i₂ _ hi12 hi2 ↦
      gA.twoSelectorRel_rev_of_add_le hf le_rfl hA hi12 hi2
    outwardB := fun hB i hi1 hi2 ↦ by
      have h0 := gB.twoSelectorRel_of_add_le hf le_rfl hB (i := 0) (by omega) (hi2.trans_eq rfl)
      rwa [armB.zero_eq] at h0
    inwardB := fun hB i hi1 hi2 ↦ by
      have h0 := gB.twoSelectorRel_rev_of_add_le hf le_rfl hB (i := 0) (by omega) (hi2.trans_eq rfl)
      rwa [armB.zero_eq] at h0
    tailOutwardB := fun hB i₁ i₂ _ hi12 hi2 ↦
      gB.twoSelectorRel_of_add_le hf le_rfl hB hi12 hi2
    tailInwardB := fun hB i₁ i₂ _ hi12 hi2 ↦
      gB.twoSelectorRel_rev_of_add_le hf le_rfl hB hi12 hi2
    arms_disjoint_prefix := fun i hi0 hir heq ↦ by
      have hd := hgeo.dist_eq (by omega : m - i ≤ m + i) (by omega)
      dsimp only [armA, armB] at heq
      rw [heq, Γ.dist_self] at hd; omega
  }⟩⟩

/-- If a geodesic `v` from `c` has closest vertex `arm.a idx` in the tail `[arm.len - 3p, arm.len]`
of a directed `RayArm`, then `v` intersects `Γ.metricBall (arm.a (arm.len - 5p)) r`
(`main.tex:402-415`). -/
theorem exists_arm_splice {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}
    (hf : IsSelector (pairFamily Γ.WithGraphDist) f) {c : V} {r p : ℕ}
    (arm : RayArm Γ c r p) (hr : twoSelectorModulus hf ≤ r) (hp : p = 2 * r + 1)
    (horient :
      ((∀ i, r + 1 ≤ i → i ≤ arm.len → twoSelectorRel Γ f c (arm.a i)) ∧
        (∀ i₁ i₂, arm.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ arm.len →
          twoSelectorRel Γ f (arm.a i₁) (arm.a i₂))) ∨
      ((∀ i, r + 1 ≤ i → i ≤ arm.len → twoSelectorRel Γ f (arm.a i) c) ∧
        (∀ i₁ i₂, arm.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ arm.len →
          twoSelectorRel Γ f (arm.a i₂) (arm.a i₁))))
    {v : ℕ → V} {n idx : ℕ} (hv0 : v 0 = c) (hvgeo : IsGeodesicVertexPath Γ v n)
    (hidx0 : arm.len - 3 * p ≤ idx) (hidx : idx ≤ arm.len)
    (hmin_w : Γ.dist (v n) (arm.a idx) ≤ Γ.dist (v n) (arm.a (arm.len - 5 * p))) :
    ∃ s ≤ n, v s ∈ Γ.metricBall (arm.a (arm.len - 5 * p)) r := by
  by_contra! hno
  have hlen := arm.len_ge
  have huw := arm.unit_window
  set w := arm.a (arm.len - 5 * p)
  set u := arm.a idx
  have hwu_dist : Γ.dist w u = idx - (arm.len - 5 * p) := by
    have hd := arm.dist_eq_natAbs_sub (i := arm.len - 5 * p) (j := idx)
      (by omega) (by omega) (by omega) hidx
    dsimp only [w, u]; omega
  set d := Γ.dist u (v n)
  obtain ⟨t, ht0, htd, htgeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) u (v n)
  have ht_not_ball : ∀ s ≤ d, t s ∉ Γ.metricBall w r := by
    intro s hs
    rw [notMem_metricBall_iff_lt_dist]
    by_contra! hle
    have hts_vn : Γ.dist (t s) (v n) = d - s := by
      have hd' := htgeo.dist_eq hs le_rfl
      rw [htd] at hd'; omega
    have htri1 := hconn.out.dist_triangle (u := v n) (v := t s) (w := w)
    rw [Γ.dist_comm (u := v n) (v := t s), Γ.dist_comm (u := t s) (v := w)] at htri1
    have hts_u : Γ.dist u (t s) = s := by
      simpa [ht0] using htgeo.dist_eq (Nat.zero_le s) hs
    have htri2 := hconn.out.dist_triangle (u := w) (v := t s) (w := u)
    rw [Γ.dist_comm (u := t s) (v := u)] at htri2
    have hd_eq : d = Γ.dist (v n) u := Γ.dist_comm
    omega
  rcases horient with ⟨hout, htail_out⟩ | ⟨hin, htail_in⟩
  · have hcw : twoSelectorRel Γ f c w := hout (arm.len - 5 * p) (by omega) (by omega)
    have hwu : twoSelectorRel Γ f w u :=
      htail_out (arm.len - 5 * p) idx (by omega) (by omega) hidx
    have hwvn : twoSelectorRel Γ f w (v n) := by
      have hrel := twoSelectorRel_walk_right hf hr (fun s hs ↦ (htgeo.2 s hs).le)
        (fun s hs ↦ ht_not_ball s (by omega)) (by rw [ht0]; exact hwu)
      rwa [htd] at hrel
    let vrev : ℕ → V := fun s ↦ v (n - s)
    have hwc : twoSelectorRel Γ f w c := by
      have hrel := twoSelectorRel_walk_right hf hr (u := vrev) (k := n)
        (fun s hs ↦ by
          dsimp only [vrev]
          have hs' := hvgeo.2 (n - (s + 1)) (by omega)
          rw [show n - (s + 1) + 1 = n - s by omega, Γ.dist_comm] at hs'
          exact hs'.le)
        (fun s hs ↦ hno (n - s) (by omega))
        (by dsimp only [vrev]; simpa using hwvn)
      dsimp only [vrev] at hrel; simpa [hv0] using hrel
    exact twoSelectorRel_asymm hcw hwc
  · have hwc : twoSelectorRel Γ f w c := hin (arm.len - 5 * p) (by omega) (by omega)
    have huw : twoSelectorRel Γ f u w :=
      htail_in (arm.len - 5 * p) idx (by omega) (by omega) hidx
    have hvnw : twoSelectorRel Γ f (v n) w := by
      have hrel := twoSelectorRel_walk_left hf hr (fun s hs ↦ (htgeo.2 s hs).le)
        (fun s hs ↦ ht_not_ball s (by omega)) (by rw [ht0]; exact huw)
      rwa [htd] at hrel
    let vrev : ℕ → V := fun s ↦ v (n - s)
    have hcw : twoSelectorRel Γ f c w := by
      have hrel := twoSelectorRel_walk_left hf hr (u := vrev) (k := n)
        (fun s hs ↦ by
          dsimp only [vrev]
          have hs' := hvgeo.2 (n - (s + 1)) (by omega)
          rw [show n - (s + 1) + 1 = n - s by omega, Γ.dist_comm] at hs'
          exact hs'.le)
        (fun s hs ↦ hno (n - s) (by omega))
        (by dsimp only [vrev]; simpa using hvnw)
      dsimp only [vrev] at hrel; simpa [hv0] using hrel
    exact twoSelectorRel_asymm hcw hwc

/-- Inductive step `P_k ↦ P_{k+1}` (`main.tex:393-433`): given an unbounded connected graph and a
current `RayStage`, produces a successor stage extending either `armA` or `armB` by at least
`6p + r + 1` while leaving the other arm unchanged. -/
theorem RayStage.exists_step (hunb : ¬ BoundedSpace Γ.WithGraphDist)
    {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}
    (hf : IsSelector (pairFamily Γ.WithGraphDist) f) {c : V} {r p : ℕ}
    (st : RayStage Γ f c r p) (hr : twoSelectorModulus hf ≤ r) (hp : p = 2 * r + 1) :
    ∃ st' : RayStage Γ f c r p,
      (st'.armB = st.armB ∧ st.armA.len + 6 * p + r + 1 ≤ st'.armA.len ∧
        ∀ i ≤ st.armA.len - 5 * p - r, st'.armA.a i = st.armA.a i) ∨
      (st'.armA = st.armA ∧ st.armB.len + 6 * p + r + 1 ≤ st'.armB.len ∧
        ∀ i ≤ st.armB.len - 5 * p - r, st'.armB.a i = st.armB.a i) := by
  have hlenA := st.armA.len_ge
  have hlenB := st.armB.len_ge
  set m := st.armB.len + st.armA.len
  let z : ℕ → V := fun i ↦
    if i ≤ st.armB.len then st.armB.a (st.armB.len - i) else st.armA.a (i - st.armB.len)
  have hz_step : ∀ i < m, Γ.dist (z i) (z (i + 1)) ≤ p := by
    intro i hi
    dsimp only [z]
    by_cases hiB : i + 1 ≤ st.armB.len
    · have hiB0 : i ≤ st.armB.len := by omega
      simp only [hiB0, hiB, ↓reduceIte]
      have hs := st.armB.step_le (st.armB.len - (i + 1)) (by omega)
      rw [show st.armB.len - (i + 1) + 1 = st.armB.len - i by omega, Γ.dist_comm] at hs
      exact hs
    · by_cases heq : i = st.armB.len
      · subst heq
        have hnot : ¬ st.armB.len + 1 ≤ st.armB.len := by omega
        simp only [le_rfl, hnot, ↓reduceIte, Nat.sub_self, Nat.add_sub_cancel_left]
        have h0 : st.armB.a 0 = st.armA.a 0 := st.armB.zero_eq.trans st.armA.zero_eq.symm
        rw [h0]
        exact (st.armA.unit_prefix 0 (by omega)).le.trans (by omega)
      · have hnot1 : ¬ i ≤ st.armB.len := by omega
        have hnot2 : ¬ i + 1 ≤ st.armB.len := by omega
        simp only [hnot1, hnot2, ↓reduceIte,
          show i + 1 - st.armB.len = i - st.armB.len + 1 by omega]
        exact st.armA.step_le (i - st.armB.len) (by omega)
  have hz0_disj : ∀ i, (2 * (r + p) + 1) + 1 ≤ i → i ≤ m →
      z i ∉ Γ.metricBall (z 0) (p + r) := by
    intro i hi1 hi2
    rw [notMem_metricBall_iff_lt_dist]
    dsimp only [z]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have hd0 : Γ.dist c (st.armB.a st.armB.len) = st.armB.len := st.armB.dist_origin _ le_rfl
    split_ifs with hiB
    · have hdi : Γ.dist c (st.armB.a (st.armB.len - i)) = st.armB.len - i :=
        st.armB.dist_origin _ (by omega)
      have htri := hconn.out.dist_triangle
        (u := c) (v := st.armB.a (st.armB.len - i)) (w := st.armB.a st.armB.len)
      rw [Γ.dist_comm (u := st.armB.a (st.armB.len - i))] at htri
      omega
    · by_cases hi4 : i - st.armB.len < 4 * p
      · have hdi : Γ.dist c (st.armA.a (i - st.armB.len)) = i - st.armB.len :=
          st.armA.dist_origin _ (by omega)
        have htri := hconn.out.dist_triangle
          (u := c) (v := st.armA.a (i - st.armB.len)) (w := st.armB.a st.armB.len)
        rw [Γ.dist_comm (u := st.armA.a (i - st.armB.len))] at htri
        omega
      · have hsep := st.dist_armB_armA_gt hf hr (by omega)
          (i := i - st.armB.len) (k := st.armB.len) (by omega) (by omega) (by omega) le_rfl
        omega
  have hzm_disj : ∀ i, i + (2 * (r + p) + 1) ≤ m →
      z i ∉ Γ.metricBall (z m) (p + r) := by
    intro i hi
    rw [notMem_metricBall_iff_lt_dist]
    dsimp only [z]
    have hnotm : ¬ m ≤ st.armB.len := by omega
    simp only [hnotm, ↓reduceIte, show m - st.armB.len = st.armA.len by omega]
    have hdm : Γ.dist c (st.armA.a st.armA.len) = st.armA.len := st.armA.dist_origin _ le_rfl
    split_ifs with hiB
    · by_cases hi4 : st.armB.len - i < 4 * p
      · have hdi : Γ.dist c (st.armB.a (st.armB.len - i)) = st.armB.len - i :=
          st.armB.dist_origin _ (by omega)
        have htri := hconn.out.dist_triangle
          (u := c) (v := st.armB.a (st.armB.len - i)) (w := st.armA.a st.armA.len)
        rw [Γ.dist_comm (u := st.armB.a (st.armB.len - i))] at htri
        omega
      · have hsep := st.dist_armB_armA_gt hf hr (by omega)
          (i := st.armA.len) (k := st.armB.len - i) (by omega) le_rfl (by omega) (by omega)
        rw [Γ.dist_comm] at hsep
        omega
    · have hdi : Γ.dist c (st.armA.a (i - st.armB.len)) = i - st.armB.len :=
        st.armA.dist_origin _ (by omega)
      have htri := hconn.out.dist_triangle
        (u := c) (v := st.armA.a (i - st.armB.len)) (w := st.armA.a st.armA.len)
      rw [Γ.dist_comm (u := st.armA.a (i - st.armB.len))] at htri
      omega
  set R := max st.armA.len st.armB.len + 6 * p + r + 1 + (p + r)
  obtain ⟨v₀, hv₀⟩ := exists_dist_gt_of_not_boundedSpace hunb c R
  obtain ⟨v, hv0, hvn, hvgeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) c v₀
  set n := Γ.dist c v₀
  have hnA : st.armA.len + 6 * p + r + 1 ≤ n := by omega
  have hnB : st.armB.len + 6 * p + r + 1 ≤ n := by omega
  obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image
    (Finset.range (m + 1)) (fun i ↦ Γ.dist v₀ (z i)) ⟨0, by simp⟩
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem)
  have hv_min : ∀ i ≤ m, Γ.dist v₀ (z j) ≤ Γ.dist v₀ (z i) := fun i hi ↦
    hjmin i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))
  have hv_far : p + r < Γ.dist v₀ (z j) := by
    have hcz : Γ.dist c (z j) ≤ max st.armA.len st.armB.len := by
      dsimp only [z]
      split_ifs with hjB
      · rw [st.armB.dist_origin _ (by omega)]; omega
      · rw [st.armA.dist_origin _ (by omega)]; omega
    have hn_eq : n = Γ.dist c v₀ := rfl
    have htri := hconn.out.dist_triangle (u := c) (v := z j) (w := v₀)
    rw [Γ.dist_comm (u := z j)] at htri
    omega
  have horientA : ((∀ i, r + 1 ≤ i → i ≤ st.armA.len → twoSelectorRel Γ f c (st.armA.a i)) ∧
        (∀ i₁ i₂, st.armA.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ st.armA.len →
          twoSelectorRel Γ f (st.armA.a i₁) (st.armA.a i₂))) ∨
      ((∀ i, r + 1 ≤ i → i ≤ st.armA.len → twoSelectorRel Γ f (st.armA.a i) c) ∧
        (∀ i₁ i₂, st.armA.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ st.armA.len →
          twoSelectorRel Γ f (st.armA.a i₂) (st.armA.a i₁))) :=
    st.opposed.elim
      (fun h ↦ Or.inl ⟨st.outwardA h.1, st.tailOutwardA h.1⟩)
      (fun h ↦ Or.inr ⟨st.inwardA h.1, st.tailInwardA h.1⟩)
  have horientB : ((∀ i, r + 1 ≤ i → i ≤ st.armB.len → twoSelectorRel Γ f c (st.armB.a i)) ∧
        (∀ i₁ i₂, st.armB.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ st.armB.len →
          twoSelectorRel Γ f (st.armB.a i₁) (st.armB.a i₂))) ∨
      ((∀ i, r + 1 ≤ i → i ≤ st.armB.len → twoSelectorRel Γ f (st.armB.a i) c) ∧
        (∀ i₁ i₂, st.armB.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ st.armB.len →
          twoSelectorRel Γ f (st.armB.a i₂) (st.armB.a i₁))) :=
    st.opposed.elim
      (fun h ↦ Or.inr ⟨st.inwardB h.2, st.tailInwardB h.2⟩)
      (fun h ↦ Or.inl ⟨st.outwardB h.2, st.tailOutwardB h.2⟩)
  rcases le_or_le_add_of_le hf hr (by omega) (by omega)
    hjm hz_step hv_min hv_far hz0_disj hzm_disj with hjB | hjA
  · have hjle : j ≤ st.armB.len := by omega
    have hzj : z j = st.armB.a (st.armB.len - j) := by
      dsimp only [z]; simp only [hjle, ↓reduceIte]
    have h5p : st.armB.len - (st.armB.len - 5 * p) ≤ st.armB.len := by omega
    have hzwB : z (st.armB.len - (st.armB.len - 5 * p)) = st.armB.a (st.armB.len - 5 * p) := by
      dsimp only [z]; simp only [h5p, ↓reduceIte]; congr 1; omega
    obtain ⟨s, hsn, hball⟩ := exists_arm_splice hf st.armB hr hp horientB hv0 hvgeo
      (idx := st.armB.len - j) (by omega) (by omega)
      (by rw [hvn, ← hzj, ← hzwB]; exact hv_min _ (by omega))
    let armB' := st.armB.extend (by omega) (by omega) hnB hv0 hvgeo hsn hball
    have hoppB' : (ArmOutward Γ f c r p st.armA ∧ ArmInward Γ f c r p armB') ∨
        (ArmInward Γ f c r p st.armA ∧ ArmOutward Γ f c r p armB') := by
      rcases st.opposed with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inl ⟨hA, (st.armB.extend_inward hf hr (by omega) (st.inwardB hB)
          hnB hv0 hvgeo hsn hball).1⟩
      · exact Or.inr ⟨hA, (st.armB.extend_outward hf hr (by omega) (st.outwardB hB)
          hnB hv0 hvgeo hsn hball).1⟩
    refine ⟨{
      armA := st.armA
      armB := armB'
      opposed := hoppB'
      outwardA := st.outwardA
      inwardA := st.inwardA
      tailOutwardA := st.tailOutwardA
      tailInwardA := st.tailInwardA
      outwardB := fun hB' ↦ by
        rcases st.opposed with ⟨hA, hB⟩ | ⟨_, hB⟩
        · exfalso
          have hB'_in := (st.armB.extend_inward hf hr (by omega) (st.inwardB hB)
            hnB hv0 hvgeo hsn hball).1
          exact twoSelectorRel_asymm hB' hB'_in
        · exact (st.armB.extend_outward hf hr (by omega) (st.outwardB hB)
            hnB hv0 hvgeo hsn hball).2.1
      inwardB := fun hB' ↦ by
        rcases st.opposed with ⟨_, hB⟩ | ⟨_, hB⟩
        · exact (st.armB.extend_inward hf hr (by omega) (st.inwardB hB)
            hnB hv0 hvgeo hsn hball).2.1
        · exfalso
          have hB'_out := (st.armB.extend_outward hf hr (by omega) (st.outwardB hB)
            hnB hv0 hvgeo hsn hball).1
          exact twoSelectorRel_asymm hB'_out hB'
      tailOutwardB := fun hB' ↦ by
        rcases st.opposed with ⟨hA, hB⟩ | ⟨_, hB⟩
        · exfalso
          have hB'_in := (st.armB.extend_inward hf hr (by omega) (st.inwardB hB)
            hnB hv0 hvgeo hsn hball).1
          exact twoSelectorRel_asymm hB' hB'_in
        · exact (st.armB.extend_outward hf hr (by omega) (st.outwardB hB)
            hnB hv0 hvgeo hsn hball).2.2
      tailInwardB := fun hB' ↦ by
        rcases st.opposed with ⟨_, hB⟩ | ⟨_, hB⟩
        · exact (st.armB.extend_inward hf hr (by omega) (st.inwardB hB)
            hnB hv0 hvgeo hsn hball).2.2
        · exfalso
          have hB'_out := (st.armB.extend_outward hf hr (by omega) (st.outwardB hB)
            hnB hv0 hvgeo hsn hball).1
          exact twoSelectorRel_asymm hB'_out hB'
      arms_disjoint_prefix := fun i hi0 hir ↦ by
        dsimp only [armB']
        rw [st.armB.extend_apply_of_le (by omega) hnB hv0 hvgeo hsn hball (by omega)]
        exact st.arms_disjoint_prefix i hi0 hir
    }, Or.inr ⟨rfl, hnB, fun i hi ↦
      st.armB.extend_apply_of_le (by omega) hnB hv0 hvgeo hsn hball hi⟩⟩
  · have hjgt : ¬ j ≤ st.armB.len := by omega
    have hzj : z j = st.armA.a (j - st.armB.len) := by
      dsimp only [z]; simp only [hjgt, ↓reduceIte]
    have hnot5p : ¬ st.armB.len + (st.armA.len - 5 * p) ≤ st.armB.len := by omega
    have hzwA : z (st.armB.len + (st.armA.len - 5 * p)) = st.armA.a (st.armA.len - 5 * p) := by
      dsimp only [z]; simp only [hnot5p, ↓reduceIte, Nat.add_sub_cancel_left]
    obtain ⟨s, hsn, hball⟩ := exists_arm_splice hf st.armA hr hp horientA hv0 hvgeo
      (idx := j - st.armB.len) (by omega) (by omega)
      (by rw [hvn, ← hzj, ← hzwA]; exact hv_min _ (by omega))
    let armA' := st.armA.extend (by omega) (by omega) hnA hv0 hvgeo hsn hball
    have hoppA' : (ArmOutward Γ f c r p armA' ∧ ArmInward Γ f c r p st.armB) ∨
        (ArmInward Γ f c r p armA' ∧ ArmOutward Γ f c r p st.armB) := by
      rcases st.opposed with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inl ⟨(st.armA.extend_outward hf hr (by omega) (st.outwardA hA)
          hnA hv0 hvgeo hsn hball).1, hB⟩
      · exact Or.inr ⟨(st.armA.extend_inward hf hr (by omega) (st.inwardA hA)
          hnA hv0 hvgeo hsn hball).1, hB⟩
    refine ⟨{
      armA := armA'
      armB := st.armB
      opposed := hoppA'
      outwardA := fun hA' ↦ by
        rcases st.opposed with ⟨hA, _⟩ | ⟨hA, _⟩
        · exact (st.armA.extend_outward hf hr (by omega) (st.outwardA hA)
            hnA hv0 hvgeo hsn hball).2.1
        · exfalso
          have hA'_in := (st.armA.extend_inward hf hr (by omega) (st.inwardA hA)
            hnA hv0 hvgeo hsn hball).1
          exact twoSelectorRel_asymm hA' hA'_in
      inwardA := fun hA' ↦ by
        rcases st.opposed with ⟨hA, _⟩ | ⟨hA, _⟩
        · exfalso
          have hA'_out := (st.armA.extend_outward hf hr (by omega) (st.outwardA hA)
            hnA hv0 hvgeo hsn hball).1
          exact twoSelectorRel_asymm hA'_out hA'
        · exact (st.armA.extend_inward hf hr (by omega) (st.inwardA hA)
            hnA hv0 hvgeo hsn hball).2.1
      tailOutwardA := fun hA' ↦ by
        rcases st.opposed with ⟨hA, _⟩ | ⟨hA, _⟩
        · exact (st.armA.extend_outward hf hr (by omega) (st.outwardA hA)
            hnA hv0 hvgeo hsn hball).2.2
        · exfalso
          have hA'_in := (st.armA.extend_inward hf hr (by omega) (st.inwardA hA)
            hnA hv0 hvgeo hsn hball).1
          exact twoSelectorRel_asymm hA' hA'_in
      tailInwardA := fun hA' ↦ by
        rcases st.opposed with ⟨hA, _⟩ | ⟨hA, _⟩
        · exfalso
          have hA'_out := (st.armA.extend_outward hf hr (by omega) (st.outwardA hA)
            hnA hv0 hvgeo hsn hball).1
          exact twoSelectorRel_asymm hA'_out hA'
        · exact (st.armA.extend_inward hf hr (by omega) (st.inwardA hA)
            hnA hv0 hvgeo hsn hball).2.2
      outwardB := st.outwardB
      inwardB := st.inwardB
      tailOutwardB := st.tailOutwardB
      tailInwardB := st.tailInwardB
      arms_disjoint_prefix := fun i hi0 hir ↦ by
        dsimp only [armA']
        rw [st.armA.extend_apply_of_le (by omega) hnA hv0 hvgeo hsn hball (by omega)]
        exact st.arms_disjoint_prefix i hi0 hir
    }, Or.inl ⟨rfl, hnA, fun i hi ↦
      st.armA.extend_apply_of_le (by omega) hnA hv0 hvgeo hsn hball hi⟩⟩

end InductiveArms

end Papers.arxiv_2104_10654

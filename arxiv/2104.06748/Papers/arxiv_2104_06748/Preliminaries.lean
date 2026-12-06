module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Chaira, Samih Lazaiz, "Best proximity
   points in ultrametric spaces", arXiv:2104.06748, https://arxiv.org/abs/2104.06748. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Zorn
public import Papers.arxiv_2104_06748.Defs

/-!
# Foundational Theorems in Spherically Complete Ultrametric Spaces

This module formalizes the foundational ultrametric approximation and fixed-point theorems from
Section 1 ("Introduction and preliminaries") and the constant-distance ball property from Section 2
("Main results") of Karim Chaira and Samih Lazaiz, *Best proximity points in ultrametric spaces*
(`arXiv:2104.06748v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_06748.isProximinal_of_sphericallyCompleteSpace`: every nonempty spherically
  complete subspace $A$ of an ultrametric space $(M, d)$ is proximinal in $M$.
- `Papers.arxiv_2104_06748.IsSphericallyCompletePair.isProximinalPair`: every spherically complete
  pair in an ultrametric space is a proximinal pair.
- `Papers.arxiv_2104_06748.exists_minimalInvariantBall_subset_closedBall_dist_self` and
  `Papers.arxiv_2104_06748.exists_fixedPt_or_minimalInvariantBall`: in a spherically complete
  ultrametric space, every closed ball $B(x, d(x, Tx))$ for a nonexpansive mapping $T$ contains
  either a fixed point of $T$ or a minimal $T$-invariant closed ball of positive radius (together
  with subspace counterparts).
- `Papers.arxiv_2104_06748.exists_fixedPt_in_invariant_closedBall_of_hasWeakRegularProperty`: in a
  spherically complete ultrametric space, any nonexpansive mapping with the weak-regular property
  has a fixed point in every $T$-invariant closed ball.
- `Papers.arxiv_2104_06748.dist_eq_of_mem_closedBall_of_notMem` and
  `Papers.arxiv_2104_06748.dist_eq_of_disjoint_closedBall`: constant distance from an external
  point to an ultrametric ball and between two disjoint ultrametric balls.

## Source correspondence

- Theorem 1.6 (`main.tex`, lines 127–129; Martínez-Maurica & Pellón 1987):
  `Papers.arxiv_2104_06748.isProximinal_of_sphericallyCompleteSpace`,
  `Papers.arxiv_2104_06748.IsSphericallyCompletePair.isProximinalPair`.
- Theorem 1.9 (`main.tex`, lines 149–151; Petalas & Vidalis 1993, Kirk & Shahzad 2012):
  `Papers.arxiv_2104_06748.exists_minimalInvariantBall_subset_closedBall_dist_self`,
  `Papers.arxiv_2104_06748.exists_minimalInvariantBallOn_subset_closedBall_dist_self`,
  `Papers.arxiv_2104_06748.exists_fixedPt_or_minimalInvariantBall`,
  `Papers.arxiv_2104_06748.exists_fixedPt_or_minimalInvariantBallOn`.
- Theorem 1.12 (`main.tex`, lines 176–178; Bachar, Bounkhel & Lazaiz):
  `Papers.arxiv_2104_06748.exists_fixedPt_in_invariant_closedBall_of_hasWeakRegularProperty`,
  `Papers.arxiv_2104_06748.exists_fixedPt_of_hasWeakRegularProperty`,
  `Papers.arxiv_2104_06748.exists_fixedPt_in_inter_closedBall_of_hasWeakRegularPropertyOn`.
- Remark 2.4 (`main.tex`, lines 299–301):
  `Papers.arxiv_2104_06748.dist_eq_of_mem_closedBall_of_notMem`,
  `Papers.arxiv_2104_06748.dist_eq_of_mem_ball_of_notMem`,
  `Papers.arxiv_2104_06748.dist_eq_of_disjoint_closedBall`,
  `Papers.arxiv_2104_06748.dist_eq_of_disjoint_ball`.

## Formalization Notes

- `isProximinal_of_sphericallyCompleteSpace` requires `hA : A.Nonempty` because
  `TauCeti.SphericallyCompleteSpace (∅ : Set M)` holds vacuously while `IsProximinal ∅` fails
  whenever `M` is nonempty.
- `exists_fixedPt_in_invariant_closedBall_of_hasWeakRegularProperty` requires `hr₀ : 0 ≤ r₀`
  because `closedBall x₀ r₀` is empty when `r₀ < 0`.
-/

public section

namespace Papers.arxiv_2104_06748

open Filter Function Metric NormedSpace Set TauCeti

/-! ### Spherically complete subspaces are proximinal (`main.tex`, lines 127–129) -/

section Proximinality

variable {M : Type*} [PseudoMetricSpace M] [IsUltrametricDist M]

/-- If $A$ is a nonempty spherically complete subspace of an ultrametric space $(M, d)$, then $A$ is
proximinal in $M$. -/
theorem isProximinal_of_sphericallyCompleteSpace {A : Set M} (hA : A.Nonempty)
    [SphericallyCompleteSpace A] : IsProximinal A := by
  rw [isProximinal_iff]
  intro x
  let d : ℝ := infDist x A
  have hd₀ : 0 ≤ d := infDist_nonneg
  have hex : ∀ n : ℕ, ∃ a ∈ A, dist x a < d + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact (infDist_lt_iff hA).mp (lt_add_of_pos_right d hpos)
  choose a haA ha_lt using hex
  let c : ℕ → A := fun n ↦ ⟨a n, haA n⟩
  let r : ℕ → ℝ := fun n ↦ d + 1 / ((n : ℝ) + 1)
  have hr₀ : ∀ n : ℕ, 0 ≤ r n := fun n ↦ by
    dsimp [r]
    positivity
  have hr_anti : Antitone r := by
    intro m n hmn
    dsimp [r]
    gcongr
  have hballs : Antitone (fun n : ℕ ↦ closedBall (c n) (r n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hmem : c (n + 1) ∈ closedBall (c n) (r n) := by
      rw [mem_closedBall, Subtype.dist_eq]
      calc
        dist (a (n + 1)) (a n) ≤ max (dist (a (n + 1)) x) (dist x (a n)) :=
          dist_triangle_max (a (n + 1)) x (a n)
        _ ≤ r n := by
          rw [dist_comm (a (n + 1)) x]
          exact max_le ((ha_lt (n + 1)).le.trans (hr_anti n.le_succ)) (ha_lt n).le
    rw [IsUltrametricDist.closedBall_eq_of_mem hmem]
    exact closedBall_subset_closedBall (hr_anti n.le_succ)
  obtain ⟨y, hy⟩ := SphericallyCompleteSpace.nonempty_iInter_closedBall hr₀ hballs
  refine ⟨(y : M), y.2, ?_⟩
  have hle_n : ∀ n : ℕ, dist x (y : M) ≤ r n := by
    intro n
    have hyn : y ∈ closedBall (c n) (r n) := mem_iInter.mp hy n
    rw [mem_closedBall, Subtype.dist_eq, dist_comm] at hyn
    calc
      dist x (y : M) ≤ max (dist x (a n)) (dist (a n) (y : M)) :=
        dist_triangle_max x (a n) (y : M)
      _ ≤ r n := max_le (ha_lt n).le hyn
  have hlim : Tendsto r atTop (nhds d) := by
    simpa only [r, add_zero] using
      (tendsto_const_nhds (x := d)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hle : dist x (y : M) ≤ d :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle_n
  exact le_antisymm hle (infDist_le_dist_of_mem y.2)

/-- Every spherically complete pair $(A, B)$ in an ultrametric space $(M, d)$ is a proximinal
pair. -/
theorem IsSphericallyCompletePair.isProximinalPair {A B : Set M}
    (hAB : IsSphericallyCompletePair A B) : IsProximinalPair A B := by
  rcases isSphericallyCompletePair_iff.mp hAB with ⟨hA, hB, hA_sc, hB_sc⟩
  exact isProximinalPair_iff.mpr ⟨hA, hB,
    @isProximinal_of_sphericallyCompleteSpace M _ _ A hA hA_sc,
    @isProximinal_of_sphericallyCompleteSpace M _ _ B hB hB_sc⟩

end Proximinality

/-! ### Petalas–Vidalis / Kirk–Shahzad fixed-point alternative (`main.tex`, L149) -/

section KirkShahzad

variable {M : Type*} [PseudoMetricSpace M] [IsUltrametricDist M]

/-- In an ultrametric space, for any nonexpansive mapping $T : M \to M$ and any point $x \in M$,
the closed ball $B(x, d(x, Tx))$ is $T$-invariant. -/
theorem IsNonexpansive.mapsTo_closedBall_dist_self {T : M → M} (hT : IsNonexpansive T) (x : M) :
    MapsTo T (closedBall x (dist x (T x))) (closedBall x (dist x (T x))) := by
  intro z hz
  rw [mem_closedBall] at hz ⊢
  rw [dist_comm] at hz ⊢
  calc
    dist x (T z) ≤ max (dist x (T x)) (dist (T x) (T z)) := dist_triangle_max x (T x) (T z)
    _ ≤ max (dist x (T x)) (dist x z) := max_le_max_left _ (isNonexpansive_iff.mp hT x z)
    _ ≤ dist x (T x) := max_le le_rfl hz

/-- If $T(A) \subseteq A$ and $T$ is nonexpansive on $A$, then $A \cap B(x, d(x, Tx))$ is
$T$-invariant for every $x \in A$. -/
theorem IsNonexpansiveOn.mapsTo_inter_closedBall_dist_self {A : Set M} {T : M → M}
    (hTA : MapsTo T A A) (hT : IsNonexpansiveOn A T) {x : M} (hx : x ∈ A) :
    MapsTo T (A ∩ closedBall x (dist x (T x))) (A ∩ closedBall x (dist x (T x))) := by
  rintro z ⟨hzA, hzB⟩
  refine ⟨hTA hzA, ?_⟩
  rw [mem_closedBall] at hzB ⊢
  rw [dist_comm] at hzB ⊢
  calc
    dist x (T z) ≤ max (dist x (T x)) (dist (T x) (T z)) := dist_triangle_max x (T x) (T z)
    _ ≤ max (dist x (T x)) (dist x z) := max_le_max_left _ (isNonexpansiveOn_iff.mp hT hx hzA)
    _ ≤ dist x (T x) := max_le le_rfl hzB

private theorem IsNonexpansive.dist_self_le_of_mem_closedBall {T : M → M} (hT : IsNonexpansive T)
    {x y : M} (hy : y ∈ closedBall x (dist x (T x))) :
    dist y (T y) ≤ dist x (T x) := by
  have hTy : T y ∈ closedBall x (dist x (T x)) := hT.mapsTo_closedBall_dist_self x hy
  rw [mem_closedBall] at hy hTy
  calc
    dist y (T y) ≤ max (dist y x) (dist x (T y)) := dist_triangle_max y x (T y)
    _ ≤ dist x (T x) := max_le hy (by simpa only [dist_comm] using hTy)

private theorem IsNonexpansive.closedBall_dist_self_subset_of_mem {T : M → M}
    (hT : IsNonexpansive T) {x y : M} (hy : y ∈ closedBall x (dist x (T x))) :
    closedBall y (dist y (T y)) ⊆ closedBall x (dist x (T x)) := by
  rw [IsUltrametricDist.closedBall_eq_of_mem hy]
  exact closedBall_subset_closedBall (hT.dist_self_le_of_mem_closedBall hy)

private theorem IsNonexpansive.dist_self_le_of_closedBall_subset {T : M → M}
    (hT : IsNonexpansive T) {x y : M}
    (hsub : closedBall x (dist x (T x)) ⊆ closedBall y (dist y (T y))) :
    dist x (T x) ≤ dist y (T y) :=
  hT.dist_self_le_of_mem_closedBall (hsub (mem_closedBall_self dist_nonneg))

/-- In a spherically complete ultrametric space $M$, for any nonexpansive map $T : M \to M$ and
$x \in M$, the closed ball $B(x, d(x, Tx))$ contains a point $z \in B(x, d(x, Tx))$ such that
$B(z, d(z, Tz)) \subseteq B(x, d(x, Tx))$ and $B(z, d(z, Tz))$ is a minimal $T$-invariant closed
ball. -/
theorem exists_minimalInvariantBall_subset_closedBall_dist_self [SphericallyCompleteSpace M]
    {T : M → M} (hT : IsNonexpansive T) (x : M) :
    ∃ z ∈ closedBall x (dist x (T x)),
      closedBall z (dist z (T z)) ⊆ closedBall x (dist x (T x)) ∧
        IsMinimalInvariantBall T z (dist z (T z)) := by
  classical
  let B : M → Set M := fun u ↦ closedBall u (dist u (T u))
  let 𝒮 : Set (Set M) := {S | ∃ u ∈ B x, S = B u}
  have hx𝒮 : B x ∈ 𝒮 := ⟨x, mem_closedBall_self dist_nonneg, rfl⟩
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ 𝒮, ∀ s ∈ c, lb ⊆ s := by
    intro c hc𝒮 hchain hc_ne
    have hcenter : ∀ s : c, ∃ u ∈ B x, s.1 = B u := fun s ↦ hc𝒮 s.2
    choose u hu_mem hu_eq using hcenter
    let rad : c → ℝ := fun s ↦ dist (u s) (T (u s))
    have hrad_nonneg : ∀ s : c, 0 ≤ rad s := fun _ ↦ dist_nonneg
    have hrad_bdd : BddBelow (range rad) := ⟨0, by rintro _ ⟨s, rfl⟩; exact hrad_nonneg s⟩
    have hrad_mono : ∀ s₁ s₂ : c, s₁.1 ⊆ s₂.1 → rad s₁ ≤ rad s₂ := by
      intro s₁ s₂ hsub
      rw [hu_eq s₁, hu_eq s₂] at hsub
      exact hT.dist_self_le_of_closedBall_subset hsub
    have hsub_of_lt : ∀ s₁ s₂ : c, rad s₁ < rad s₂ → s₁.1 ⊆ s₂.1 := by
      intro s₁ s₂ hlt
      rcases eq_or_ne s₁ s₂ with rfl | hne
      · exact Subset.rfl
      · rcases hchain s₁.2 s₂.2 (fun h ↦ hne (Subtype.ext h)) with h12 | h21
        · exact h12
        · exact absurd (hrad_mono s₂ s₁ h21) hlt.not_ge
    let r_inf : ℝ := ⨅ s : c, rad s
    have : Nonempty c := hc_ne.to_subtype
    by_cases hmin : ∃ s₀ : c, rad s₀ = r_inf
    · obtain ⟨s₀, hs₀⟩ := hmin
      refine ⟨s₀.1, hc𝒮 s₀.2, fun s hs ↦ ?_⟩
      let s' : c := ⟨s, hs⟩
      rcases eq_or_ne s₀ s' with h_eq | hne
      · exact (congrArg Subtype.val h_eq).subset
      · rcases hchain s₀.2 hs (fun h ↦ hne (Subtype.ext h)) with h12 | h21
        · exact h12
        · have hle1 : r_inf ≤ rad s' := ciInf_le hrad_bdd s'
          have hle2 : rad s' ≤ r_inf := hs₀ ▸ hrad_mono s' s₀ h21
          have hrad_eq : rad s' = rad s₀ := (le_antisymm hle2 hle1).trans hs₀.symm
          have hu_in : u s' ∈ B (u s₀) := by
            have : u s' ∈ s'.1 := by
              rw [hu_eq s']
              exact mem_closedBall_self dist_nonneg
            rw [← hu_eq s₀]
            exact h21 this
          have hB_eq : s₀.1 = s'.1 := by
            rw [hu_eq s₀, hu_eq s']
            change closedBall (u s₀) (rad s₀) = closedBall (u s') (rad s')
            rw [IsUltrametricDist.closedBall_eq_of_mem hu_in, hrad_eq]
          exact hB_eq.subset
    · push Not at hmin
      have hgt : ∀ s : c, r_inf < rad s := fun s ↦
        lt_of_le_of_ne (ciInf_le hrad_bdd s) (Ne.symm (hmin s))
      have hex_n : ∀ n : ℕ, ∃ s : c, rad s < r_inf + 1 / ((n : ℝ) + 1) := by
        intro n
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        exact exists_lt_of_ciInf_lt (lt_add_of_pos_right r_inf hpos)
      choose seq hseq using hex_n
      let U : ℕ → c := fun n ↦
        Nat.rec (seq 0) (fun k prev ↦ if prev.1 ⊆ (seq (k + 1)).1 then prev else seq (k + 1)) n
      have hU_step : ∀ n : ℕ, (U (n + 1)).1 ⊆ (U n).1 := by
        intro n
        dsimp [U]
        split_ifs with hsub
        · exact Subset.rfl
        · have hne : (U n).1 ≠ (seq (n + 1)).1 := fun heq ↦ hsub heq.subset
          rcases hchain (U n).2 (seq (n + 1)).2 hne with h12 | h21
          · exact absurd h12 hsub
          · exact h21
      have hU_sub_seq : ∀ n : ℕ, (U n).1 ⊆ (seq n).1 := by
        intro n
        cases n with
        | zero => exact Subset.rfl
        | succ n =>
          dsimp [U]
          split_ifs with hsub
          · exact hsub
          · exact Subset.rfl
      have hU_anti : Antitone (fun n : ℕ ↦ closedBall (u (U n)) (rad (U n))) := by
        refine antitone_nat_of_succ_le fun n ↦ ?_
        have := hU_step n
        rwa [hu_eq (U (n + 1)), hu_eq (U n)] at this
      obtain ⟨z, hz⟩ := SphericallyCompleteSpace.nonempty_iInter_closedBall
        (fun n ↦ hrad_nonneg (U n)) hU_anti
      have hz_mem : ∀ n : ℕ, z ∈ B (u (U n)) := fun n ↦ mem_iInter.mp hz n
      have hz_Bx : z ∈ B x :=
        (hT.closedBall_dist_self_subset_of_mem (hu_mem (U 0))) (hz_mem 0)
      refine ⟨B z, ⟨z, hz_Bx, rfl⟩, fun s hs ↦ ?_⟩
      let s' : c := ⟨s, hs⟩
      have hpos : 0 < rad s' - r_inf := sub_pos.mpr (hgt s')
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have hrad_lt : rad (U n) < rad s' := by
        have h1 : rad (U n) ≤ rad (seq n) := hrad_mono (U n) (seq n) (hU_sub_seq n)
        have h2 : rad (seq n) < r_inf + 1 / ((n : ℝ) + 1) := hseq n
        linarith
      have hU_sub_s : (U n).1 ⊆ s := hsub_of_lt (U n) s' hrad_lt
      have hBz_sub_U : B z ⊆ (U n).1 := by
        rw [hu_eq (U n)]
        exact hT.closedBall_dist_self_subset_of_mem (hz_mem n)
      exact hBz_sub_U.trans hU_sub_s
  obtain ⟨m, hm_sub, hm_min⟩ := zorn_superset_nonempty 𝒮 hchain (B x) hx𝒮
  obtain ⟨z, hz_Bx, rfl⟩ := hm_min.prop
  refine ⟨z, hz_Bx, hm_sub, isMinimalInvariantBall_iff.mpr
    ⟨dist_nonneg, hT.mapsTo_closedBall_dist_self z, fun y hy ↦ ?_⟩⟩
  have hy_Bx : y ∈ B x := hm_sub hy
  have hBy_𝒮 : B y ∈ 𝒮 := ⟨y, hy_Bx, rfl⟩
  have hBy_sub_Bz : B y ⊆ B z := hT.closedBall_dist_self_subset_of_mem hy
  have hBz_sub_By : B z ⊆ B y := hm_min.2 hBy_𝒮 hBy_sub_Bz
  exact le_antisymm (hT.dist_self_le_of_mem_closedBall hy)
    (hT.dist_self_le_of_closedBall_subset hBz_sub_By)

/-- On a spherically complete $T$-invariant subspace $A \subseteq M$, for any $x \in A$, the
relative closed ball $A \cap B(x, d(x, Tx))$ contains a point $z \in A \cap B(x, d(x, Tx))$ such
that $A \cap B(z, d(z, Tz)) \subseteq A \cap B(x, d(x, Tx))$ and $A \cap B(z, d(z, Tz))$ is a
minimal $T$-invariant ball in $A$. -/
theorem exists_minimalInvariantBallOn_subset_closedBall_dist_self {A : Set M}
    [SphericallyCompleteSpace A] {T : M → M} (hTA : MapsTo T A A) (hT : IsNonexpansiveOn A T)
    {x : M} (hx : x ∈ A) :
    ∃ z ∈ A ∩ closedBall x (dist x (T x)),
      A ∩ closedBall z (dist z (T z)) ⊆ A ∩ closedBall x (dist x (T x)) ∧
        IsMinimalInvariantBallOn A T z (dist z (T z)) := by
  have hT_sub : IsNonexpansive (hTA.restrict T A A) := (isNonexpansiveOn_iff_subtype hTA).mp hT
  obtain ⟨⟨z, hzA⟩, hz_mem, hz_sub, hz_min⟩ :=
    exists_minimalInvariantBall_subset_closedBall_dist_self hT_sub ⟨x, hx⟩
  refine ⟨z, ⟨hzA, hz_mem⟩, ?_, (isMinimalInvariantBallOn_iff_subtype hTA hzA).mpr hz_min⟩
  rintro y ⟨hyA, hyB⟩
  have hy_sub : (⟨y, hyA⟩ : A) ∈
      closedBall (⟨z, hzA⟩ : A) (dist (⟨z, hzA⟩ : A) (hTA.restrict T A A ⟨z, hzA⟩)) := hyB
  exact ⟨hyA, hz_sub hy_sub⟩

end KirkShahzad

section KirkShahzadMetric

variable {M : Type*} [MetricSpace M] [IsUltrametricDist M]

/-- In a spherically complete ultrametric space $M$, if $T : M \to M$ is a nonexpansive map, then
every closed ball of the form $B(x, d(x, Tx))$ contains either a fixed point of $T$ or a minimal
$T$-invariant closed ball $B(z, d(z, Tz)) \subseteq B(x, d(x, Tx))$ of positive radius
$d(z, Tz) > 0$. -/
theorem exists_fixedPt_or_minimalInvariantBall [SphericallyCompleteSpace M] {T : M → M}
    (hT : IsNonexpansive T) (x : M) :
    (∃ z ∈ closedBall x (dist x (T x)), IsFixedPt T z) ∨
      ∃ z ∈ closedBall x (dist x (T x)),
        0 < dist z (T z) ∧
          closedBall z (dist z (T z)) ⊆ closedBall x (dist x (T x)) ∧
            IsMinimalInvariantBall T z (dist z (T z)) := by
  obtain ⟨z, hz_mem, hz_sub, hz_min⟩ :=
    exists_minimalInvariantBall_subset_closedBall_dist_self hT x
  rcases eq_or_lt_of_le (dist_nonneg (x := z) (y := T z)) with hzero | hpos
  · left
    refine ⟨z, hz_mem, ?_⟩
    exact (dist_eq_zero.mp hzero.symm).symm
  · right
    exact ⟨z, hz_mem, hpos, hz_sub, hz_min⟩

/-- On a spherically complete $T$-invariant subspace $A$ of an ultrametric space $M$, for any
$x \in A$, $A \cap B(x, d(x, Tx))$ contains either a fixed point of $T$ or a minimal $T$-invariant
ball in $A$ of positive radius. -/
theorem exists_fixedPt_or_minimalInvariantBallOn {A : Set M} [SphericallyCompleteSpace A]
    {T : M → M} (hTA : MapsTo T A A) (hT : IsNonexpansiveOn A T) {x : M} (hx : x ∈ A) :
    (∃ z ∈ A ∩ closedBall x (dist x (T x)), IsFixedPt T z) ∨
      ∃ z ∈ A ∩ closedBall x (dist x (T x)),
        0 < dist z (T z) ∧
          A ∩ closedBall z (dist z (T z)) ⊆ A ∩ closedBall x (dist x (T x)) ∧
            IsMinimalInvariantBallOn A T z (dist z (T z)) := by
  obtain ⟨z, hz_mem, hz_sub, hz_min⟩ :=
    exists_minimalInvariantBallOn_subset_closedBall_dist_self hTA hT hx
  rcases eq_or_lt_of_le (dist_nonneg (x := z) (y := T z)) with hzero | hpos
  · left
    exact ⟨z, hz_mem, (dist_eq_zero.mp hzero.symm).symm⟩
  · right
    exact ⟨z, hz_mem, hpos, hz_sub, hz_min⟩

end KirkShahzadMetric

/-! ### Fixed points under the weak-regular property (`main.tex`, L176) -/

section WeakRegularFixedPoint

variable {M : Type*} [MetricSpace M] [IsUltrametricDist M]

/-- In a spherically complete ultrametric space $(M, d)$, if $T : M \to M$ is a nonexpansive map
with the weak-regular property, then $T$ has a fixed point in any $T$-invariant closed ball
$B(x_0, r_0)$ (with $r_0 \ge 0$). -/
theorem exists_fixedPt_in_invariant_closedBall_of_hasWeakRegularProperty
    [SphericallyCompleteSpace M] {T : M → M} (hT : IsNonexpansive T)
    (hreg : HasWeakRegularProperty T) {x₀ : M} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hinv : MapsTo T (closedBall x₀ r₀) (closedBall x₀ r₀)) :
    ∃ z ∈ closedBall x₀ r₀, IsFixedPt T z := by
  have hTx₀ : T x₀ ∈ closedBall x₀ r₀ := hinv (mem_closedBall_self hr₀)
  have hdist_le : dist x₀ (T x₀) ≤ r₀ := by
    simpa only [mem_closedBall, dist_comm] using hTx₀
  have hsub₀ : closedBall x₀ (dist x₀ (T x₀)) ⊆ closedBall x₀ r₀ :=
    closedBall_subset_closedBall hdist_le
  rcases exists_fixedPt_or_minimalInvariantBall hT x₀ with ⟨z, hz_mem, hz_fix⟩ |
    ⟨z, hz_mem, hz_pos, _, hz_min⟩
  · exact ⟨z, hsub₀ hz_mem, hz_fix⟩
  · exfalso
    rcases isMinimalInvariantBall_iff.mp hz_min with ⟨_, hz_maps, hz_dist⟩
    have hzne : z ≠ T z := fun h ↦ hz_pos.ne' (by simp [← h])
    have horb_mem : ∀ n : ℕ, T^[n] z ∈ closedBall z (dist z (T z)) := by
      intro n
      induction n with
      | zero => exact mem_closedBall_self dist_nonneg
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hz_maps ih
    have horb_dist : ∀ n : ℕ, dist (T^[n] z) (T^[n + 1] z) = dist z (T z) := by
      intro n
      rw [Function.iterate_succ_apply']
      exact hz_dist (T^[n] z) (horb_mem n)
    have hlt := (hasWeakRegularProperty_iff.mp hreg z hzne).2
    simp only [horb_dist, limsup_const] at hlt
    exact hlt.false

/-- In a spherically complete ultrametric space, any nonexpansive mapping with the weak-regular
property has a fixed point in $B(x, d(x, Tx))$ for every $x \in M$. -/
theorem exists_fixedPt_of_hasWeakRegularProperty [SphericallyCompleteSpace M] {T : M → M}
    (hT : IsNonexpansive T) (hreg : HasWeakRegularProperty T) (x : M) :
    ∃ z ∈ closedBall x (dist x (T x)), IsFixedPt T z :=
  exists_fixedPt_in_invariant_closedBall_of_hasWeakRegularProperty hT hreg dist_nonneg
    (hT.mapsTo_closedBall_dist_self x)

/-- On a spherically complete $T$-invariant subspace $A \subseteq M$, if $T$ is nonexpansive on $A$
and has the weak-regular property on $A$, then for every $x \in A$, $T$ has a fixed point in
$A \cap B(x, d(x, Tx))$. -/
theorem exists_fixedPt_in_inter_closedBall_of_hasWeakRegularPropertyOn {A : Set M}
    [SphericallyCompleteSpace A] {T : M → M} (hTA : MapsTo T A A) (hT : IsNonexpansiveOn A T)
    (hreg : HasWeakRegularPropertyOn A T) {x : M} (hx : x ∈ A) :
    ∃ z ∈ A ∩ closedBall x (dist x (T x)), IsFixedPt T z := by
  have hT_sub := (isNonexpansiveOn_iff_subtype hTA).mp hT
  have hreg_sub := (hasWeakRegularPropertyOn_iff_subtype hTA).mp hreg
  obtain ⟨⟨z, hzA⟩, hz_mem, hz_fix⟩ :=
    exists_fixedPt_of_hasWeakRegularProperty hT_sub hreg_sub ⟨x, hx⟩
  exact ⟨z, ⟨hzA, hz_mem⟩, congrArg Subtype.val hz_fix⟩

end WeakRegularFixedPoint

/-! ### Constant distance between disjoint balls (`main.tex`, lines 299–301) -/

section DisjointBalls

variable {M : Type*} [PseudoMetricSpace M] [IsUltrametricDist M]

/-- In an ultrametric space, if $B = B(c, r)$ is a closed ball and $a \notin B$, then
$d(a, x) = d(a, y)$ for all $x, y \in B$. -/
theorem dist_eq_of_mem_closedBall_of_notMem {c a x y : M} {r : ℝ}
    (ha : a ∉ closedBall c r) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    dist a x = dist a y := by
  have hxy : dist x y ≤ r := by
    rw [mem_closedBall] at hx hy
    calc
      dist x y ≤ max (dist x c) (dist c y) := dist_triangle_max x c y
      _ ≤ r := max_le hx (by simpa only [dist_comm] using hy)
  have hax : r < dist a x := by
    by_contra! hle
    apply ha
    rw [mem_closedBall] at hx ⊢
    calc
      dist a c ≤ max (dist a x) (dist x c) := dist_triangle_max a x c
      _ ≤ r := max_le hle hx
  have hne : dist a x ≠ dist x y := (hxy.trans_lt hax).ne'
  calc
    dist a x = max (dist a x) (dist x y) := (max_eq_left (hxy.trans hax.le)).symm
    _ = dist a y := (IsUltrametricDist.dist_eq_max_of_dist_ne_dist a x y hne).symm

/-- In an ultrametric space, if $B = B^\circ(c, r)$ is an open ball and $a \notin B$, then
$d(a, x) = d(a, y)$ for all $x, y \in B$. -/
theorem dist_eq_of_mem_ball_of_notMem {c a x y : M} {r : ℝ}
    (ha : a ∉ ball c r) (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
    dist a x = dist a y := by
  have hxy : dist x y < r := by
    rw [mem_ball] at hx hy
    calc
      dist x y ≤ max (dist x c) (dist c y) := dist_triangle_max x c y
      _ < r := max_lt hx (by simpa only [dist_comm] using hy)
  have hax : r ≤ dist a x := by
    by_contra! hlt
    apply ha
    rw [mem_ball] at hx ⊢
    calc
      dist a c ≤ max (dist a x) (dist x c) := dist_triangle_max a x c
      _ < r := max_lt hlt hx
  have hne : dist a x ≠ dist x y := (hxy.trans_le hax).ne'
  calc
    dist a x = max (dist a x) (dist x y) := (max_eq_left (hxy.le.trans hax)).symm
    _ = dist a y := (IsUltrametricDist.dist_eq_max_of_dist_ne_dist a x y hne).symm

/-- If $B_1 = B(c_1, r_1)$ and $B_2 = B(c_2, r_2)$ are disjoint closed balls in an ultrametric
space, then $d(x, y) = d(x', y')$ for all $x, x' \in B_1$ and $y, y' \in B_2$. -/
theorem dist_eq_of_disjoint_closedBall {c₁ c₂ x x' y y' : M} {r₁ r₂ : ℝ}
    (hdisj : Disjoint (closedBall c₁ r₁) (closedBall c₂ r₂))
    (hx : x ∈ closedBall c₁ r₁) (hx' : x' ∈ closedBall c₁ r₁)
    (hy : y ∈ closedBall c₂ r₂) (hy' : y' ∈ closedBall c₂ r₂) :
    dist x y = dist x' y' := by
  have hy_not : y ∉ closedBall c₁ r₁ := hdisj.notMem_of_mem_right hy
  have hx'_not : x' ∉ closedBall c₂ r₂ := hdisj.notMem_of_mem_left hx'
  calc
    dist x y = dist y x := dist_comm x y
    _ = dist y x' := dist_eq_of_mem_closedBall_of_notMem hy_not hx hx'
    _ = dist x' y := dist_comm y x'
    _ = dist x' y' := dist_eq_of_mem_closedBall_of_notMem hx'_not hy hy'

/-- If $B_1 = B^\circ(c_1, r_1)$ and $B_2 = B^\circ(c_2, r_2)$ are disjoint open balls in an
ultrametric space, then $d(x, y) = d(x', y')$ for all $x, x' \in B_1$ and $y, y' \in B_2$. -/
theorem dist_eq_of_disjoint_ball {c₁ c₂ x x' y y' : M} {r₁ r₂ : ℝ}
    (hdisj : Disjoint (ball c₁ r₁) (ball c₂ r₂))
    (hx : x ∈ ball c₁ r₁) (hx' : x' ∈ ball c₁ r₁)
    (hy : y ∈ ball c₂ r₂) (hy' : y' ∈ ball c₂ r₂) :
    dist x y = dist x' y' := by
  have hy_not : y ∉ ball c₁ r₁ := hdisj.notMem_of_mem_right hy
  have hx'_not : x' ∉ ball c₂ r₂ := hdisj.notMem_of_mem_left hx'
  calc
    dist x y = dist y x := dist_comm x y
    _ = dist y x' := dist_eq_of_mem_ball_of_notMem hy_not hx hx'
    _ = dist x' y := dist_comm y x'
    _ = dist x' y' := dist_eq_of_mem_ball_of_notMem hx'_not hy hy'

end DisjointBalls

end Papers.arxiv_2104_06748

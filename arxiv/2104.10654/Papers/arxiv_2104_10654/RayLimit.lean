module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Coarse selectors of
   graphs", arXiv:2104.10654, https://arxiv.org/abs/2104.10654. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2104_10654.GeodesicReduction
public import Papers.arxiv_2104_10654.GraphCoarse
public import Papers.arxiv_2104_10654.InductiveRay

/-!
# Pointwise Inductive Ray Limit (`RayLimit`) in Unbounded Graphs

Countable iteration and pointwise stabilization of the inductive two-sided chain `P_k`
(`main.tex:433-457`), producing either a single coarsely dense `p`-step ray (`twoSided = false`) or
two coarsely dense `p`-step rays (`twoSided = true`) whose `[4p, ∞)` tails remain separated at
distance `> 3p`, formalized in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_10654.RayLimit`: structure bundling the stabilized ray(s) `rayA`, `rayB`,
  radial distances from `c`, `p`-bounded step bounds, coarse density in `Γ.WithGraphDist`, and
  `> 3p` tail separation.
- `Papers.arxiv_2104_10654.exists_rayLimit`: existence of a `RayLimit` in every unbounded
  connected simple graph admitting a coarse `2`-selector.

## Source correspondence

- Paper: Igor Protasov, *Coarse selectors of graphs*, `arXiv:2104.10654` (`main.tex`).
- Section 2 (`main.tex:433-457`): `RayLimit`, `exists_rayLimit`.
-/

public section

namespace Papers.arxiv_2104_10654

open Set CoarseSpace SimpleGraph
open scoped NNReal ENNReal Papers.arxiv_2104_10654

section RayLimitConstruction

variable {V : Type*} {Γ : SimpleGraph V}

/-- Outcome of the countable inductive ray construction (`main.tex:434-457`): either a single
coarsely dense `p`-step ray `rayA` (Case 1) or two coarsely dense `p`-step rays `rayA, rayB`
whose `[4p, ∞)` tails remain at distance `> 3p` (Case 2). -/
structure RayLimit (Γ : SimpleGraph V) [Fact Γ.Connected] (c : V) (p : ℕ) where
  /-- First infinite `p`-step ray starting at `rayA 0 = c`. -/
  rayA : ℕ → V
  /-- Second infinite `p`-step ray starting at `rayB 0 = c` (active when `twoSided = true`). -/
  rayB : ℕ → V
  /-- Whether the construction produced two separated rays (`true`) or one (`false`). -/
  twoSided : Bool
  rayA_zero : rayA 0 = c
  rayA_dist_origin : ∀ i : ℕ, Γ.dist c (rayA i) = i
  rayA_step_le : ∀ i : ℕ, Γ.dist (rayA i) (rayA (i + 1)) ≤ p
  rayB_zero : rayB 0 = c
  rayB_dist_origin : twoSided = true → ∀ i : ℕ, Γ.dist c (rayB i) = i
  rayB_step_le : twoSided = true → ∀ i : ℕ, Γ.dist (rayB i) (rayB (i + 1)) ≤ p
  coarselyDense_one : twoSided = false →
    IsCoarselyDense (WithGraphDist.ofVert '' Set.range rayA : Set Γ.WithGraphDist)
  coarselyDense_two : twoSided = true →
    IsCoarselyDense
      (WithGraphDist.ofVert '' (Set.range rayA ∪ Set.range rayB) : Set Γ.WithGraphDist)
  tails_separated : twoSided = true →
    ∀ i k : ℕ, 4 * p ≤ i → 4 * p ≤ k → 3 * p < Γ.dist (rayB k) (rayA i)
  rays_disjoint_pos : twoSided = true →
    ∀ i k : ℕ, 0 < i → 0 < k → rayA i ≠ rayB k
  geodesic_crosses_ball : twoSided = true →
    ∀ i k : ℕ, 0 < i → 0 < k → ∀ (γ : ℕ → V) (d : ℕ),
      γ 0 = rayB k → γ d = rayA i → IsGeodesicVertexPath Γ γ d →
      ∃ s ≤ d, γ s ∈ Γ.metricBall c (3 * p)

variable [hconn : Fact Γ.Connected]

/-- Every unbounded connected graph with a coarse `2`-selector admits a `RayLimit`
(`main.tex:384-435`). -/
theorem exists_rayLimit (hunb : ¬ BoundedSpace Γ.WithGraphDist)
    {f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist}
    (hf : IsSelector (pairFamily Γ.WithGraphDist) f) :
    ∃ (c : V) (p : ℕ), 0 < p ∧ Nonempty (RayLimit Γ c p) := by
  set r := twoSelectorModulus hf
  set p := 2 * r + 1
  have hr_eq : r = twoSelectorModulus hf := rfl
  have hp_eq : p = 2 * r + 1 := rfl
  obtain ⟨c, ⟨st₀⟩⟩ := RayStage.exists_init hunb hf
  have hstep : ∀ st : RayStage Γ f c r p, ∃ st' : RayStage Γ f c r p,
      (st'.armB = st.armB ∧ st.armA.len + 6 * p + r + 1 ≤ st'.armA.len ∧
        ∀ i ≤ st.armA.len - 5 * p - r, st'.armA.a i = st.armA.a i) ∨
      (st'.armA = st.armA ∧ st.armB.len + 6 * p + r + 1 ≤ st'.armB.len ∧
        ∀ i ≤ st.armB.len - 5 * p - r, st'.armB.a i = st.armB.a i) :=
    fun st ↦ st.exists_step hunb hf le_rfl rfl
  let seq : ℕ → RayStage Γ f c r p := Nat.rec st₀ (fun _ st ↦ (hstep st).choose)
  have hseq_spec : ∀ k : ℕ,
      ((seq (k + 1)).armB = (seq k).armB ∧
        (seq k).armA.len + 6 * p + r + 1 ≤ (seq (k + 1)).armA.len ∧
        ∀ i ≤ (seq k).armA.len - 5 * p - r, (seq (k + 1)).armA.a i = (seq k).armA.a i) ∨
      ((seq (k + 1)).armA = (seq k).armA ∧
        (seq k).armB.len + 6 * p + r + 1 ≤ (seq (k + 1)).armB.len ∧
        ∀ i ≤ (seq k).armB.len - 5 * p - r, (seq (k + 1)).armB.a i = (seq k).armB.a i) :=
    fun k ↦ (hstep (seq k)).choose_spec
  have hlenA_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → (seq k₁).armA.len ≤ (seq k₂).armA.len := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Nat.succ_eq_add_one]
      rcases hseq_spec m with ⟨_, hA, _⟩ | ⟨hA, _, _⟩
      · omega
      · rw [hA]; exact ih
  have hlenB_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → (seq k₁).armB.len ≤ (seq k₂).armB.len := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Nat.succ_eq_add_one]
      rcases hseq_spec m with ⟨hB, _, _⟩ | ⟨_, hB, _⟩
      · rw [hB]; exact ih
      · omega
  have hstabA : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → ∀ i ≤ (seq k₁).armA.len - 5 * p - r,
      (seq k₂).armA.a i = (seq k₁).armA.a i := by
    intro k₁ k₂ hle
    induction hle with
    | refl => intro i _; rfl
    | @step m _ ih =>
      intro i hi
      have hlen_m := hlenA_mono k₁ m ‹k₁ ≤ m›
      rcases hseq_spec m with ⟨_, _, hA⟩ | ⟨hA, _, _⟩
      · rw [hA i (by omega), ih i hi]
      · rw [hA, ih i hi]
  have hstabB : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → ∀ i ≤ (seq k₁).armB.len - 5 * p - r,
      (seq k₂).armB.a i = (seq k₁).armB.a i := by
    intro k₁ k₂ hle
    induction hle with
    | refl => intro i _; rfl
    | @step m _ ih =>
      intro i hi
      have hlen_m := hlenB_mono k₁ m ‹k₁ ≤ m›
      rcases hseq_spec m with ⟨hB, _, _⟩ | ⟨_, _, hB⟩
      · rw [hB, ih i hi]
      · rw [hB i (by omega), ih i hi]
  have hsum_grow : ∀ k : ℕ,
      (seq 0).armA.len + (seq 0).armB.len + k ≤ (seq k).armA.len + (seq k).armB.len := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases hseq_spec k with ⟨hB, hA, _⟩ | ⟨hA, hB, _⟩
      · rw [hB]; omega
      · rw [hA]; omega
  have hcoarselyDense_two : ∀ (a b : ℕ → V),
      a 0 = c → (∀ i : ℕ, Γ.dist c (a i) = i) →
      (∀ i : ℕ, Γ.dist (a i) (a (i + 1)) ≤ p) →
      b 0 = c → (∀ i : ℕ, Γ.dist c (b i) = i) →
      (∀ i : ℕ, Γ.dist (b i) (b (i + 1)) ≤ p) →
      (∀ i k : ℕ, 0 < i → 0 < k → ∀ (γ : ℕ → V) (d : ℕ),
        γ 0 = b k → γ d = a i → IsGeodesicVertexPath Γ γ d →
        ∃ s ≤ d, γ s ∈ Γ.metricBall c (3 * p)) →
      IsCoarselyDense
        (WithGraphDist.ofVert '' (Set.range a ∪ Set.range b) : Set Γ.WithGraphDist) := by
    intro a b ha0 hadist hastep hb0 hbdist hbstep hcross
    refine isCoarselyDense_of_forall_exists_dist_le (Nat.cast_nonneg (p + r)) (fun v ↦ ?_)
    set M := 2 * Γ.dist c v.toVert + 7 * p + r + 1
    set m' := M + M
    have hm'_eq : m' = M + M := rfl
    have hM_eq : M = 2 * Γ.dist c v.toVert + 7 * p + r + 1 := rfl
    let z' : ℕ → V := fun i ↦ if i ≤ M then b (M - i) else a (i - M)
    have hz'_step : ∀ i < m', Γ.dist (z' i) (z' (i + 1)) ≤ p := by
      intro i hi
      dsimp only [z']
      by_cases hiB : i + 1 ≤ M
      · have hiB' : i ≤ M := by omega
        simp only [hiB', hiB, ↓reduceIte]
        have hs := hbstep (M - (i + 1))
        rw [show M - (i + 1) + 1 = M - i by omega, Γ.dist_comm] at hs
        exact hs
      · by_cases heq : i = M
        · subst heq
          have h1 : M ≤ M := le_rfl
          have h2 : ¬ M + 1 ≤ M := by omega
          simp only [h1, h2, ↓reduceIte, Nat.sub_self, Nat.add_sub_cancel_left, hb0, ← ha0]
          exact hastep 0
        · have h1 : ¬ i ≤ M := by omega
          have h2 : ¬ i + 1 ≤ M := by omega
          simp only [h1, h2, ↓reduceIte, show i + 1 - M = i - M + 1 by omega]
          exact hastep (i - M)
    have hz'0_disj : ∀ i, (2 * (r + p) + 1) + 1 ≤ i → i ≤ m' →
        z' i ∉ Γ.metricBall (z' 0) (p + r) := by
      intro i hi1 hi2
      rw [notMem_metricBall_iff_lt_dist]
      dsimp only [z']
      have h0 : 0 ≤ M := Nat.zero_le _
      simp only [h0, ↓reduceIte, Nat.sub_zero]
      have hd0 := hbdist M
      split_ifs with hiB
      · have hdi := hbdist (M - i)
        have htri := hconn.out.dist_triangle (u := c) (v := b (M - i)) (w := b M)
        rw [Γ.dist_comm (u := b (M - i))] at htri
        omega
      · obtain ⟨γ, hγ0, hγd, hγgeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) (b M) (a (i - M))
        set d := Γ.dist (b M) (a (i - M))
        obtain ⟨s, hsd, hball⟩ := hcross (i - M) M (by omega) (by omega) γ d hγ0 hγd hγgeo
        have hcs : Γ.dist c (γ s) ≤ 3 * p := mem_metricBall_iff_dist_le.mp hball
        have hsb : Γ.dist (b M) (γ s) = s := by
          simpa [hγ0] using hγgeo.dist_eq (Nat.zero_le s) hsd
        have htri := hconn.out.dist_triangle (u := c) (v := γ s) (w := b M)
        rw [Γ.dist_comm (u := γ s)] at htri
        omega
    have hz'm_disj : ∀ i, i + (2 * (r + p) + 1) ≤ m' →
        z' i ∉ Γ.metricBall (z' m') (p + r) := by
      intro i hi
      rw [notMem_metricBall_iff_lt_dist]
      dsimp only [z']
      have hm' : ¬ m' ≤ M := by omega
      simp only [hm', ↓reduceIte, show m' - M = M by omega]
      have hdm := hadist M
      split_ifs with hiB
      · by_cases hi4 : M - i < 4 * p
        · have hdi := hbdist (M - i)
          have htri := hconn.out.dist_triangle (u := c) (v := b (M - i)) (w := a M)
          rw [Γ.dist_comm (u := b (M - i))] at htri
          omega
        · obtain ⟨γ, hγ0, hγd, hγgeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) (b (M - i)) (a M)
          set d := Γ.dist (b (M - i)) (a M)
          obtain ⟨s, hsd, hball⟩ := hcross M (M - i) (by omega) (by omega) γ d hγ0 hγd hγgeo
          have hcs : Γ.dist c (γ s) ≤ 3 * p := mem_metricBall_iff_dist_le.mp hball
          have hsa : Γ.dist (γ s) (a M) = d - s := by
            have hd := hγgeo.dist_eq hsd le_rfl
            rwa [hγd] at hd
          have htri := hconn.out.dist_triangle (u := c) (v := γ s) (w := a M)
          rw [Γ.dist_comm (u := a M) (v := b (M - i))]
          omega
      · have hdi := hadist (i - M)
        have htri := hconn.out.dist_triangle (u := c) (v := a (i - M)) (w := a M)
        rw [Γ.dist_comm (u := a (i - M))] at htri
        omega
    obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image
      (Finset.range (m' + 1)) (fun i ↦ Γ.dist v.toVert (z' i)) ⟨0, by simp⟩
    have hjm : j ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem)
    have hv_min : ∀ i ≤ m', Γ.dist v.toVert (z' j) ≤ Γ.dist v.toVert (z' i) := fun i hi ↦
      hjmin i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))
    refine ⟨.ofVert (z' j), ?_, ?_⟩
    · dsimp only [z']
      split_ifs
      · exact ⟨b (M - j), Or.inr ⟨M - j, rfl⟩, rfl⟩
      · exact ⟨a (j - M), Or.inl ⟨j - M, rfl⟩, rfl⟩
    · by_contra! hfar
      rw [dist_withGraphDist, realDist_def] at hfar
      have hfar' : p + r < Γ.dist v.toVert (z' j) := by exact_mod_cast hfar
      have hloc := le_or_le_add_of_le hf le_rfl (by omega) (by omega)
        hjm hz'_step hv_min hfar' hz'0_disj hz'm_disj
      have hczM : z' M = c := by
        have hM : M ≤ M := le_rfl
        dsimp only [z']
        simp only [hM, ↓reduceIte, Nat.sub_self]
        exact hb0
      have hv_le_M : Γ.dist v.toVert (z' j) ≤ Γ.dist v.toVert c := by
        rw [← hczM]; exact hv_min M (by omega)
      have hczj : M - (2 * (r + p) + 1) ≤ Γ.dist c (z' j) := by
        dsimp only [z']
        rcases hloc with h1 | h2
        · have h1' : j ≤ M := by omega
          simp only [h1', ↓reduceIte]
          rw [hbdist]; omega
        · have h2' : ¬ j ≤ M := by omega
          simp only [h2', ↓reduceIte]
          rw [hadist]; omega
      have htri := hconn.out.dist_triangle (u := c) (v := v.toVert) (w := z' j)
      rw [Γ.dist_comm (u := v.toVert) (v := c)] at hv_le_M
      omega
  have hfinish : ∀ (rayA : ℕ → V)
      (hA0 : rayA 0 = c) (hAdist : ∀ i : ℕ, Γ.dist c (rayA i) = i)
      (hAstep : ∀ i : ℕ, Γ.dist (rayA i) (rayA (i + 1)) ≤ p)
      (hAorient : (∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayA i)) ∨
        (∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayA i) c))
      (armB₀ : RayArm Γ c r p)
      (hB_opp : ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayA i)) →
          ∀ i, r + 1 ≤ i → i ≤ armB₀.len → twoSelectorRel Γ f (armB₀.a i) c) ∧
        ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayA i) c) →
          ∀ i, r + 1 ≤ i → i ≤ armB₀.len → twoSelectorRel Γ f c (armB₀.a i)))
      (hB_tail : ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayA i)) →
          ∀ i₁ i₂, armB₀.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ armB₀.len →
            twoSelectorRel Γ f (armB₀.a i₂) (armB₀.a i₁)) ∧
        ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayA i) c) →
          ∀ i₁ i₂, armB₀.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ armB₀.len →
            twoSelectorRel Γ f (armB₀.a i₁) (armB₀.a i₂)))
      (hAB_sep : ∀ i k : ℕ, 4 * p ≤ i → 4 * p ≤ k → k ≤ armB₀.len →
        3 * p < Γ.dist (armB₀.a k) (rayA i))
      (hAB_init_disj : ∀ i : ℕ, 0 < i → i ≤ armB₀.len → rayA i ≠ armB₀.a i),
      Nonempty (RayLimit Γ c p) := by
    intro rayA hA0 hAdist hAstep hAorient armB₀ hB_opp hB_tail hAB_sep hAB_init_disj
    let BState := { arm : RayArm Γ c r p //
      (((∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayA i)) →
          ∀ i, r + 1 ≤ i → i ≤ arm.len → twoSelectorRel Γ f (arm.a i) c) ∧
        ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayA i) c) →
          ∀ i, r + 1 ≤ i → i ≤ arm.len → twoSelectorRel Γ f c (arm.a i))) ∧
      (((∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayA i)) →
          ∀ i₁ i₂, arm.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ arm.len →
            twoSelectorRel Γ f (arm.a i₂) (arm.a i₁)) ∧
        ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayA i) c) →
          ∀ i₁ i₂, arm.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ arm.len →
            twoSelectorRel Γ f (arm.a i₁) (arm.a i₂))) ∧
      (∀ i k : ℕ, 4 * p ≤ i → 4 * p ≤ k → k ≤ arm.len →
        3 * p < Γ.dist (arm.a k) (rayA i)) ∧
      (∀ i : ℕ, 0 < i → i ≤ arm.len → rayA i ≠ arm.a i) }
    let sB₀ : BState := ⟨armB₀, hB_opp, hB_tail, hAB_sep, hAB_init_disj⟩
    have hBstep : ∀ s : BState, ∃ s' : BState,
        (s'.1 = s.1 ∧ ∀ v : V, ∃ i : ℕ, Γ.dist v (rayA i) ≤ s.1.len + 7 * p + 2 * r + 1) ∨
        (s.1.len + 6 * p + r + 1 ≤ s'.1.len ∧
          ∀ i ≤ s.1.len - 5 * p - r, s'.1.a i = s.1.a i) := by
      intro s
      by_cases hcovA : ∀ v : V, ∃ i : ℕ, Γ.dist v (rayA i) ≤ s.1.len + 7 * p + 2 * r + 1
      · exact ⟨s, Or.inl ⟨rfl, hcovA⟩⟩
      · push Not at hcovA
        obtain ⟨v₀, hv₀_far⟩ := hcovA
        have hv₀_c : s.1.len + 7 * p + 2 * r + 1 < Γ.dist v₀ c := by
          simpa [hA0] using hv₀_far 0
        have hd₀_ge : s.1.len + 6 * p + r + 1 ≤ Γ.dist c v₀ := by
          rw [Γ.dist_comm]; omega
        have hv₀_rayA : ∀ i : ℕ, p + r < Γ.dist v₀ (rayA i) := fun i ↦
          (hv₀_far i).trans_le' (by omega)
        have hv₀_armB : ∀ k ≤ s.1.len, p + r < Γ.dist v₀ (s.1.a k) := fun k hk ↦ by
          have hck := s.1.dist_origin k hk
          have htri := hconn.out.dist_triangle (u := v₀) (v := s.1.a k) (w := c)
          rw [Γ.dist_comm (u := s.1.a k)] at htri
          omega
        set M_A := 2 * Γ.dist c v₀ + 4 * p + 1
        set M_B := s.1.len
        have hlenB_s := s.1.len_ge
        set m' := M_B + M_A
        have hm'_eq : m' = M_B + M_A := rfl
        have hMA_eq : M_A = 2 * Γ.dist c v₀ + 4 * p + 1 := rfl
        let z' : ℕ → V := fun i ↦ if i ≤ M_B then s.1.a (M_B - i) else rayA (i - M_B)
        have hz'_step : ∀ i < m', Γ.dist (z' i) (z' (i + 1)) ≤ p := by
          intro i hi
          dsimp only [z']
          by_cases hiB : i + 1 ≤ M_B
          · have hiB' : i ≤ M_B := by omega
            simp only [hiB', hiB, ↓reduceIte]
            have hs := s.1.step_le (M_B - (i + 1)) (by omega)
            rw [show M_B - (i + 1) + 1 = M_B - i by omega, Γ.dist_comm] at hs
            exact hs
          · by_cases heq : i = M_B
            · subst heq
              have h1 : M_B ≤ M_B := le_rfl
              have h2 : ¬ M_B + 1 ≤ M_B := by omega
              simp only [h1, h2, ↓reduceIte, Nat.sub_self, Nat.add_sub_cancel_left,
                s.1.zero_eq, ← hA0]
              exact hAstep 0
            · have h1 : ¬ i ≤ M_B := by omega
              have h2 : ¬ i + 1 ≤ M_B := by omega
              simp only [h1, h2, ↓reduceIte, show i + 1 - M_B = i - M_B + 1 by omega]
              exact hAstep (i - M_B)
        have hz'0_disj : ∀ i, (2 * (r + p) + 1) + 1 ≤ i → i ≤ m' →
            z' i ∉ Γ.metricBall (z' 0) (p + r) := by
          intro i hi1 hi2
          rw [notMem_metricBall_iff_lt_dist]
          dsimp only [z']
          have h0 : 0 ≤ M_B := Nat.zero_le _
          simp only [h0, ↓reduceIte, Nat.sub_zero]
          have hd0 : Γ.dist c (s.1.a M_B) = M_B := s.1.dist_origin _ le_rfl
          split_ifs with hiB
          · have hdi : Γ.dist c (s.1.a (M_B - i)) = M_B - i := s.1.dist_origin _ (by omega)
            have htri := hconn.out.dist_triangle
              (u := c) (v := s.1.a (M_B - i)) (w := s.1.a M_B)
            rw [Γ.dist_comm (u := s.1.a (M_B - i))] at htri
            omega
          · by_cases hi4 : i - M_B < 4 * p
            · have hdi : Γ.dist c (rayA (i - M_B)) = i - M_B := hAdist _
              have htri := hconn.out.dist_triangle
                (u := c) (v := rayA (i - M_B)) (w := s.1.a M_B)
              rw [Γ.dist_comm (u := rayA (i - M_B))] at htri
              omega
            · have hsep := s.2.2.2.1 (i - M_B) M_B (by omega) (by omega) le_rfl
              omega
        have hz'm_disj : ∀ i, i + (2 * (r + p) + 1) ≤ m' →
            z' i ∉ Γ.metricBall (z' m') (p + r) := by
          intro i hi
          rw [notMem_metricBall_iff_lt_dist]
          dsimp only [z']
          have hm' : ¬ m' ≤ M_B := by omega
          simp only [hm', ↓reduceIte, show m' - M_B = M_A by omega]
          have hdm : Γ.dist c (rayA M_A) = M_A := hAdist M_A
          split_ifs with hiB
          · by_cases hi4 : M_B - i < 4 * p
            · have hdi : Γ.dist c (s.1.a (M_B - i)) = M_B - i := s.1.dist_origin _ (by omega)
              have htri := hconn.out.dist_triangle
                (u := c) (v := s.1.a (M_B - i)) (w := rayA M_A)
              rw [Γ.dist_comm (u := s.1.a (M_B - i))] at htri
              omega
            · have hsep := s.2.2.2.1 M_A (M_B - i) (by omega) (by omega) (by omega)
              rw [Γ.dist_comm] at hsep
              omega
          · have hdi : Γ.dist c (rayA (i - M_B)) = i - M_B := hAdist _
            have htri := hconn.out.dist_triangle
              (u := c) (v := rayA (i - M_B)) (w := rayA M_A)
            rw [Γ.dist_comm (u := rayA (i - M_B))] at htri
            omega
        obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image
          (Finset.range (m' + 1)) (fun i ↦ Γ.dist v₀ (z' i)) ⟨0, by simp⟩
        have hjm : j ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem)
        have hv_min : ∀ i ≤ m', Γ.dist v₀ (z' j) ≤ Γ.dist v₀ (z' i) := fun i hi ↦
          hjmin i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))
        have hv_far : p + r < Γ.dist v₀ (z' j) := by
          dsimp only [z']
          split_ifs with hjB
          · exact hv₀_armB (M_B - j) (by omega)
          · exact hv₀_rayA (j - M_B)
        have hj_not_A : ¬ (m' ≤ j + (2 * (r + p) + 1)) := by
          intro hjA
          have hj_gt : ¬ j ≤ M_B := by omega
          have hzj_eq : z' j = rayA (j - M_B) := by
            dsimp only [z']; simp only [hj_gt, ↓reduceIte]
          have hczj : Γ.dist c (z' j) = j - M_B := by rw [hzj_eq, hAdist]
          have hczMB : z' M_B = c := by
            have hM : M_B ≤ M_B := le_rfl
            dsimp only [z']
            simp only [hM, ↓reduceIte, Nat.sub_self]
            exact s.1.zero_eq
          have hv_le_c : Γ.dist v₀ (z' j) ≤ Γ.dist c v₀ := by
            rw [Γ.dist_comm (u := c) (v := v₀), ← hczMB]
            exact hv_min M_B (by omega)
          have htri := hconn.out.dist_triangle (u := c) (v := v₀) (w := z' j)
          omega
        have hjB : j ≤ 2 * (r + p) + 1 := by
          rcases le_or_le_add_of_le hf le_rfl (by omega) (by omega)
            hjm hz'_step hv_min hv_far hz'0_disj hz'm_disj with h1 | h2
          · exact h1
          · exact absurd h2 hj_not_A
        obtain ⟨g₀, hg₀0, hg₀end, hg₀geo⟩ := exists_isGeodesicVertexPath (Γ := Γ) c v₀
        set d₀ := Γ.dist c v₀
        have horientB_s : ((∀ i, r + 1 ≤ i → i ≤ s.1.len → twoSelectorRel Γ f c (s.1.a i)) ∧
              (∀ i₁ i₂, s.1.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ s.1.len →
                twoSelectorRel Γ f (s.1.a i₁) (s.1.a i₂))) ∨
            ((∀ i, r + 1 ≤ i → i ≤ s.1.len → twoSelectorRel Γ f (s.1.a i) c) ∧
              (∀ i₁ i₂, s.1.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ s.1.len →
                twoSelectorRel Γ f (s.1.a i₂) (s.1.a i₁))) :=
          hAorient.elim (fun h ↦ Or.inr ⟨s.2.1.1 h, s.2.2.1.1 h⟩)
            (fun h ↦ Or.inl ⟨s.2.1.2 h, s.2.2.1.2 h⟩)
        have hzjB : z' j = s.1.a (M_B - j) := by
          have h1 : j ≤ M_B := by omega
          dsimp only [z']; simp only [h1, ↓reduceIte]
        have hzwB : z' (M_B - (M_B - 5 * p)) = s.1.a (M_B - 5 * p) := by
          have h1 : M_B - (M_B - 5 * p) ≤ M_B := by omega
          dsimp only [z']; simp only [h1, ↓reduceIte]; congr 1; omega
        obtain ⟨s₀, hs₀d₀, hball₀⟩ := exists_arm_splice hf s.1 le_rfl (by omega) horientB_s
          hg₀0 hg₀geo (idx := M_B - j) (by omega) (by omega)
          (by rw [hg₀end, ← hzjB, ← hzwB]; exact hv_min _ (by omega))
        let arm' := s.1.extend (by omega) (by omega) hd₀_ge hg₀0 hg₀geo hs₀d₀ hball₀
        have hopp' : ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayA i)) →
              ∀ i, r + 1 ≤ i → i ≤ arm'.len → twoSelectorRel Γ f (arm'.a i) c) ∧
            ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayA i) c) →
              ∀ i, r + 1 ≤ i → i ≤ arm'.len → twoSelectorRel Γ f c (arm'.a i)) :=
          ⟨fun hAo ↦ (s.1.extend_inward hf le_rfl (by omega) (s.2.1.1 hAo)
              hd₀_ge hg₀0 hg₀geo hs₀d₀ hball₀).2.1,
           fun hAi ↦ (s.1.extend_outward hf le_rfl (by omega) (s.2.1.2 hAi)
              hd₀_ge hg₀0 hg₀geo hs₀d₀ hball₀).2.1⟩
        have htail' : ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayA i)) →
              ∀ i₁ i₂, arm'.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ arm'.len →
                twoSelectorRel Γ f (arm'.a i₂) (arm'.a i₁)) ∧
            ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayA i) c) →
              ∀ i₁ i₂, arm'.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ arm'.len →
                twoSelectorRel Γ f (arm'.a i₁) (arm'.a i₂)) :=
          ⟨fun hAo ↦ (s.1.extend_inward hf le_rfl (by omega) (s.2.1.1 hAo)
              hd₀_ge hg₀0 hg₀geo hs₀d₀ hball₀).2.2,
           fun hAi ↦ (s.1.extend_outward hf le_rfl (by omega) (s.2.1.2 hAi)
              hd₀_ge hg₀0 hg₀geo hs₀d₀ hball₀).2.2⟩
        have hsep' : ∀ i k : ℕ, 4 * p ≤ i → 4 * p ≤ k → k ≤ arm'.len →
            3 * p < Γ.dist (arm'.a k) (rayA i) := by
          intro i k hi4 hk4 hklen
          by_contra! hle
          set d := Γ.dist (arm'.a k) (rayA i)
          obtain ⟨g, hg0, hgd, hgeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) (arm'.a k) (rayA i)
          have hnot_ball : ∀ t ≤ d, g t ∉ Γ.metricBall c r := by
            intro t ht
            rw [notMem_metricBall_iff_lt_dist]
            have hgt : Γ.dist (arm'.a k) (g t) = t := by
              simpa [hg0] using hgeo.dist_eq (Nat.zero_le t) ht
            have hck : Γ.dist c (arm'.a k) = k := arm'.dist_origin k hklen
            have htri := hconn.out.dist_triangle (u := c) (v := g t) (w := arm'.a k)
            rw [Γ.dist_comm (u := g t)] at htri
            omega
          rcases hAorient with hAo | hAi
          · have h1 := hAo i (by omega)
            have h2 : twoSelectorRel Γ f (g 0) c := by
              rw [hg0]; exact hopp'.1 hAo k (by omega) hklen
            have h3 : twoSelectorRel Γ f (g d) c :=
              twoSelectorRel_walk_left hf le_rfl (fun t ht ↦ (hgeo.2 t ht).le)
                (fun t ht ↦ hnot_ball t (by omega)) h2
            rw [hgd] at h3
            exact twoSelectorRel_asymm h1 h3
          · have h1 := hAi i (by omega)
            have h2 : twoSelectorRel Γ f c (g 0) := by
              rw [hg0]; exact hopp'.2 hAi k (by omega) hklen
            have h3 : twoSelectorRel Γ f c (g d) :=
              twoSelectorRel_walk_right hf le_rfl (fun t ht ↦ (hgeo.2 t ht).le)
                (fun t ht ↦ hnot_ball t (by omega)) h2
            rw [hgd] at h3
            exact twoSelectorRel_asymm h3 h1
        have hdisj' : ∀ i : ℕ, 0 < i → i ≤ arm'.len → rayA i ≠ arm'.a i := by
          intro i hi0 hi
          by_cases hi4 : 4 * p ≤ i
          · have hs := hsep' i i hi4 hi4 hi
            intro heq; rw [heq, Γ.dist_self] at hs; omega
          · have hlen_s := s.1.len_ge
            have hprefix : arm'.a i = s.1.a i :=
              s.1.extend_apply_of_le (by omega) hd₀_ge hg₀0 hg₀geo hs₀d₀ hball₀ (by omega)
            rw [hprefix]; exact s.2.2.2.2 i hi0 (by omega)
        exact ⟨⟨arm', hopp', htail', hsep', hdisj'⟩,
          Or.inr ⟨by dsimp only [arm']; rw [RayArm.extend_len]; exact hd₀_ge, fun i hi ↦
            s.1.extend_apply_of_le (by omega) hd₀_ge hg₀0 hg₀geo hs₀d₀ hball₀ hi⟩⟩
    let seqB : ℕ → BState := Nat.rec sB₀ (fun _ s ↦ (hBstep s).choose)
    have hseqB_spec : ∀ k : ℕ,
        ((seqB (k + 1)).1 = (seqB k).1 ∧
          ∀ v : V, ∃ i : ℕ, Γ.dist v (rayA i) ≤ (seqB k).1.len + 7 * p + 2 * r + 1) ∨
        ((seqB k).1.len + 6 * p + r + 1 ≤ (seqB (k + 1)).1.len ∧
          ∀ i ≤ (seqB k).1.len - 5 * p - r, (seqB (k + 1)).1.a i = (seqB k).1.a i) :=
      fun k ↦ (hBstep (seqB k)).choose_spec
    by_cases hterm : ∃ k : ℕ, (seqB (k + 1)).1 = (seqB k).1 ∧
        ∀ v : V, ∃ i : ℕ, Γ.dist v (rayA i) ≤ (seqB k).1.len + 7 * p + 2 * r + 1
    · rcases hterm with ⟨k, _, hcov⟩
      refine ⟨({
        rayA := rayA
        rayB := fun _ ↦ c
        twoSided := false
        rayA_zero := hA0
        rayA_dist_origin := hAdist
        rayA_step_le := hAstep
        rayB_zero := rfl
        rayB_dist_origin := fun h ↦ Bool.noConfusion h
        rayB_step_le := fun h ↦ Bool.noConfusion h
        coarselyDense_one := fun _ ↦
          isCoarselyDense_of_forall_exists_dist_le (X := Γ.WithGraphDist)
            (V := WithGraphDist.ofVert '' Set.range rayA)
            (Nat.cast_nonneg ((seqB k).1.len + 7 * p + 2 * r + 1)) (fun v ↦ by
              obtain ⟨i, hi⟩ := hcov v.toVert
              refine ⟨.ofVert (rayA i), ⟨rayA i, ⟨i, rfl⟩, rfl⟩, ?_⟩
              rw [dist_withGraphDist, realDist_def]
              exact_mod_cast hi)
        coarselyDense_two := fun h ↦ Bool.noConfusion h
        tails_separated := fun h ↦ Bool.noConfusion h
        rays_disjoint_pos := fun h ↦ Bool.noConfusion h
        geodesic_crosses_ball := fun h ↦ Bool.noConfusion h
      } : RayLimit Γ c p)⟩
    · push Not at hterm
      have hB_grow : ∀ k : ℕ,
          (seqB k).1.len + 6 * p + r + 1 ≤ (seqB (k + 1)).1.len ∧
          ∀ i ≤ (seqB k).1.len - 5 * p - r, (seqB (k + 1)).1.a i = (seqB k).1.a i := by
        intro k
        rcases hseqB_spec k with ⟨heq, hcov⟩ | hgrow
        · obtain ⟨v, hv⟩ := hterm k heq
          obtain ⟨i, hi⟩ := hcov v
          exact absurd hi (not_le_of_gt (hv i))
        · exact hgrow
      have hBlen_ge : ∀ k : ℕ, (seqB 0).1.len + k ≤ (seqB k).1.len := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => have := (hB_grow k).1; omega
      have hBstab : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → ∀ i ≤ (seqB k₁).1.len - 5 * p - r,
          (seqB k₂).1.a i = (seqB k₁).1.a i := by
        intro k₁ k₂ hle
        induction hle with
        | refl => intro i _; rfl
        | @step m _ ih =>
          intro i hi
          have hlen_m := hBlen_ge m
          have hlen_k1 := hBlen_ge k₁
          have hmono : (seqB k₁).1.len ≤ (seqB m).1.len := by
            clear ih hi hlen_m hlen_k1
            induction ‹k₁ ≤ m› with
            | refl => exact le_rfl
            | @step n _ ihn => rw [Nat.succ_eq_add_one]; have := (hB_grow n).1; omega
          rw [(hB_grow m).2 i (by omega), ih i hi]
      let idxB : ℕ → ℕ := fun i ↦ i + 5 * p + r
      have hidxB_ok : ∀ i : ℕ, i ≤ (seqB (idxB i)).1.len - 5 * p - r := fun i ↦ by
        have h1 := hBlen_ge (idxB i)
        have h2 := (seqB 0).1.len_ge
        dsimp only [idxB] at h1 ⊢; omega
      let rayB : ℕ → V := fun i ↦ (seqB (idxB i)).1.a i
      have hrayB_eq : ∀ i k : ℕ, idxB i ≤ k → rayB i = (seqB k).1.a i := fun i k hk ↦
        (hBstab (idxB i) k hk i (hidxB_ok i)).symm
      have hB0 : rayB 0 = c := (seqB (idxB 0)).1.zero_eq
      have hBdist : ∀ i : ℕ, Γ.dist c (rayB i) = i := fun i ↦
        (seqB (idxB i)).1.dist_origin i (by have := hidxB_ok i; omega)
      have hBstep_ray : ∀ i : ℕ, Γ.dist (rayB i) (rayB (i + 1)) ≤ p := fun i ↦ by
        rw [hrayB_eq i (idxB (i + 1)) (by dsimp only [idxB]; omega)]
        exact (seqB (idxB (i + 1))).1.step_le i (by have := hidxB_ok (i + 1); omega)
      have hBsep_ray : ∀ i k : ℕ, 4 * p ≤ i → 4 * p ≤ k → 3 * p < Γ.dist (rayB k) (rayA i) :=
        fun i k hi4 hk4 ↦
          (seqB (idxB k)).2.2.2.1 i k hi4 hk4 (by have := hidxB_ok k; omega)
      have hcross_ray : ∀ i k : ℕ, 0 < i → 0 < k → ∀ (γ : ℕ → V) (d : ℕ),
          γ 0 = rayB k → γ d = rayA i → IsGeodesicVertexPath Γ γ d →
          ∃ s ≤ d, γ s ∈ Γ.metricBall c (3 * p) := by
        intro i k hi0 hk0 γ d hγ0 hγd hγgeo
        by_cases hir : i ≤ r
        · refine ⟨d, le_rfl, ?_⟩
          rw [mem_metricBall_iff_dist_le, hγd, hAdist]; omega
        · by_cases hkr : k ≤ r
          · refine ⟨0, Nat.zero_le d, ?_⟩
            rw [mem_metricBall_iff_dist_le, hγ0, hBdist]; omega
          · by_contra! hno
            have hno_r : ∀ s ≤ d, γ s ∉ Γ.metricBall c r := fun s hs ↦ by
              have hs' := notMem_metricBall_iff_lt_dist.mp (hno s hs)
              rw [notMem_metricBall_iff_lt_dist]; omega
            rcases hAorient with hAo | hAi
            · have h1 := hAo i (by omega)
              have h2 : twoSelectorRel Γ f (γ 0) c := by
                rw [hγ0]
                exact (seqB (idxB k)).2.1.1 hAo k (by omega) (by have := hidxB_ok k; omega)
              have h3 : twoSelectorRel Γ f (γ d) c :=
                twoSelectorRel_walk_left hf le_rfl (fun s hs ↦ (hγgeo.2 s hs).le) hno_r h2
              rw [hγd] at h3
              exact twoSelectorRel_asymm h1 h3
            · have h1 := hAi i (by omega)
              have h2 : twoSelectorRel Γ f c (γ 0) := by
                rw [hγ0]
                exact (seqB (idxB k)).2.1.2 hAi k (by omega) (by have := hidxB_ok k; omega)
              have h3 : twoSelectorRel Γ f c (γ d) :=
                twoSelectorRel_walk_right hf le_rfl (fun s hs ↦ (hγgeo.2 s hs).le) hno_r h2
              rw [hγd] at h3
              exact twoSelectorRel_asymm h3 h1
      refine ⟨{
        rayA := rayA
        rayB := rayB
        twoSided := true
        rayA_zero := hA0
        rayA_dist_origin := hAdist
        rayA_step_le := hAstep
        rayB_zero := hB0
        rayB_dist_origin := fun _ ↦ hBdist
        rayB_step_le := fun _ ↦ hBstep_ray
        coarselyDense_one := fun h ↦ Bool.noConfusion h
        coarselyDense_two := fun _ ↦
          hcoarselyDense_two rayA rayB hA0 hAdist hAstep hB0 hBdist hBstep_ray hcross_ray
        tails_separated := fun _ ↦ hBsep_ray
        rays_disjoint_pos := fun _ i k hi0 hk0 heq ↦ by
          by_cases hik : i = k
          · subst hik
            exact (seqB (idxB i)).2.2.2.2 i hi0 (by have := hidxB_ok i; omega) heq
          · have h1 := hAdist i
            have h2 := hBdist k
            rw [heq] at h1; omega
        geodesic_crosses_ball := fun _ ↦ hcross_ray
      }⟩
  -- Extract at least one infinite ray from `seq` (since `lenA + lenB → ∞`) and invoke `hfinish`.
  by_cases hunbA : ∀ N : ℕ, ∃ k : ℕ, N ≤ (seq k).armA.len
  · let idxA : ℕ → ℕ := fun i ↦ (hunbA (i + 5 * p + r)).choose
    have hidxA_ok : ∀ i : ℕ, i ≤ (seq (idxA i)).armA.len - 5 * p - r := fun i ↦ by
      have h := (hunbA (i + 5 * p + r)).choose_spec
      change i + 5 * p + r ≤ (seq (idxA i)).armA.len at h
      omega
    let rayA : ℕ → V := fun i ↦ (seq (idxA i)).armA.a i
    have hrayA_eq : ∀ i k : ℕ, idxA i ≤ k → rayA i = (seq k).armA.a i := fun i k hk ↦
      (hstabA (idxA i) k hk i (hidxA_ok i)).symm
    have hA0 : rayA 0 = c := (seq (idxA 0)).armA.zero_eq
    have hAdist : ∀ i : ℕ, Γ.dist c (rayA i) = i := fun i ↦
      (seq (idxA i)).armA.dist_origin i (by have := hidxA_ok i; omega)
    have hAstep : ∀ i : ℕ, Γ.dist (rayA i) (rayA (i + 1)) ≤ p := fun i ↦ by
      let k := max (idxA i) (idxA (i + 1))
      rw [hrayA_eq i k (le_max_left _ _), hrayA_eq (i + 1) k (le_max_right _ _)]
      exact (seq k).armA.step_le i
        (by have := hidxA_ok (i + 1); have := hlenA_mono (idxA (i + 1)) k (le_max_right _ _); omega)
    have hAorient : (∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayA i)) ∨
        (∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayA i) c) := by
      rcases (seq 0).opposed with ⟨hA₀, _⟩ | ⟨hA₀, _⟩
      · refine Or.inl (fun i hi1 ↦ ?_)
        have hA_k : ArmOutward Γ f c r p (seq (idxA i)).armA := by
          rw [armOutward_def]
          have h0 : (seq (idxA i)).armA.a 0 = (seq 0).armA.a 0 :=
            hstabA 0 (idxA i) (Nat.zero_le _) 0 (by have := (seq 0).armA.len_ge; omega)
          have hr1 : (seq (idxA i)).armA.a (r + 1) = (seq 0).armA.a (r + 1) :=
            hstabA 0 (idxA i) (Nat.zero_le _) (r + 1) (by have := (seq 0).armA.len_ge; omega)
          rw [h0, hr1]; exact (armOutward_def Γ f c r p (seq 0).armA).mp hA₀
        exact (seq (idxA i)).outwardA hA_k i hi1 (by have := hidxA_ok i; omega)
      · refine Or.inr (fun i hi1 ↦ ?_)
        have hA_k : ArmInward Γ f c r p (seq (idxA i)).armA := by
          rw [armInward_def]
          have h0 : (seq (idxA i)).armA.a 0 = (seq 0).armA.a 0 :=
            hstabA 0 (idxA i) (Nat.zero_le _) 0 (by have := (seq 0).armA.len_ge; omega)
          have hr1 : (seq (idxA i)).armA.a (r + 1) = (seq 0).armA.a (r + 1) :=
            hstabA 0 (idxA i) (Nat.zero_le _) (r + 1) (by have := (seq 0).armA.len_ge; omega)
          rw [h0, hr1]; exact (armInward_def Γ f c r p (seq 0).armA).mp hA₀
        exact (seq (idxA i)).inwardA hA_k i hi1 (by have := hidxA_ok i; omega)
    have hB_opp : ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayA i)) →
          ∀ i, r + 1 ≤ i → i ≤ (seq 0).armB.len → twoSelectorRel Γ f ((seq 0).armB.a i) c) ∧
        ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayA i) c) →
          ∀ i, r + 1 ≤ i → i ≤ (seq 0).armB.len → twoSelectorRel Γ f c ((seq 0).armB.a i)) := by
      rcases (seq 0).opposed with ⟨hA₀, hB₀⟩ | ⟨hA₀, hB₀⟩
      · refine ⟨fun _ ↦ (seq 0).inwardB hB₀, fun hAi ↦ ?_⟩
        exfalso
        have hr1 : rayA (r + 1) = (seq 0).armA.a (r + 1) :=
          hstabA 0 (idxA (r + 1)) (Nat.zero_le _) (r + 1) (by have := (seq 0).armA.len_ge; omega)
        have h1 := hAi (r + 1) le_rfl
        rw [hr1] at h1
        have h0 := (armOutward_def Γ f c r p (seq 0).armA).mp hA₀
        rw [(seq 0).armA.zero_eq] at h0
        exact twoSelectorRel_asymm h0 h1
      · refine ⟨fun hAo ↦ ?_, fun _ ↦ (seq 0).outwardB hB₀⟩
        exfalso
        have hr1 : rayA (r + 1) = (seq 0).armA.a (r + 1) :=
          hstabA 0 (idxA (r + 1)) (Nat.zero_le _) (r + 1) (by have := (seq 0).armA.len_ge; omega)
        have h1 := hAo (r + 1) le_rfl
        rw [hr1] at h1
        have h0 := (armInward_def Γ f c r p (seq 0).armA).mp hA₀
        rw [(seq 0).armA.zero_eq] at h0
        exact twoSelectorRel_asymm h1 h0
    have hB_tail : ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayA i)) →
          ∀ i₁ i₂, (seq 0).armB.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ (seq 0).armB.len →
            twoSelectorRel Γ f ((seq 0).armB.a i₂) ((seq 0).armB.a i₁)) ∧
        ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayA i) c) →
          ∀ i₁ i₂, (seq 0).armB.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ (seq 0).armB.len →
            twoSelectorRel Γ f ((seq 0).armB.a i₁) ((seq 0).armB.a i₂)) := by
      rcases (seq 0).opposed with ⟨hA₀, hB₀⟩ | ⟨hA₀, hB₀⟩
      · refine ⟨fun _ ↦ (seq 0).tailInwardB hB₀, fun hAi ↦ ?_⟩
        exfalso
        have hr1 : rayA (r + 1) = (seq 0).armA.a (r + 1) :=
          hstabA 0 (idxA (r + 1)) (Nat.zero_le _) (r + 1) (by have := (seq 0).armA.len_ge; omega)
        have h1 := hAi (r + 1) le_rfl
        rw [hr1] at h1
        have h0 := (armOutward_def Γ f c r p (seq 0).armA).mp hA₀
        rw [(seq 0).armA.zero_eq] at h0
        exact twoSelectorRel_asymm h0 h1
      · refine ⟨fun hAo ↦ ?_, fun _ ↦ (seq 0).tailOutwardB hB₀⟩
        exfalso
        have hr1 : rayA (r + 1) = (seq 0).armA.a (r + 1) :=
          hstabA 0 (idxA (r + 1)) (Nat.zero_le _) (r + 1) (by have := (seq 0).armA.len_ge; omega)
        have h1 := hAo (r + 1) le_rfl
        rw [hr1] at h1
        have h0 := (armInward_def Γ f c r p (seq 0).armA).mp hA₀
        rw [(seq 0).armA.zero_eq] at h0
        exact twoSelectorRel_asymm h1 h0
    have hAB_sep : ∀ i k : ℕ, 4 * p ≤ i → 4 * p ≤ k → k ≤ (seq 0).armB.len →
        3 * p < Γ.dist ((seq 0).armB.a k) (rayA i) := by
      intro i k hi4 hk4 hklen
      by_contra! hle
      set d := Γ.dist ((seq 0).armB.a k) (rayA i)
      obtain ⟨g, hg0, hgd, hgeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) ((seq 0).armB.a k) (rayA i)
      have hnot_ball : ∀ t ≤ d, g t ∉ Γ.metricBall c r := by
        intro t ht
        rw [notMem_metricBall_iff_lt_dist]
        have hgt : Γ.dist ((seq 0).armB.a k) (g t) = t := by
          simpa [hg0] using hgeo.dist_eq (Nat.zero_le t) ht
        have hck : Γ.dist c ((seq 0).armB.a k) = k := (seq 0).armB.dist_origin k hklen
        have htri := hconn.out.dist_triangle (u := c) (v := g t) (w := (seq 0).armB.a k)
        rw [Γ.dist_comm (u := g t)] at htri
        omega
      rcases hAorient with hAo | hAi
      · have h1 := hAo i (by omega)
        have h2 : twoSelectorRel Γ f (g 0) c := by
          rw [hg0]; exact hB_opp.1 hAo k (by omega) hklen
        have h3 : twoSelectorRel Γ f (g d) c :=
          twoSelectorRel_walk_left hf le_rfl (fun t ht ↦ (hgeo.2 t ht).le)
            (fun t ht ↦ hnot_ball t (by omega)) h2
        rw [hgd] at h3
        exact twoSelectorRel_asymm h1 h3
      · have h1 := hAi i (by omega)
        have h2 : twoSelectorRel Γ f c (g 0) := by
          rw [hg0]; exact hB_opp.2 hAi k (by omega) hklen
        have h3 : twoSelectorRel Γ f c (g d) :=
          twoSelectorRel_walk_right hf le_rfl (fun t ht ↦ (hgeo.2 t ht).le)
            (fun t ht ↦ hnot_ball t (by omega)) h2
        rw [hgd] at h3
        exact twoSelectorRel_asymm h3 h1
    have hAB_init_disj : ∀ i : ℕ, 0 < i → i ≤ (seq 0).armB.len → rayA i ≠ (seq 0).armB.a i := by
      intro i hi0 hi
      by_cases hi4 : 4 * p ≤ i
      · have hs := hAB_sep i i hi4 hi4 hi
        intro heq; rw [heq, Γ.dist_self] at hs; omega
      · have hlenA0 := (seq 0).armA.len_ge
        have hrA : rayA i = (seq 0).armA.a i :=
          hstabA 0 (idxA i) (Nat.zero_le _) i (by omega)
        rw [hrA]
        by_cases hir : i ≤ r
        · exact (seq 0).arms_disjoint_prefix i hi0 hir
        · rcases (seq 0).opposed with ⟨hA₀, hB₀⟩ | ⟨hA₀, hB₀⟩
          · intro heq
            have h1 := (seq 0).outwardA hA₀ i (by omega) (by omega)
            have h2 := (seq 0).inwardB hB₀ i (by omega) hi
            rw [heq] at h1
            exact twoSelectorRel_asymm h1 h2
          · intro heq
            have h1 := (seq 0).inwardA hA₀ i (by omega) (by omega)
            have h2 := (seq 0).outwardB hB₀ i (by omega) hi
            rw [heq] at h1
            exact twoSelectorRel_asymm h2 h1
    refine ⟨c, p, by omega, hfinish rayA hA0 hAdist hAstep hAorient
      (seq 0).armB hB_opp hB_tail hAB_sep hAB_init_disj⟩
  · push Not at hunbA
    obtain ⟨NA, hNA⟩ := hunbA
    have hunbB : ∀ N : ℕ, ∃ k : ℕ, N ≤ (seq k).armB.len := fun N ↦ by
      refine ⟨NA + N, ?_⟩
      have h1 := hNA (NA + N)
      have h2 := hsum_grow (NA + N)
      omega
    let idxB : ℕ → ℕ := fun i ↦ (hunbB (i + 5 * p + r)).choose
    have hidxB_ok : ∀ i : ℕ, i ≤ (seq (idxB i)).armB.len - 5 * p - r := fun i ↦ by
      have h := (hunbB (i + 5 * p + r)).choose_spec
      change i + 5 * p + r ≤ (seq (idxB i)).armB.len at h
      omega
    let rayB : ℕ → V := fun i ↦ (seq (idxB i)).armB.a i
    have hrayB_eq : ∀ i k : ℕ, idxB i ≤ k → rayB i = (seq k).armB.a i := fun i k hk ↦
      (hstabB (idxB i) k hk i (hidxB_ok i)).symm
    have hB0 : rayB 0 = c := (seq (idxB 0)).armB.zero_eq
    have hBdist : ∀ i : ℕ, Γ.dist c (rayB i) = i := fun i ↦
      (seq (idxB i)).armB.dist_origin i (by have := hidxB_ok i; omega)
    have hBstep : ∀ i : ℕ, Γ.dist (rayB i) (rayB (i + 1)) ≤ p := fun i ↦ by
      let k := max (idxB i) (idxB (i + 1))
      rw [hrayB_eq i k (le_max_left _ _), hrayB_eq (i + 1) k (le_max_right _ _)]
      exact (seq k).armB.step_le i
        (by have := hidxB_ok (i + 1); have := hlenB_mono (idxB (i + 1)) k (le_max_right _ _); omega)
    have hBorient : (∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayB i)) ∨
        (∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayB i) c) := by
      rcases (seq 0).opposed with ⟨_, hB₀⟩ | ⟨_, hB₀⟩
      · refine Or.inr (fun i hi1 ↦ ?_)
        have hB_k : ArmInward Γ f c r p (seq (idxB i)).armB := by
          rw [armInward_def]
          have h0 : (seq (idxB i)).armB.a 0 = (seq 0).armB.a 0 :=
            hstabB 0 (idxB i) (Nat.zero_le _) 0 (by have := (seq 0).armB.len_ge; omega)
          have hr1 : (seq (idxB i)).armB.a (r + 1) = (seq 0).armB.a (r + 1) :=
            hstabB 0 (idxB i) (Nat.zero_le _) (r + 1) (by have := (seq 0).armB.len_ge; omega)
          rw [h0, hr1]; exact (armInward_def Γ f c r p (seq 0).armB).mp hB₀
        exact (seq (idxB i)).inwardB hB_k i hi1 (by have := hidxB_ok i; omega)
      · refine Or.inl (fun i hi1 ↦ ?_)
        have hB_k : ArmOutward Γ f c r p (seq (idxB i)).armB := by
          rw [armOutward_def]
          have h0 : (seq (idxB i)).armB.a 0 = (seq 0).armB.a 0 :=
            hstabB 0 (idxB i) (Nat.zero_le _) 0 (by have := (seq 0).armB.len_ge; omega)
          have hr1 : (seq (idxB i)).armB.a (r + 1) = (seq 0).armB.a (r + 1) :=
            hstabB 0 (idxB i) (Nat.zero_le _) (r + 1) (by have := (seq 0).armB.len_ge; omega)
          rw [h0, hr1]; exact (armOutward_def Γ f c r p (seq 0).armB).mp hB₀
        exact (seq (idxB i)).outwardB hB_k i hi1 (by have := hidxB_ok i; omega)
    have hA_opp : ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayB i)) →
          ∀ i, r + 1 ≤ i → i ≤ (seq 0).armA.len → twoSelectorRel Γ f ((seq 0).armA.a i) c) ∧
        ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayB i) c) →
          ∀ i, r + 1 ≤ i → i ≤ (seq 0).armA.len → twoSelectorRel Γ f c ((seq 0).armA.a i)) := by
      rcases (seq 0).opposed with ⟨hA₀, hB₀⟩ | ⟨hA₀, hB₀⟩
      · refine ⟨fun hBo ↦ ?_, fun _ ↦ (seq 0).outwardA hA₀⟩
        exfalso
        have hr1 : rayB (r + 1) = (seq 0).armB.a (r + 1) :=
          hstabB 0 (idxB (r + 1)) (Nat.zero_le _) (r + 1) (by have := (seq 0).armB.len_ge; omega)
        have h1 := hBo (r + 1) le_rfl
        rw [hr1] at h1
        have h0 := (armInward_def Γ f c r p (seq 0).armB).mp hB₀
        rw [(seq 0).armB.zero_eq] at h0
        exact twoSelectorRel_asymm h1 h0
      · refine ⟨fun _ ↦ (seq 0).inwardA hA₀, fun hBi ↦ ?_⟩
        exfalso
        have hr1 : rayB (r + 1) = (seq 0).armB.a (r + 1) :=
          hstabB 0 (idxB (r + 1)) (Nat.zero_le _) (r + 1) (by have := (seq 0).armB.len_ge; omega)
        have h1 := hBi (r + 1) le_rfl
        rw [hr1] at h1
        have h0 := (armOutward_def Γ f c r p (seq 0).armB).mp hB₀
        rw [(seq 0).armB.zero_eq] at h0
        exact twoSelectorRel_asymm h0 h1
    have hA_tail : ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f c (rayB i)) →
          ∀ i₁ i₂, (seq 0).armA.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ (seq 0).armA.len →
            twoSelectorRel Γ f ((seq 0).armA.a i₂) ((seq 0).armA.a i₁)) ∧
        ((∀ i, r + 1 ≤ i → twoSelectorRel Γ f (rayB i) c) →
          ∀ i₁ i₂, (seq 0).armA.unitStart ≤ i₁ → i₁ + r + 1 ≤ i₂ → i₂ ≤ (seq 0).armA.len →
            twoSelectorRel Γ f ((seq 0).armA.a i₁) ((seq 0).armA.a i₂)) := by
      rcases (seq 0).opposed with ⟨hA₀, hB₀⟩ | ⟨hA₀, hB₀⟩
      · refine ⟨fun hBo ↦ ?_, fun _ ↦ (seq 0).tailOutwardA hA₀⟩
        exfalso
        have hr1 : rayB (r + 1) = (seq 0).armB.a (r + 1) :=
          hstabB 0 (idxB (r + 1)) (Nat.zero_le _) (r + 1) (by have := (seq 0).armB.len_ge; omega)
        have h1 := hBo (r + 1) le_rfl
        rw [hr1] at h1
        have h0 := (armInward_def Γ f c r p (seq 0).armB).mp hB₀
        rw [(seq 0).armB.zero_eq] at h0
        exact twoSelectorRel_asymm h1 h0
      · refine ⟨fun _ ↦ (seq 0).tailInwardA hA₀, fun hBi ↦ ?_⟩
        exfalso
        have hr1 : rayB (r + 1) = (seq 0).armB.a (r + 1) :=
          hstabB 0 (idxB (r + 1)) (Nat.zero_le _) (r + 1) (by have := (seq 0).armB.len_ge; omega)
        have h1 := hBi (r + 1) le_rfl
        rw [hr1] at h1
        have h0 := (armOutward_def Γ f c r p (seq 0).armB).mp hB₀
        rw [(seq 0).armB.zero_eq] at h0
        exact twoSelectorRel_asymm h0 h1
    have hBA_sep : ∀ i k : ℕ, 4 * p ≤ i → 4 * p ≤ k → k ≤ (seq 0).armA.len →
        3 * p < Γ.dist ((seq 0).armA.a k) (rayB i) := by
      intro i k hi4 hk4 hklen
      by_contra! hle
      set d := Γ.dist ((seq 0).armA.a k) (rayB i)
      obtain ⟨g, hg0, hgd, hgeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) ((seq 0).armA.a k) (rayB i)
      have hnot_ball : ∀ t ≤ d, g t ∉ Γ.metricBall c r := by
        intro t ht
        rw [notMem_metricBall_iff_lt_dist]
        have hgt : Γ.dist ((seq 0).armA.a k) (g t) = t := by
          simpa [hg0] using hgeo.dist_eq (Nat.zero_le t) ht
        have hck : Γ.dist c ((seq 0).armA.a k) = k := (seq 0).armA.dist_origin k hklen
        have htri := hconn.out.dist_triangle (u := c) (v := g t) (w := (seq 0).armA.a k)
        rw [Γ.dist_comm (u := g t)] at htri
        omega
      rcases hBorient with hBo | hBi
      · have h1 := hBo i (by omega)
        have h2 : twoSelectorRel Γ f (g 0) c := by
          rw [hg0]; exact hA_opp.1 hBo k (by omega) hklen
        have h3 : twoSelectorRel Γ f (g d) c :=
          twoSelectorRel_walk_left hf le_rfl (fun t ht ↦ (hgeo.2 t ht).le)
            (fun t ht ↦ hnot_ball t (by omega)) h2
        rw [hgd] at h3
        exact twoSelectorRel_asymm h1 h3
      · have h1 := hBi i (by omega)
        have h2 : twoSelectorRel Γ f c (g 0) := by
          rw [hg0]; exact hA_opp.2 hBi k (by omega) hklen
        have h3 : twoSelectorRel Γ f c (g d) :=
          twoSelectorRel_walk_right hf le_rfl (fun t ht ↦ (hgeo.2 t ht).le)
            (fun t ht ↦ hnot_ball t (by omega)) h2
        rw [hgd] at h3
        exact twoSelectorRel_asymm h3 h1
    have hBA_init_disj : ∀ i : ℕ, 0 < i → i ≤ (seq 0).armA.len → rayB i ≠ (seq 0).armA.a i := by
      intro i hi0 hi
      by_cases hi4 : 4 * p ≤ i
      · have hs := hBA_sep i i hi4 hi4 hi
        intro heq; rw [heq, Γ.dist_self] at hs; omega
      · have hlenB0 := (seq 0).armB.len_ge
        have hrB : rayB i = (seq 0).armB.a i :=
          hstabB 0 (idxB i) (Nat.zero_le _) i (by omega)
        rw [hrB]
        by_cases hir : i ≤ r
        · exact ((seq 0).arms_disjoint_prefix i hi0 hir).symm
        · rcases (seq 0).opposed with ⟨hA₀, hB₀⟩ | ⟨hA₀, hB₀⟩
          · intro heq
            have h1 := (seq 0).outwardA hA₀ i (by omega) hi
            have h2 := (seq 0).inwardB hB₀ i (by omega) (by omega)
            rw [← heq] at h1
            exact twoSelectorRel_asymm h1 h2
          · intro heq
            have h1 := (seq 0).inwardA hA₀ i (by omega) hi
            have h2 := (seq 0).outwardB hB₀ i (by omega) (by omega)
            rw [← heq] at h1
            exact twoSelectorRel_asymm h2 h1
    refine ⟨c, p, by omega, hfinish rayB hB0 hBdist hBstep hBorient
      (seq 0).armA hA_opp hA_tail hBA_sep hBA_init_disj⟩

end RayLimitConstruction

end Papers.arxiv_2104_10654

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
public import Papers.arxiv_2104_10654.RayLimit

/-!
# Main Theorems: Characterization of Graphs and Geodesic Spaces with Coarse Selectors

Formalizes Case 1 and Case 2 of the ray-asymorphism classification (`main.tex:438-457`),
**Theorem 1** characterizing connected simple graphs admitting a bornologous coarse selector or
a coarse `2`-selector (`main.tex:193-209`), and **Theorem 2** characterizing unbounded geodesic
metric spaces admitting a coarse `2`-selector or a compatible linear order (`main.tex:241-253`,
`main.tex:459-487`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_10654.RayLimit.isCoarselyEquivalent_natLineGraph`: Case 1
  (`twoSided = false`) asymorphism onto `ℕ` and coarse equivalence
  `Γ.WithGraphDist ~ natLineGraph.WithGraphDist`.
- `Papers.arxiv_2104_10654.RayLimit.isCoarselyEquivalent_intLineGraph`: Case 2
  (`twoSided = true`) asymorphism onto `ℤ` and coarse equivalence
  `Γ.WithGraphDist ~ intLineGraph.WithGraphDist`.
- `Papers.arxiv_2104_10654.theorem_one_tfae`,
  `Papers.arxiv_2104_10654.theorem_one_tfae_nat_or_int`: Theorem 1 equivalence
  `(i) ⇔ (ii) ⇔ (iii)` for connected simple graphs.
- `Papers.arxiv_2104_10654.theorem_two_i`,
  `Papers.arxiv_2104_10654.theorem_two_ii`: Theorem 2(i) and Theorem 2(ii) for unbounded
  geodesic metric spaces.

## Source correspondence

- Paper: Igor Protasov, *Coarse selectors of graphs*, `arXiv:2104.10654` (`main.tex`).
- Section 1, Theorem 1 (`main.tex:193-209`) & Section 2 (`main.tex:438-457`):
  `RayLimit.isCoarselyEquivalent_natLineGraph`, `RayLimit.isCoarselyEquivalent_intLineGraph`,
  `theorem_one_tfae`, `theorem_one_tfae_nat_or_int`, `theorem_one_iff_nat_or_int`.
- Section 1, Theorem 2 (`main.tex:241-253`) & Section 3 (`main.tex:459-487`):
  `theorem_two_i`, `theorem_two_ii`.
-/

public section

namespace Papers.arxiv_2104_10654

open Set CoarseSpace SimpleGraph Metric TauCeti
open scoped NNReal ENNReal Papers.arxiv_2104_10654

section RayAsymorphisms

variable {V : Type*} {Γ : SimpleGraph V} [hconn : Fact Γ.Connected] {c : V} {p : ℕ}

private lemma ray_dist_ge_natDist {r : ℕ → V} (hdist : ∀ i : ℕ, Γ.dist c (r i) = i) (i j : ℕ) :
    Nat.dist i j ≤ Γ.dist (r i) (r j) := by
  have h1 := hconn.out.dist_triangle (u := c) (v := r i) (w := r j)
  have h2 := hconn.out.dist_triangle (u := c) (v := r j) (w := r i)
  rw [hdist i, hdist j] at h1 h2
  rw [Γ.dist_comm (u := r j) (v := r i)] at h2
  unfold Nat.dist
  omega

private lemma ray_dist_le_mul_natDist {r : ℕ → V}
    (hstep : ∀ i : ℕ, Γ.dist (r i) (r (i + 1)) ≤ p) (i j : ℕ) :
    Γ.dist (r i) (r j) ≤ p * Nat.dist i j := by
  have hadd : ∀ a d : ℕ, Γ.dist (r a) (r (a + d)) ≤ p * d := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      have htri := hconn.out.dist_triangle (u := r a) (v := r (a + d)) (w := r (a + d + 1))
      have hs := hstep (a + d)
      rw [show a + (d + 1) = a + d + 1 by omega]
      calc
        Γ.dist (r a) (r (a + d + 1)) ≤
            Γ.dist (r a) (r (a + d)) + Γ.dist (r (a + d)) (r (a + d + 1)) := htri
        _ ≤ p * d + p := Nat.add_le_add ih hs
        _ = p * (d + 1) := by ring
  rcases le_total i j with hij | hji
  · have h := hadd i (j - i)
    rw [Nat.add_sub_of_le hij, ← Nat.dist_eq_sub_of_le hij] at h
    exact h
  · have h := hadd j (i - j)
    rw [Nat.add_sub_of_le hji, ← Nat.dist_eq_sub_of_le_right hji, Γ.dist_comm] at h
    exact h

/-- **Case 1** (`main.tex:438-444`): when `rl.twoSided = false`, the map `rayA i ↦ i` is an
asymorphism from the coarsely dense subset `Set.range rayA` onto `natLineGraph`, so
`Γ.WithGraphDist` is coarsely equivalent to `natLineGraph.WithGraphDist` (and to `ℕ`). -/
theorem RayLimit.isCoarselyEquivalent_natLineGraph (rl : RayLimit Γ c p) (hp : 0 < p)
    (h1 : rl.twoSided = false) :
    IsCoarselyEquivalent Γ.WithGraphDist natLineGraph.WithGraphDist := by
  let S : Set Γ.WithGraphDist := WithGraphDist.ofVert '' Set.range rl.rayA
  have hmemS : ∀ i : ℕ, (WithGraphDist.ofVert (rl.rayA i) : Γ.WithGraphDist) ∈ S :=
    fun i ↦ ⟨rl.rayA i, ⟨i, rfl⟩, rfl⟩
  have hS_ex : ∀ x : S, ∃ i : ℕ, (WithGraphDist.ofVert (rl.rayA i) : Γ.WithGraphDist) = x.1 := by
    rintro ⟨x, y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  let idx : S → ℕ := fun x ↦ (hS_ex x).choose
  have hidx_eq : ∀ x : S, (WithGraphDist.ofVert (rl.rayA (idx x)) : Γ.WithGraphDist) = x.1 :=
    fun x ↦ (hS_ex x).choose_spec
  have hinjA : Function.Injective rl.rayA := fun i j hij ↦ by
    have hi := rl.rayA_dist_origin i
    have hj := rl.rayA_dist_origin j
    rw [hij] at hi
    omega
  let e : S ≃ natLineGraph.WithGraphDist := {
    toFun := fun x ↦ .ofVert (idx x)
    invFun := fun n ↦ ⟨.ofVert (rl.rayA n.toVert), hmemS n.toVert⟩
    left_inv := fun x ↦ Subtype.ext (hidx_eq x)
    right_inv := fun n ↦ WithGraphDist.ext (hinjA (congrArg WithGraphDist.toVert
      (hidx_eq ⟨.ofVert (rl.rayA n.toVert), hmemS n.toVert⟩)))
  }
  have hqi : IsQuasiIsometricEmbedding (p : ℝ) 0 e := by
    refine Metric.isQuasiIsometricEmbedding_iff.mpr ⟨by exact_mod_cast hp, le_rfl, fun x y ↦ ?_⟩
    have hx : x.1.toVert = rl.rayA (idx x) := congrArg WithGraphDist.toVert (hidx_eq x).symm
    have hy : y.1.toVert = rl.rayA (idx y) := congrArg WithGraphDist.toVert (hidx_eq y).symm
    have hlo : (Nat.dist (idx x) (idx y) : ℝ) ≤ (Γ.dist (rl.rayA (idx x)) (rl.rayA (idx y)) : ℝ) :=
      by exact_mod_cast ray_dist_ge_natDist rl.rayA_dist_origin (idx x) (idx y)
    have hhi : (Γ.dist (rl.rayA (idx x)) (rl.rayA (idx y)) : ℝ) ≤
        (p : ℝ) * (Nat.dist (idx x) (idx y) : ℝ) := by
      exact_mod_cast ray_dist_le_mul_natDist rl.rayA_step_le (idx x) (idx y)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hd_nonneg : (0 : ℝ) ≤ (Γ.dist (rl.rayA (idx x)) (rl.rayA (idx y)) : ℝ) :=
      Nat.cast_nonneg _
    simp only [e, Equiv.coe_fn_mk, Subtype.dist_eq, dist_withGraphDist, realDist_def,
      natLineGraph_dist, hx, hy, sub_zero, add_zero]
    refine ⟨?_, hlo.trans (by nlinarith)⟩
    have hmul := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hp_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul] at hmul
  have hasym : @IsAsymorphism S natLineGraph.WithGraphDist
      (@Subtype.instCoarseSpace Γ.WithGraphDist instCoarseSpaceWithGraphDist _)
      instCoarseSpaceWithGraphDist e := by
    change @IsAsymorphism S natLineGraph.WithGraphDist
      (CoarseSpace.comap (Subtype.val : S → Γ.WithGraphDist) (ofPseudoMetricSpace Γ.WithGraphDist))
      (ofPseudoMetricSpace natLineGraph.WithGraphDist) e
    rw [CoarseSpace.comap_subtype_ofPseudoMetricSpace_eq]
    exact isAsymorphism_ofPseudoMetricSpace_of_isQuasiIsometricEmbedding hqi
  have hce_sub : IsCoarselyEquivalent S Γ.WithGraphDist :=
    (isCoarseEquiv_subtypeVal_iff_isCoarselyDense.mpr
      (rl.coarselyDense_one h1)).isCoarselyEquivalent
  exact hce_sub.symm.trans hasym.isCoarseEquiv.isCoarselyEquivalent

/-- **Case 2** (`main.tex:448-457`): when `rl.twoSided = true`, the map `c ↦ 0, rayA i ↦ i,
rayB i ↦ -i` is an asymorphism from the coarsely dense subset `Set.range rayA ∪ Set.range rayB`
onto `intLineGraph`, so `Γ.WithGraphDist` is coarsely equivalent to `intLineGraph.WithGraphDist`
(and to `ℤ`). -/
theorem RayLimit.isCoarselyEquivalent_intLineGraph (rl : RayLimit Γ c p) (hp : 0 < p)
    (h2 : rl.twoSided = true) :
    IsCoarselyEquivalent Γ.WithGraphDist intLineGraph.WithGraphDist := by
  let emb : ℤ → V := fun z ↦ if 0 ≤ z then rl.rayA z.natAbs else rl.rayB (-z).natAbs
  have hemb_zero : emb 0 = c := by simp [emb, rl.rayA_zero]
  have hemb_pos : ∀ i : ℕ, emb (i : ℤ) = rl.rayA i := fun i ↦ by
    have hi : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
    simp [emb, hi]
  have hemb_neg : ∀ k : ℕ, emb (-(k : ℤ)) = rl.rayB k := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simp [emb, rl.rayA_zero, rl.rayB_zero]
    · have hk : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
      dsimp only [emb]
      simp only [hk, ↓reduceIte, neg_neg, Int.natAbs_natCast]
  have hrange : WithGraphDist.ofVert '' (Set.range rl.rayA ∪ Set.range rl.rayB) =
      Set.range (fun z : ℤ ↦ (WithGraphDist.ofVert (emb z) : Γ.WithGraphDist)) := by
    ext x
    simp only [Set.mem_image, Set.mem_union, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩ | ⟨k, rfl⟩, rfl⟩
      · exact ⟨(i : ℤ), by rw [hemb_pos]⟩
      · exact ⟨-(k : ℤ), by rw [hemb_neg]⟩
    · rintro ⟨z, rfl⟩
      dsimp only [emb]
      split_ifs
      · exact ⟨rl.rayA z.natAbs, Or.inl ⟨z.natAbs, rfl⟩, rfl⟩
      · exact ⟨rl.rayB (-z).natAbs, Or.inr ⟨(-z).natAbs, rfl⟩, rfl⟩
  have hinj_emb : Function.Injective emb := by
    intro z₁ z₂ heq
    dsimp only [emb] at heq
    split_ifs at heq with hz₁ hz₂ hz₂
    · have hd1 := rl.rayA_dist_origin z₁.natAbs
      have hd2 := rl.rayA_dist_origin z₂.natAbs
      rw [heq] at hd1; omega
    · exfalso
      have hk0 : 0 < (-z₂).natAbs := by omega
      by_cases hz1 : z₁.natAbs = 0
      · have hd := rl.rayB_dist_origin h2 (-z₂).natAbs
        rw [← heq, hz1, rl.rayA_zero, Γ.dist_self] at hd
        omega
      · exact rl.rays_disjoint_pos h2 z₁.natAbs (-z₂).natAbs (by omega) hk0 heq
    · exfalso
      have hk0 : 0 < (-z₁).natAbs := by omega
      by_cases hz2 : z₂.natAbs = 0
      · have hd := rl.rayB_dist_origin h2 (-z₁).natAbs
        rw [heq, hz2, rl.rayA_zero, Γ.dist_self] at hd
        omega
      · exact rl.rays_disjoint_pos h2 z₂.natAbs (-z₁).natAbs (by omega) hk0 heq.symm
    · have hd1 := rl.rayB_dist_origin h2 (-z₁).natAbs
      have hd2 := rl.rayB_dist_origin h2 (-z₂).natAbs
      rw [heq] at hd1; omega
  have hemb_step : ∀ z : ℤ, Γ.dist (emb z) (emb (z + 1)) ≤ p := by
    intro z
    by_cases hz0 : 0 ≤ z
    · have hz1 : 0 ≤ z + 1 := by omega
      have hna : (z + 1).natAbs = z.natAbs + 1 := by omega
      dsimp only [emb]
      simp only [hz0, hz1, hna, ↓reduceIte]
      exact rl.rayA_step_le z.natAbs
    · by_cases hzm1 : z = -1
      · subst hzm1
        have h1 : ¬ (0 : ℤ) ≤ -1 := by omega
        have h2' : (0 : ℤ) ≤ -1 + 1 := by omega
        dsimp only [emb]
        simp only [h1, h2', ↓reduceIte]
        have hna1 : (-(-1 : ℤ)).natAbs = 1 := by decide
        have hna0 : ((-1 : ℤ) + 1).natAbs = 0 := by decide
        have h0 : rl.rayA 0 = rl.rayB 0 := rl.rayA_zero.trans rl.rayB_zero.symm
        rw [hna1, hna0, h0, Γ.dist_comm]
        exact rl.rayB_step_le h2 0
      · have hz1 : ¬ (0 : ℤ) ≤ z + 1 := by omega
        have hna : (-z).natAbs = (-(z + 1)).natAbs + 1 := by omega
        dsimp only [emb]
        simp only [hz0, hz1, hna, ↓reduceIte, Γ.dist_comm]
        exact rl.rayB_step_le h2 (-(z + 1)).natAbs
  have hemb_hi : ∀ z₁ z₂ : ℤ, Γ.dist (emb z₁) (emb z₂) ≤ p * (z₁ - z₂).natAbs := by
    have hadd : ∀ (a : ℤ) (d : ℕ), Γ.dist (emb a) (emb (a + (d : ℤ))) ≤ p * d := by
      intro a d
      induction d with
      | zero => simp
      | succ d ih =>
        have htri := hconn.out.dist_triangle
          (u := emb a) (v := emb (a + (d : ℤ))) (w := emb (a + (d : ℤ) + 1))
        have hs := hemb_step (a + (d : ℤ))
        rw [show a + ((d + 1 : ℕ) : ℤ) = a + (d : ℤ) + 1 by push_cast; ring]
        calc
          Γ.dist (emb a) (emb (a + (d : ℤ) + 1)) ≤
              Γ.dist (emb a) (emb (a + (d : ℤ))) +
                Γ.dist (emb (a + (d : ℤ))) (emb (a + (d : ℤ) + 1)) := htri
          _ ≤ p * d + p := Nat.add_le_add ih hs
          _ = p * (d + 1) := by ring
    intro z₁ z₂
    rcases le_total z₁ z₂ with h12 | h21
    · have h := hadd z₁ (z₂ - z₁).natAbs
      have heq : z₁ + ((z₂ - z₁).natAbs : ℤ) = z₂ := by omega
      have hna : (z₂ - z₁).natAbs = (z₁ - z₂).natAbs := by omega
      rw [heq, hna] at h
      exact h
    · have h := hadd z₂ (z₁ - z₂).natAbs
      have heq : z₂ + ((z₁ - z₂).natAbs : ℤ) = z₁ := by omega
      rw [heq, Γ.dist_comm] at h
      exact h
  have hemb_lo_cross :
      ∀ i k : ℕ, 0 < i → 0 < k → i + k ≤ Γ.dist (rl.rayB k) (rl.rayA i) + 6 * p := by
    intro i k hi0 hk0
    set d := Γ.dist (rl.rayB k) (rl.rayA i)
    obtain ⟨γ, hγ0, hγd, hγgeo⟩ := exists_isGeodesicVertexPath (Γ := Γ) (rl.rayB k) (rl.rayA i)
    obtain ⟨s, hsd, hball⟩ := rl.geodesic_crosses_ball h2 i k hi0 hk0 γ d hγ0 hγd hγgeo
    have hcs : Γ.dist c (γ s) ≤ 3 * p := mem_metricBall_iff_dist_le.mp hball
    have hsb : Γ.dist (γ s) (rl.rayB k) = s := by
      have hd := hγgeo.dist_eq (Nat.zero_le s) hsd
      rw [hγ0, Γ.dist_comm] at hd
      exact hd
    have hsa : Γ.dist (γ s) (rl.rayA i) = d - s := by
      have hd := hγgeo.dist_eq hsd le_rfl
      rw [hγd] at hd
      exact hd
    have htb := hconn.out.dist_triangle (u := c) (v := γ s) (w := rl.rayB k)
    have hta := hconn.out.dist_triangle (u := c) (v := γ s) (w := rl.rayA i)
    rw [rl.rayB_dist_origin h2 k, hsb] at htb
    rw [rl.rayA_dist_origin i, hsa] at hta
    omega
  have hemb_lo : ∀ z₁ z₂ : ℤ, (z₁ - z₂).natAbs ≤ Γ.dist (emb z₁) (emb z₂) + 6 * p := by
    intro z₁ z₂
    dsimp only [emb]
    split_ifs with hz₁ hz₂ hz₂
    · have h := ray_dist_ge_natDist rl.rayA_dist_origin z₁.natAbs z₂.natAbs
      unfold Nat.dist at h; omega
    · by_cases hz1 : z₁.natAbs = 0
      · have hd := rl.rayB_dist_origin h2 (-z₂).natAbs
        rw [hz1, rl.rayA_zero]
        omega
      · have h := hemb_lo_cross z₁.natAbs (-z₂).natAbs (by omega) (by omega)
        rw [Γ.dist_comm] at h
        omega
    · by_cases hz2 : z₂.natAbs = 0
      · have hd := rl.rayB_dist_origin h2 (-z₁).natAbs
        rw [hz2, rl.rayA_zero, Γ.dist_comm]
        omega
      · have h := hemb_lo_cross z₂.natAbs (-z₁).natAbs (by omega) (by omega)
        omega
    · have h := ray_dist_ge_natDist (rl.rayB_dist_origin h2) (-z₁).natAbs (-z₂).natAbs
      unfold Nat.dist at h; omega
  let S : Set Γ.WithGraphDist :=
    Set.range (fun z : ℤ ↦ (WithGraphDist.ofVert (emb z) : Γ.WithGraphDist))
  let idx : S → ℤ := fun x ↦ x.2.choose
  have hidx_eq : ∀ x : S, (WithGraphDist.ofVert (emb (idx x)) : Γ.WithGraphDist) = x.1 :=
    fun x ↦ x.2.choose_spec
  let e : S ≃ intLineGraph.WithGraphDist := {
    toFun := fun x ↦ .ofVert (idx x)
    invFun := fun z ↦ ⟨.ofVert (emb z.toVert), ⟨z.toVert, rfl⟩⟩
    left_inv := fun x ↦ Subtype.ext (hidx_eq x)
    right_inv := fun z ↦ WithGraphDist.ext (hinj_emb (congrArg WithGraphDist.toVert
      (hidx_eq ⟨.ofVert (emb z.toVert), ⟨z.toVert, rfl⟩⟩)))
  }
  have hqi : IsQuasiIsometricEmbedding (p : ℝ) ((6 * p : ℕ) : ℝ) e := by
    refine Metric.isQuasiIsometricEmbedding_iff.mpr
      ⟨by exact_mod_cast hp, Nat.cast_nonneg _, fun x y ↦ ?_⟩
    have hx : x.1.toVert = emb (idx x) := congrArg WithGraphDist.toVert (hidx_eq x).symm
    have hy : y.1.toVert = emb (idx y) := congrArg WithGraphDist.toVert (hidx_eq y).symm
    have hlo : ((idx x - idx y).natAbs : ℝ) ≤
        (Γ.dist (emb (idx x)) (emb (idx y)) : ℝ) + ((6 * p : ℕ) : ℝ) := by
      exact_mod_cast hemb_lo (idx x) (idx y)
    have hhi : (Γ.dist (emb (idx x)) (emb (idx y)) : ℝ) ≤
        (p : ℝ) * ((idx x - idx y).natAbs : ℝ) := by
      exact_mod_cast hemb_hi (idx x) (idx y)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hd_nonneg : (0 : ℝ) ≤ (Γ.dist (emb (idx x)) (emb (idx y)) : ℝ) := Nat.cast_nonneg _
    have h6p_nonneg : (0 : ℝ) ≤ ((6 * p : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [e, Equiv.coe_fn_mk, Subtype.dist_eq, dist_withGraphDist, realDist_def,
      intLineGraph_dist, hx, hy]
    refine ⟨?_, by nlinarith⟩
    have hmul := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hp_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul] at hmul
    linarith
  have hasym : @IsAsymorphism S intLineGraph.WithGraphDist
      (@Subtype.instCoarseSpace Γ.WithGraphDist instCoarseSpaceWithGraphDist _)
      instCoarseSpaceWithGraphDist e := by
    change @IsAsymorphism S intLineGraph.WithGraphDist
      (CoarseSpace.comap (Subtype.val : S → Γ.WithGraphDist) (ofPseudoMetricSpace Γ.WithGraphDist))
      (ofPseudoMetricSpace intLineGraph.WithGraphDist) e
    rw [CoarseSpace.comap_subtype_ofPseudoMetricSpace_eq]
    exact isAsymorphism_ofPseudoMetricSpace_of_isQuasiIsometricEmbedding hqi
  have hS_dense : IsCoarselyDense S := by
    have hd := rl.coarselyDense_two h2
    rwa [hrange] at hd
  have hce_sub : IsCoarselyEquivalent S Γ.WithGraphDist :=
    (isCoarseEquiv_subtypeVal_iff_isCoarselyDense.mpr hS_dense).isCoarselyEquivalent
  exact hce_sub.symm.trans hasym.isCoarseEquiv.isCoarselyEquivalent

end RayAsymorphisms

section TheoremOne

variable {V : Type*} {Γ : SimpleGraph V} [Fact Γ.Connected]

/-- **Theorem 1 `(ii) ⇒ (iii)`** (`main.tex:202-209`, `main.tex:268-457`): any connected simple
graph admitting a coarse `2`-selector is either bounded or coarsely equivalent to `natLineGraph`
or `intLineGraph`. -/
theorem bounded_or_coarselyEquivalent_of_hasTwoSelector (h : HasTwoSelector Γ.WithGraphDist) :
    BoundedSpace Γ.WithGraphDist ∨
      IsCoarselyEquivalent Γ.WithGraphDist natLineGraph.WithGraphDist ∨
      IsCoarselyEquivalent Γ.WithGraphDist intLineGraph.WithGraphDist := by
  by_cases hbd : BoundedSpace Γ.WithGraphDist
  · exact Or.inl hbd
  · rcases h with ⟨f, hf⟩
    obtain ⟨c, p, hp, ⟨rl⟩⟩ := exists_rayLimit hbd hf
    cases hts : rl.twoSided
    · exact Or.inr (Or.inl (rl.isCoarselyEquivalent_natLineGraph hp hts))
    · exact Or.inr (Or.inr (rl.isCoarselyEquivalent_intLineGraph hp hts))

/-- **Theorem 1** (`main.tex:193-209`): for a connected simple graph `Γ`, admitting a bornologous
coarse selector, admitting a coarse `2`-selector, and being bounded or coarsely equivalent to
`natLineGraph` or `intLineGraph` are equivalent. -/
theorem theorem_one_tfae :
    List.TFAE [
      HasBornologousSelector Γ.WithGraphDist,
      HasTwoSelector Γ.WithGraphDist,
      BoundedSpace Γ.WithGraphDist ∨
        IsCoarselyEquivalent Γ.WithGraphDist natLineGraph.WithGraphDist ∨
        IsCoarselyEquivalent Γ.WithGraphDist intLineGraph.WithGraphDist
    ] := by
  tfae_have 1 → 2 := hasTwoSelector_of_hasBornologousSelector
  tfae_have 2 → 3 := bounded_or_coarselyEquivalent_of_hasTwoSelector
  tfae_have 3 → 1 := hasBornologousSelector_of_bounded_or_coarselyEquivalent
  tfae_finish

/-- **Theorem 1** (`main.tex:193-209`) stated on the metric coarse spaces
`(ℕ, ofPseudoMetricSpace ℕ)` and `(ℤ, ofPseudoMetricSpace ℤ)` with `IsBounded Set.univ`. -/
theorem theorem_one_tfae_nat_or_int :
    List.TFAE [
      HasBornologousSelector Γ.WithGraphDist,
      HasTwoSelector Γ.WithGraphDist,
      IsBounded (Set.univ : Set Γ.WithGraphDist) ∨
        @IsCoarselyEquivalent Γ.WithGraphDist ℕ
          instCoarseSpaceWithGraphDist (ofPseudoMetricSpace ℕ) ∨
        @IsCoarselyEquivalent Γ.WithGraphDist ℤ
          instCoarseSpaceWithGraphDist (ofPseudoMetricSpace ℤ)
    ] := by
  tfae_have 1 → 2 := hasTwoSelector_of_hasBornologousSelector
  tfae_have 2 → 3 := fun h2 ↦ by
    rcases bounded_or_coarselyEquivalent_of_hasTwoSelector h2 with hbd | hN | hZ
    · exact Or.inl (isBounded_univ_withGraphDist_iff.mpr hbd)
    · let _ : CoarseSpace ℕ := ofPseudoMetricSpace ℕ
      exact Or.inr (Or.inl (hN.trans isCoarselyEquivalent_natLineGraph_nat))
    · let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
      exact Or.inr (Or.inr (hZ.trans isCoarselyEquivalent_intLineGraph_int))
  tfae_have 3 → 1 := hasBornologousSelector_of_isBounded_or_coarselyEquivalent_nat_or_int
  tfae_finish

/-- Equivalence between `HasBornologousSelector` and `HasTwoSelector` on connected simple graphs
(Theorem 1 `(i) ⇔ (ii)`). -/
theorem hasBornologousSelector_iff_hasTwoSelector :
    HasBornologousSelector Γ.WithGraphDist ↔ HasTwoSelector Γ.WithGraphDist :=
  theorem_one_tfae.out 1 2

/-- Equivalence between `HasBornologousSelector` and the structural classification (Theorem 1
`(i) ⇔ (iii)`). -/
theorem theorem_one_iff_nat_or_int :
    HasBornologousSelector Γ.WithGraphDist ↔
      IsBounded (Set.univ : Set Γ.WithGraphDist) ∨
        @IsCoarselyEquivalent Γ.WithGraphDist ℕ
          instCoarseSpaceWithGraphDist (ofPseudoMetricSpace ℕ) ∨
        @IsCoarselyEquivalent Γ.WithGraphDist ℤ
          instCoarseSpaceWithGraphDist (ofPseudoMetricSpace ℤ) :=
  theorem_one_tfae_nat_or_int.out 1 3

end TheoremOne

section TheoremTwo

variable {X : Type*} [MetricSpace X] [IsGeodesicSpace X]

/-- **Theorem 2(i)** (`main.tex:246-247`, `main.tex:469-480`): an unbounded geodesic metric space
`X` admits a coarse `2`-selector if and only if `X` is coarsely equivalent to `ℕ` or `ℤ`. -/
theorem theorem_two_i (hunb : ¬ BoundedSpace X) :
    @HasTwoSelector X (ofPseudoMetricSpace X) ↔
      @IsCoarselyEquivalent X ℕ (ofPseudoMetricSpace X) (ofPseudoMetricSpace ℕ) ∨
      @IsCoarselyEquivalent X ℤ (ofPseudoMetricSpace X) (ofPseudoMetricSpace ℤ) := by
  let _ : CoarseSpace X := ofPseudoMetricSpace X
  let _ : CoarseSpace ℕ := ofPseudoMetricSpace ℕ
  let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
  constructor
  · intro h2
    have _ : Nonempty X := nonempty_of_not_boundedSpace hunb
    obtain ⟨V, Γ, hconn, hce⟩ := exists_connected_simpleGraph_isCoarselyEquivalent (X := X)
    have h2Γ : HasTwoSelector Γ.WithGraphDist :=
      (hasTwoSelector_iff_of_isCoarselyEquivalent hce).mp h2
    have hunb_univ : ¬ IsBounded (Set.univ : Set X) :=
      hunb ∘ isBounded_univ_ofPseudoMetricSpace_iff.mp
    have hunbΓ : ¬ BoundedSpace Γ.WithGraphDist := fun hbdΓ ↦
      hunb_univ (hce.isBounded_univ_iff.mpr (isBounded_univ_withGraphDist_iff.mpr hbdΓ))
    rcases bounded_or_coarselyEquivalent_of_hasTwoSelector h2Γ with hbdΓ | hN | hZ
    · exact absurd hbdΓ hunbΓ
    · exact Or.inl (hce.trans (hN.trans isCoarselyEquivalent_natLineGraph_nat))
    · exact Or.inr (hce.trans (hZ.trans isCoarselyEquivalent_intLineGraph_int))
  · rintro (hN | hZ)
    · exact (hasTwoSelector_iff_of_isCoarselyEquivalent hN).mpr
        hasBornologousSelector_ofPseudoMetricSpace_nat.hasTwoSelector
    · exact (hasTwoSelector_iff_of_isCoarselyEquivalent hZ).mpr
        hasBornologousSelector_ofPseudoMetricSpace_int.hasTwoSelector

/-- **Theorem 2(ii)** (`main.tex:251-252`, `main.tex:483-486`): if an unbounded geodesic metric
space `X` admits a linear order compatible with its coarse structure, then `X` is coarsely
equivalent to `ℕ` or `ℤ`. -/
theorem theorem_two_ii (hunb : ¬ BoundedSpace X)
    (hord : @AdmitsCompatibleLinearOrder X (ofPseudoMetricSpace X)) :
    @IsCoarselyEquivalent X ℕ (ofPseudoMetricSpace X) (ofPseudoMetricSpace ℕ) ∨
    @IsCoarselyEquivalent X ℤ (ofPseudoMetricSpace X) (ofPseudoMetricSpace ℤ) :=
  let _ : CoarseSpace X := ofPseudoMetricSpace X
  (theorem_two_i hunb).mp hord.hasTwoSelector

/-- Corollary of Theorem 2(ii) (`main.tex:233-235`, `251-252`): an unbounded geodesic metric space
whose coarse structure is an interval coarse structure with respect to some linear order is
coarsely equivalent to `ℕ` or `ℤ`. -/
theorem theorem_two_ii_of_intervalCoarseSpace (hunb : ¬ BoundedSpace X)
    {l : LinearOrder X} (hint : @IsIntervalCoarseSpace X (ofPseudoMetricSpace X) l) :
    @IsCoarselyEquivalent X ℕ (ofPseudoMetricSpace X) (ofPseudoMetricSpace ℕ) ∨
    @IsCoarselyEquivalent X ℤ (ofPseudoMetricSpace X) (ofPseudoMetricSpace ℤ) :=
  theorem_two_ii hunb
    (@IsIntervalCoarseSpace.admitsCompatibleLinearOrder X (ofPseudoMetricSpace X) l hint)

end TheoremTwo

end Papers.arxiv_2104_10654

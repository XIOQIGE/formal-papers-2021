module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miltiadis Karamanlis, "Simplices and
   Regular Polygonal Tori in Euclidean Ramsey Theory", arXiv:2105.07689 (v3),
   https://arxiv.org/abs/2105.07689 (DOI: https://doi.org/10.37236/10944). Original paper
   copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07689.AlmostRegular
public import Papers.arxiv_2105_07689.Schoenberg
public import Papers.arxiv_2105_07689.ToriDense

/-!
# Simplices Embed into Regular Polygonal Tori

Main assembly of Miltiadis Karamanlis's theorem that every simplex embeds isometrically into a
regular polygonal torus, together with the regular-expansion embedding proposition and a concrete
3-4-5 scalene triangle witness.

## Main declarations

* `Papers.arxiv_2105_07689.IsRegularExpansion.embedsInto_mRegularPolygonalTorus`: every regular
  expansion of a finite subset `X ⊆ EuclideanSpace ℝ (Fin k)` embeds isometrically into an
  `m`-regular polygonal torus.
* `Papers.arxiv_2105_07689.IsSimplexSet.embedsInto_mRegularPolygonalTorus`: every simplex set in a
  real inner product space embeds isometrically into an `m`-regular polygonal torus.
* `Papers.arxiv_2105_07689.IsSimplexSet.embedsInto_regularPolygonalTorus`: every simplex set in a
  real inner product space embeds isometrically into a regular polygonal torus.
* `Papers.arxiv_2105_07689.simplex_embedsInto_regularPolygonalTorus`: the vertex set of every
  `Affine.Simplex ℝ P d` in a real inner product torsor embeds isometrically into a regular
  polygonal torus.
* `Papers.arxiv_2105_07689.triangle345Set`, `Papers.arxiv_2105_07689.triangle345Set_def`,
  `Papers.arxiv_2105_07689.isSimplexSet_triangle345Set`,
  `Papers.arxiv_2105_07689.not_isRegularSimplexSet_triangle345Set`,
  `Papers.arxiv_2105_07689.triangle345Set_joint_main_witness`: concrete 3-4-5 scalene triangle
  witness demonstrating joint non-vacuity of the main theorems.

## Source correspondence

* `arXiv:2105.07689`
  `Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex`:
  - Section 3.3, Proposition (``, lines 238–240):
    `Papers.arxiv_2105_07689.IsRegularExpansion.embedsInto_mRegularPolygonalTorus`.
  - Section 1, Theorem (``, lines 97–99):
    `Papers.arxiv_2105_07689.IsSimplexSet.embedsInto_mRegularPolygonalTorus`,
    `Papers.arxiv_2105_07689.IsSimplexSet.embedsInto_regularPolygonalTorus`,
    `Papers.arxiv_2105_07689.simplex_embedsInto_regularPolygonalTorus`.

## Formalization notes

None.
-/

public section

open scoped Real

namespace Papers.arxiv_2105_07689

/-! ### Section 1: Regular Expansions Embed into Polygonal Tori (`prop:Plus_Epsilon_Into_Torus`) -/

section PlusEpsilonIntoTorus

private noncomputable def expansionDefectMatrix
    {k n m : ℕ} {r : ℝ} {X : Set (EuclideanSpace ℝ (Fin k))}
    (eX : Fin n ≃ X) (f : X → modelMRRegularTorus k m r) (α : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0 else
      Real.sqrt
        (dist (eX i : EuclideanSpace ℝ (Fin k)) (eX j : EuclideanSpace ℝ (Fin k)) ^ 2 -
          dist (f (eX i) : EuclideanSpace ℝ (Fin (2 * k)))
            (f (eX j) : EuclideanSpace ℝ (Fin (2 * k))) ^ 2 + α ^ 2)

private lemma expansionDefectMatrix_sq_bounds
    {k n m : ℕ} (hn : 2 ≤ n) {r α : ℝ} (hα : 0 < α)
    {X : Set (EuclideanSpace ℝ (Fin k))} (eX : Fin n ≃ X)
    {f : X → modelMRRegularTorus k m r}
    (hf : IsDeltaEmbedding (α ^ 2 / (n : ℝ) ^ 2) f)
    {i j : Fin n} (hij : i ≠ j) :
    let δ : ℝ := α ^ 2 / (n : ℝ) ^ 2
    0 < α ^ 2 - δ ∧
      0 < expansionDefectMatrix eX f α i j ∧
      α ^ 2 - δ < expansionDefectMatrix eX f α i j ^ 2 ∧
      expansionDefectMatrix eX f α i j ^ 2 < α ^ 2 + δ ∧
      expansionDefectMatrix eX f α i j ^ 2 =
        dist (eX i : EuclideanSpace ℝ (Fin k)) (eX j : EuclideanSpace ℝ (Fin k)) ^ 2 -
          dist (f (eX i) : EuclideanSpace ℝ (Fin (2 * k)))
            (f (eX j) : EuclideanSpace ℝ (Fin (2 * k))) ^ 2 + α ^ 2 := by
  intro δ
  have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hα_pos : 0 < α ^ 2 := sq_pos_of_pos hα
  have hδ_lt : δ < α ^ 2 := by
    have hdiv : α ^ 2 / (n : ℝ) ^ 2 ≤ α ^ 2 / 4 :=
      div_le_div_of_nonneg_left hα_pos.le (by norm_num) h4
    linarith
  have hdiff := ((isDeltaEmbedding_iff f).mp hf).2 (eX i) (eX j)
  rw [abs_sub_comm] at hdiff
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hdiff
  set arg : ℝ :=
    dist (eX i : EuclideanSpace ℝ (Fin k)) (eX j : EuclideanSpace ℝ (Fin k)) ^ 2 -
      dist (f (eX i) : EuclideanSpace ℝ (Fin (2 * k)))
        (f (eX j) : EuclideanSpace ℝ (Fin (2 * k))) ^ 2 + α ^ 2
  have harg_pos : 0 < arg := by linarith
  have hpos : 0 < expansionDefectMatrix eX f α i j := by
    simp only [expansionDefectMatrix, Matrix.of_apply, hij, ↓reduceIte]
    exact Real.sqrt_pos.mpr harg_pos
  have harg_sq : expansionDefectMatrix eX f α i j ^ 2 = arg := by
    simp only [expansionDefectMatrix, Matrix.of_apply, hij, ↓reduceIte]
    exact Real.sq_sqrt harg_pos.le
  refine ⟨by linarith, hpos, by linarith, by linarith, harg_sq⟩

private lemma isAlmostRegular_expansionDefectMatrix
    {k n m : ℕ} (hn : 2 ≤ n) {r α : ℝ} (hα : 0 < α)
    {X : Set (EuclideanSpace ℝ (Fin k))} (eX : Fin n ≃ X)
    {f : X → modelMRRegularTorus k m r}
    (hf : IsDeltaEmbedding (α ^ 2 / (n : ℝ) ^ 2) f) :
    IsAlmostRegularMatrix (expansionDefectMatrix eX f α) := by
  let A := expansionDefectMatrix eX f α
  let δ : ℝ := α ^ 2 / (n : ℝ) ^ 2
  have hsymm : A.IsSymm := by
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    simp only [A, expansionDefectMatrix, Matrix.of_apply]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      simp [hji, hij, dist_comm]
  have hdiag : ∀ i : Fin n, A i i = 0 := fun i ↦ by
    simp [A, expansionDefectMatrix]
  have hoff_pos : ∀ i j : Fin n, i ≠ j → 0 < A i j := fun i j hij ↦
    (expansionDefectMatrix_sq_bounds hn hα eX hf hij).2.1
  have hmax_bounds : α ^ 2 - δ < matrixMaxEntry A ^ 2 ∧ matrixMaxEntry A ^ 2 < α ^ 2 + δ := by
    obtain ⟨i₀, j₀, hij₀⟩ := exists_eq_matrixMaxEntry (by omega : 1 ≤ n) A
    have hne₀ : i₀ ≠ j₀ := by
      intro heq
      subst heq
      have hi01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hpos := hoff_pos ⟨0, by omega⟩ ⟨1, by omega⟩ hi01
      have hle := le_matrixMaxEntry A ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [← hij₀, hdiag i₀] at hle
      linarith
    obtain ⟨_, _, hlo, hhi, _⟩ := expansionDefectMatrix_sq_bounds hn hα eX hf hne₀
    change α ^ 2 - δ < A i₀ j₀ ^ 2 at hlo
    change A i₀ j₀ ^ 2 < α ^ 2 + δ at hhi
    rw [hij₀] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hsum_lt :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        (matrixMaxEntry A ^ 2 - A i j ^ 2)) < matrixMaxEntry A ^ 2 := by
    let U : Finset (Fin n × Fin n) :=
      ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        (fun p ↦ p.1 < p.2)
    have hsum_eq :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (matrixMaxEntry A ^ 2 - A i j ^ 2)) =
          ∑ p ∈ U, (matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2) := by
      dsimp only [U]
      rw [Finset.univ_product_univ, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
    have hU_ne : U.Nonempty := by
      refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp [Fin.lt_def]
    have hU_card : U.card = n.choose 2 := by
      dsimp only [U]
      rw [Finset.card_product_filter_lt, Finset.card_fin]
    have hterm_lt : ∀ p ∈ U, matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2 < 2 * δ := by
      intro p hp
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      obtain ⟨_, _, hlo, _, _⟩ := expansionDefectMatrix_sq_bounds hn hα eX hf hp_lt.ne
      change α ^ 2 - δ < A p.1 p.2 ^ 2 at hlo
      linarith [hmax_bounds.2]
    have hsum_bd :
        ∑ p ∈ U, (matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2) < (U.card : ℝ) * (2 * δ) := by
      calc
        ∑ p ∈ U, (matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2)
            < ∑ _p ∈ U, (2 * δ) := Finset.sum_lt_sum_of_nonempty hU_ne hterm_lt
        _ = (U.card : ℝ) * (2 * δ) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hchoose : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
      have hnat : 2 * n.choose 2 = n * (n - 1) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose n 2
        simpa [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_zero,
          Nat.mul_comm] using h.symm
      have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast [show 1 ≤ n by omega] at hcast
      linarith
    have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hδ_nonneg : 0 ≤ δ := by dsimp [δ]; positivity
    have hbound : (n.choose 2 : ℝ) * (2 * δ) ≤ α ^ 2 - δ := by
      calc
        (n.choose 2 : ℝ) * (2 * δ) = ((n.choose 2 : ℝ) * 2) * δ := by ring
        _ = (n : ℝ) * ((n : ℝ) - 1) * δ := by rw [hchoose]
        _ ≤ ((n : ℝ) ^ 2 - 1) * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ_nonneg
          nlinarith
        _ = α ^ 2 - δ := by
          have hn_ne : (n : ℝ) ≠ 0 := by linarith
          dsimp [δ]
          field_simp
    calc
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (matrixMaxEntry A ^ 2 - A i j ^ 2))
          = ∑ p ∈ U, (matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2) := hsum_eq
      _ < (U.card : ℝ) * (2 * δ) := hsum_bd
      _ = (n.choose 2 : ℝ) * (2 * δ) := by rw [hU_card]
      _ ≤ α ^ 2 - δ := hbound
      _ < matrixMaxEntry A ^ 2 := hmax_bounds.1
  exact isAlmostRegularMatrix_iff.mpr ⟨hsymm, hdiag, hoff_pos, hsum_lt⟩

/-- Every regular expansion `Y` (in a pseudometric space) of a finite Euclidean set `X ⊆ ℝ^k`
embeds isometrically into an `m`-regular polygonal torus for some `m, N : ℕ`. -/
theorem IsRegularExpansion.embedsInto_mRegularPolygonalTorus
    {F : Type*} [PseudoMetricSpace F]
    {k : ℕ} {X : Set (EuclideanSpace ℝ (Fin k))} (hX : X.Finite)
    {Y : Set F} (hXY : IsRegularExpansion Y X) :
    ∃ (m N : ℕ) (T : Set (EuclideanSpace ℝ (Fin (2 * N)))),
      IsMRegularPolygonalTorus m T ∧ EmbedsInto Y T := by
  classical
  rcases isRegularExpansion_iff.mp hXY with ⟨α, e, hα, hdist⟩
  by_cases hsub : X.Subsingleton
  · have hY_sub : Y.Subsingleton := by
      intro y₁ hy₁ y₂ hy₂
      have heq : e.symm ⟨y₁, hy₁⟩ = e.symm ⟨y₂, hy₂⟩ :=
        Subtype.ext (hsub (e.symm ⟨y₁, hy₁⟩).2 (e.symm ⟨y₂, hy₂⟩).2)
      have hval := congrArg (fun x : X ↦ (e x : F)) heq
      simpa using hval
    have hT12 : IsMRegularPolygonalTorus 2 (modelMRRegularTorus 1 2 1) :=
      (isMRRegularPolygonalTorus_modelMRRegularTorus le_rfl le_rfl
        zero_lt_one).isMRegularPolygonalTorus
    exact ⟨2, 1, modelMRRegularTorus 1 2 1, hT12,
      embedsInto_modelMRRegularTorus_of_subsingleton hY_sub (by omega : 1 ≤ 2) 1⟩
  · have hk : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      exact hsub fun a _ b _ ↦ PiLp.ext fun i ↦ i.elim0
    have : Fintype X := hX.fintype
    let n : ℕ := Fintype.card X
    have hn : 2 ≤ n := by
      have hnt : ∃ a b : X, a ≠ b := by
        by_contra h
        push Not at h
        exact hsub fun a ha b hb ↦ congrArg Subtype.val (h ⟨a, ha⟩ ⟨b, hb⟩)
      exact Fintype.one_lt_card_iff.mpr hnt
    let eX : Fin n ≃ X := (Fintype.equivFin X).symm
    let δ : ℝ := α ^ 2 / (n : ℝ) ^ 2
    have hδ : 0 < δ := by positivity
    obtain ⟨m, hm, r, hr, hf_emb⟩ := deltaEmbedsInto_modelMRRegularTorus k hδ X hX
    rcases deltaEmbedsInto_iff.mp hf_emb with ⟨f, hf⟩
    let A := expansionDefectMatrix eX f α
    have hA : IsAlmostRegularMatrix A := isAlmostRegular_expansionDefectMatrix hn hα eX hf
    obtain ⟨ℓ, d, Δ, _, _, _, Z, _, _, hZ_real⟩ := hA.exists_realizedFrom_prod_regularSimplices
    have hZ_almost : IsAlmostRegularSimplex Z :=
      isAlmostRegularSimplex_iff.mpr ⟨n, A, hA, hZ_real⟩
    obtain ⟨N₀, T₀, hT₀, hZT₀⟩ := hZ_almost.embedsInto_mRegularPolygonalTorus hm
    rcases matrixRealizedFrom_iff.mp hZ_real with ⟨z, rfl, hz_real⟩
    rcases (embedsInto_iff_exists_map (Set.range z) T₀).mp hZT₀ with ⟨h, hh_dist⟩
    rcases isMRegularPolygonalTorus_iff.mp hT₀ with ⟨hN₀, hm₀, r₀, S₀, hS₀, rfl⟩
    let S₁ : Fin k → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ modelRegularPolygon m r
    have hT₁ : IsMRegularPolygonalTorus m (planarProduct S₁) := by
      rw [← modelMRRegularTorus_def k m r]
      exact (isMRRegularPolygonalTorus_modelMRRegularTorus hk hm hr).isMRegularPolygonalTorus
    have hT₂ : IsMRegularPolygonalTorus m (planarProduct S₀) :=
      isMRegularPolygonalTorus_iff.mpr ⟨hN₀, hm₀, r₀, S₀, hS₀, rfl⟩
    refine ⟨m, k + N₀, planarProduct (Fin.append S₁ S₀),
      isMRegularPolygonalTorus_append hT₁ hT₂, ?_⟩
    refine embedsInto_planarProduct_append
      (fun y : Y ↦ (f (e.symm y) : EuclideanSpace ℝ (Fin (2 * k))))
      (fun y : Y ↦ (h ⟨z (eX.symm (e.symm y)), Set.mem_range_self _⟩ :
        EuclideanSpace ℝ (Fin (2 * N₀))))
      (fun y ↦ by
        rw [← modelMRRegularTorus_def k m r]
        exact (f (e.symm y)).2)
      (fun y ↦ (h ⟨z (eX.symm (e.symm y)), Set.mem_range_self _⟩).2)
      (fun y y' ↦ ?_)
    by_cases hyy' : y = y'
    · subst hyy'
      simp
    · let a : X := e.symm y
      let b : X := e.symm y'
      have hab : a ≠ b := e.symm.injective.ne hyy'
      let i : Fin n := eX.symm a
      let j : Fin n := eX.symm b
      have hij : i ≠ j := eX.symm.injective.ne hab
      have hhz :
          dist (h ⟨z i, Set.mem_range_self _⟩ : EuclideanSpace ℝ (Fin (2 * N₀)))
            (h ⟨z j, Set.mem_range_self _⟩) ^ 2 = A i j ^ 2 := by
        rw [hh_dist ⟨z i, Set.mem_range_self _⟩ ⟨z j, Set.mem_range_self _⟩, hz_real.apply i j]
      have hA_sq :
          A i j ^ 2 =
            dist (a : EuclideanSpace ℝ (Fin k)) (b : EuclideanSpace ℝ (Fin k)) ^ 2 -
              dist (f a : EuclideanSpace ℝ (Fin (2 * k)))
                (f b : EuclideanSpace ℝ (Fin (2 * k))) ^ 2 + α ^ 2 := by
        have hsq := (expansionDefectMatrix_sq_bounds hn hα eX hf hij).2.2.2.2
        simpa [A, i, j, eX.apply_symm_apply] using hsq
      have hY_sq :
          dist (y : F) (y' : F) ^ 2 =
            dist (a : EuclideanSpace ℝ (Fin k)) (b : EuclideanSpace ℝ (Fin k)) ^ 2 + α ^ 2 := by
        have hea : (e a : F) = (y : F) := congrArg Subtype.val (e.apply_symm_apply y)
        have heb : (e b : F) = (y' : F) := congrArg Subtype.val (e.apply_symm_apply y')
        rw [← hea, ← heb]
        exact hdist a b hab
      change dist (f a : EuclideanSpace ℝ (Fin (2 * k)))
            (f b : EuclideanSpace ℝ (Fin (2 * k))) ^ 2 +
          dist (h ⟨z i, Set.mem_range_self _⟩ : EuclideanSpace ℝ (Fin (2 * N₀)))
            (h ⟨z j, Set.mem_range_self _⟩) ^ 2 =
          dist (y : F) (y' : F) ^ 2
      rw [hhz, hA_sq, hY_sq]
      ring

end PlusEpsilonIntoTorus

/-! ### Section 2: Simplices Embed into Regular Polygonal Tori (`thm:Simplices_Into_Tori`) -/

section SimplicesIntoTori

/-- Every simplex set in a real inner product space embeds isometrically into an `m`-regular
polygonal torus for some `m, N : ℕ`. -/
theorem IsSimplexSet.embedsInto_mRegularPolygonalTorus
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Set E} (hY : IsSimplexSet Y) :
    ∃ (m N : ℕ) (T : Set (EuclideanSpace ℝ (Fin (2 * N)))),
      IsMRegularPolygonalTorus m T ∧ EmbedsInto Y T := by
  obtain ⟨_, _, _, hX, hXY⟩ := hY.exists_regularExpansion
  exact hXY.embedsInto_mRegularPolygonalTorus hX.finite

/-- Every simplex set in a real inner product space embeds isometrically into a regular polygonal
torus. -/
theorem IsSimplexSet.embedsInto_regularPolygonalTorus
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Set E} (hY : IsSimplexSet Y) :
    ∃ (N : ℕ) (T : Set (EuclideanSpace ℝ (Fin (2 * N)))),
      IsRegularPolygonalTorus T ∧ EmbedsInto Y T := by
  obtain ⟨_, N, T, hT, hYT⟩ := hY.embedsInto_mRegularPolygonalTorus
  exact ⟨N, T, hT.isRegularPolygonalTorus, hYT⟩

/-- The vertex set of every `Affine.Simplex ℝ P d` in a real inner product torsor embeds
isometrically into a regular polygonal torus. -/
theorem simplex_embedsInto_regularPolygonalTorus {E P : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace P] [NormedAddTorsor E P]
    {d : ℕ} (s : Affine.Simplex ℝ P d) :
    ∃ (N : ℕ) (T : Set (EuclideanSpace ℝ (Fin (2 * N)))),
      IsRegularPolygonalTorus T ∧ EmbedsInto (Set.range s.points) T := by
  let φ : E ≃ᵢ P := IsometryEquiv.vaddConst (s.points 0)
  let Y : Set E := φ.symm '' Set.range s.points
  have hY_fin : Y.Finite := (simplex_isSimplexSet_range s).finite.image φ.symm
  have hY_simp : IsSimplexSet Y :=
    isSimplexSet_of_equiv_dist (simplex_isSimplexSet_range s) hY_fin
      (φ.symm.toEquiv.image (Set.range s.points))
      (fun a b ↦ φ.symm.dist_eq a.1 b.1)
  obtain ⟨N, T, hT, hEmb⟩ := hY_simp.embedsInto_regularPolygonalTorus
  have hEmb' : EmbedsInto (φ '' Y) T := hEmb.isometryEquiv_left φ
  have himg : φ '' Y = Set.range s.points := by
    dsimp [Y]
    rw [← Set.image_comp]
    ext x
    simp
  exact ⟨N, T, hT, himg ▸ hEmb'⟩

end SimplicesIntoTori

/-! ### Section 3: Concrete Intended-Domain Joint Non-Vacuity Witness (3-4-5 Scalene Triangle) -/

section JointWitness

/-- Explicit 3-4-5 scalene right triangle `{!₂[0, 0], !₂[3, 0], !₂[0, 4]}` in `ℝ²`. -/
noncomputable def triangle345Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[3, 0], !₂[0, 4]}

/-- Definitional expansion of `Papers.arxiv_2105_07689.triangle345Set`. -/
theorem triangle345Set_def :
    triangle345Set = {(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[3, 0], !₂[0, 4]} := by rfl

private noncomputable def triangle345Simplex : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  { points := ![(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[3, 0], !₂[0, 4]]
    independent := by
      rw [affineIndependent_iff_of_fintype]
      intro w hw hsum i
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0,
        Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three] at hsum
      rw [Fin.sum_univ_three] at hw
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hsum
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hsum
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, vsub_eq_sub, sub_zero,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Fin.isValue] at h0 h1
      have hw0 : w 0 = 0 := by linarith
      have hw1 : w 1 = 0 := by linarith
      have hw2 : w 2 = 0 := by linarith
      fin_cases i <;> assumption }

private lemma range_triangle345Simplex : Set.range triangle345Simplex.points = triangle345Set := by
  ext z
  simp only [triangle345Simplex, triangle345Set_def, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.exists_iff, or_false]
  tauto

/-- The 3-4-5 right triangle `triangle345Set` is a genuine simplex set in `ℝ²`. -/
theorem isSimplexSet_triangle345Set : IsSimplexSet triangle345Set :=
  range_triangle345Simplex ▸ simplex_isSimplexSet_range triangle345Simplex

/-- The 3-4-5 right triangle `triangle345Set` is not a regular simplex set. -/
theorem not_isRegularSimplexSet_triangle345Set : ¬ IsRegularSimplexSet triangle345Set := by
  intro hreg
  rcases (isRegularSimplexSet_iff.mp hreg).2 with ⟨α, hα⟩
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := !₂[0, 4]
  have hp0 : p0 ∈ triangle345Set := by simp [triangle345Set_def, p0]
  have hp1 : p1 ∈ triangle345Set := by simp [triangle345Set_def, p1]
  have hp2 : p2 ∈ triangle345Set := by simp [triangle345Set_def, p2]
  have h01 : p0 ≠ p1 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [p0, p1] at this
  have h02 : p0 ≠ p2 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp [p0, p2] at this
  have d01 : dist p0 p1 = 3 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [p0, p1]
  have d02 : dist p0 p2 = 4 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [p0, p2]
  have e1 := hα p0 hp0 p1 hp1 h01
  have e2 := hα p0 hp0 p2 hp2 h02
  linarith

/-- Joint intended-domain non-vacuity witness: `triangle345Set` is a non-regular, non-equilateral
simplex in `ℝ²`, admits a Euclidean simplex `X` of which it is a regular expansion, embeds into an
`m`-regular polygonal torus via its regular expansion, and embeds into a regular polygonal torus. -/
theorem triangle345Set_joint_main_witness :
    IsSimplexSet triangle345Set ∧
      ¬ IsRegularSimplexSet triangle345Set ∧
      (∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
        Set.range s.points = triangle345Set ∧ ¬ s.Equilateral) ∧
      (∃ (k : ℕ) (X : Set (EuclideanSpace ℝ (Fin k))),
        1 ≤ k ∧ IsSimplexSet X ∧ IsRegularExpansion triangle345Set X ∧
          (∃ (m N : ℕ) (T : Set (EuclideanSpace ℝ (Fin (2 * N)))),
            IsMRegularPolygonalTorus m T ∧ EmbedsInto triangle345Set T)) ∧
      (∃ (N : ℕ) (T : Set (EuclideanSpace ℝ (Fin (2 * N)))),
        IsRegularPolygonalTorus T ∧ EmbedsInto triangle345Set T) := by
  have hnot_eq : ¬ triangle345Simplex.Equilateral := fun hs ↦
    not_isRegularSimplexSet_triangle345Set
      (range_triangle345Simplex ▸ isRegularSimplexSet_of_equilateral hs)
  obtain ⟨k, X, hk, hX, hXY⟩ := isSimplexSet_triangle345Set.exists_regularExpansion
  obtain ⟨N, T, hT, hEmb⟩ := simplex_embedsInto_regularPolygonalTorus triangle345Simplex
  exact ⟨isSimplexSet_triangle345Set, not_isRegularSimplexSet_triangle345Set,
    ⟨triangle345Simplex, range_triangle345Simplex, hnot_eq⟩,
    ⟨k, X, hk, hX, hXY, hXY.embedsInto_mRegularPolygonalTorus hX.finite⟩,
    N, T, hT, range_triangle345Simplex ▸ hEmb⟩

end JointWitness

end Papers.arxiv_2105_07689

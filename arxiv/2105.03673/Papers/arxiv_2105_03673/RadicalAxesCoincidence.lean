module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Avcı, Ömer Talip Akalın, Faruk Avcı,
   Halil Salih Orhan, "Generalization of Apollonius Circle", arXiv:2105.03673,
   https://arxiv.org/abs/2105.03673. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_03673.GeneralizedLemoine
public import Papers.arxiv_2105_03673.PowerRatioLocus

/-!
# Circumcenter Power Formula and Coinciding Radical Axes

Coordinate-free and planar formalization under standard Lean axioms of Theorem 2.5 of Ömer Avcı,
Ömer Talip Akalın, Faruk Avcı, and Halil Salih Orhan, *Generalization of Apollonius Circle*
(`arXiv:2105.03673v1`):

* **Circumcenter power formulas**: `power_genApolloniusCircle_of_dist_eq` and
  `power_genApolloniusCircle_circumcenter` compute the exact power of the circumcenter $O$ of
  $\triangle O_1 O_2 O_3$ with respect to $K_1, K_2, K_3$.
* **Radical-axis incidence at the circumcenter**: `circumcenter_mem_radicalAxis_iff_collinear` and
  `circumcenter_mem_radicalAxes_of_collinear` show that $O$ has equal power with respect to
  $K_1, K_2, K_3$ (and lies on all three pairwise radical axes) whenever $M_1, M_2, M_3$ are
  collinear.
* **Center-coincidence criterion and coinciding radical axes**: `genApolloniusCenter_eq_rot_iff` and
  `genApolloniusCenters_pairwise_ne_of_powers_ne_zero` characterize coincidence of generalized
  Apollonius centers, and `radicalAxes_eq_and_circumcenter_mem_of_collinear`,
  `radicalAxes_eq_and_circumcenter_mem_planar`, and
  `radicalAxes_eq_and_circumcenter_mem_of_powers_ne_zero` prove coincidence of the three radical
  axes $l_1 = l_2 = l_3$ passing through $O$.

## Main declarations

* `Papers.arxiv_2105_03673.power_genApolloniusCircle_of_dist_eq`,
  `Papers.arxiv_2105_03673.power_genApolloniusCircle_circumcenter`.
* `Papers.arxiv_2105_03673.circumcenter_mem_radicalAxis_iff_collinear`,
  `Papers.arxiv_2105_03673.circumcenter_mem_radicalAxes_of_collinear`.
* `Papers.arxiv_2105_03673.genApolloniusCenter_eq_rot_iff`,
  `Papers.arxiv_2105_03673.genApolloniusCenters_pairwise_ne_of_powers_ne_zero`.
* `Papers.arxiv_2105_03673.radicalAxes_eq_and_circumcenter_mem_of_collinear`,
  `Papers.arxiv_2105_03673.radicalAxes_eq_and_circumcenter_mem_planar`,
  `Papers.arxiv_2105_03673.radicalAxes_eq_and_circumcenter_mem_of_powers_ne_zero`.

## Source correspondence

* `Apollonius.tex`, `\section{Results }`, lines 447–488:
  - Theorem 2.5 (lines 447–488): `power_genApolloniusCircle_of_dist_eq`,
    `power_genApolloniusCircle_circumcenter`, `circumcenter_mem_radicalAxis_iff_collinear`,
    `circumcenter_mem_radicalAxes_of_collinear`, `genApolloniusCenter_eq_rot_iff`,
    `genApolloniusCenters_pairwise_ne_of_powers_ne_zero`,
    `radicalAxes_eq_and_circumcenter_mem_of_collinear`,
    `radicalAxes_eq_and_circumcenter_mem_planar`,
    `radicalAxes_eq_and_circumcenter_mem_of_powers_ne_zero`.

## Source notes

* Theorem 2.5 (lines 447–488, `arXiv:2105.03673v1`): lines 481–483 write $+$ instead of $-$ in
  $P_{K_2}(O) = r^2 - \frac{k r_3^2 - r_1^2}{k - 1}$ (`power_genApolloniusCircle_circumcenter`),
  leaving $P_{K_2}(O) = P_{K_3}(O)$ unaffected; and pairwise distinctness of $M_1, M_2, M_3$ is
  required so no pair $(K_i, K_j)$ coincides and gives radical axis $\top$ (see
  `Papers/arxiv_2105_03673/README.md`, `## Formalization Notes`, and
  `exists_coinciding_genApolloniusCircles_radicalAxis_ne` in
  `Papers/arxiv_2105_03673/GeneralizedLemoineWitnesses.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_03673

open Real EuclideanGeometry
open scoped Affine EuclideanGeometry RealInnerProductSpace

/-! ### Circumcenter Power Formula and Coinciding Radical Axes -/

section RadicalAxesCoincidence

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Power of any point `X` equidistant (`dist X Γ₁.center = R` and `dist X Γ₂.center = R`) from the
centers of `Γ₁` and `Γ₂` with respect to `genApolloniusCircle A Γ₁ Γ₂` when
`Γ₁.power A ≠ Γ₂.power A`. -/
theorem power_genApolloniusCircle_of_dist_eq {A X : P} {Γ₁ Γ₂ : Sphere P} {R : ℝ}
    (hp : Γ₁.power A ≠ Γ₂.power A) (hd₁ : dist X Γ₁.center = R)
    (hd₂ : dist X Γ₂.center = R) :
    (genApolloniusCircle (V := V) A Γ₁ Γ₂).power X =
      R ^ 2 - (Γ₁.power A * Γ₂.radius ^ 2 - Γ₂.power A * Γ₁.radius ^ 2) /
        (Γ₁.power A - Γ₂.power A) := by
  have hpX₁ : Γ₁.power X = R ^ 2 - Γ₁.radius ^ 2 := by
    change dist X Γ₁.center ^ 2 - Γ₁.radius ^ 2 = R ^ 2 - Γ₁.radius ^ 2
    rw [hd₁]
  have hpX₂ : Γ₂.power X = R ^ 2 - Γ₂.radius ^ 2 := by
    change dist X Γ₂.center ^ 2 - Γ₂.radius ^ 2 = R ^ 2 - Γ₂.radius ^ 2
    rw [hd₂]
  have hsub : Γ₁.power A - Γ₂.power A ≠ 0 := sub_ne_zero.mpr hp
  rw [power_genApolloniusCircle (V := V) hp X, hpX₁, hpX₂]
  field_simp [hsub]
  ring

/-- Exact power formulas at the circumcenter $O$ of $\triangle O_1 O_2 O_3$ with circumradius $R$
for all three generalized Apollonius circles $K_1, K_2, K_3$:
$P_{K_i}(O) = R^2 - \frac{P_{\Gamma_{i+1}}(O_i) r_{i+2}^2 - P_{\Gamma_{i+2}}(O_i) r_{i+1}^2}
{P_{\Gamma_{i+1}}(O_i) - P_{\Gamma_{i+2}}(O_i)}$. -/
theorem power_genApolloniusCircle_circumcenter {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center]) :
    let T : Affine.Triangle ℝ P := ⟨![Γ₁.center, Γ₂.center, Γ₃.center], hTri⟩
    (Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center →
      (genApolloniusCircle (V := V) Γ₁.center Γ₂ Γ₃).power T.circumcenter =
        T.circumradius ^ 2 -
          (Γ₂.power Γ₁.center * Γ₃.radius ^ 2 - Γ₃.power Γ₁.center * Γ₂.radius ^ 2) /
            (Γ₂.power Γ₁.center - Γ₃.power Γ₁.center)) ∧
    (Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center →
      (genApolloniusCircle (V := V) Γ₂.center Γ₃ Γ₁).power T.circumcenter =
        T.circumradius ^ 2 -
          (Γ₃.power Γ₂.center * Γ₁.radius ^ 2 - Γ₁.power Γ₂.center * Γ₃.radius ^ 2) /
            (Γ₃.power Γ₂.center - Γ₁.power Γ₂.center)) ∧
    (Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center →
      (genApolloniusCircle (V := V) Γ₃.center Γ₁ Γ₂).power T.circumcenter =
        T.circumradius ^ 2 -
          (Γ₁.power Γ₃.center * Γ₂.radius ^ 2 - Γ₂.power Γ₃.center * Γ₁.radius ^ 2) /
            (Γ₁.power Γ₃.center - Γ₂.power Γ₃.center)) := by
  intro T
  have hd₁ : dist T.circumcenter Γ₁.center = T.circumradius :=
    T.dist_circumcenter_eq_circumradius' 0
  have hd₂ : dist T.circumcenter Γ₂.center = T.circumradius :=
    T.dist_circumcenter_eq_circumradius' 1
  have hd₃ : dist T.circumcenter Γ₃.center = T.circumradius :=
    T.dist_circumcenter_eq_circumradius' 2
  exact ⟨fun hp₁ ↦ power_genApolloniusCircle_of_dist_eq (V := V) hp₁ hd₂ hd₃,
    fun hp₂ ↦ power_genApolloniusCircle_of_dist_eq (V := V) hp₂ hd₃ hd₁,
    fun hp₃ ↦ power_genApolloniusCircle_of_dist_eq (V := V) hp₃ hd₁ hd₂⟩

private theorem circumcenter_power_sub_mul_eq_neg_genLemoine {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center) :
    let T : Affine.Triangle ℝ P := ⟨![Γ₁.center, Γ₂.center, Γ₃.center], hTri⟩
    ((genApolloniusCircle (V := V) Γ₂.center Γ₃ Γ₁).power T.circumcenter -
        (genApolloniusCircle (V := V) Γ₃.center Γ₁ Γ₂).power T.circumcenter) *
      (Γ₃.power Γ₂.center - Γ₁.power Γ₂.center) *
      (Γ₁.power Γ₃.center - Γ₂.power Γ₃.center) =
      -(genLemoineLHS Γ₁ Γ₂ Γ₃ - genLemoineRHS Γ₁ Γ₂ Γ₃) := by
  intro T
  rcases power_genApolloniusCircle_circumcenter (V := V) hTri with ⟨-, hK₂, hK₃⟩
  have hsub₂ : Γ₃.power Γ₂.center - Γ₁.power Γ₂.center ≠ 0 := sub_ne_zero.mpr hp₂
  have hsub₃ : Γ₁.power Γ₃.center - Γ₂.power Γ₃.center ≠ 0 := sub_ne_zero.mpr hp₃
  rw [hK₂ hp₂, hK₃ hp₃, ← power_prod_sub_eq_genLemoine]
  have hp₁₂ : Γ₂.power Γ₁.center = dist Γ₁.center Γ₂.center ^ 2 - Γ₂.radius ^ 2 := rfl
  have hp₂₃ : Γ₃.power Γ₂.center = dist Γ₂.center Γ₃.center ^ 2 - Γ₃.radius ^ 2 := rfl
  have hp₃₁ : Γ₁.power Γ₃.center = dist Γ₃.center Γ₁.center ^ 2 - Γ₁.radius ^ 2 := rfl
  have hp₁₃ : Γ₃.power Γ₁.center = dist Γ₁.center Γ₃.center ^ 2 - Γ₃.radius ^ 2 := rfl
  have hp₂₁ : Γ₁.power Γ₂.center = dist Γ₂.center Γ₁.center ^ 2 - Γ₁.radius ^ 2 := rfl
  have hp₃₂ : Γ₂.power Γ₃.center = dist Γ₃.center Γ₂.center ^ 2 - Γ₂.radius ^ 2 := rfl
  field_simp [hsub₂, hsub₃]
  rw [hp₁₂, hp₂₃, hp₃₁, hp₁₃, hp₂₁, hp₃₂,
    dist_comm Γ₁.center Γ₃.center, dist_comm Γ₂.center Γ₁.center, dist_comm Γ₃.center Γ₂.center]
  ring

/-- The circumcenter $O$ of $\triangle O_1 O_2 O_3$ lies on the radical axis of
$K_{O_2}(\Gamma_3, \Gamma_1)$ and $K_{O_3}(\Gamma_1, \Gamma_2)$ if and only if
`genLemoineLHS Γ₁ Γ₂ Γ₃ = genLemoineRHS Γ₁ Γ₂ Γ₃` (and hence if and only if the three generalized
Apollonius centers are collinear). -/
theorem circumcenter_mem_radicalAxis_iff_collinear {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center) :
    let T : Affine.Triangle ℝ P := ⟨![Γ₁.center, Γ₂.center, Γ₃.center], hTri⟩
    T.circumcenter ∈
      (genApolloniusCircle (V := V) Γ₂.center Γ₃ Γ₁).radicalAxis (V := V)
        (genApolloniusCircle (V := V) Γ₃.center Γ₁ Γ₂) ↔
      Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
        genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
        genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P) := by
  intro T
  have hsub₂ : Γ₃.power Γ₂.center - Γ₁.power Γ₂.center ≠ 0 := sub_ne_zero.mpr hp₂
  have hsub₃ : Γ₁.power Γ₃.center - Γ₂.power Γ₃.center ≠ 0 := sub_ne_zero.mpr hp₃
  have hid := circumcenter_power_sub_mul_eq_neg_genLemoine (V := V) hTri hp₂ hp₃
  rw [Sphere.mem_radicalAxis_iff,
    collinear_genApolloniusCenters_iff (V := V) hTri hp₁ hp₂ hp₃,
    ← sub_eq_zero (a := genLemoineLHS Γ₁ Γ₂ Γ₃), ← neg_eq_zero, ← hid,
    mul_eq_zero, mul_eq_zero, or_iff_left hsub₃, or_iff_left hsub₂, sub_eq_zero]

private theorem affineIndependent_rot {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    AffineIndependent ℝ ![B, C, A] := by
  let e : Fin 3 ↪ Fin 3 := ⟨![1, 2, 0], by decide⟩
  have hpts : (![A, B, C] ∘ e) = ![B, C, A] := by ext i; fin_cases i <;> rfl
  exact hpts ▸ h.comp_embedding e

private theorem triangle_circumcenter_rot {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    (⟨![B, C, A], affineIndependent_rot h⟩ : Affine.Triangle ℝ P).circumcenter =
      (⟨![A, B, C], h⟩ : Affine.Triangle ℝ P).circumcenter := by
  let T₁ : Affine.Triangle ℝ P := ⟨![A, B, C], h⟩
  let T₂ : Affine.Triangle ℝ P := ⟨![B, C, A], affineIndependent_rot h⟩
  have hrange : Set.range T₂.points = Set.range T₁.points := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hmem : T₁.circumcenter ∈ affineSpan ℝ (Set.range T₂.points) :=
    hrange ▸ T₁.circumcenter_mem_affineSpan
  refine (T₂.eq_circumcenter_of_dist_eq hmem (r := T₁.circumradius) fun i ↦ ?_).symm
  fin_cases i
  · exact T₁.dist_circumcenter_eq_circumradius 1
  · exact T₁.dist_circumcenter_eq_circumradius 2
  · exact T₁.dist_circumcenter_eq_circumradius 0

/-- Whenever the three generalized Apollonius centers are collinear, the circumcenter $O$ of
$\triangle O_1 O_2 O_3$ has equal power with respect to all three generalized Apollonius circles
$K_1, K_2, K_3$ and therefore belongs to all three pairwise radical axes $l_1, l_2, l_3$. -/
theorem circumcenter_mem_radicalAxes_of_collinear {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center)
    (hcol : Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P)) :
    let T : Affine.Triangle ℝ P := ⟨![Γ₁.center, Γ₂.center, Γ₃.center], hTri⟩
    let K₁ := genApolloniusCircle (V := V) Γ₁.center Γ₂ Γ₃
    let K₂ := genApolloniusCircle (V := V) Γ₂.center Γ₃ Γ₁
    let K₃ := genApolloniusCircle (V := V) Γ₃.center Γ₁ Γ₂
    K₁.power T.circumcenter = K₂.power T.circumcenter ∧
      K₂.power T.circumcenter = K₃.power T.circumcenter ∧
      T.circumcenter ∈ K₂.radicalAxis (V := V) K₃ ∧
      T.circumcenter ∈ K₃.radicalAxis (V := V) K₁ ∧
      T.circumcenter ∈ K₁.radicalAxis (V := V) K₂ := by
  intro T K₁ K₂ K₃
  have hl₁ : T.circumcenter ∈ K₂.radicalAxis (V := V) K₃ :=
    (circumcenter_mem_radicalAxis_iff_collinear (V := V) hTri hp₁ hp₂ hp₃).mpr hcol
  have hTri₂ : AffineIndependent ℝ ![Γ₂.center, Γ₃.center, Γ₁.center] :=
    affineIndependent_rot hTri
  have hcol₂ : Collinear ℝ ({genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂,
      genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃} : Set P) := by
    have hset : ({genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
        genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂,
        genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃} : Set P) =
        {genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
          genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
          genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  have hl₂_rot :=
    (circumcenter_mem_radicalAxis_iff_collinear (V := V) hTri₂ hp₂ hp₃ hp₁).mpr hcol₂
  have hl₂ : T.circumcenter ∈ K₃.radicalAxis (V := V) K₁ := by
    rwa [triangle_circumcenter_rot hTri] at hl₂_rot
  have hp₂₃ : K₂.power T.circumcenter = K₃.power T.circumcenter :=
    Sphere.mem_radicalAxis_iff.mp hl₁
  have hp₃₁ : K₃.power T.circumcenter = K₁.power T.circumcenter :=
    Sphere.mem_radicalAxis_iff.mp hl₂
  have hp₁₂ : K₁.power T.circumcenter = K₂.power T.circumcenter :=
    hp₃₁.symm.trans hp₂₃.symm
  exact ⟨hp₁₂, hp₂₃, hl₁, hl₂, Sphere.mem_radicalAxis_iff.mpr hp₁₂⟩

/-- Exact characterization of when two generalized Apollonius centers $M_{O_1}(\Gamma_2, \Gamma_3)$
and $M_{O_2}(\Gamma_3, \Gamma_1)$ coincide: for affinely independent $(O_1, O_2, O_3)$ with
$P_{\Gamma_2}(O_1) \ne P_{\Gamma_3}(O_1)$ and $P_{\Gamma_3}(O_2) \ne P_{\Gamma_1}(O_2)$, one has
$M_1 = M_2$ if and only if $\Gamma_3$ passes through both $O_1$ and $O_2$
($P_{\Gamma_3}(O_1) = 0 \land P_{\Gamma_3}(O_2) = 0$). -/
theorem genApolloniusCenter_eq_rot_iff {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center) :
    genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃ =
        genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁ ↔
      Γ₃.power Γ₁.center = 0 ∧ Γ₃.power Γ₂.center = 0 := by
  have hs₁ : (0 : ℝ) + -Γ₃.power Γ₁.center + Γ₂.power Γ₁.center ≠ 0 := by
    intro h0; exact hp₁ (by linarith)
  have hs₂ : Γ₃.power Γ₂.center + 0 + -Γ₁.power Γ₂.center ≠ 0 := by
    intro h0; exact hp₂ (by linarith)
  rw [genApolloniusCenter_eq_baryPoint (V := V) Γ₁.center hp₁,
    genApolloniusCenter_eq_baryPoint_middle (V := V) Γ₂.center hp₂,
    EuclideanGeometry.baryPoint_eq_baryPoint_iff hTri hs₁ hs₂]
  constructor
  · rintro ⟨k, hk, hx, hy, -⟩
    exact ⟨by linarith, (mul_eq_zero.mp hx.symm).resolve_left hk⟩
  · rintro ⟨hz₁, hz₂⟩
    have hp₁₂_ne : Γ₂.power Γ₁.center ≠ 0 := by rwa [hz₁] at hp₁
    have hp₂₁_ne : Γ₁.power Γ₂.center ≠ 0 := by rwa [hz₂, ne_comm] at hp₂
    refine ⟨-(Γ₂.power Γ₁.center / Γ₁.power Γ₂.center),
      neg_ne_zero.mpr (div_ne_zero hp₁₂_ne hp₂₁_ne), ?_, ?_, ?_⟩
    · rw [hz₂, mul_zero]
    · rw [hz₁, neg_zero, mul_zero]
    · field_simp [hp₂₁_ne]

/-- Sufficient cross-power condition for pairwise distinctness of all three generalized Apollonius
centers: if $P_{\Gamma_3}(O_1) \ne 0$, $P_{\Gamma_1}(O_2) \ne 0$, and $P_{\Gamma_2}(O_3) \ne 0$,
then $M_1 \ne M_2$, $M_2 \ne M_3$, and $M_3 \ne M_1$. -/
theorem genApolloniusCenters_pairwise_ne_of_powers_ne_zero {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center)
    (hden₁ : Γ₃.power Γ₁.center ≠ 0) (hden₂ : Γ₁.power Γ₂.center ≠ 0)
    (hden₃ : Γ₂.power Γ₃.center ≠ 0) :
    genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃ ≠
        genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁ ∧
      genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁ ≠
        genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂ ∧
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂ ≠
        genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃ := by
  have hTri₂ := affineIndependent_rot hTri
  have hTri₃ := affineIndependent_rot hTri₂
  refine ⟨fun h ↦ hden₁ ((genApolloniusCenter_eq_rot_iff (V := V) hTri hp₁ hp₂).mp h).1,
    fun h ↦ hden₂ ((genApolloniusCenter_eq_rot_iff (V := V) hTri₂ hp₂ hp₃).mp h).1,
    fun h ↦ hden₃ ((genApolloniusCenter_eq_rot_iff (V := V) hTri₃ hp₃ hp₁).mp h).1⟩

private theorem span_vsub_eq_of_collinear {M₁ M₂ M₃ : P}
    (hcol : Collinear ℝ ({M₁, M₂, M₃} : Set P))
    (h₁₂ : M₁ ≠ M₂) (h₂₃ : M₂ ≠ M₃) (h₃₁ : M₃ ≠ M₁) :
    (ℝ ∙ (M₃ -ᵥ M₂)) = (ℝ ∙ (M₁ -ᵥ M₃)) ∧ (ℝ ∙ (M₁ -ᵥ M₃)) = (ℝ ∙ (M₂ -ᵥ M₁)) := by
  have hm₁ : M₁ ∈ ({M₁, M₂, M₃} : Set P) := Set.mem_insert _ _
  have hm₂ : M₂ ∈ ({M₁, M₂, M₃} : Set P) := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hm₃ : M₃ ∈ ({M₁, M₂, M₃} : Set P) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hM₁_line : M₁ ∈ line[ℝ, M₂, M₃] := hcol.mem_affineSpan_of_mem_of_ne hm₂ hm₃ hm₁ h₂₃
  have hM₂_line₃₁ : M₂ ∈ line[ℝ, M₃, M₁] := hcol.mem_affineSpan_of_mem_of_ne hm₃ hm₁ hm₂ h₃₁
  have hM₃_line₁₂ : M₃ ∈ line[ℝ, M₁, M₂] := hcol.mem_affineSpan_of_mem_of_ne hm₁ hm₂ hm₃ h₁₂
  have hline₂₃_eq : line[ℝ, M₂, M₃] = line[ℝ, M₃, M₁] :=
    le_antisymm
      (affineSpan_pair_le_of_mem_of_mem hM₂_line₃₁ (left_mem_affineSpan_pair ℝ M₃ M₁))
      (affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ M₂ M₃) hM₁_line)
  have hline₃₁_eq : line[ℝ, M₃, M₁] = line[ℝ, M₁, M₂] :=
    le_antisymm
      (affineSpan_pair_le_of_mem_of_mem hM₃_line₁₂ (left_mem_affineSpan_pair ℝ M₁ M₂))
      (affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ M₃ M₁) hM₂_line₃₁)
  have hdir (p q : P) : line[ℝ, p, q].direction = ℝ ∙ (q -ᵥ p) := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
  exact ⟨by rw [← hdir M₂ M₃, ← hdir M₃ M₁, hline₂₃_eq],
    by rw [← hdir M₃ M₁, ← hdir M₁ M₂, hline₃₁_eq]⟩

/-- Coinciding radical axes through the circumcenter: for three spheres $\Gamma_1, \Gamma_2,
\Gamma_3$ whose centers form an affinely independent triangle $\triangle O_1 O_2 O_3$ with
circumcenter $O$, if the three generalized Apollonius centers $M_1, M_2, M_3$ are non-degenerate,
collinear, and pairwise distinct, then the three radical axes $l_1 = \mathrm{rad}(K_2, K_3)$,
$l_2 = \mathrm{rad}(K_3, K_1)$, and $l_3 = \mathrm{rad}(K_1, K_2)$ coincide and pass through $O$. -/
theorem radicalAxes_eq_and_circumcenter_mem_of_collinear {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center)
    (hcol : Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P))
    (hM₁₂ : genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃ ≠
      genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁)
    (hM₂₃ : genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁ ≠
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂)
    (hM₃₁ : genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂ ≠
      genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃) :
    let K₁ := genApolloniusCircle (V := V) Γ₁.center Γ₂ Γ₃
    let K₂ := genApolloniusCircle (V := V) Γ₂.center Γ₃ Γ₁
    let K₃ := genApolloniusCircle (V := V) Γ₃.center Γ₁ Γ₂
    K₂.radicalAxis (V := V) K₃ = K₃.radicalAxis (V := V) K₁ ∧
      K₃.radicalAxis (V := V) K₁ = K₁.radicalAxis (V := V) K₂ ∧
      (⟨![Γ₁.center, Γ₂.center, Γ₃.center], hTri⟩ : Affine.Triangle ℝ P).circumcenter ∈
        K₂.radicalAxis (V := V) K₃ := by
  intro K₁ K₂ K₃
  rcases circumcenter_mem_radicalAxes_of_collinear (V := V) hTri hp₁ hp₂ hp₃ hcol with
    ⟨-, -, hO₁, hO₂, hO₃⟩
  rcases span_vsub_eq_of_collinear hcol hM₁₂ hM₂₃ hM₃₁ with ⟨hsp₁₂, hsp₂₃⟩
  have hc₂₃ : K₂.center ≠ K₃.center := by
    rw [genApolloniusCircle_center, genApolloniusCircle_center]; exact hM₂₃
  have hc₃₁ : K₃.center ≠ K₁.center := by
    rw [genApolloniusCircle_center, genApolloniusCircle_center]; exact hM₃₁
  have hc₁₂ : K₁.center ≠ K₂.center := by
    rw [genApolloniusCircle_center, genApolloniusCircle_center]; exact hM₁₂
  have hdir₁ := Sphere.direction_radicalAxis_of_center_ne (V := V) hc₂₃
  have hdir₂ := Sphere.direction_radicalAxis_of_center_ne (V := V) hc₃₁
  have hdir₃ := Sphere.direction_radicalAxis_of_center_ne (V := V) hc₁₂
  rw [genApolloniusCircle_center, genApolloniusCircle_center] at hdir₁ hdir₂ hdir₃
  exact ⟨(AffineSubspace.eq_iff_direction_eq_of_mem hO₁ hO₂).mpr
      (by rw [hdir₁, hdir₂, hsp₁₂]),
    (AffineSubspace.eq_iff_direction_eq_of_mem hO₂ hO₃).mpr
      (by rw [hdir₂, hdir₃, hsp₂₃]), hO₁⟩

/-- Coinciding radical axes through the circumcenter under nonzero cross-powers: whenever
$P_{\Gamma_3}(O_1) \ne 0$, $P_{\Gamma_1}(O_2) \ne 0$, and $P_{\Gamma_2}(O_3) \ne 0$, collinearity
of $M_1, M_2, M_3$ automatically implies pairwise distinctness of $M_1, M_2, M_3$, so
$l_1 = l_2 = l_3$ and $O \in l_1$. -/
theorem radicalAxes_eq_and_circumcenter_mem_of_powers_ne_zero {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center)
    (hden₁ : Γ₃.power Γ₁.center ≠ 0) (hden₂ : Γ₁.power Γ₂.center ≠ 0)
    (hden₃ : Γ₂.power Γ₃.center ≠ 0)
    (hcol : Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P)) :
    (genApolloniusCircle (V := V) Γ₂.center Γ₃ Γ₁).radicalAxis (V := V)
        (genApolloniusCircle (V := V) Γ₃.center Γ₁ Γ₂) =
      (genApolloniusCircle (V := V) Γ₃.center Γ₁ Γ₂).radicalAxis (V := V)
        (genApolloniusCircle (V := V) Γ₁.center Γ₂ Γ₃) ∧
    (genApolloniusCircle (V := V) Γ₃.center Γ₁ Γ₂).radicalAxis (V := V)
        (genApolloniusCircle (V := V) Γ₁.center Γ₂ Γ₃) =
      (genApolloniusCircle (V := V) Γ₁.center Γ₂ Γ₃).radicalAxis (V := V)
        (genApolloniusCircle (V := V) Γ₂.center Γ₃ Γ₁) ∧
    (⟨![Γ₁.center, Γ₂.center, Γ₃.center], hTri⟩ : Affine.Triangle ℝ P).circumcenter ∈
      (genApolloniusCircle (V := V) Γ₂.center Γ₃ Γ₁).radicalAxis (V := V)
        (genApolloniusCircle (V := V) Γ₃.center Γ₁ Γ₂) := by
  rcases genApolloniusCenters_pairwise_ne_of_powers_ne_zero (V := V) hTri hp₁ hp₂ hp₃
    hden₁ hden₂ hden₃ with ⟨hM₁₂, hM₂₃, hM₃₁⟩
  exact radicalAxes_eq_and_circumcenter_mem_of_collinear (V := V) hTri hp₁ hp₂ hp₃ hcol
    hM₁₂ hM₂₃ hM₃₁

end RadicalAxesCoincidence

section RadicalAxesCoincidencePlanar

variable (V : Type*) {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Planar specialization of coinciding radical axes through the circumcenter: in a Euclidean
plane, the common radical axis $l_1 = l_2 = l_3$ has $1$-dimensional direction submodule, equals an
affine line `line[ℝ, p, q]` with `p ≠ q`, and passes through the circumcenter $O$. -/
theorem radicalAxes_eq_and_circumcenter_mem_planar [Fact (Module.finrank ℝ V = 2)]
    {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center)
    (hcol : Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P))
    (hM₁₂ : genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃ ≠
      genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁)
    (hM₂₃ : genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁ ≠
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂)
    (hM₃₁ : genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂ ≠
      genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃) :
    let K₁ := genApolloniusCircle (V := V) Γ₁.center Γ₂ Γ₃
    let K₂ := genApolloniusCircle (V := V) Γ₂.center Γ₃ Γ₁
    let K₃ := genApolloniusCircle (V := V) Γ₃.center Γ₁ Γ₂
    let l₁ := K₂.radicalAxis (V := V) K₃
    l₁ = K₃.radicalAxis (V := V) K₁ ∧
      K₃.radicalAxis (V := V) K₁ = K₁.radicalAxis (V := V) K₂ ∧
      (⟨![Γ₁.center, Γ₂.center, Γ₃.center], hTri⟩ : Affine.Triangle ℝ P).circumcenter ∈ l₁ ∧
      Module.finrank ℝ l₁.direction = 1 ∧
      ∃ p q : P, p ≠ q ∧ (l₁ : Set P) = (line[ℝ, p, q] : Set P) := by
  intro K₁ K₂ K₃ l₁
  rcases radicalAxes_eq_and_circumcenter_mem_of_collinear (V := V) hTri hp₁ hp₂ hp₃ hcol
    hM₁₂ hM₂₃ hM₃₁ with ⟨hl₁₂, hl₂₃, hO⟩
  have hc₂₃ : K₂.center ≠ K₃.center := by
    rw [genApolloniusCircle_center, genApolloniusCircle_center]; exact hM₂₃
  exact ⟨hl₁₂, hl₂₃, hO, Sphere.finrank_direction_radicalAxis_of_center_ne hc₂₃,
    radicalAxis_eq_line_of_center_ne V hc₂₃⟩

end RadicalAxesCoincidencePlanar

end Papers.arxiv_2105_03673

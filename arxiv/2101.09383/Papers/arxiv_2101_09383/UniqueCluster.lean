module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James T. Campbell, Alexandra Deane, and Anthony Quas, "The Lightning Model", arXiv:2101.09383,
https://arxiv.org/abs/2101.09383. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.RandomMatrix.SpectralConcentration
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2101_09383.ClusterCount

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Lightning Model: Box Rescaling Transformation and Uniqueness Trichotomy

Formalization of Lemma 4.3 (``) and Theorem 4.2
(``) of James T. Campbell, Alexandra Deane, and Anthony Quas,
*The Lightning Model* (`Lightning_Model_revise_jtp.tex`,
`arXiv:2101.09383`), establishing that for every $\epsilon > 0$, the number $N_\omega$ of infinite
strongly connected clusters in the Lightning Model is $\mathbb{P}_\epsilon$-almost surely equal to
$0$, $1$, or $\infty$.

## Main declarations

- **Box layers and rescaling transformations**: `boxLayer`, `boxLayer_def`, `mem_boxLayer`,
  `boxScaleFactor`, `boxScaleFactor_def`, `unitClampScale`, `unitClampScale_def`,
  `coe_unitClampScale_of_mem_Icc`, `coordScale`, `coordScale_def`, `coordScale_apply_of_mem`,
  `coordScale_apply_of_notMem`, `boxScaleTransform`, `boxScaleTransform_def`,
  `coe_boxScaleTransform_apply`.
- **Lemma 4.3 (``)**:
  - Part 1 (positivity of rescaled image measure): `vertexMeasure_image_coordScale_pos`,
    `vertexMeasure_image_boxScaleTransform_pos`.
  - Part 2 (strong connectivity of central sub-box $B_n$):
    `box_biConnected_edgeMap_boxScaleTransform`,
    `intLInfBall_subset_strongCluster_edgeMap_boxScaleTransform`.
  - Part 3 (uniform lower bound on no-break probability): `exists_delta_noBreak_boxScaleTransform`.
- **Theorem 4.2 (``)**:
  `exists_numInfStrongClusters_ae_mem_zero_one_top`, `ae_numInfStrongClusters_mem_zero_one_top`.

## Source correspondence

- `Lightning_Model_revise_jtp.tex`:
  - Section 4 (``):
    - Definition of layers $L_i$ and transformation $\Psi_n^\eta$: `boxLayer`, `boxScaleFactor`,
      `coordScale`, `boxScaleTransform`.
    - `` (Lemma 4.3): `vertexMeasure_image_boxScaleTransform_pos`,
      `box_biConnected_edgeMap_boxScaleTransform`,
      `intLInfBall_subset_strongCluster_edgeMap_boxScaleTransform`,
      `exists_delta_noBreak_boxScaleTransform`.
    - `` (Theorem 4.2):
      `exists_numInfStrongClusters_ae_mem_zero_one_top`,
      `ae_numInfStrongClusters_mem_zero_one_top`.

## Formalization Notes

In `` (`Lightning_Model_revise_jtp.tex:730-739`), Part 2 requires $\epsilon < 1$
(failing at $\epsilon = 1$, where $\eta = 0$ and $\Psi_n^0 = \mathrm{id}$), and Part 3 yields
$\delta > 0$ depending on $\epsilon \in (0, 1)$ (vanishing as $\epsilon \to 0^+$). Counterexamples
are proved in `BoxScaleCounterexamples.lean` and documented in `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Relation SimpleGraph Combinatorics.Grid
open scoped ENNReal Topology Pointwise

namespace Papers.arxiv_2101_09383

/-! ### Box Layers and Potential Rescaling Transformations -/

section BoxTransformDefs

/-- The $i$-th concentric layer $L_i = \{v \in \mathbb{Z}^2 : \|v\|_\infty + i = 2n\}$ inside the
box $B_{2n}$. -/
def boxLayer (n i : ℕ) : Set Vertex :=
  {v : Vertex | intLInfNorm v + i = 2 * n}

/-- Definitional unfolding of `boxLayer`. -/
lemma boxLayer_def (n i : ℕ) :
    boxLayer n i = {v : Vertex | intLInfNorm v + i = 2 * n} := rfl

/-- Membership characterization for `boxLayer n i`. -/
@[simp, grind =]
theorem mem_boxLayer (n i : ℕ) (v : Vertex) :
    v ∈ boxLayer n i ↔ intLInfNorm v + i = 2 * n := Iff.rfl

/-- Per-vertex multiplicative scaling factor for $\Psi_n^\eta$, equal to
$(1 - \eta)^{2n - \|a\|_\infty}$ for $a \in B_{2n}$ and $1$ outside $B_{2n}$. -/
noncomputable def boxScaleFactor (n : ℕ) (η : ℝ) (a : Vertex) : ℝ :=
  if a ∈ intLInfBall (0 : Vertex) (2 * n) then (1 - η) ^ (2 * n - intLInfNorm a) else 1

/-- Definitional unfolding of `boxScaleFactor`. -/
lemma boxScaleFactor_def (n : ℕ) (η : ℝ) (a : Vertex) :
    boxScaleFactor n η a =
      if a ∈ intLInfBall (0 : Vertex) (2 * n) then (1 - η) ^ (2 * n - intLInfNorm a) else 1 := rfl

/-- On layer $L_i$, `boxScaleFactor n η a` equals $(1 - \eta)^i$. -/
theorem boxScaleFactor_of_mem_boxLayer {n i : ℕ} (η : ℝ) {a : Vertex}
    (ha : a ∈ boxLayer n i) : boxScaleFactor n η a = (1 - η) ^ i := by
  have hnorm : intLInfNorm a + i = 2 * n := (mem_boxLayer n i a).mp ha
  have hball : a ∈ intLInfBall (0 : Vertex) (2 * n) := by
    rw [mem_intLInfBall, intLInfDist_zero_left]; omega
  simp only [boxScaleFactor, hball, ↓reduceIte]
  congr 1; omega

/-- Outside $B_{2n}$, `boxScaleFactor n η a` equals $1$. -/
theorem boxScaleFactor_of_notMem_ball (n : ℕ) (η : ℝ) {a : Vertex}
    (ha : a ∉ intLInfBall (0 : Vertex) (2 * n)) : boxScaleFactor n η a = 1 := by
  simp [boxScaleFactor, ha]

/-- For $\eta \in [0, 1)$, `boxScaleFactor n η a` lies in $(0, 1]$ for every vertex $a$. -/
theorem boxScaleFactor_pos_and_le_one (n : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (a : Vertex) :
    0 < boxScaleFactor n η a ∧ boxScaleFactor n η a ≤ 1 := by
  simp only [boxScaleFactor]
  split_ifs
  · have hpos : 0 < 1 - η := sub_pos.mpr hη1
    have hle1 : 1 - η ≤ 1 := sub_le_self 1 hη0
    exact ⟨pow_pos hpos _, pow_le_one₀ hpos.le hle1⟩
  · exact ⟨zero_lt_one, le_rfl⟩

/-- Clamped multiplication on `unitInterval` sending $t \mapsto \max(0, \min(1, r t))$. -/
def unitClampScale (r : ℝ) (t : unitInterval) : unitInterval :=
  ⟨max 0 (min 1 (r * (t : ℝ))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Definitional unfolding of `unitClampScale`. -/
lemma unitClampScale_def (r : ℝ) (t : unitInterval) :
    unitClampScale r t =
      ⟨max 0 (min 1 (r * (t : ℝ))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ := rfl

/-- When $0 \le r \le 1$, `unitClampScale r t` has real value $r \cdot t$. -/
@[simp]
theorem coe_unitClampScale_of_mem_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : unitInterval) :
    (unitClampScale r t : ℝ) = r * (t : ℝ) := by
  have hle1 : r * (t : ℝ) ≤ 1 := by nlinarith [t.2.1, t.2.2]
  simp only [unitClampScale]
  rw [min_eq_right hle1, max_eq_right (mul_nonneg hr0 t.2.1)]

/-- Finite-coordinate rescaling on `VertexConfig` scaling $\phi_a$ by $c_a$ for $a \in F$ and
leaving $\phi_a$ unchanged for $a \notin F$. -/
def coordScale (F : Finset Vertex) (c : Vertex → ℝ) (φ : VertexConfig) : VertexConfig :=
  fun a ↦ if a ∈ F then unitClampScale (c a) (φ a) else φ a

/-- Definitional unfolding of `coordScale`. -/
lemma coordScale_def (F : Finset Vertex) (c : Vertex → ℝ) (φ : VertexConfig) :
    coordScale F c φ =
      fun a ↦ if a ∈ F then unitClampScale (c a) (φ a) else φ a := rfl

/-- Evaluation of `coordScale F c φ` at $a \in F$. -/
@[simp]
theorem coordScale_apply_of_mem {F : Finset Vertex} (c : Vertex → ℝ) (φ : VertexConfig)
    {a : Vertex} (ha : a ∈ F) :
    coordScale F c φ a = unitClampScale (c a) (φ a) := by
  simp [coordScale, ha]

/-- Evaluation of `coordScale F c φ` at $a \notin F$. -/
@[simp]
theorem coordScale_apply_of_notMem {F : Finset Vertex} (c : Vertex → ℝ) (φ : VertexConfig)
    {a : Vertex} (ha : a ∉ F) :
    coordScale F c φ a = φ a := by
  simp [coordScale, ha]

/-- The box rescaling transformation $\Psi_n^\eta : \mathbb{V} \to \mathbb{V}$ multiplying $\phi_a$
by $(1 - \eta)^{2n - \|a\|_\infty}$ on $B_{2n}$ and fixing coordinates outside $B_{2n}$. -/
noncomputable def boxScaleTransform (n : ℕ) (η : ℝ) (φ : VertexConfig) : VertexConfig :=
  coordScale (intLInfBall (0 : Vertex) (2 * n)) (boxScaleFactor n η) φ

/-- Definitional unfolding of `boxScaleTransform`. -/
lemma boxScaleTransform_def (n : ℕ) (η : ℝ) (φ : VertexConfig) :
    boxScaleTransform n η φ =
      coordScale (intLInfBall (0 : Vertex) (2 * n)) (boxScaleFactor n η) φ := rfl

/-- For $\eta \in [0, 1)$, `(boxScaleTransform n η φ a : ℝ) = boxScaleFactor n η a * (φ a : ℝ)` for
every vertex $a$. -/
theorem coe_boxScaleTransform_apply (n : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (φ : VertexConfig) (a : Vertex) :
    (boxScaleTransform n η φ a : ℝ) = boxScaleFactor n η a * (φ a : ℝ) := by
  have hc := boxScaleFactor_pos_and_le_one n hη0 hη1 a
  rw [boxScaleTransform_def]
  by_cases ha : a ∈ intLInfBall (0 : Vertex) (2 * n)
  · rw [coordScale_apply_of_mem _ _ ha, coe_unitClampScale_of_mem_Icc hc.1.le hc.2]
  · rw [coordScale_apply_of_notMem _ _ ha, boxScaleFactor_of_notMem_ball n η ha, one_mul]

end BoxTransformDefs

/-! ### Lemma 4.3(1): Finite-Coordinate Rescaling Preserves Positive Measure -/

section MeasurePositivity

private lemma measurable_unitClampScale (r : ℝ) : Measurable (unitClampScale r) :=
  Measurable.subtype_mk
    (measurable_const.max (measurable_const.min (measurable_const.mul measurable_subtype_coe)))

private lemma measurableEmbedding_unitClampScale {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    MeasurableEmbedding (unitClampScale r) := by
  have hinj : Function.Injective (unitClampScale r) := by
    intro t₁ t₂ h
    apply Subtype.ext
    have hval := congrArg (Subtype.val : unitInterval → ℝ) h
    simp only [coe_unitClampScale_of_mem_Icc hr0.le hr1] at hval
    exact mul_left_cancel₀ hr0.ne' hval
  refine ⟨hinj, measurable_unitClampScale r, fun s hs ↦ ?_⟩
  have hval_s : MeasurableSet ((Subtype.val : unitInterval → ℝ) '' s) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs
  have hmul_s : MeasurableSet ((fun x : ℝ ↦ r * x) '' ((Subtype.val : unitInterval → ℝ) '' s)) :=
    (Homeomorph.mulLeft₀ r hr0.ne').measurableEmbedding.measurableSet_image.mpr hval_s
  have hpre : unitClampScale r '' s =
      (Subtype.val : unitInterval → ℝ) ⁻¹'
        ((fun x : ℝ ↦ r * x) '' ((Subtype.val : unitInterval → ℝ) '' s)) := by
    ext t
    simp only [Set.mem_image, Set.mem_preimage, exists_exists_and_eq_and]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, heq ▸ (coe_unitClampScale_of_mem_Icc hr0.le hr1 u).symm⟩,
      fun ⟨u, hu, heq⟩ ↦
        ⟨u, hu, Subtype.ext ((coe_unitClampScale_of_mem_Icc hr0.le hr1 u).trans heq)⟩⟩
  rw [hpre]
  exact measurable_subtype_coe hmul_s

private lemma unitLebesgue_image_unitClampScale {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {B : Set unitInterval} (hB : MeasurableSet B) :
    unitLebesgue (unitClampScale r '' B) = ENNReal.ofReal r * unitLebesgue B := by
  have hB' : MeasurableSet (unitClampScale r '' B) :=
    (measurableEmbedding_unitClampScale hr0 hr1).measurableSet_image.mpr hB
  have hval_img : (Subtype.val : unitInterval → ℝ) '' (unitClampScale r '' B) =
      r • ((Subtype.val : unitInterval → ℝ) '' B) := by
    ext x
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, exists_exists_and_eq_and,
      coe_unitClampScale_of_mem_Icc hr0.le hr1]
  have hmeas_val : ∀ s : Set unitInterval, MeasurableSet s →
      unitLebesgue s = volume ((Subtype.val : unitInterval → ℝ) '' s) := fun s hs ↦ by
    rw [unitLebesgue_def, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr ht)
      volume hs]
  rw [hmeas_val _ hB', hmeas_val _ hB, hval_img,
    Measure.addHaar_smul_of_nonneg volume hr0.le _, Module.finrank_self, pow_one]

private noncomputable def vertexSplitAt (a : Vertex) :
    VertexConfig ≃ᵐ unitInterval × ({b : Vertex // b ≠ a} → unitInterval) where
  toFun φ := (φ a, fun b ↦ φ b.1)
  invFun p b := if h : b = a then p.1 else p.2 ⟨b, h⟩
  left_inv φ := by ext b; by_cases h : b = a <;> simp [h]
  right_inv p := by ext1; · simp
                    · ext ⟨b, hb⟩; simp [hb]
  measurable_toFun :=
    (measurable_pi_apply a).prodMk (measurable_pi_iff.mpr fun b ↦ measurable_pi_apply b.1)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun b ↦ ?_
    by_cases h : b = a
    · convert measurable_fst using 1; ext p; simp [h]
    · convert (measurable_pi_apply (⟨b, h⟩ : {b : Vertex // b ≠ a})).comp measurable_snd using 1
      ext p; simp [h]

private lemma measurePreserving_vertexSplitAt (a : Vertex) :
    MeasurePreserving (vertexSplitAt a) vertexMeasure
      (unitLebesgue.prod (Measure.infinitePi fun _ : {b : Vertex // b ≠ a} ↦ unitLebesgue)) := by
  let S : Set Vertex := {a}
  have hpair := TauCeti.Probability.infinitePi_map_pair_domRestrict
    (fun _ : Vertex ↦ unitLebesgue) (disjoint_compl_right : Disjoint S Sᶜ)
  let e1 : (S → unitInterval) ≃ᵐ unitInterval :=
    { toFun := fun u ↦ u ⟨a, Set.mem_singleton a⟩
      invFun := fun t _ ↦ t
      left_inv := fun u ↦ by ext ⟨b, hb⟩; obtain rfl : b = a := hb; rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_apply _
      measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_id }
  let e2 : ((Sᶜ : Set Vertex) → unitInterval) ≃ᵐ ({b : Vertex // b ≠ a} → unitInterval) :=
    MeasurableEquiv.piCongrLeft (fun _ : {b : Vertex // b ≠ a} ↦ unitInterval)
      (Equiv.refl {b : Vertex // b ≠ a})
  have h1 : (Measure.infinitePi fun i : S ↦ unitLebesgue).map e1 = unitLebesgue :=
    Measure.infinitePi_map_eval (fun _ : S ↦ unitLebesgue) ⟨a, Set.mem_singleton a⟩
  have h2 : (Measure.infinitePi fun i : (Sᶜ : Set Vertex) ↦ unitLebesgue).map e2 =
      Measure.infinitePi fun _ : {b : Vertex // b ≠ a} ↦ unitLebesgue :=
    Measure.infinitePi_map_piCongrLeft (fun _ : {b : Vertex // b ≠ a} ↦ unitLebesgue)
      (Equiv.refl {b : Vertex // b ≠ a})
  have hcomp : vertexSplitAt a = (MeasurableEquiv.prodCongr e1 e2) ∘
      (fun φ : VertexConfig ↦ (S.domRestrict φ, (Sᶜ : Set Vertex).domRestrict φ)) := by
    ext φ <;> rfl
  refine ⟨(vertexSplitAt a).measurable, ?_⟩
  rw [vertexMeasure_def, hcomp,
    ← Measure.map_map (MeasurableEquiv.prodCongr e1 e2).measurable
      ((Measurable.of_eval fun x ↦ measurable_pi_apply x.1).prodMk
        (Measurable.of_eval fun x ↦ measurable_pi_apply x.1)),
    hpair, show (⇑(e1.prodCongr e2)) = Prod.map e1 e2 from rfl,
    ← Measure.map_prod_map _ _ e1.measurable e2.measurable, h1, h2]

private def singleCoordScale (a : Vertex) (r : ℝ) (φ : VertexConfig) : VertexConfig :=
  Function.update φ a (unitClampScale r (φ a))

private lemma measurableSet_and_measure_image_singleCoordScale (a : Vertex) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) {A : Set VertexConfig} (hA : MeasurableSet A) :
    MeasurableSet (singleCoordScale a r '' A) ∧
      vertexMeasure (singleCoordScale a r '' A) = ENNReal.ofReal r * vertexMeasure A := by
  let restMeasure : Measure ({b : Vertex // b ≠ a} → unitInterval) :=
    Measure.infinitePi fun _ : {b : Vertex // b ≠ a} ↦ unitLebesgue
  have : SigmaFinite restMeasure := inferInstance
  let e := vertexSplitAt a
  let T : unitInterval × ({b : Vertex // b ≠ a} → unitInterval) →
      unitInterval × ({b : Vertex // b ≠ a} → unitInterval) :=
    fun p ↦ (unitClampScale r p.1, p.2)
  have hT_emb : MeasurableEmbedding T :=
    (measurableEmbedding_unitClampScale hr0 hr1).prodMap MeasurableEmbedding.id
  have hconj : e '' (singleCoordScale a r '' A) = T '' (e '' A) := by
    ext p; simp only [Set.mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨φ, hφ, heq⟩ ↦ ⟨φ, hφ, ?_⟩, fun ⟨φ, hφ, heq⟩ ↦ ⟨φ, hφ, ?_⟩⟩ <;>
    · subst heq; ext1
      · simp [e, vertexSplitAt, singleCoordScale, T]
      · ext ⟨b, hb⟩; simp [e, vertexSplitAt, singleCoordScale, T, hb]
  have heA : MeasurableSet (e '' A) := e.measurableEmbedding.measurableSet_image.mpr hA
  have hTeA : MeasurableSet (T '' (e '' A)) := hT_emb.measurableSet_image.mpr heA
  have himgA : MeasurableSet (singleCoordScale a r '' A) := by
    have hpre : e ⁻¹' (T '' (e '' A)) = singleCoordScale a r '' A := by
      rw [← hconj]; exact e.injective.preimage_image _
    rw [← hpre]; exact e.measurable hTeA
  refine ⟨himgA, ?_⟩
  have hmp := measurePreserving_vertexSplitAt a
  have hmeas_eq : ∀ S : Set VertexConfig, MeasurableSet S →
      vertexMeasure S = (unitLebesgue.prod restMeasure) (e '' S) := fun S hS ↦ by
    rw [← hmp.map_eq,
      Measure.map_apply e.measurable (e.measurableEmbedding.measurableSet_image.mpr hS),
      e.injective.preimage_image]
  rw [hmeas_eq _ himgA, hmeas_eq _ hA, hconj,
    Measure.prod_apply_symm hTeA, Measure.prod_apply_symm heA]
  have hlint :
      (∫⁻ y, unitLebesgue ((fun x ↦ (x, y)) ⁻¹' (T '' (e '' A))) ∂restMeasure) =
        ∫⁻ y, ENNReal.ofReal r * unitLebesgue ((fun x ↦ (x, y)) ⁻¹' (e '' A)) ∂restMeasure := by
    refine lintegral_congr fun y ↦ ?_
    have hsec_y : (fun x ↦ (x, y)) ⁻¹' (T '' (e '' A)) =
        unitClampScale r '' ((fun x ↦ (x, y)) ⁻¹' (e '' A)) := by
      ext x; simp only [Set.mem_preimage, Set.mem_image, T, Prod.mk.injEq]
      exact ⟨fun ⟨⟨x', y'⟩, hm, hx, hy⟩ ↦ ⟨x', hy ▸ hm, hx⟩,
        fun ⟨x', hm, hx⟩ ↦ ⟨⟨x', y⟩, hm, hx, rfl⟩⟩
    rw [hsec_y, unitLebesgue_image_unitClampScale hr0 hr1 (measurable_prodMk_right heA)]
  have hmeas_sec : Measurable fun y : {b : Vertex // b ≠ a} → unitInterval ↦
      unitLebesgue ((fun x ↦ (x, y)) ⁻¹' (e '' A)) := by
    have hm1 : Measurable fun y : {b : Vertex // b ≠ a} → unitInterval ↦
        ∫⁻ x : unitInterval, (e '' A).indicator
          (1 : unitInterval × ({b : Vertex // b ≠ a} → unitInterval) → ℝ≥0∞) (x, y)
          ∂unitLebesgue :=
      (measurable_const.indicator heA).lintegral_prod_left'
    convert hm1 using 1; ext y
    have hind : (fun x : unitInterval ↦
        (e '' A).indicator
          (1 : unitInterval × ({b : Vertex // b ≠ a} → unitInterval) → ℝ≥0∞) (x, y)) =
        ((fun x : unitInterval ↦ (x, y)) ⁻¹' (e '' A)).indicator 1 := by ext x; rfl
    rw [hind, lintegral_indicator (measurable_prodMk_right heA)]
    simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ]
  rw [hlint, lintegral_const_mul _ hmeas_sec]

private lemma measurableSet_and_measure_image_coordScale (F : Finset Vertex) (c : Vertex → ℝ)
    (hc : ∀ a ∈ F, 0 < c a ∧ c a ≤ 1) {A : Set VertexConfig} (hA : MeasurableSet A) :
    MeasurableSet (coordScale F c '' A) ∧
      vertexMeasure (coordScale F c '' A) = ENNReal.ofReal (∏ a ∈ F, c a) * vertexMeasure A := by
  induction F using Finset.induction_on generalizing A with
  | empty =>
    have hid : coordScale ∅ c = id := by ext φ a; simp
    simp [hid, hA]
  | @insert a F' ha ih =>
    have hc' : ∀ b ∈ F', 0 < c b ∧ c b ≤ 1 := fun b hb ↦ hc b (Finset.mem_insert_of_mem hb)
    have hca := hc a (Finset.mem_insert_self a F')
    have hcomp : coordScale (insert a F') c = singleCoordScale a (c a) ∘ coordScale F' c := by
      ext φ b
      by_cases hba : b = a
      · subst hba; simp [singleCoordScale, ha]
      · by_cases hbF : b ∈ F' <;> simp [singleCoordScale, hba, hbF]
    obtain ⟨hm1, hmeas1⟩ := ih hc' hA
    obtain ⟨hm2, hmeas2⟩ := measurableSet_and_measure_image_singleCoordScale a hca.1 hca.2 hm1
    rw [hcomp, Set.image_comp]; refine ⟨hm2, ?_⟩
    rw [hmeas2, hmeas1, Finset.prod_insert ha, ENNReal.ofReal_mul hca.1.le, mul_assoc]

/-- Finite-coordinate rescaling preserves measurability and positivity of `vertexMeasure`. -/
theorem vertexMeasure_image_coordScale_pos (F : Finset Vertex) (c : Vertex → ℝ)
    (hc : ∀ a ∈ F, 0 < c a ∧ c a ≤ 1) {A : Set VertexConfig} (hA : MeasurableSet A)
    (hpos : 0 < vertexMeasure A) :
    MeasurableSet (coordScale F c '' A) ∧ 0 < vertexMeasure (coordScale F c '' A) := by
  obtain ⟨hm, heq⟩ := measurableSet_and_measure_image_coordScale F c hc hA
  have hprod_pos : 0 < ∏ a ∈ F, c a := Finset.prod_pos fun a ha ↦ (hc a ha).1
  exact ⟨hm, heq ▸ ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hprod_pos).ne' hpos.ne'⟩

/-- **Lemma 4.3(1)** (``): for every $n \in \mathbb{N}$ and $\eta \in (0, 1)$,
the image $\Psi_n^\eta(A)$ of any measurable event $A \subseteq \mathbb{V}$ with
$\lambda(A) > 0$ also has $\lambda(\Psi_n^\eta(A)) > 0$. -/
theorem vertexMeasure_image_boxScaleTransform_pos (n : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {A : Set VertexConfig} (hA : MeasurableSet A) (hpos : 0 < vertexMeasure A) :
    MeasurableSet (boxScaleTransform n η '' A) ∧ 0 < vertexMeasure (boxScaleTransform n η '' A) :=
  vertexMeasure_image_coordScale_pos (intLInfBall (0 : Vertex) (2 * n)) (boxScaleFactor n η)
    (fun a _ ↦ boxScaleFactor_pos_and_le_one n hη0.le hη1 a) hA hpos

end MeasurePositivity

/-! ### Lemma 4.3(2): Central Sub-Box $B_n$ is Strongly Connected -/

section CentralSubboxConnectivity

private lemma eta_mem_Ioo_of_log_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : Real.log (1 / ε) < (n : ℝ)) :
    0 < Real.log (1 / ε) / n ∧ Real.log (1 / ε) / n < 1 := by
  have hlog_pos : 0 < Real.log (1 / ε) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).mpr hε1)
  have hn_pos : (0 : ℝ) < n := hlog_pos.trans hn
  exact ⟨div_pos hlog_pos hn_pos, (div_lt_one hn_pos).mpr hn⟩

private lemma one_sub_eta_pow_lt_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : Real.log (1 / ε) < (n : ℝ)) :
    (1 - Real.log (1 / ε) / n) ^ n < ε := by
  obtain ⟨hη0, hη1⟩ := eta_mem_Ioo_of_log_lt hε0 hε1 hn
  set η : ℝ := Real.log (1 / ε) / n
  have h1 : 1 - η < Real.exp (-η) := by
    have := Real.add_one_lt_exp (neg_ne_zero.mpr hη0.ne'); linarith
  have hn_ne : n ≠ 0 := fun h0 ↦ by
    subst h0; simp at hn; linarith [Real.log_neg hε0 hε1]
  have hpow : (1 - η) ^ n < Real.exp (-η) ^ n :=
    pow_lt_pow_left₀ h1 (sub_nonneg.mpr hη1.le) hn_ne
  have hexp : Real.exp (-η) ^ n = ε := by
    rw [← Real.exp_nat_mul]
    have hmul : (n : ℝ) * -η = -Real.log (1 / ε) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
      dsimp only [η]; field_simp [hn0]
    rw [hmul, Real.exp_neg, one_div, Real.exp_log (inv_pos.mpr hε0), inv_inv]
  exact hpow.trans_eq hexp

private lemma boxScaleTransform_lt_eps_of_mem_ball {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : Real.log (1 / ε) < (n : ℝ)) (φ : VertexConfig) {a : Vertex}
    (ha : a ∈ intLInfBall (0 : Vertex) n) :
    (boxScaleTransform n (Real.log (1 / ε) / n) φ a : ℝ) < ε := by
  obtain ⟨hη0, hη1⟩ := eta_mem_Ioo_of_log_lt hε0 hε1 hn
  set η : ℝ := Real.log (1 / ε) / n
  have ha2n : a ∈ intLInfBall (0 : Vertex) (2 * n) := intLInfBall_mono 0 (by omega) ha
  have hnorm : intLInfNorm a ≤ n := by simpa [mem_intLInfBall, intLInfDist_zero_left] using ha
  have hfac_le : boxScaleFactor n η a ≤ (1 - η) ^ n := by
    simp only [boxScaleFactor, ha2n, ↓reduceIte]
    exact pow_le_pow_of_le_one (sub_nonneg.mpr hη1.le) (sub_le_self 1 hη0.le) (by omega)
  rw [coe_boxScaleTransform_apply n hη0.le hη1]
  have hmul : boxScaleFactor n η a * (φ a : ℝ) ≤ boxScaleFactor n η a := by
    nlinarith [(boxScaleFactor_pos_and_le_one n hη0.le hη1 a).1, (φ a).2.2]
  exact (hmul.trans hfac_le).trans_lt (one_sub_eta_pow_lt_eps hε0 hε1 hn)

private lemma biConnected_adj_edgeMap_of_lt {ε : ℝ} {ψ : VertexConfig} {a b : Vertex}
    (hadj : baseGraph.Adj a b) (ha : (ψ a : ℝ) < ε) (hb : (ψ b : ℝ) < ε) :
    BiConnected (edgeMap ε ψ) a b :=
  ⟨reaches_of_adj ⟨hadj, (edgeMap_apply_eq_true _ _ _).mpr (by linarith [(ψ a).2.1])⟩,
   reaches_of_adj ⟨hadj.symm, (edgeMap_apply_eq_true _ _ _).mpr (by linarith [(ψ b).2.1])⟩⟩

private lemma biConnected_axis_segment {ε : ℝ} {ψ : VertexConfig} {n : ℕ}
    (hψ : ∀ v ∈ intLInfBall (0 : Vertex) n, (ψ v : ℝ) < ε) (idx : Fin 2)
    {base : Vertex} (hbase : base ∈ intLInfBall (0 : Vertex) n) (hbase0 : base idx = 0) :
    ∀ {z : ℤ}, z.natAbs ≤ n →
      BiConnected (edgeMap ε ψ) base (Function.update base idx z) := by
  have hmem : ∀ w : ℤ, w.natAbs ≤ n → Function.update base idx w ∈ intLInfBall (0 : Vertex) n := by
    intro w hw
    rw [mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff] at hbase ⊢
    intro i; by_cases hi : i = idx
    · subst hi; simpa using hw
    · simpa [hi] using hbase i
  have hadj_step : ∀ w₁ w₂ : ℤ, |w₁ - w₂| = 1 →
      baseGraph.Adj (Function.update base idx w₁) (Function.update base idx w₂) := by
    intro w₁ w₂ h1; rw [baseGraph_adj, Fin.sum_univ_two]; fin_cases idx <;> simp [h1]
  have hboth : ∀ k : ℕ, k ≤ n →
      BiConnected (edgeMap ε ψ) base (Function.update base idx (k : ℤ)) ∧
      BiConnected (edgeMap ε ψ) base (Function.update base idx (-(k : ℤ))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : Function.update base idx (0 : ℤ) = base := by
        ext i; by_cases hi : i = idx <;> simp [hi, hbase0]
      simp only [Nat.cast_zero, neg_zero, heq]
      exact ⟨⟨reaches_refl _ _, reaches_refl _ _⟩, ⟨reaches_refl _ _, reaches_refl _ _⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihp, ihn⟩ := ih (by omega)
      have hkp : ((k : ℤ)).natAbs ≤ n := by omega
      have hk1p : (((k + 1 : ℕ) : ℤ)).natAbs ≤ n := by omega
      have hkn : (-(k : ℤ)).natAbs ≤ n := by omega
      have hk1n : (-((k + 1 : ℕ) : ℤ)).natAbs ≤ n := by omega
      exact ⟨biConnected_trans ihp (biConnected_adj_edgeMap_of_lt (hadj_step _ _ (by simp))
          (hψ _ (hmem _ hkp)) (hψ _ (hmem _ hk1p))),
        biConnected_trans ihn (biConnected_adj_edgeMap_of_lt (hadj_step _ _ (by simp))
          (hψ _ (hmem _ hkn)) (hψ _ (hmem _ hk1n)))⟩
  intro z hz
  rcases le_total 0 z with hz0 | hz0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz0; exact (hboth k (by omega)).1
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hz0)
    have hz' : z = -(k : ℤ) := neg_eq_iff_eq_neg.mp hk
    rw [hz'] at hz ⊢; exact (hboth k (by omega)).2

private lemma biConnected_box_of_lt_eps {ε : ℝ} {ψ : VertexConfig} {n : ℕ}
    (hψ : ∀ v ∈ intLInfBall (0 : Vertex) n, (ψ v : ℝ) < ε) {u v : Vertex}
    (hu : u ∈ intLInfBall (0 : Vertex) n) (hv : v ∈ intLInfBall (0 : Vertex) n) :
    BiConnected (edgeMap ε ψ) u v := by
  have hzero : ∀ w ∈ intLInfBall (0 : Vertex) n, BiConnected (edgeMap ε ψ) 0 w := by
    intro w hw
    have hw_norm : intLInfNorm w ≤ n := by simpa [mem_intLInfBall, intLInfDist_zero_left] using hw
    let w1 : Vertex := Function.update (0 : Vertex) 1 (w 1)
    have hw1mem : w1 ∈ intLInfBall (0 : Vertex) n := by
      rw [mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff]
      intro i; fin_cases i <;> simp [w1, (natAbs_le_intLInfNorm w 1).trans hw_norm]
    have hweq : Function.update w1 0 (w 0) = w := by ext i; fin_cases i <;> simp [w1]
    rw [← hweq]
    exact biConnected_trans
      (biConnected_axis_segment hψ 1 (self_mem_intLInfBall 0 n) rfl
        ((natAbs_le_intLInfNorm w 1).trans hw_norm))
      (biConnected_axis_segment hψ 0 hw1mem rfl ((natAbs_le_intLInfNorm w 0).trans hw_norm))
  exact biConnected_trans (biConnected_symm (hzero u hu)) (hzero v hv)

/-- **Lemma 4.3(2)** (``): for $\epsilon \in (0, 1)$, $n > \log(1/\epsilon)$,
and $\eta = \log(1/\epsilon) / n$, every pair of vertices $u, v \in B_n$ is bidirectionally
connected in $f_\epsilon(\Psi_n^\eta(\phi))$ for every $\phi \in \mathbb{V}$. -/
theorem box_biConnected_edgeMap_boxScaleTransform {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : Real.log (1 / ε) < (n : ℝ)) (φ : VertexConfig) {u v : Vertex}
    (hu : u ∈ intLInfBall (0 : Vertex) n) (hv : v ∈ intLInfBall (0 : Vertex) n) :
    BiConnected (edgeMap ε (boxScaleTransform n (Real.log (1 / ε) / n) φ)) u v :=
  biConnected_box_of_lt_eps (fun _ hw ↦ boxScaleTransform_lt_eps_of_mem_ball hε0 hε1 hn φ hw) hu hv

/-- Corollary of Lemma 4.3(2): $B_n$ is contained in the strongly connected cluster of the origin
in $f_\epsilon(\Psi_n^\eta(\phi))$. -/
theorem intLInfBall_subset_strongCluster_edgeMap_boxScaleTransform {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) {n : ℕ} (hn : Real.log (1 / ε) < (n : ℝ)) (φ : VertexConfig) :
    (intLInfBall (0 : Vertex) n : Set Vertex) ⊆
      strongCluster (edgeMap ε (boxScaleTransform n (Real.log (1 / ε) / n) φ)) 0 :=
  fun _ hv ↦ box_biConnected_edgeMap_boxScaleTransform hε0 hε1 hn φ
    (self_mem_intLInfBall 0 n) hv

end CentralSubboxConnectivity

/-! ### Lemma 4.3(3): Uniform Positive Lower Bound on No-Break Probability -/

section NoBreakLowerBound

private lemma log_inv_lt_of_inv_lt {ε : ℝ} (hε0 : 0 < ε) {n : ℕ}
    (hn : 1 / ε < (n : ℝ)) : Real.log (1 / ε) < (n : ℝ) := by
  rw [one_div] at hn ⊢
  have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hε0); linarith

private lemma intLInfNorm_sub_le_one_of_baseGraph_adj {a b : Vertex} (hab : baseGraph.Adj a b) :
    intLInfNorm a ≤ intLInfNorm b + 1 ∧ intLInfNorm b ≤ intLInfNorm a + 1 := by
  rw [baseGraph_adj, Fin.sum_univ_two] at hab
  simp only [Int.abs_eq_natAbs] at hab
  have hab' : (a 0 - b 0).natAbs + (a 1 - b 1).natAbs = 1 := by exact_mod_cast hab
  have ha0 := natAbs_le_intLInfNorm a 0; have ha1 := natAbs_le_intLInfNorm a 1
  have hb0 := natAbs_le_intLInfNorm b 0; have hb1 := natAbs_le_intLInfNorm b 1
  constructor <;>
  · rw [intLInfNorm_le_iff]; intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega

private lemma edge_preserved_if_not_outer_outward {ε : ℝ} (hε0 : 0 < ε) {n : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (φ : VertexConfig) {a b : Vertex} (hab : baseGraph.Adj a b)
    (hopen : edgeMap ε φ ⟨(a, b), hab⟩ = true)
    (hnot_outer : ¬(intLInfNorm a + 1 = intLInfNorm b ∧ intLInfNorm b ≤ 2 * n ∧
      (2 * n - intLInfNorm b : ℝ) < 1 / ε)) :
    edgeMap ε (boxScaleTransform n η φ) ⟨(a, b), hab⟩ = true := by
  rw [edgeMap_apply_eq_true] at hopen ⊢
  rw [coe_boxScaleTransform_apply n hη0.le hη1, coe_boxScaleTransform_apply n hη0.le hη1]
  have h1m_pos : 0 < 1 - η := sub_pos.mpr hη1
  have h1m_le1 : 1 - η ≤ 1 := sub_le_self 1 hη0.le
  obtain ⟨hdiff1, hdiff2⟩ := intLInfNorm_sub_le_one_of_baseGraph_adj hab
  by_cases hcase1 : intLInfNorm b ≤ intLInfNorm a
  · have hfac_le : boxScaleFactor n η b ≤ boxScaleFactor n η a := by
      simp only [boxScaleFactor, mem_intLInfBall, intLInfDist_zero_left]
      split_ifs with hb ha
      · exact pow_le_pow_of_le_one h1m_pos.le h1m_le1 (by omega)
      · exact pow_le_one₀ h1m_pos.le h1m_le1
      · omega
      · exact le_rfl
    have hfac := boxScaleFactor_pos_and_le_one n hη0.le hη1 a
    nlinarith [(φ b).2.1, hfac.1, hfac.2]
  · have hinc : intLInfNorm a + 1 = intLInfNorm b := by omega
    by_cases hb2n : intLInfNorm b ≤ 2 * n
    · have hi_ge : 1 / ε ≤ ((2 * n - intLInfNorm b : ℕ) : ℝ) :=
        not_lt.mp fun hlt ↦ hnot_outer ⟨hinc, hb2n, by
          rwa [Nat.cast_sub hb2n, Nat.cast_mul, Nat.cast_ofNat] at hlt⟩
      set i : ℕ := 2 * n - intLInfNorm b
      have ha2n : intLInfNorm a ≤ 2 * n := by omega
      have hfa : boxScaleFactor n η a = (1 - η) ^ (i + 1) := by
        simp only [boxScaleFactor, mem_intLInfBall, intLInfDist_zero_left, ha2n, ↓reduceIte]
        congr 1; omega
      have hfb : boxScaleFactor n η b = (1 - η) ^ i := by
        simp only [boxScaleFactor, mem_intLInfBall, intLInfDist_zero_left, hb2n, ↓reduceIte]; rfl
      rw [hfa, hfb]
      have hcb_pos : 0 < (1 - η) ^ i := pow_pos h1m_pos i
      have hstep1 : (1 - η) ^ i * (φ b : ℝ) < (1 - η) ^ i * ((φ a : ℝ) + ε) :=
        mul_lt_mul_of_pos_left hopen hcb_pos
      have hinv1 : 1 + η ≤ (1 - η)⁻¹ := by
        rw [le_inv_comm₀ (by linarith) h1m_pos]
        by_contra hlt; push Not at hlt
        have hmul := mul_lt_mul_of_pos_left hlt (by linarith : 0 < 1 + η)
        rw [mul_inv_cancel₀ (by linarith : 1 + η ≠ 0)] at hmul
        have hsq : (1 + η) * (1 - η) = 1 - η ^ 2 := by ring
        nlinarith [sq_nonneg η]
      have hbern : 1 + (i : ℝ) * η ≤ ((1 - η)⁻¹) ^ i :=
        (one_add_mul_le_pow (by linarith) i).trans (pow_le_pow_left₀ (by linarith) hinv1 i)
      have hi_mul : 1 ≤ ε * (i : ℝ) := by have := (div_le_iff₀ hε0).mp hi_ge; linarith
      have hbracket : η * (φ a : ℝ) ≤ ε * (((1 - η) ^ i)⁻¹ - 1) := by
        have h1 : η * (φ a : ℝ) ≤ η := by nlinarith [(φ a).2.2]
        have h2 : η ≤ ε * ((i : ℝ) * η) := by nlinarith
        have h3 : ε * ((i : ℝ) * η) ≤ ε * (((1 - η) ^ i)⁻¹ - 1) := by
          rw [← inv_pow]; nlinarith
        exact h1.trans (h2.trans h3)
      have hmul_cb := mul_le_mul_of_nonneg_left hbracket hcb_pos.le
      have hcancel : (1 - η) ^ i * (ε * (((1 - η) ^ i)⁻¹ - 1)) = ε - (1 - η) ^ i * ε := by
        have hne : (1 - η) ^ i ≠ 0 := hcb_pos.ne'; field_simp [hne]
      rw [pow_succ]; linarith
    · have ha_ge : 2 * n ≤ intLInfNorm a := by
        have hlt : 2 * n < intLInfNorm b := Nat.lt_of_not_ge hb2n
        rw [← hinc] at hlt; exact Nat.le_of_lt_succ hlt
      have hfa1 : boxScaleFactor n η a = 1 := by
        simp only [boxScaleFactor, mem_intLInfBall, intLInfDist_zero_left]
        split_ifs with ha
        · have hzero : 2 * n - intLInfNorm a = 0 := by omega
          rw [hzero, pow_zero]
        · rfl
      have hb_not : b ∉ intLInfBall (0 : Vertex) (2 * n) := by
        rw [mem_intLInfBall, intLInfDist_zero_left]; exact hb2n
      rw [hfa1, boxScaleFactor_of_notMem_ball n η hb_not]; linarith

private lemma vertexMeasure_edge_broken_le {ε : ℝ} (hε0 : 0 < ε) {n : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {a b : Vertex} (hab : baseGraph.Adj a b)
    (hinc : intLInfNorm a + 1 = intLInfNorm b) (hb2n : intLInfNorm b ≤ 2 * n) :
    vertexMeasure {φ : VertexConfig |
      edgeMap ε φ ⟨(a, b), hab⟩ = true ∧
      edgeMap ε (boxScaleTransform n η φ) ⟨(a, b), hab⟩ = false} ≤
      ENNReal.ofReal (η / 2) := by
  have hab_ne : a ≠ b := fun h ↦ by subst h; omega
  set i : ℕ := 2 * n - intLInfNorm b
  have ha2n : intLInfNorm a ≤ 2 * n := by omega
  have hfa : boxScaleFactor n η a = (1 - η) ^ (i + 1) := by
    simp only [boxScaleFactor, mem_intLInfBall, intLInfDist_zero_left, ha2n, ↓reduceIte]
    congr 1; omega
  have hfb : boxScaleFactor n η b = (1 - η) ^ i := by
    simp only [boxScaleFactor, mem_intLInfBall, intLInfDist_zero_left, hb2n, ↓reduceIte]; rfl
  let R : Set (unitInterval × unitInterval) :=
    {p | (1 - η) * (p.1 : ℝ) + ε ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) < (p.1 : ℝ) + ε}
  have hsub : {φ : VertexConfig |
      edgeMap ε φ ⟨(a, b), hab⟩ = true ∧
      edgeMap ε (boxScaleTransform n η φ) ⟨(a, b), hab⟩ = false} ⊆
      (fun φ : VertexConfig ↦ (φ a, φ b)) ⁻¹' R := by
    intro φ ⟨hopen, hclosed⟩
    rw [edgeMap_apply_eq_true] at hopen
    rw [edgeMap_apply_eq_false, coe_boxScaleTransform_apply n hη0.le hη1,
      coe_boxScaleTransform_apply n hη0.le hη1, hfa, hfb, pow_succ] at hclosed
    refine ⟨le_of_mul_le_mul_left ?_ (pow_pos (sub_pos.mpr hη1) i), hopen⟩
    dsimp only at *
    have hpow_le : (1 - η) ^ i ≤ 1 := pow_le_one₀ (sub_pos.mpr hη1).le (sub_le_self 1 hη0.le)
    nlinarith [hpow_le, hε0]
  have hR_meas : MeasurableSet R :=
    (measurableSet_le
      ((measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).add_const ε)
      (measurable_subtype_coe.comp measurable_snd)).inter
      (measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
        ((measurable_subtype_coe.comp measurable_fst).add_const ε))
  have hmap : vertexMeasure.map (fun φ : VertexConfig ↦ (φ a, φ b)) =
      unitLebesgue.prod unitLebesgue := by
    rw [vertexMeasure_def]
    exact Measure.infinitePi_map_eval_prod (P := fun _ : Vertex ↦ unitLebesgue) hab_ne
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply ((measurable_pi_apply a).prodMk (measurable_pi_apply b)) hR_meas,
    hmap, Measure.prod_apply hR_meas]
  have hsec : ∀ s : unitInterval,
      unitLebesgue (Prod.mk s ⁻¹' R) ≤ ENNReal.ofReal (η * (s : ℝ)) := fun s ↦ by
    calc unitLebesgue (Prod.mk s ⁻¹' R)
      _ ≤ unitLebesgue ((Subtype.val : unitInterval → ℝ) ⁻¹'
            Set.Ico ((1 - η) * (s : ℝ) + ε) ((s : ℝ) + ε)) := measure_mono fun _ ht ↦ ht
      _ = (volume.restrict (Set.Icc (0 : ℝ) 1))
            (Set.Ico ((1 - η) * (s : ℝ) + ε) ((s : ℝ) + ε)) := by
          rw [← Measure.map_apply measurable_subtype_coe measurableSet_Ico, map_coe_unitLebesgue]
      _ ≤ volume (Set.Ico ((1 - η) * (s : ℝ) + ε) ((s : ℝ) + ε)) := by
          rw [Measure.restrict_apply measurableSet_Ico]; exact measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal (((s : ℝ) + ε) - ((1 - η) * (s : ℝ) + ε)) := Real.volume_Ico
      _ ≤ ENNReal.ofReal (η * (s : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
  refine (lintegral_mono hsec).trans ?_
  have hint_eq : ∫⁻ s : unitInterval, ENNReal.ofReal (η * (s : ℝ)) ∂unitLebesgue =
      ENNReal.ofReal (∫ s : unitInterval, η * (s : ℝ) ∂unitLebesgue) := by
    refine (ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound (f := fun s : unitInterval ↦ η * (s : ℝ))
        (measurable_const.mul measurable_subtype_coe).aestronglyMeasurable η
        (Filter.Eventually.of_forall fun s ↦ ?_))
      (Filter.Eventually.of_forall fun s ↦ mul_nonneg hη0.le s.2.1)).symm
    rw [Real.norm_of_nonneg (mul_nonneg hη0.le s.2.1)]; nlinarith [s.2.2]
  rw [hint_eq]; refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_unitLebesgue (fun x : ℝ ↦ η * x), intervalIntegral.integral_const_mul, integral_id]
  norm_num; linarith

private lemma measurable_boxScaleTransform (n : ℕ) (η : ℝ) :
    Measurable (boxScaleTransform n η) := by
  refine measurable_pi_iff.mpr fun v ↦ ?_
  by_cases hv : v ∈ intLInfBall (0 : Vertex) (2 * n)
  · have hm : Measurable fun φ : VertexConfig ↦ unitClampScale (boxScaleFactor n η v) (φ v) :=
      (measurable_unitClampScale (boxScaleFactor n η v)).comp (measurable_pi_apply v)
    convert hm using 1; ext φ; simp [boxScaleTransform_def, hv]
  · convert (measurable_pi_apply v : Measurable fun φ : VertexConfig ↦ φ v) using 1
    ext φ; simp [boxScaleTransform_def, hv]

private lemma measurableSet_edgeMap_le_boxScaleTransform (ε : ℝ) (n : ℕ) (η : ℝ) :
    MeasurableSet {φ : VertexConfig | edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n η φ)} := by
  have heq : {φ : VertexConfig | edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n η φ)} =
      ⋂ e : DirEdge, ({φ : VertexConfig | edgeMap ε φ e = true}ᶜ ∪
        {φ : VertexConfig | edgeMap ε (boxScaleTransform n η φ) e = true}) := by
    ext φ; simp only [Set.mem_ofPred_eq, edgeConfig_le_iff, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, imp_iff_not_or]
  rw [heq]
  exact .iInter fun e ↦ MeasurableSet.union
    ((measurable_edgeMap ε) ((measurableSet_singleton true).preimage (measurable_pi_apply e))).compl
    (((measurable_edgeMap ε).comp (measurable_boxScaleTransform n η))
      ((measurableSet_singleton true).preimage (measurable_pi_apply e)))

private lemma intLInfNorm_vec2_eq_left {x y : ℤ} (h : y.natAbs ≤ x.natAbs) :
    intLInfNorm ![x, y] = x.natAbs :=
  le_antisymm (intLInfNorm_le_iff.mpr fun i ↦ by fin_cases i <;> simp [h])
    (natAbs_le_intLInfNorm ![x, y] 0)

private lemma intLInfNorm_vec2_eq_right {x y : ℤ} (h : x.natAbs ≤ y.natAbs) :
    intLInfNorm ![x, y] = y.natAbs :=
  le_antisymm (intLInfNorm_le_iff.mpr fun i ↦ by fin_cases i <;> simp [h])
    (natAbs_le_intLInfNorm ![x, y] 1)

private lemma classify_outer_outward_edge {n M₀ : ℕ} (hM : M₀ + 1 ≤ n) {a b : Vertex}
    (hab : baseGraph.Adj a b) (hinc : intLInfNorm a + 1 = intLInfNorm b)
    (hb2n : intLInfNorm b ≤ 2 * n) (hlayer : 2 * n - intLInfNorm b ≤ M₀) :
    let N : ℤ := (2 * n : ℤ)
    let K : ℤ := N - (M₀ : ℤ) - 1
    let cornerCoord : Finset ℤ := Finset.Icc (-N) (-K) ∪ Finset.Icc K N
    let sideCoord : Finset ℤ := Finset.Ioo (-K) K
    (b 0 ∈ cornerCoord ∧ b 1 ∈ cornerCoord) ∨
    (b 1 ∈ sideCoord ∧ a 1 = b 1 ∧
      ((K + 1 ≤ b 0 ∧ b 0 ≤ N ∧ a 0 = b 0 - 1) ∨
       (-N ≤ b 0 ∧ b 0 ≤ -(K + 1) ∧ a 0 = b 0 + 1))) ∨
    (b 0 ∈ sideCoord ∧ a 0 = b 0 ∧
      ((K + 1 ≤ b 1 ∧ b 1 ≤ N ∧ a 1 = b 1 - 1) ∨
       (-N ≤ b 1 ∧ b 1 ≤ -(K + 1) ∧ a 1 = b 1 + 1))) := by
  intro N K cornerCoord sideCoord
  set na : ℕ := intLInfNorm a
  set nb : ℕ := intLInfNorm b
  have hna0 : (a 0).natAbs ≤ na := natAbs_le_intLInfNorm a 0
  have hna1 : (a 1).natAbs ≤ na := natAbs_le_intLInfNorm a 1
  have hnb0 : (b 0).natAbs ≤ nb := natAbs_le_intLInfNorm b 0
  have hnb1 : (b 1).natAbs ≤ nb := natAbs_le_intLInfNorm b 1
  have hK_pos : 1 ≤ K := by omega
  have hb0_le : (b 0).natAbs ≤ 2 * n := hnb0.trans hb2n
  have hb1_le : (b 1).natAbs ≤ 2 * n := hnb1.trans hb2n
  have h_mem_corner_iff : ∀ z : ℤ, z.natAbs ≤ 2 * n → (z ∈ cornerCoord ↔ K ≤ (z.natAbs : ℤ)) :=
    fun z hz ↦ by simp only [cornerCoord, Finset.mem_union, Finset.mem_Icc]; omega
  have h_mem_side_iff : ∀ z : ℤ, (z ∈ sideCoord ↔ (z.natAbs : ℤ) < K) :=
    fun z ↦ by simp only [sideCoord, Finset.mem_Ioo]; omega
  rw [baseGraph_adj, Fin.sum_univ_two] at hab
  simp only [Int.abs_eq_natAbs] at hab
  have hab' : (a 0 - b 0).natAbs + (a 1 - b 1).natAbs = 1 := by exact_mod_cast hab
  by_cases hc0 : b 0 ∈ cornerCoord
  · by_cases hc1 : b 1 ∈ cornerCoord
    · exact Or.inl ⟨hc0, hc1⟩
    · refine Or.inr (Or.inl ?_)
      have hs1 : b 1 ∈ sideCoord := (h_mem_side_iff (b 1)).mpr
        (not_le.mp fun hle ↦ hc1 ((h_mem_corner_iff (b 1) hb1_le).mpr hle))
      have hb1_lt : ((b 1).natAbs : ℤ) < K := (h_mem_side_iff (b 1)).mp hs1
      have hnorm_b : nb = (b 0).natAbs := by
        obtain ⟨i, hi⟩ := exists_natAbs_eq_intLInfNorm (by omega : 0 < 2) b
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hi <;> omega
      refine ⟨hs1, by omega, ?_⟩
      by_cases hpos0 : 0 ≤ b 0
      · left; exact ⟨by omega, by omega, by omega⟩
      · right; exact ⟨by omega, by omega, by omega⟩
  · refine Or.inr (Or.inr ?_)
    have hs0 : b 0 ∈ sideCoord := (h_mem_side_iff (b 0)).mpr
      (not_le.mp fun hle ↦ hc0 ((h_mem_corner_iff (b 0) hb0_le).mpr hle))
    have hb0_lt : ((b 0).natAbs : ℤ) < K := (h_mem_side_iff (b 0)).mp hs0
    have hnorm_b : nb = (b 1).natAbs := by
      obtain ⟨i, hi⟩ := exists_natAbs_eq_intLInfNorm (by omega : 0 < 2) b
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hi <;> omega
    refine ⟨hs0, by omega, ?_⟩
    by_cases hpos1 : 0 ≤ b 1
    · left; exact ⟨by omega, by omega, by omega⟩
    · right; exact ⟨by omega, by omega, by omega⟩

private lemma noBreak_prob_ge_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : 1 / ε < (n : ℝ))
    (hbase : 0 ≤ 1 - ((Nat.floor (1 / ε) + 1 : ℕ) : ℝ) * (Real.log (1 / ε) / n / 2)) :
    let M₀ : ℕ := Nat.floor (1 / ε)
    let η : ℝ := Real.log (1 / ε) / n
    ENNReal.ofReal ((1 - ((M₀ + 1 : ℕ) : ℝ) * (η / 2)) ^ (16 * n) -
      16 * (((M₀ + 2 : ℕ) : ℝ) ^ 2) * (η / 2)) ≤
      vertexMeasure {φ : VertexConfig | edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n η φ)} := by
  intro M₀ η
  classical
  have hlog_lt : Real.log (1 / ε) < (n : ℝ) := log_inv_lt_of_inv_lt hε0 hn
  obtain ⟨hη0, hη1⟩ := eta_mem_Ioo_of_log_lt hε0 hε1 hlog_lt
  have hM0_le : (M₀ : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
  have hM1_le_n : M₀ + 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_lt.mp (hM0_le.trans_lt hn))
  let N : ℤ := (2 * n : ℤ)
  let K : ℤ := N - (M₀ : ℤ) - 1
  have hK_pos : 1 ≤ K := by omega
  let cornerCoord : Finset ℤ := Finset.Icc (-N) (-K) ∪ Finset.Icc K N
  let sideCoord : Finset ℤ := Finset.Ioo (-K) K
  let Vcorner : Finset Vertex := (cornerCoord ×ˢ cornerCoord).image fun p ↦ ![p.1, p.2]
  let EcornerRaw : Finset DirEdge :=
    Vcorner.biUnion fun b ↦ (SimpleGraph.intLatticeNeighbors b).attach.image fun a ↦
      ⟨(a.1, b), (SimpleGraph.mem_intLatticeNeighbors.mp a.2).symm⟩
  let Ecorner : Finset DirEdge :=
    EcornerRaw.filter fun e ↦ intLInfNorm e.1.1 + 1 = intLInfNorm e.1.2 ∧ intLInfNorm e.1.2 ≤ 2 * n
  let sliceVerts : Fin 4 × sideCoord → Finset Vertex := fun ⟨d, t⟩ ↦
    match d with
    | 0 => (Finset.Icc K N).image fun x ↦ ![x, t.1]
    | 1 => (Finset.Icc (-N) (-K)).image fun x ↦ ![x, t.1]
    | 2 => (Finset.Icc K N).image fun y ↦ ![t.1, y]
    | 3 => (Finset.Icc (-N) (-K)).image fun y ↦ ![t.1, y]
  let sliceEdges : Fin 4 × sideCoord → Finset DirEdge := fun ⟨d, t⟩ ↦
    match d with
    | 0 => (Finset.Icc (K + 1) N).image fun x ↦
        ⟨(![x - 1, t.1], ![x, t.1]), by rw [baseGraph_adj, Fin.sum_univ_two]; simp⟩
    | 1 => (Finset.Icc (K + 1) N).image fun x ↦
        ⟨(![-(x - 1), t.1], ![-x, t.1]), by rw [baseGraph_adj, Fin.sum_univ_two]; simp⟩
    | 2 => (Finset.Icc (K + 1) N).image fun y ↦
        ⟨(![t.1, y - 1], ![t.1, y]), by rw [baseGraph_adj, Fin.sum_univ_two]; simp⟩
    | 3 => (Finset.Icc (K + 1) N).image fun y ↦
        ⟨(![t.1, -(y - 1)], ![t.1, -y]), by rw [baseGraph_adj, Fin.sum_univ_two]; simp⟩
  let brokenEdge : DirEdge → Set VertexConfig := fun e ↦
    {φ : VertexConfig | edgeMap ε φ e = true ∧ edgeMap ε (boxScaleTransform n η φ) e = false}
  have hbroken_meas : ∀ e : DirEdge, MeasurableSet (brokenEdge e) := fun e ↦
    ((measurable_edgeMap ε) ((measurableSet_singleton true).preimage (measurable_pi_apply e))).inter
      (((measurable_edgeMap ε).comp (measurable_boxScaleTransform n η))
        ((measurableSet_singleton false).preimage (measurable_pi_apply e)))
  have hslice_edge_cond : ∀ (idx : Fin 4 × sideCoord) (e : DirEdge), e ∈ sliceEdges idx →
      intLInfNorm e.1.1 + 1 = intLInfNorm e.1.2 ∧ intLInfNorm e.1.2 ≤ 2 * n ∧
      e.1.1 ∈ sliceVerts idx ∧ e.1.2 ∈ sliceVerts idx := by
    rintro ⟨d, t⟩ e hes
    have ht_lt : ((t.1).natAbs : ℤ) < K := by have := Finset.mem_Ioo.mp t.2; omega
    fin_cases d <;>
    · simp only [sliceEdges, Finset.mem_image, Finset.mem_Icc] at hes
      obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hes
      refine ⟨?_, ?_, ?_, ?_⟩
      · first
        | rw [intLInfNorm_vec2_eq_left (by omega), intLInfNorm_vec2_eq_left (by omega)]; omega
        | rw [intLInfNorm_vec2_eq_right (by omega), intLInfNorm_vec2_eq_right (by omega)]; omega
      · rw [intLInfNorm_le_iff]; intro i; fin_cases i <;> simp <;> omega
      · simp only [sliceVerts, Finset.mem_image, Finset.mem_Icc]
        first
        | exact ⟨z - 1, ⟨by omega, by omega⟩, rfl⟩
        | exact ⟨-(z - 1), ⟨by omega, by omega⟩, by ext i; fin_cases i <;> simp⟩
      · simp only [sliceVerts, Finset.mem_image, Finset.mem_Icc]
        first
        | exact ⟨z, ⟨by omega, by omega⟩, rfl⟩
        | exact ⟨-z, ⟨by omega, by omega⟩, by ext i; fin_cases i <;> simp⟩
  have hbroken_le : ∀ e : DirEdge,
      (e ∈ Ecorner ∨ ∃ idx : Fin 4 × sideCoord, e ∈ sliceEdges idx) →
      vertexMeasure (brokenEdge e) ≤ ENNReal.ofReal (η / 2) := by
    intro e he
    have hcond : intLInfNorm e.1.1 + 1 = intLInfNorm e.1.2 ∧ intLInfNorm e.1.2 ≤ 2 * n := by
      rcases he with hec | ⟨idx, hes⟩
      · exact (Finset.mem_filter.mp hec).2
      · exact ⟨(hslice_edge_cond idx e hes).1, (hslice_edge_cond idx e hes).2.1⟩
    exact vertexMeasure_edge_broken_le hε0 hη0 hη1 e.2 hcond.1 hcond.2
  have hEcorner_card : Ecorner.card ≤ 16 * (M₀ + 2) ^ 2 := by
    have hcc : cornerCoord.card ≤ 2 * (M₀ + 2) :=
      (Finset.card_union_le _ _).trans (by simp only [Int.card_Icc]; omega)
    have hVc : Vcorner.card ≤ (2 * (M₀ + 2)) ^ 2 := by
      calc Vcorner.card
        _ ≤ (cornerCoord ×ˢ cornerCoord).card := Finset.card_image_le
        _ = cornerCoord.card * cornerCoord.card := Finset.card_product _ _
        _ ≤ (2 * (M₀ + 2)) * (2 * (M₀ + 2)) := Nat.mul_le_mul hcc hcc
        _ = (2 * (M₀ + 2)) ^ 2 := by ring
    calc Ecorner.card
      _ ≤ EcornerRaw.card := Finset.card_filter_le _ _
      _ ≤ ∑ b ∈ Vcorner, ((SimpleGraph.intLatticeNeighbors b).attach.image fun a ↦
            (⟨(a.1, b), (SimpleGraph.mem_intLatticeNeighbors.mp a.2).symm⟩ : DirEdge)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ b ∈ Vcorner, (SimpleGraph.intLatticeNeighbors b).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans (by simp)
      _ = ∑ _ ∈ Vcorner, 4 := Finset.sum_congr rfl fun b _ ↦ SimpleGraph.card_intLatticeNeighbors b
      _ = Vcorner.card * 4 := by simp
      _ ≤ (2 * (M₀ + 2)) ^ 2 * 4 := Nat.mul_le_mul_right 4 hVc
      _ = 16 * (M₀ + 2) ^ 2 := by ring
  let BadCorner : Set VertexConfig := ⋃ e ∈ Ecorner, brokenEdge e
  have hBadCorner_le : vertexMeasure BadCorner ≤
      ENNReal.ofReal (16 * (((M₀ + 2 : ℕ) : ℝ) ^ 2) * (η / 2)) := by
    refine (measure_biUnion_finset_le Ecorner brokenEdge).trans ?_
    refine (Finset.sum_le_sum fun e he ↦ hbroken_le e (Or.inl he)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_r : (Ecorner.card : ℝ) ≤ 16 * (((M₀ + 2 : ℕ) : ℝ) ^ 2) := by
      exact_mod_cast hEcorner_card
    nlinarith
  let BadSlice : Fin 4 × sideCoord → Set VertexConfig :=
    fun idx ↦ ⋃ e ∈ sliceEdges idx, brokenEdge e
  let GoodSlice : Fin 4 × sideCoord → Set VertexConfig := fun idx ↦ (BadSlice idx)ᶜ
  have hBadSlice_meas : ∀ idx, MeasurableSet (BadSlice idx) := fun idx ↦
    .biUnion (sliceEdges idx).countable_toSet fun e _ ↦ hbroken_meas e
  have hBadSlice_le : ∀ idx, vertexMeasure (BadSlice idx) ≤
      ENNReal.ofReal (((M₀ + 1 : ℕ) : ℝ) * (η / 2)) := by
    intro idx
    have hcard_s : (sliceEdges idx).card ≤ M₀ + 1 := by
      rcases idx with ⟨d, t⟩
      fin_cases d <;> · refine Finset.card_image_le.trans ?_; simp only [Int.card_Icc]; omega
    refine (measure_biUnion_finset_le (sliceEdges idx) brokenEdge).trans ?_
    refine (Finset.sum_le_sum fun e he ↦ hbroken_le e (Or.inr ⟨idx, he⟩)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_r : ((sliceEdges idx).card : ℝ) ≤ ((M₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_s
    nlinarith
  have hGoodSlice_ge : ∀ idx,
      ENNReal.ofReal (1 - ((M₀ + 1 : ℕ) : ℝ) * (η / 2)) ≤ vertexMeasure (GoodSlice idx) := by
    intro idx
    rw [measure_compl (hBadSlice_meas idx) (measure_ne_top vertexMeasure _), measure_univ]
    have hle := hBadSlice_le idx
    by_cases h1 : 1 - ((M₀ + 1 : ℕ) : ℝ) * (η / 2) ≤ 0
    · rw [ENNReal.ofReal_of_nonpos h1]; exact zero_le
    · push Not at h1
      rw [← ENNReal.ofReal_one, ← (ENNReal.ofReal_sub (1 : ℝ) (by positivity)).symm]
      exact tsub_le_tsub le_rfl hle
  have hdisj_verts : Pairwise (Function.onFun Disjoint sliceVerts) := by
    rintro ⟨d₁, t₁⟩ ⟨d₂, t₂⟩ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    have hmem_prop : ∀ (d : Fin 4) (t : sideCoord) (w : Vertex), w ∈ sliceVerts (d, t) →
        match d with
        | 0 => K ≤ w 0 ∧ w 0 ≤ N ∧ w 1 = t.1
        | 1 => -N ≤ w 0 ∧ w 0 ≤ -K ∧ w 1 = t.1
        | 2 => w 0 = t.1 ∧ K ≤ w 1 ∧ w 1 ≤ N
        | 3 => w 0 = t.1 ∧ -N ≤ w 1 ∧ w 1 ≤ -K := by
      intro d t w hw
      fin_cases d <;>
      · simp only [sliceVerts, Finset.mem_image, Finset.mem_Icc] at hw
        obtain ⟨z, hz, rfl⟩ := hw; simp [hz]
    have ht_ne : d₁ = d₂ → t₁.1 ≠ t₂.1 := fun hd h ↦ hne (Prod.ext hd (Subtype.ext h))
    have hp1 := hmem_prop d₁ t₁ v hv1; have hp2 := hmem_prop d₂ t₂ v hv2
    have ht1 := Finset.mem_Ioo.mp t₁.2; have ht2 := Finset.mem_Ioo.mp t₂.2
    fin_cases d₁ <;> fin_cases d₂ <;> simp only [forall_true_left] at hp1 hp2 ht_ne
    all_goals omega
  have hindep_blocks : iIndepFun
      (fun (idx : Fin 4 × sideCoord) (φ : VertexConfig) (v : sliceVerts idx) ↦ φ v.1)
      vertexMeasure :=
    iIndepFun_eval_vertexMeasure.finsets_comp
      (fun v ↦ (measurable_pi_apply v).aemeasurable) sliceVerts hdisj_verts
  have hGood_meas_comap : ∀ idx : Fin 4 × sideCoord,
      MeasurableSet[MeasurableSpace.comap
        (fun (φ : VertexConfig) (v : sliceVerts idx) ↦ φ v.1) MeasurableSpace.pi]
        (GoodSlice idx) := by
    intro idx
    let S_block : Set ((v : sliceVerts idx) → unitInterval) :=
      {u | ∀ e ∈ sliceEdges idx,
        ∀ (he1 : e.1.1 ∈ sliceVerts idx) (he2 : e.1.2 ∈ sliceVerts idx),
        ¬((u ⟨e.1.2, he2⟩ : ℝ) < (u ⟨e.1.1, he1⟩ : ℝ) + ε ∧
          (boxScaleTransform n η (fun w ↦ if hw : w ∈ sliceVerts idx then u ⟨w, hw⟩ else 0)
            e.1.1 : ℝ) + ε ≤
            (boxScaleTransform n η (fun w ↦ if hw : w ∈ sliceVerts idx then u ⟨w, hw⟩ else 0)
              e.1.2 : ℝ))}
    have hS_meas : MeasurableSet S_block := by
      have heq : S_block = ⋂ e ∈ sliceEdges idx, ⋂ (he1 : e.1.1 ∈ sliceVerts idx),
          ⋂ (he2 : e.1.2 ∈ sliceVerts idx),
          ({u : (v : sliceVerts idx) → unitInterval |
            (u ⟨e.1.2, he2⟩ : ℝ) < (u ⟨e.1.1, he1⟩ : ℝ) + ε} ∩
           {u : (v : sliceVerts idx) → unitInterval |
            (boxScaleTransform n η (fun w ↦ if hw : w ∈ sliceVerts idx then u ⟨w, hw⟩ else 0)
              e.1.1 : ℝ) + ε ≤
              (boxScaleTransform n η (fun w ↦ if hw : w ∈ sliceVerts idx then u ⟨w, hw⟩ else 0)
                e.1.2 : ℝ)})ᶜ := by
        ext u; simp only [S_block, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_inter_iff]
      rw [heq]
      refine .iInter fun e ↦ .iInter fun _ ↦ .iInter fun he1 ↦ .iInter fun he2 ↦ ?_
      have hm_ext : Measurable (fun (u : (v : sliceVerts idx) → unitInterval) (w : Vertex) ↦
          if hw : w ∈ sliceVerts idx then u ⟨w, hw⟩ else (0 : unitInterval)) := by
        refine measurable_pi_iff.mpr fun w ↦ ?_
        by_cases hw : w ∈ sliceVerts idx
        · convert measurable_pi_apply (⟨w, hw⟩ : sliceVerts idx) using 1; ext u; simp [hw]
        · convert (measurable_const :
              Measurable fun _ : (v : sliceVerts idx) → unitInterval ↦ (0 : unitInterval)) using 1
          ext u; simp [hw]
      have hm_v : ∀ w : Vertex, Measurable fun u : (v : sliceVerts idx) → unitInterval ↦
          (boxScaleTransform n η
            (fun z ↦ if hz : z ∈ sliceVerts idx then u ⟨z, hz⟩ else 0) w : ℝ) :=
        fun w ↦ measurable_subtype_coe.comp ((measurable_pi_apply w).comp
          ((measurable_boxScaleTransform n η).comp hm_ext))
      refine MeasurableSet.compl (MeasurableSet.inter ?_ ?_)
      · exact measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply _))
          ((measurable_subtype_coe.comp (measurable_pi_apply _)).add_const ε)
      · exact measurableSet_le ((hm_v e.1.1).add_const ε) (hm_v e.1.2)
    refine ⟨S_block, hS_meas, ?_⟩
    ext φ
    simp only [Set.mem_preimage, S_block, GoodSlice, BadSlice, brokenEdge, Set.mem_compl_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, edgeMap_apply_eq_true, edgeMap_apply_eq_false]
    have hpsi_eq : ∀ {w : Vertex}, w ∈ sliceVerts idx →
        boxScaleTransform n η (fun z ↦ if hz : z ∈ sliceVerts idx then φ z else 0) w =
          boxScaleTransform n η φ w := fun hw ↦ by simp [boxScaleTransform_def, coordScale_def, hw]
    exact ⟨fun h e he ↦ by
        have hev := hslice_edge_cond idx e he
        have h1 := h e he hev.2.2.1 hev.2.2.2
        rwa [hpsi_eq hev.2.2.1, hpsi_eq hev.2.2.2] at h1,
      fun h e he he1 he2 ↦ by have h1 := h e he; rwa [hpsi_eq he1, hpsi_eq he2]⟩
  have hGood_iInter : vertexMeasure (⋂ idx : Fin 4 × sideCoord, GoodSlice idx) =
      ∏ idx : Fin 4 × sideCoord, vertexMeasure (GoodSlice idx) :=
    hindep_blocks.meas_iInter hGood_meas_comap
  have hcard_idx : Fintype.card (Fin 4 × sideCoord) ≤ 16 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have hsc : sideCoord.card ≤ 4 * n := by simp only [sideCoord, Int.card_Ioo]; omega
    omega
  have hprod_ge : ENNReal.ofReal ((1 - ((M₀ + 1 : ℕ) : ℝ) * (η / 2)) ^ (16 * n)) ≤
      ∏ idx : Fin 4 × sideCoord, vertexMeasure (GoodSlice idx) := by
    have hbase_le1 : 1 - ((M₀ + 1 : ℕ) : ℝ) * (η / 2) ≤ 1 := by
      have : 0 ≤ ((M₀ + 1 : ℕ) : ℝ) * (η / 2) := by positivity
      linarith
    calc ENNReal.ofReal ((1 - ((M₀ + 1 : ℕ) : ℝ) * (η / 2)) ^ (16 * n))
      _ ≤ ENNReal.ofReal ((1 - ((M₀ + 1 : ℕ) : ℝ) * (η / 2)) ^
            Fintype.card (Fin 4 × sideCoord)) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hbase hbase_le1 hcard_idx)
      _ = ∏ _ : Fin 4 × sideCoord, ENNReal.ofReal (1 - ((M₀ + 1 : ℕ) : ℝ) * (η / 2)) := by
          rw [ENNReal.ofReal_pow hbase, Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ idx : Fin 4 × sideCoord, vertexMeasure (GoodSlice idx) :=
          Finset.prod_le_prod fun idx _ ↦ hGoodSlice_ge idx
  have hcover : (⋂ idx : Fin 4 × sideCoord, GoodSlice idx) ⊆
      {φ : VertexConfig | edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n η φ)} ∪ BadCorner := by
    intro φ hGood
    rw [Set.mem_union, or_iff_not_imp_right]
    intro hNotCorner
    rw [Set.mem_ofPred_eq, edgeConfig_le_iff]
    intro e he_open
    by_cases he_psi : edgeMap ε (boxScaleTransform n η φ) e = true
    · exact he_psi
    · exfalso
      have he_closed : edgeMap ε (boxScaleTransform n η φ) e = false := Bool.eq_false_iff.mpr he_psi
      have houter : intLInfNorm e.1.1 + 1 = intLInfNorm e.1.2 ∧ intLInfNorm e.1.2 ≤ 2 * n ∧
          ((2 * n - intLInfNorm e.1.2 : ℕ) : ℝ) < 1 / ε := by
        by_contra hnot
        have hnot' : ¬(intLInfNorm e.1.1 + 1 = intLInfNorm e.1.2 ∧ intLInfNorm e.1.2 ≤ 2 * n ∧
            (2 * n - intLInfNorm e.1.2 : ℝ) < 1 / ε) := by
          rintro ⟨h1, h2, h3⟩; apply hnot; refine ⟨h1, h2, ?_⟩
          rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat]; exact h3
        have hopen' := edge_preserved_if_not_outer_outward hε0 hη0 hη1 φ e.2 he_open hnot'
        rw [hopen'] at he_closed; cases he_closed
      have hlayer : 2 * n - intLInfNorm e.1.2 ≤ M₀ := by
        have hlt_floor : 2 * n - intLInfNorm e.1.2 < M₀ + 1 := (Nat.cast_lt (α := ℝ)).mp (by
          simpa [M₀] using houter.2.2.trans (Nat.lt_floor_add_one (1 / ε)))
        omega
      have hclass := classify_outer_outward_edge hM1_le_n e.2 houter.1 houter.2.1 hlayer
      rcases hclass with ⟨hc0, hc1⟩ | ⟨hs1, ha1, hhoriz⟩ | ⟨hs0, ha0, hvert⟩
      · apply hNotCorner
        refine Set.mem_biUnion (x := e) ?_ ⟨he_open, he_closed⟩
        refine Finset.mem_filter.mpr ⟨?_, houter.1, houter.2.1⟩
        simp only [EcornerRaw, Vcorner, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists, Finset.mem_product]
        refine ⟨e.1.2, ⟨⟨e.1.2 0, e.1.2 1⟩, ⟨hc0, hc1⟩, ?_⟩, e.1.1,
          SimpleGraph.mem_intLatticeNeighbors.mpr e.2.symm, Subtype.ext rfl⟩
        ext i; fin_cases i <;> rfl
      · rcases hhoriz with ⟨hb0_lo, hb0_hi, ha0⟩ | ⟨hb0_lo, hb0_hi, ha0⟩
        · have he_mem : e ∈ sliceEdges (0, ⟨e.1.2 1, hs1⟩) := by
            simp only [sliceEdges, Finset.mem_image, Finset.mem_Icc]
            refine ⟨e.1.2 0, ⟨hb0_lo, hb0_hi⟩, Subtype.ext ?_⟩
            ext1 <;> ext i <;> fin_cases i <;> simp [ha0, ha1]
          exact (Set.mem_iInter.mp hGood (0, ⟨e.1.2 1, hs1⟩))
            (Set.mem_biUnion he_mem ⟨he_open, he_closed⟩)
        · have he_mem : e ∈ sliceEdges (1, ⟨e.1.2 1, hs1⟩) := by
            simp only [sliceEdges, Finset.mem_image, Finset.mem_Icc]
            refine ⟨-e.1.2 0, ⟨by omega, by omega⟩, Subtype.ext ?_⟩
            ext1 <;> ext i <;> fin_cases i <;> simp [ha0, ha1]; omega
          exact (Set.mem_iInter.mp hGood (1, ⟨e.1.2 1, hs1⟩))
            (Set.mem_biUnion he_mem ⟨he_open, he_closed⟩)
      · rcases hvert with ⟨hb1_lo, hb1_hi, ha1⟩ | ⟨hb1_lo, hb1_hi, ha1⟩
        · have he_mem : e ∈ sliceEdges (2, ⟨e.1.2 0, hs0⟩) := by
            simp only [sliceEdges, Finset.mem_image, Finset.mem_Icc]
            refine ⟨e.1.2 1, ⟨hb1_lo, hb1_hi⟩, Subtype.ext ?_⟩
            ext1 <;> ext i <;> fin_cases i <;> simp [ha0, ha1]
          exact (Set.mem_iInter.mp hGood (2, ⟨e.1.2 0, hs0⟩))
            (Set.mem_biUnion he_mem ⟨he_open, he_closed⟩)
        · have he_mem : e ∈ sliceEdges (3, ⟨e.1.2 0, hs0⟩) := by
            simp only [sliceEdges, Finset.mem_image, Finset.mem_Icc]
            refine ⟨-e.1.2 1, ⟨by omega, by omega⟩, Subtype.ext ?_⟩
            ext1 <;> ext i <;> fin_cases i <;> simp [ha0, ha1]; omega
          exact (Set.mem_iInter.mp hGood (3, ⟨e.1.2 0, hs0⟩))
            (Set.mem_biUnion he_mem ⟨he_open, he_closed⟩)
  have hle_union := (measure_mono (μ := vertexMeasure) hcover).trans
    (measure_union_le (μ := vertexMeasure)
      {φ : VertexConfig | edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n η φ)} BadCorner)
  rw [hGood_iInter] at hle_union
  have hsub_ineq : ENNReal.ofReal ((1 - ((M₀ + 1 : ℕ) : ℝ) * (η / 2)) ^ (16 * n)) -
      ENNReal.ofReal (16 * (((M₀ + 2 : ℕ) : ℝ) ^ 2) * (η / 2)) ≤
      vertexMeasure {φ : VertexConfig | edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n η φ)} :=
    tsub_le_iff_right.mpr (hprod_ge.trans (hle_union.trans (add_le_add le_rfl hBadCorner_le)))
  by_cases hdiff_nonpos : (1 - ((M₀ + 1 : ℕ) : ℝ) * (η / 2)) ^ (16 * n) -
      16 * (((M₀ + 2 : ℕ) : ℝ) ^ 2) * (η / 2) ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hdiff_nonpos]; exact zero_le
  · push Not at hdiff_nonpos
    have h2_nonneg : 0 ≤ 16 * (((M₀ + 2 : ℕ) : ℝ) ^ 2) * (η / 2) := by positivity
    rw [ENNReal.ofReal_sub ((1 - ((M₀ + 1 : ℕ) : ℝ) * (η / 2)) ^ (16 * n)) h2_nonneg]
    exact hsub_ineq

private lemma noBreak_prob_pos_of_inv_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : 1 / ε < (n : ℝ)) :
    ENNReal.ofReal ((ε / 2) ^ (intLInfBall (0 : Vertex) (2 * n)).card) ≤
      vertexMeasure {φ : VertexConfig |
        edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n (Real.log (1 / ε) / n) φ)} := by
  have hlog_lt : Real.log (1 / ε) < (n : ℝ) := log_inv_lt_of_inv_lt hε0 hn
  obtain ⟨hη0, hη1⟩ := eta_mem_Ioo_of_log_lt hε0 hε1 hlog_lt
  set η : ℝ := Real.log (1 / ε) / n
  let B2n : Finset Vertex := intLInfBall (0 : Vertex) (2 * n)
  let Cube : Set VertexConfig :=
    Set.pi (B2n : Set Vertex) fun _ ↦ {t : unitInterval | (t : ℝ) < ε / 2}
  have hsub : Cube ⊆
      {φ : VertexConfig | edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n η φ)} := by
    intro φ hφ
    rw [Set.mem_ofPred_eq, edgeConfig_le_iff]
    intro e he_open
    rw [edgeMap_apply_eq_true] at he_open ⊢
    rw [coe_boxScaleTransform_apply n hη0.le hη1, coe_boxScaleTransform_apply n hη0.le hη1]
    by_cases hb : e.1.2 ∈ B2n
    · have hb_lt : (φ e.1.2 : ℝ) < ε / 2 := hφ e.1.2 hb
      have hfb := boxScaleFactor_pos_and_le_one n hη0.le hη1 e.1.2
      have hfa := boxScaleFactor_pos_and_le_one n hη0.le hη1 e.1.1
      nlinarith [(φ e.1.2).2.1, (φ e.1.1).2.1]
    · have hfb1 : boxScaleFactor n η e.1.2 = 1 := boxScaleFactor_of_notMem_ball n η hb
      by_cases ha : e.1.1 ∈ B2n
      · have hab := intLInfNorm_sub_le_one_of_baseGraph_adj e.2
        have ha_norm : intLInfNorm e.1.1 ≤ 2 * n := by
          simpa [B2n, mem_intLInfBall, intLInfDist_zero_left] using ha
        have hb_gt : 2 * n < intLInfNorm e.1.2 := not_le.mp fun hle ↦
          hb (by simpa [B2n, mem_intLInfBall, intLInfDist_zero_left] using hle)
        have ha_eq : intLInfNorm e.1.1 = 2 * n := by omega
        have hfa1 : boxScaleFactor n η e.1.1 = 1 := by simp [boxScaleFactor, ha_eq]
        rw [hfa1, hfb1]; linarith
      · rw [boxScaleFactor_of_notMem_ball n η ha, hfb1]; linarith
  have hm_slice : ∀ v ∈ B2n, MeasurableSet {t : unitInterval | (t : ℝ) < ε / 2} :=
    fun _ _ ↦ measurableSet_lt measurable_subtype_coe measurable_const
  have hunit : unitLebesgue {t : unitInterval | (t : ℝ) < ε / 2} = ENNReal.ofReal (ε / 2) := by
    have hpre : {t : unitInterval | (t : ℝ) < ε / 2} =
        (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Iio (ε / 2) := rfl
    rw [hpre, ← Measure.map_apply measurable_subtype_coe measurableSet_Iio,
      map_coe_unitLebesgue, Measure.restrict_apply measurableSet_Iio]
    have hinter : Set.Iio (ε / 2) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 (ε / 2) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
    rw [hinter, Real.volume_Ico, sub_zero]
  have hcube : vertexMeasure Cube = ENNReal.ofReal ((ε / 2) ^ B2n.card) := by
    dsimp only [Cube]
    rw [vertexMeasure_def, Measure.infinitePi_pi (μ := fun _ : Vertex ↦ unitLebesgue) hm_slice,
      Finset.prod_congr rfl fun _ _ ↦ hunit, Finset.prod_const,
      ← ENNReal.ofReal_pow (by positivity)]
  exact hcube.symm.trans_le (measure_mono (μ := vertexMeasure) hsub)

/-- **Lemma 4.3(3)** (``): for every $\epsilon \in (0, 1)$, there exists a
constant $\delta > 0$ independent of $n$ such that for all $n > 1 / \epsilon$ and
$\eta = \log(1/\epsilon) / n$, the probability that $\Psi_n^\eta$ breaks no open directed edge is
at least $\delta$. -/
theorem exists_delta_noBreak_boxScaleTransform {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 / ε < (n : ℝ) →
      ENNReal.ofReal δ ≤
        vertexMeasure {φ : VertexConfig |
          edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n (Real.log (1 / ε) / n) φ)} := by
  let M₀ : ℕ := Nat.floor (1 / ε)
  let C₁ : ℝ := 8 * (((M₀ + 2 : ℕ) : ℝ) ^ 2) * Real.log (1 / ε)
  let C₂ : ℝ := ((M₀ + 1 : ℕ) : ℝ) * Real.log (1 / ε) / 2
  have htend1 : Filter.Tendsto (fun n : ℕ ↦ ((1 + (-C₂) / (n : ℝ)) ^ n) ^ 16) Filter.atTop
      (nhds (Real.exp (-C₂) ^ 16)) := ((Real.tendsto_one_add_div_pow_exp (-C₂)).pow 16)
  have htend2 : Filter.Tendsto (fun n : ℕ ↦ C₁ / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend3 : Filter.Tendsto (fun n : ℕ ↦ C₂ / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim_pos : 0 < Real.exp (-C₂) ^ 16 := pow_pos (Real.exp_pos _) 16
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((htend1.sub htend2).eventually
      (Ioi_mem_nhds (by linarith : Real.exp (-C₂) ^ 16 / 2 < Real.exp (-C₂) ^ 16 - 0)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (htend3.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let N₀ : ℕ := max N₁ N₂
  let δ_fin : ℝ := ∏ k ∈ Finset.range N₀, (ε / 2) ^ (intLInfBall (0 : Vertex) (2 * k)).card
  let δ : ℝ := min (Real.exp (-C₂) ^ 16 / 2) δ_fin
  have hδ_fin_pos : 0 < δ_fin := Finset.prod_pos fun k _ ↦ pow_pos (by positivity) _
  refine ⟨δ, lt_min (by positivity) hδ_fin_pos, fun n hn ↦ ?_⟩
  by_cases hn_ge : N₀ ≤ n
  · refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
    have hasymp := hN₁ n ((le_max_left N₁ N₂).trans hn_ge)
    have hsmall := hN₂ n ((le_max_right N₁ N₂).trans hn_ge)
    have hbase : 0 ≤ 1 - ((Nat.floor (1 / ε) + 1 : ℕ) : ℝ) * (Real.log (1 / ε) / n / 2) := by
      have hC2 : C₂ / (n : ℝ) =
          ((Nat.floor (1 / ε) + 1 : ℕ) : ℝ) * (Real.log (1 / ε) / n / 2) := by
        dsimp only [C₂, M₀]; ring
      linarith
    have hrewrite :
        ((1 + (-C₂) / (n : ℝ)) ^ n) ^ 16 - C₁ / (n : ℝ) =
          (1 - ((M₀ + 1 : ℕ) : ℝ) * (Real.log (1 / ε) / n / 2)) ^ (16 * n) -
            16 * (((M₀ + 2 : ℕ) : ℝ) ^ 2) * (Real.log (1 / ε) / n / 2) := by
      have h1 : 1 + (-C₂) / (n : ℝ) = 1 - ((M₀ + 1 : ℕ) : ℝ) * (Real.log (1 / ε) / n / 2) := by
        dsimp only [C₂]; ring
      have h2 : C₁ / (n : ℝ) = 16 * (((M₀ + 2 : ℕ) : ℝ) ^ 2) * (Real.log (1 / ε) / n / 2) := by
        dsimp only [C₁]; ring
      rw [h1, h2, ← pow_mul, mul_comm n 16]
    rw [hrewrite] at hasymp
    exact (ENNReal.ofReal_le_ofReal hasymp.le).trans (noBreak_prob_ge_asymptotic hε0 hε1 hn hbase)
  · push Not at hn_ge
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
    have hle_term : δ_fin ≤ (ε / 2) ^ (intLInfBall (0 : Vertex) (2 * n)).card := by
      dsimp only [δ_fin]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hn_ge)]
      exact mul_le_of_le_one_right (pow_nonneg (by positivity) _)
        (Finset.prod_le_one₀ (fun k _ ↦ pow_nonneg (by positivity) _)
          (fun k _ ↦ pow_le_one₀ (by positivity) (by linarith)))
    exact (ENNReal.ofReal_le_ofReal hle_term).trans (noBreak_prob_pos_of_inv_lt hε0 hε1 hn)

end NoBreakLowerBound

/-! ### Theorem 4.2 (``): Trichotomy -/

section UniquenessTrichotomy

private lemma ae_numInfStrongClusters_eq_one_of_one_le {ε : ℝ} (hε : 1 ≤ ε) :
    ∀ᵐ ω ∂lightningMeasure ε, numInfStrongClusters ω = 1 := by
  simp only [← Set.mem_singleton_iff]
  rw [lightningMeasure_def, ae_map_iff (measurable_edgeMap ε).aemeasurable
    (measurable_numInfStrongClusters (measurableSet_singleton 1))]
  have hnull_sing : ∀ a : Vertex, vertexMeasure {φ : VertexConfig | φ a = 1} = 0 := fun a ↦ by
    rw [show {φ : VertexConfig | φ a = 1} =
          (fun φ : VertexConfig ↦ φ a) ⁻¹' ({1} : Set unitInterval) from rfl,
      ← Measure.map_apply (measurable_pi_apply a) (measurableSet_singleton 1),
      map_eval_vertexMeasure, measure_singleton]
  rw [ae_iff]
  refine measure_mono_null (fun φ hφ ↦ ?_) (measure_iUnion_null hnull_sing)
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
  have hlt1 : ∀ a : Vertex, (φ a : ℝ) < 1 := fun a ↦
    lt_of_le_of_ne (φ a).2.2 fun heq ↦ hnot a (Subtype.ext heq)
  have hedge : edgeMap ε φ = fun _ ↦ true := by
    ext e; rw [edgeMap_apply_eq_true]; linarith [(φ e.1.1).2.1, hlt1 e.1.2]
  exact hφ (by simp [hedge, numInfStrongClusters_all_true])

private lemma reaches_of_sub_agree {ω₁ ω₂ : EdgeConfig} {S : Set Vertex}
    (hagree : ∀ {x y : Vertex} (hadj : baseGraph.Adj x y),
      x ∈ S → y ∈ S → ω₁ ⟨(x, y), hadj⟩ = ω₂ ⟨(x, y), hadj⟩)
    {a b : Vertex} (hclosed : ∀ z : Vertex, Reaches ω₁ a z → Reaches ω₁ z b → z ∈ S)
    (hr : Reaches ω₁ a b) : Reaches ω₂ a b := by
  rw [reaches_def] at hr
  induction hr with
  | refl => exact reaches_refl ω₂ a
  | @tail c d hac hcd ih =>
    have hc_mem : c ∈ S := hclosed c hac (reaches_of_adj hcd)
    have hd_mem : d ∈ S := hclosed d (hac.trans (reaches_of_adj hcd)) (reaches_refl ω₁ d)
    obtain ⟨hadj, hω1⟩ := (toDigraph_adj ω₁ c d).mp hcd
    have hω2 : ω₂ ⟨(c, d), hadj⟩ = true := by rw [← hagree hadj hc_mem hd_mem, hω1]
    exact (ih fun z h1 h2 ↦ hclosed z h1 (h2.trans (reaches_of_adj hcd))).trans
      (reaches_of_adj ((toDigraph_adj ω₂ c d).mpr ⟨hadj, hω2⟩))

private lemma unique_infCluster_after_surgery {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : Real.log (1 / ε) < (n : ℝ)) {φ : VertexConfig}
    (hle : edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n (Real.log (1 / ε) / n) φ))
    (hmeet : edgeMap ε φ ∈ allInfClustersMeetBoxEvent n)
    (hpos_k : 0 < numInfStrongClusters (edgeMap ε φ)) :
    let η : ℝ := Real.log (1 / ε) / n
    let CStar : Set Vertex := strongCluster (edgeMap ε (boxScaleTransform n η φ)) 0
    let Λ : Finset Vertex :=
      @Finset.filter Vertex (fun v ↦ v ∈ CStar) (Classical.decPred _)
        (intLInfBall (0 : Vertex) (2 * n))
    let ψ : VertexConfig := coordScale Λ (boxScaleFactor n η) φ
    numInfStrongClusters (edgeMap ε ψ) = 1 := by
  intro η CStar Λ ψ
  classical
  obtain ⟨hη0, hη1⟩ := eta_mem_Ioo_of_log_lt hε0 hε1 hn
  let B : Finset Vertex := intLInfBall (0 : Vertex) (2 * n)
  let ω₀ : EdgeConfig := edgeMap ε φ
  let ω₁ : EdgeConfig := edgeMap ε (boxScaleTransform n η φ)
  let ω₂ : EdgeConfig := edgeMap ε ψ
  have hcluster_sub : ∀ C : (toDigraph ω₀).SCC, C.carrier.Infinite → C.carrier ⊆ CStar := by
    intro C hCinf
    obtain ⟨v, hvC, hvBn⟩ := hmeet C hCinf
    have hvCStar : v ∈ CStar :=
      intLInfBall_subset_strongCluster_edgeMap_boxScaleTransform hε0 hε1 hn φ hvBn
    intro w hwC
    have hbi0 : BiConnected ω₀ v w := (mem_strongCluster ω₀ v w).mp (by
      rw [strongCluster_eq_scc_carrier, Digraph.SCC.mem_carrier,
        Digraph.SCC.mem_carrier.mp hvC, Digraph.SCC.mem_carrier.mp hwC])
    exact biConnected_trans hvCStar (biConnected_mono hle hbi0)
  have hCStar_inf : CStar.Infinite := by
    have hne : {C : (toDigraph ω₀).SCC | C.carrier.Infinite}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hpos_k.ne' (by rw [numInfStrongClusters_def, hempty, Set.encard_empty])
    obtain ⟨C, hCinf⟩ := hne
    exact hCinf.mono (hcluster_sub C hCinf)
  have hpsi_on : ∀ v ∈ CStar, ψ v = boxScaleTransform n η φ v := by
    intro v hv
    by_cases hvB : v ∈ B
    · have hvΛ : v ∈ Λ := by dsimp only [Λ]; rw [Finset.mem_filter]; exact ⟨hvB, hv⟩
      have hvB' : v ∈ intLInfBall (0 : Vertex) (2 * n) := hvB
      simp [ψ, boxScaleTransform_def, hvB', hvΛ]
    · have hvΛ : v ∉ Λ := by dsimp only [Λ]; rw [Finset.mem_filter]; exact fun h ↦ hvB h.1
      have hvB' : v ∉ intLInfBall (0 : Vertex) (2 * n) := hvB
      simp [ψ, boxScaleTransform_def, hvB', hvΛ]
  have hpsi_off : ∀ v ∉ CStar, ψ v = φ v := by
    intro v hv
    have hvΛ : v ∉ Λ := by dsimp only [Λ]; rw [Finset.mem_filter]; exact fun h ↦ hv h.2
    simp [ψ, hvΛ]
  have hCStar_sub_w2 : CStar ⊆ strongCluster ω₂ 0 := by
    intro v hv
    have hclosed : ∀ {a b : Vertex}, a ∈ CStar → b ∈ CStar →
        ∀ z : Vertex, Reaches ω₁ a z → Reaches ω₁ z b → z ∈ CStar :=
      fun ha hb _ haz hzb ↦ ⟨ha.1.trans haz, hzb.trans hb.2⟩
    have hagree : ∀ {x y : Vertex} (hadj : baseGraph.Adj x y),
        x ∈ CStar → y ∈ CStar → ω₁ ⟨(x, y), hadj⟩ = ω₂ ⟨(x, y), hadj⟩ :=
      fun {x y} hadj hx hy ↦ Bool.eq_iff_iff.mpr (by
        simp only [ω₁, ω₂, edgeMap_apply_eq_true, hpsi_on x hx, hpsi_on y hy])
    exact ⟨reaches_of_sub_agree hagree (hclosed (self_mem_strongCluster ω₁ 0) hv) hv.1,
      reaches_of_sub_agree hagree (hclosed hv (self_mem_strongCluster ω₁ 0)) hv.2⟩
  refine (numInfStrongClusters_eq_one_iff ω₂).mpr
    ⟨⟨0, hCStar_inf.mono hCStar_sub_w2⟩, fun a b ha hb ↦ ?_⟩
  have hbi0 : ∀ w : Vertex, (strongCluster ω₂ w).Infinite → BiConnected ω₂ 0 w := by
    intro w hw_inf
    by_cases hinter : (strongCluster ω₂ w ∩ CStar).Nonempty
    · obtain ⟨z, hzw, hzC⟩ := hinter
      exact biConnected_trans (hCStar_sub_w2 hzC) (biConnected_symm hzw)
    · exfalso
      rw [Set.not_nonempty_iff_eq_empty] at hinter
      have hdisj : ∀ z ∈ strongCluster ω₂ w, z ∉ CStar := fun z hzw hzC ↦ by
        have : z ∈ strongCluster ω₂ w ∩ CStar := ⟨hzw, hzC⟩; rwa [hinter] at this
      have hsub_w0 : strongCluster ω₂ w ⊆ strongCluster ω₀ w := by
        intro u hu
        obtain ⟨hwu, huw⟩ : BiConnected ω₂ w u := (mem_strongCluster ω₂ w u).mp hu
        have hclosed : ∀ z : Vertex, Reaches ω₂ w z → Reaches ω₂ z u → z ∈ CStarᶜ :=
          fun z hwz hzu ↦ hdisj z ⟨hwz, reaches_trans hzu huw⟩
        have hagree : ∀ {x y : Vertex} (hadj : baseGraph.Adj x y),
            x ∈ CStarᶜ → y ∈ CStarᶜ → ω₂ ⟨(x, y), hadj⟩ = ω₀ ⟨(x, y), hadj⟩ :=
          fun {x y} hadj hx hy ↦ Bool.eq_iff_iff.mpr (by
            simp only [ω₀, ω₂, edgeMap_apply_eq_true, hpsi_off x hx, hpsi_off y hy])
        exact ⟨reaches_of_sub_agree hagree hclosed hwu, reaches_of_sub_agree hagree
          (fun z huz hzw ↦ hclosed z (reaches_trans hwu huz) (reaches_trans hzw hwu)) huw⟩
      let Cw : (toDigraph ω₀).SCC := (toDigraph ω₀).toSCC w
      have hCw_inf : Cw.carrier.Infinite := by
        rw [← strongCluster_eq_scc_carrier]; exact hw_inf.mono hsub_w0
      exact hdisj w (self_mem_strongCluster ω₂ w)
        (hcluster_sub Cw hCw_inf (Digraph.SCC.mem_carrier_self (toDigraph ω₀) w))
  exact biConnected_trans (biConnected_symm (hbi0 a ha)) (hbi0 b hb)

/-- **Theorem 4.2** (``): for every $\epsilon > 0$, there exists
$k \in \{0, 1, \infty\}$ such that $N_\omega = k$ for $\mathbb{P}_\epsilon$-almost every
$\omega \in \mathbb{E}$. -/
theorem exists_numInfStrongClusters_ae_mem_zero_one_top {ε : ℝ} (hε : 0 < ε) :
    ∃ k ∈ ({0, 1, ⊤} : Set ℕ∞),
      ∀ᵐ ω ∂lightningMeasure ε, numInfStrongClusters ω = k := by
  by_cases h1 : 1 ≤ ε
  · exact ⟨1, by simp, ae_numInfStrongClusters_eq_one_of_one_le h1⟩
  · push Not at h1
    obtain ⟨k, hk_ae⟩ := exists_numInfStrongClusters_ae_eq ε
    refine ⟨k, ?_, hk_ae⟩
    by_contra hk_not
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk_not
    obtain ⟨hk0, hk1, hktop⟩ := hk_not
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hktop
    have hm0 : m ≠ 0 := fun h ↦ hk0 (by simp [h])
    have hm1 : m ≠ 1 := fun h ↦ hk1 (by simp [h])
    have hm_pos : (0 : ℕ∞) < (m : ℕ∞) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hmeas_k : lightningMeasure ε {ω | numInfStrongClusters ω = (m : ℕ∞)} = 1 := by
      change lightningMeasure ε (numInfStrongClusters ⁻¹' {(m : ℕ∞)}) = 1
      rw [← prob_compl_eq_zero_iff (measurable_numInfStrongClusters (measurableSet_singleton _))]
      rw [ae_iff] at hk_ae; exact hk_ae
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := exists_delta_noBreak_boxScaleTransform hε h1
    let δ' : ℝ≥0∞ := ENNReal.ofReal δ
    have hδ'_pos : 0 < δ' := ENNReal.ofReal_pos.mpr hδ_pos
    have htend := tendsto_lightningMeasure_inter_allInfClustersMeetBoxEvent ε m
    rw [hmeas_k] at htend
    have hlt_one : 1 - δ' < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ'_pos.ne'
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hlt_one))
    let n : ℕ := max N₀ (Nat.floor (1 / ε) + 1)
    have hn_N₀ : N₀ ≤ n := le_max_left _ _
    have hn_inv : 1 / ε < (n : ℝ) :=
      (Nat.lt_floor_add_one (1 / ε)).trans_le (by exact_mod_cast le_max_right N₀ _)
    have hn_log : Real.log (1 / ε) < (n : ℝ) := log_inv_lt_of_inv_lt hε hn_inv
    obtain ⟨hη0, hη1⟩ := eta_mem_Ioo_of_log_lt hε h1 hn_log
    set η : ℝ := Real.log (1 / ε) / n
    let E₁ : Set VertexConfig :=
      (edgeMap ε) ⁻¹' ({ω | numInfStrongClusters ω = (m : ℕ∞)} ∩ allInfClustersMeetBoxEvent n)
    let E₂ : Set VertexConfig :=
      {φ : VertexConfig | edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n η φ)}
    have hE₁_meas : MeasurableSet E₁ :=
      (measurable_edgeMap ε) (measurableSet_inter_allInfClustersMeetBoxEvent m n)
    have hE₂_meas : MeasurableSet E₂ := measurableSet_edgeMap_le_boxScaleTransform ε n η
    have hE₁_gt : 1 - δ' < vertexMeasure E₁ := by
      have h := hN₀ n hn_N₀
      rwa [lightningMeasure_def, Measure.map_apply (measurable_edgeMap ε)
        (measurableSet_inter_allInfClustersMeetBoxEvent m n)] at h
    have hE₂_ge : δ' ≤ vertexMeasure E₂ := hδ_bound n hn_inv
    let E : Set VertexConfig := E₁ ∩ E₂
    have hE_meas : MeasurableSet E := hE₁_meas.inter hE₂_meas
    have hE_pos : 0 < vertexMeasure E := by
      by_contra hE0
      have hunion_eq : vertexMeasure (E₁ ∪ E₂) + vertexMeasure E =
          vertexMeasure E₁ + vertexMeasure E₂ := measure_union_add_inter E₁ hE₂_meas
      rw [nonpos_iff_eq_zero.mp (not_lt.mp hE0), add_zero] at hunion_eq
      have hsum_gt : 1 < vertexMeasure E₁ + vertexMeasure E₂ := by
        calc 1 = (1 - δ') + δ' := (tsub_add_cancel_of_le (hE₂_ge.trans prob_le_one)).symm
          _ < vertexMeasure E₁ + vertexMeasure E₂ :=
              ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hE₁_gt hE₂_ge
      rw [← hunion_eq] at hsum_gt; exact not_le_of_gt hsum_gt prob_le_one
    classical
    let B : Finset Vertex := intLInfBall (0 : Vertex) (2 * n)
    let CStar : VertexConfig → Set Vertex := fun φ ↦
      strongCluster (edgeMap ε (boxScaleTransform n η φ)) 0
    let trace : VertexConfig → Finset Vertex := fun φ ↦ B.filter fun v ↦ v ∈ CStar φ
    have htrace_meas : ∀ Λ : Finset Vertex, MeasurableSet {φ : VertexConfig | trace φ = Λ} := by
      intro Λ
      have heq : {φ : VertexConfig | trace φ = Λ} = if Λ ⊆ B then
          (⋂ v ∈ Λ, {φ : VertexConfig | v ∈ CStar φ}) ∩
            (⋂ v ∈ B \ Λ, {φ : VertexConfig | v ∈ CStar φ}ᶜ) else ∅ := by
        ext φ; split_ifs with hsub
        · simp only [trace, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
            Set.mem_compl_iff, Finset.ext_iff, Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun h ↦ ⟨fun v hv ↦ ((h v).mpr hv).2,
              fun v hv hvc ↦ hv.2 ((h v).mp ⟨hv.1, hvc⟩)⟩,
            fun ⟨h1, h2⟩ v ↦ ⟨fun ⟨hvB, hvc⟩ ↦ by_contra fun hvΛ ↦ h2 v ⟨hvB, hvΛ⟩ hvc,
              fun hvΛ ↦ ⟨hsub hvΛ, h1 v hvΛ⟩⟩⟩
        · simp only [trace, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h; apply hsub; intro v hv; rw [← h, Finset.mem_filter] at hv; exact hv.1
      rw [heq]; split_ifs
      · refine MeasurableSet.inter
          (.biInter (Finset.countable_toSet _) fun v _ ↦
            ((measurable_edgeMap ε).comp (measurable_boxScaleTransform n η))
              (measurableSet_biConnected 0 v))
          (.biInter (Finset.countable_toSet _) fun v _ ↦ MeasurableSet.compl
            (((measurable_edgeMap ε).comp (measurable_boxScaleTransform n η))
              (measurableSet_biConnected 0 v)))
      · exact MeasurableSet.empty
    have hE_decomp : E = ⋃ Λ ∈ B.powerset, (E ∩ {φ : VertexConfig | trace φ = Λ}) := by
      ext φ; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_powerset,
        Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun hφ ↦ ⟨trace φ, Finset.filter_subset _ _, hφ, rfl⟩, fun ⟨_, _, hφ, _⟩ ↦ hφ⟩
    obtain ⟨Λ, hΛ_pow, hA_pos⟩ :
        ∃ Λ ∈ B.powerset, 0 < vertexMeasure (E ∩ {φ : VertexConfig | trace φ = Λ}) := by
      by_contra hnot; push Not at hnot
      have h0 : vertexMeasure E = 0 := by
        rw [hE_decomp]
        exact le_antisymm ((measure_biUnion_finset_le B.powerset _).trans_eq
          (Finset.sum_eq_zero fun Λ hΛ ↦ nonpos_iff_eq_zero.mp (hnot Λ hΛ))) zero_le
      exact hE_pos.ne' h0
    let A : Set VertexConfig := E ∩ {φ : VertexConfig | trace φ = Λ}
    have hA_meas : MeasurableSet A := hE_meas.inter (htrace_meas Λ)
    let widehatPsi : VertexConfig → VertexConfig := coordScale Λ (boxScaleFactor n η)
    obtain ⟨himg_meas, himg_pos⟩ := vertexMeasure_image_coordScale_pos Λ (boxScaleFactor n η)
      (fun a _ ↦ boxScaleFactor_pos_and_le_one n hη0.le hη1 a) hA_meas hA_pos
    have himg_sub : widehatPsi '' A ⊆ (edgeMap ε) ⁻¹' {ω | numInfStrongClusters ω = 1} := by
      rintro _ ⟨φ, ⟨hE_φ, htrace_φ⟩, rfl⟩
      obtain ⟨⟨hk_φ, hmeet_φ⟩, hle_φ⟩ := hE_φ
      change numInfStrongClusters (edgeMap ε (widehatPsi φ)) = 1
      have htrace_eq : @Finset.filter Vertex (fun v ↦ v ∈ CStar φ) (Classical.decPred _) B = Λ := by
        convert htrace_φ
      rw [show widehatPsi φ = coordScale
        (@Finset.filter Vertex (fun v ↦ v ∈ CStar φ) (Classical.decPred _) B)
        (boxScaleFactor n η) φ by rw [htrace_eq]]
      exact unique_infCluster_after_surgery hε h1 hn_log hle_φ hmeet_φ
        (by rw [hk_φ]; exact hm_pos)
    have h1_pos : 0 < lightningMeasure ε {ω | numInfStrongClusters ω = 1} := by
      change 0 < lightningMeasure ε (numInfStrongClusters ⁻¹' {1})
      rw [lightningMeasure_def, Measure.map_apply (measurable_edgeMap ε)
        (measurable_numInfStrongClusters (measurableSet_singleton 1))]
      exact himg_pos.trans_le (measure_mono himg_sub)
    have h1_zero : lightningMeasure ε {ω | numInfStrongClusters ω = 1} = 0 := by
      have hsub1 : {ω | numInfStrongClusters ω = 1} ⊆
          {ω | numInfStrongClusters ω = (m : ℕ∞)}ᶜ := by
        intro ω hω1 hωm
        change numInfStrongClusters ω = 1 at hω1; change numInfStrongClusters ω = (m : ℕ∞) at hωm
        rw [hω1] at hωm; exact hm1 (Nat.cast_injective hωm.symm)
      refine measure_mono_null hsub1 ?_
      change lightningMeasure ε (numInfStrongClusters ⁻¹' {↑m})ᶜ = 0
      rw [measure_compl (measurable_numInfStrongClusters (measurableSet_singleton (m : ℕ∞)))
        (measure_ne_top (lightningMeasure ε) _), measure_univ]
      change 1 - lightningMeasure ε {ω | numInfStrongClusters ω = (m : ℕ∞)} = 0
      rw [hmeas_k, tsub_self]
    exact h1_pos.ne' h1_zero

/-- **Theorem 4.2** (``, set-membership form): for every
$\epsilon > 0$, $\mathbb{P}_\epsilon$-almost every $\omega \in \mathbb{E}$ has
$N_\omega \in \{0, 1, \infty\}$. -/
theorem ae_numInfStrongClusters_mem_zero_one_top {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂lightningMeasure ε, numInfStrongClusters ω ∈ ({0, 1, ⊤} : Set ℕ∞) := by
  obtain ⟨k, hk_mem, hk_ae⟩ := exists_numInfStrongClusters_ae_mem_zero_one_top hε
  exact hk_ae.mono fun ω hω ↦ hω ▸ hk_mem

end UniquenessTrichotomy

end Papers.arxiv_2101_09383

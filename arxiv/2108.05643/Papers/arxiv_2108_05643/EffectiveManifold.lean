module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dereich, S. Kassing, "On minimal
   representations of shallow ReLU networks", arXiv:2108.05643 (v1),
   https://arxiv.org/abs/2108.05643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05643.Defs
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Topology.ConnectedComponents

/-!
# Scaling Reparametrization `\psi` and Submanifold Fiber of an Effective Tuple

Formalizes the scaling reparametrization `\psi : (0, \infty)^{d_1} \to \mathcal{W}^{d_0, d_1, 1}`
(Eq. ``) and the `d_1`-dimensional `C^\infty` embedded-submanifold and
connected-component structure of `effectiveFiber E` from Section 2 of Dereich and Kassing
(`arXiv:2108.05643v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_05643.posOrthant`, `Papers.arxiv_2108_05643.isOpen_posOrthant`,
  `Papers.arxiv_2108_05643.isConnected_posOrthant`.
- `Papers.arxiv_2108_05643.psiMap`, `Papers.arxiv_2108_05643.effectiveFiber`,
  `Papers.arxiv_2108_05643.contDiffOn_psiMap`, `Papers.arxiv_2108_05643.psiMap_injOn`,
  `Papers.arxiv_2108_05643.image_psiMap_eq_effectiveFiber`,
  `Papers.arxiv_2108_05643.psiHomeomorph`.
- `Papers.arxiv_2108_05643.isEmbeddedSubmanifold_of_smoothGraphCharts`,
  `Papers.arxiv_2108_05643.continuousLinearEquivOfRightInverse`.
- `Papers.arxiv_2108_05643.isEmbeddedSubmanifold_effectiveFiber`,
  `Papers.arxiv_2108_05643.natCard_connectedComponents_effectiveFiber`.

## Source correspondence

- `Parameter_space_arXiv.tex`, Section 2, lines 342–355 (Eq. ``): `psiMap`,
  `effectiveFiber`, `contDiffOn_psiMap`, `psiMap_injOn`, `image_psiMap_eq_effectiveFiber`,
  `isEmbeddedSubmanifold_effectiveFiber`, `natCard_connectedComponents_effectiveFiber`.

## Formalization Notes

None.
-/

public section

open Function Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2108_05643

/-- The positive orthant `(0, \infty)^{d_1}` in `Fin d₁ → ℝ`. -/
def posOrthant (d₁ : ℕ) : Set (Fin d₁ → ℝ) :=
  {a | ∀ j : Fin d₁, 0 < a j}

@[simp]
theorem mem_posOrthant_iff {d₁ : ℕ} {a : Fin d₁ → ℝ} :
    a ∈ posOrthant d₁ ↔ ∀ j : Fin d₁, 0 < a j :=
  by rfl

/-- The positive orthant `(0, \infty)^{d_1}` is open. -/
theorem isOpen_posOrthant (d₁ : ℕ) : IsOpen (posOrthant d₁) := by
  have hEq : posOrthant d₁ = ⋂ j : Fin d₁, (fun a : Fin d₁ → ℝ ↦ a j) ⁻¹' Set.Ioi 0 := by
    ext a; simp [posOrthant]
  rw [hEq]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)

/-- The positive orthant `(0, \infty)^{d_1}` is convex. -/
theorem convex_posOrthant (d₁ : ℕ) : Convex ℝ (posOrthant d₁) := by
  intro a ha b hb u v hu hv huv j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · have hv1 : v = 1 := by linarith
    subst hv1; simp [hb j]
  · rcases eq_or_lt_of_le hv with rfl | hv'
    · have hu1 : u = 1 := by linarith
      subst hu1; simp [ha j]
    · exact add_pos (mul_pos hu' (ha j)) (mul_pos hv' (hb j))

/-- `(0, \infty)^{d_1}` is nonempty (witnessed by `(1, \dots, 1)`). -/
theorem nonempty_posOrthant (d₁ : ℕ) : (posOrthant d₁).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

/-- `(0, \infty)^{d_1}` is connected. -/
theorem isConnected_posOrthant (d₁ : ℕ) : IsConnected (posOrthant d₁) :=
  ⟨nonempty_posOrthant d₁, (convex_posOrthant d₁).isPreconnected⟩

/-- The scaling reparametrization `\psi : (0, \infty)^{d_1} \to \mathcal{W}^{d_0, d_1, 1}`
from Eq. `` (lines 344–352), extended to `Fin d₁ → ℝ`. -/
noncomputable def psiMap {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) (a : Fin d₁ → ℝ) : ParamSpace d₀ d₁ :=
  (fun j ↦ (E.orientations j * a j) • E.normals j,
   fun j ↦ -E.orientations j * a j * E.offsets j,
   fun j ↦ E.kinks j / a j,
   E.outBias)

theorem psiMap_def {d₀ d₁ : ℕ} {O : OrientationCone d₀} (E : EffectiveTuple O d₁) :
    psiMap E = fun a ↦
      (fun j ↦ (E.orientations j * a j) • E.normals j,
       fun j ↦ -E.orientations j * a j * E.offsets j,
       fun j ↦ E.kinks j / a j,
       E.outBias) :=
  by rfl

@[simp]
theorem psiMap_apply {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) (a : Fin d₁ → ℝ) :
    psiMap E a =
      (fun j ↦ (E.orientations j * a j) • E.normals j,
       fun j ↦ -E.orientations j * a j * E.offsets j,
       fun j ↦ E.kinks j / a j,
       E.outBias) :=
  by rfl

/-- The fiber of all non-degenerate shallow networks `\mathbb{W} \in \mathcal{W}^{d_0, d_1, 1}`
whose extracted effective tuple equals `E`. -/
def effectiveFiber {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) : Set (ParamSpace d₀ d₁) :=
  {W | ∃ hW : IsNonDegenerate W, effectiveTupleOf O W hW = E}

@[simp]
theorem mem_effectiveFiber_iff {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    {E : EffectiveTuple O d₁} {W : ParamSpace d₀ d₁} :
    W ∈ effectiveFiber E ↔ ∃ hW : IsNonDegenerate W, effectiveTupleOf O W hW = E :=
  by rfl

/-- Every network `\psi(a)` for `a \in (0, \infty)^{d_1}` is non-degenerate. -/
theorem isNonDegenerate_psiMap {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) {a : Fin d₁ → ℝ} (ha : a ∈ posOrthant d₁) :
    IsNonDegenerate (psiMap E a) := by
  rw [isNonDegenerate_iff]
  intro j
  have haj : 0 < a j := ha j
  have hσne : E.orientations j ≠ 0 := by
    rcases E.orientations_mem j with h | h <;> simp [h]
  refine ⟨div_ne_zero (E.kinks_ne_zero j) haj.ne', ?_⟩
  simp only [psiMap_apply, ne_eq, smul_eq_zero, mul_eq_zero, not_or]
  exact ⟨⟨hσne, haj.ne'⟩, O.ne_zero_of_mem_unitSphere (E.normals_mem j)⟩

/-- Norm of the `j`-th incoming weight vector of `\psi(a)` equals `a_j`. -/
theorem norm_psiMap_fst {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) {a : Fin d₁ → ℝ} (ha : a ∈ posOrthant d₁) (j : Fin d₁) :
    ‖(psiMap E a).1 j‖ = a j := by
  have haj : 0 < a j := ha j
  have hσabs : |E.orientations j| = 1 := by
    rcases E.orientations_mem j with h | h <;> simp [h]
  rw [psiMap_apply, norm_smul, Real.norm_eq_abs, abs_mul, hσabs, one_mul,
    abs_of_pos haj, O.norm_eq_one_of_mem_unitSphere (E.normals_mem j), mul_one]

/-- `\psi(a)` has effective tuple `E` for every `a \in (0, \infty)^{d_1}`. -/
theorem effectiveTupleOf_psiMap {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) {a : Fin d₁ → ℝ} (ha : a ∈ posOrthant d₁) :
    effectiveTupleOf O (psiMap E a) (isNonDegenerate_psiMap E ha) = E := by
  ext j
  · simp only [effectiveTupleOf_normals]
    have haj : 0 < a j := ha j
    have hnorm : ‖(psiMap E a).1 j‖ = a j := norm_psiMap_fst E ha j
    have horient : O.orient ((psiMap E a).1 j) = E.orientations j :=
      O.orient_smul_sign (E.orientations_mem j) haj
        (O.mem_posSet_of_mem_unitSphere (E.normals_mem j))
    rw [OrientationCone.posNormal_def, hnorm, horient]
    simp only [psiMap_apply, smul_smul]
    have hsq : E.orientations j * E.orientations j = 1 := by
      rcases E.orientations_mem j with h | h <;> simp [h]
    have ha_ne : a j ≠ 0 := haj.ne'
    have hscalar : E.orientations j / a j * (E.orientations j * a j) = 1 := by
      calc E.orientations j / a j * (E.orientations j * a j)
          = (E.orientations j * E.orientations j) * (a j / a j) := by ring
        _ = 1 * 1 := by rw [hsq, div_self ha_ne]
        _ = 1 := one_mul 1
    rw [hscalar, one_smul]
  · simp only [effectiveTupleOf_offsets]
    have haj : 0 < a j := ha j
    have hnorm : ‖(psiMap E a).1 j‖ = a j := norm_psiMap_fst E ha j
    have horient : O.orient ((psiMap E a).1 j) = E.orientations j :=
      O.orient_smul_sign (E.orientations_mem j) haj
        (O.mem_posSet_of_mem_unitSphere (E.normals_mem j))
    rw [OrientationCone.offsetOf_def, hnorm, horient, psiMap_apply]
    have hsq : E.orientations j * E.orientations j = 1 := by
      rcases E.orientations_mem j with h | h <;> simp [h]
    have ha_ne : a j ≠ 0 := haj.ne'
    calc -(E.orientations j / a j) * (-E.orientations j * a j * E.offsets j)
        = (E.orientations j * E.orientations j) * (a j / a j) * E.offsets j := by ring
      _ = 1 * 1 * E.offsets j := by rw [hsq, div_self ha_ne]
      _ = E.offsets j := by ring
  · simp only [effectiveTupleOf_kinks]
    have haj : 0 < a j := ha j
    rw [norm_psiMap_fst E ha j, psiMap_apply]
    exact mul_div_cancel₀ (E.kinks j) haj.ne'
  · simp only [effectiveTupleOf_orientations]
    exact O.orient_smul_sign (E.orientations_mem j) (ha j)
      (O.mem_posSet_of_mem_unitSphere (E.normals_mem j))
  · simp only [effectiveTupleOf_outBias, psiMap_apply]

/-- Every network `\psi(a)` for `a \in (0, \infty)^{d_1}` has realization
`effectiveTupleResponse E`. -/
theorem response_psiMap {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) {a : Fin d₁ → ℝ} (ha : a ∈ posOrthant d₁) :
    response (psiMap E a) = effectiveTupleResponse E := by
  ext x
  rw [response_eq_effectiveTupleResponse O (psiMap E a) (isNonDegenerate_psiMap E ha) x,
    effectiveTupleOf_psiMap E ha]

/-- `\psi` is `C^\infty`-smooth on the open positive orthant `(0, \infty)^{d_1}`. -/
theorem contDiffOn_psiMap {d₀ d₁ : ℕ} {O : OrientationCone d₀} (E : EffectiveTuple O d₁) :
    ContDiffOn ℝ ∞ (psiMap E) (posOrthant d₁) := by
  have hproj : ∀ j : Fin d₁, ContDiffOn ℝ ∞ (fun a : Fin d₁ → ℝ ↦ a j) (posOrthant d₁) :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d₁ ↦ ℝ) j).contDiff.contDiffOn
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ contDiffOn_const))
  · rw [contDiffOn_pi]
    intro j
    exact (contDiffOn_const.mul (hproj j)).smul contDiffOn_const
  · rw [contDiffOn_pi]
    intro j
    exact (contDiffOn_const.mul (hproj j)).mul contDiffOn_const
  · rw [contDiffOn_pi]
    intro j
    exact contDiffOn_const.div (hproj j) fun a ha ↦ (ha j).ne'

/-- `\psi` maps `(0, \infty)^{d_1}` injectively onto `effectiveFiber E` (lines 342–353). -/
theorem psiMap_injOn {d₀ d₁ : ℕ} {O : OrientationCone d₀} (E : EffectiveTuple O d₁) :
    Set.InjOn (psiMap E) (posOrthant d₁) := by
  intro a₁ ha₁ a₂ ha₂ hEq
  ext j
  rw [← norm_psiMap_fst E ha₁ j, hEq, norm_psiMap_fst E ha₂ j]

/-- The image of `(0, \infty)^{d_1}` under `\psi` is exactly `effectiveFiber E`. -/
theorem image_psiMap_eq_effectiveFiber {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) :
    psiMap E '' posOrthant d₁ = effectiveFiber E := by
  ext W
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨isNonDegenerate_psiMap E ha, effectiveTupleOf_psiMap E ha⟩
  · rintro ⟨hW, hEff⟩
    refine ⟨fun j ↦ ‖W.1 j‖, fun j ↦ norm_pos_iff.mpr (isNonDegenerate_iff.mp hW j).2, ?_⟩
    subst hEff
    rcases W with ⟨W1, b1, W2, b2⟩
    rw [psiMap_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (effectiveTupleOf_outBias O _ hW)))
    · ext j : 1
      have hw : W1 j ≠ 0 := (isNonDegenerate_iff.mp hW j).2
      simp only [effectiveTupleOf_orientations, effectiveTupleOf_normals]
      exact O.smul_posNormal_eq hw
    · ext j
      have hw : W1 j ≠ 0 := (isNonDegenerate_iff.mp hW j).2
      have hne : ‖W1 j‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hsq := O.orient_sq_of_ne_zero hw
      simp only [effectiveTupleOf_orientations, effectiveTupleOf_offsets,
        OrientationCone.offsetOf_def]
      calc -O.orient (W1 j) * ‖W1 j‖ * (-(O.orient (W1 j) / ‖W1 j‖) * b1 j)
          = (O.orient (W1 j) * O.orient (W1 j)) * (‖W1 j‖ / ‖W1 j‖) * b1 j := by ring
        _ = 1 * 1 * b1 j := by rw [hsq, div_self hne]
        _ = b1 j := by ring
    · ext j
      have hw : W1 j ≠ 0 := (isNonDegenerate_iff.mp hW j).2
      have hne : ‖W1 j‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      simp only [effectiveTupleOf_kinks, mul_div_cancel_left₀ _ hne]

/-! ### Smooth submanifold and connected-component structure of `effectiveFiber E` -/

private noncomputable def psiInvCoord {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) (W : ParamSpace d₀ d₁) : Fin d₁ → ℝ :=
  fun j ↦ E.orientations j * ⟪E.normals j, W.1 j⟫_ℝ

private lemma psiInvCoord_psiMap {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) (a : Fin d₁ → ℝ) :
    psiInvCoord E (psiMap E a) = a := by
  ext j
  simp only [psiInvCoord, psiMap_apply, real_inner_smul_right]
  have hn1 : ⟪E.normals j, E.normals j⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, O.norm_eq_one_of_mem_unitSphere (E.normals_mem j), one_pow]
  have hsq : E.orientations j * E.orientations j = 1 := by
    rcases E.orientations_mem j with h | h <;> simp [h]
  rw [hn1, mul_one, ← mul_assoc, hsq, one_mul]

private lemma contDiff_psiInvCoord {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) :
    ContDiff ℝ ∞ (psiInvCoord E) := by
  rw [contDiff_pi]
  intro j
  let pj : (Fin d₁ → InputSpace d₀) →L[ℝ] InputSpace d₀ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d₁ ↦ InputSpace d₀) j
  have hlin : ContDiff ℝ ∞ (fun W : ParamSpace d₀ d₁ ↦ ⟪E.normals j, W.1 j⟫_ℝ) :=
    (innerSL ℝ (E.normals j)).contDiff.comp (pj.contDiff.comp contDiff_fst)
  exact contDiff_const.mul hlin

/-- Homeomorphism from `posOrthant d₁` onto `effectiveFiber E` induced by `\psi`. -/
noncomputable def psiHomeomorph {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) :
    posOrthant d₁ ≃ₜ effectiveFiber E where
  toFun a := ⟨psiMap E a.1,
    (image_psiMap_eq_effectiveFiber E).subset ⟨a.1, a.2, rfl⟩⟩
  invFun W := ⟨psiInvCoord E W.1, by
    obtain ⟨a, ha, hEq⟩ := (image_psiMap_eq_effectiveFiber E).symm.subset W.2
    rw [← hEq, psiInvCoord_psiMap]
    exact ha⟩
  left_inv a := Subtype.ext (psiInvCoord_psiMap E a.1)
  right_inv W := by
    obtain ⟨a, _, hEq⟩ := (image_psiMap_eq_effectiveFiber E).symm.subset W.2
    apply Subtype.ext
    change psiMap E (psiInvCoord E W.1) = W.1
    rw [← hEq, psiInvCoord_psiMap]
  continuous_toFun :=
    ((contDiffOn_psiMap E).continuousOn.comp_continuous continuous_subtype_val
      fun a ↦ a.2).codRestrict _
  continuous_invFun :=
    ((contDiff_psiInvCoord E).continuous.comp continuous_subtype_val).codRestrict _

/-- Auxiliary helper: any subset `Z` of a finite-dimensional real normed space `M` covered around
each of its points by an open ambient neighborhood `U` and a `C^\infty` parameterization
`g : F → M` from an open domain `V ⊆ F` with a `C^\infty` left-inverse `π : M → F` satisfying
`U ∩ Z = g '' V` and `π '' U ⊆ V` is a `finrank ℝ F`-dimensional `C^\infty` embedded submanifold
of `M`. -/
theorem isEmbeddedSubmanifold_of_smoothGraphCharts
    {M F G : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {d : ℕ} (hd : Module.finrank ℝ F = d)
    (hdim : Module.finrank ℝ M = Module.finrank ℝ F + Module.finrank ℝ G)
    {Z : Set M}
    (hcharts : ∀ y ∈ Z,
      ∃ (U : Set M) (V : Set F) (g : F → M) (π : M → F) (L : M ≃L[ℝ] F × G),
        IsOpen U ∧ IsOpen V ∧ y ∈ U ∧
        (∀ x ∈ U, π x ∈ V) ∧
        (∀ u ∈ V, g u ∈ U ∧ π (g u) = u) ∧
        (∀ x ∈ U, x ∈ Z ↔ g (π x) = x) ∧
        (∀ x, (L x).1 = π x) ∧
        ContDiffOn ℝ ∞ g V ∧
        ContDiffOn ℝ ∞ π U) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, M) ∞ d Z := by
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (I := 𝓘(ℝ, M)) (r := ∞)
    hd hdim.symm fun y hyZ ↦ ?_
  obtain ⟨U, V, g, π, L, hU, hV, hyU, hπV, hgU, hZU, hL1, hg_smooth, hπ_smooth⟩ := hcharts y hyZ
  let toF : M → F × G := fun x ↦ ((L x).1, (L x).2 - (L (g (π x))).2)
  let invF : F × G → M := fun p ↦ L.symm (p.1, p.2 + (L (g p.1)).2)
  let T : Set (F × G) := {p : F × G | p.1 ∈ V ∧ invF p ∈ U}
  have hinv_cont : ContinuousOn invF (V ×ˢ Set.univ) := by
    refine L.symm.continuous.comp_continuousOn ?_
    refine continuousOn_fst.prodMk (continuousOn_snd.add ?_)
    exact (ContinuousLinearMap.snd ℝ F G).continuous.comp_continuousOn
      (L.continuous.comp_continuousOn
        (hg_smooth.continuousOn.comp continuousOn_fst fun p hp ↦ hp.1))
  have hT_open : IsOpen T := by
    have hT_eq : T = (V ×ˢ Set.univ) ∩ invF ⁻¹' U := by
      ext p; simp [T]
    rw [hT_eq]
    exact hinv_cont.isOpen_inter_preimage (hV.prod isOpen_univ) hU
  have hto_cont : ContinuousOn toF U := by
    refine ((ContinuousLinearMap.fst ℝ F G).continuous.comp L.continuous).continuousOn.prodMk ?_
    refine ((ContinuousLinearMap.snd ℝ F G).continuous.comp L.continuous).continuousOn.sub ?_
    refine (ContinuousLinearMap.snd ℝ F G).continuous.comp_continuousOn
      (L.continuous.comp_continuousOn ?_)
    exact hg_smooth.continuousOn.comp hπ_smooth.continuousOn hπV
  have hleft : ∀ x ∈ U, invF (toF x) = x := fun x _ ↦ by
    dsimp [toF, invF]
    rw [hL1 x, sub_add_cancel, ← hL1 x, Prod.mk.eta, L.symm_apply_apply]
  have hright : ∀ p ∈ T, toF (invF p) = p := fun p _ ↦ by
    have hp1 : π (invF p) = p.1 := by
      rw [← hL1 (invF p)]
      dsimp [invF]
      rw [L.apply_symm_apply]
    dsimp [toF]
    rw [hp1]
    dsimp [invF]
    rw [L.apply_symm_apply]
    ext <;> simp
  have hmap_src : ∀ x ∈ U, toF x ∈ T := fun x hx ↦ by
    refine ⟨?_, ?_⟩
    · dsimp [toF]; rw [hL1]; exact hπV x hx
    · rw [hleft x hx]; exact hx
  let e : OpenPartialHomeomorph M (F × G) :=
    { toFun := toF
      invFun := invF
      source := U
      target := T
      map_source' := hmap_src
      map_target' := fun _ hp ↦ hp.2
      left_inv' := hleft
      right_inv' := hright
      open_source := hU
      open_target := hT_open
      continuousOn_toFun := hto_cont
      continuousOn_invFun := hinv_cont.mono fun p hp ↦ ⟨hp.1, trivial⟩ }
  have hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) Z := by
    refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    change z ∈ Z ↔ (toF z).1 ∈ Set.univ ∧ (toF z).2 = 0
    simp only [mem_univ, true_and, toF, sub_eq_zero]
    rw [hZU z hz]
    constructor
    · intro hgz; rw [hgz]
    · intro hL2
      apply L.injective
      ext1
      · rw [hL1, hL1, (hgU (π z) (hπV z hz)).2]
      · exact hL2.symm
  have he_smooth : ContMDiffOn 𝓘(ℝ, M) 𝓘(ℝ, F × G) ∞ e e.source := by
    rw [contMDiffOn_iff_contDiffOn]
    refine ContDiffOn.prodMk ?_ ?_
    · exact ((ContinuousLinearMap.fst ℝ F G).contDiff.comp L.contDiff).contDiffOn
    · refine (((ContinuousLinearMap.snd ℝ F G).contDiff.comp L.contDiff).contDiffOn).sub ?_
      refine ((ContinuousLinearMap.snd ℝ F G).contDiff.comp L.contDiff).contDiffOn.comp ?_
        (mapsTo_univ _ _)
      exact hg_smooth.comp hπ_smooth hπV
  have he_symm_smooth : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, M) ∞ e.symm e.target := by
    rw [contMDiffOn_iff_contDiffOn]
    refine L.symm.contDiff.contDiffOn.comp ?_ (mapsTo_univ _ _)
    refine contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.add ?_)
    refine ((ContinuousLinearMap.snd ℝ F G).contDiff.comp L.contDiff).contDiffOn.comp ?_
      (mapsTo_univ _ _)
    exact hg_smooth.comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
  exact ⟨e, hyU, hslice, he_smooth, he_symm_smooth⟩

/-- Complement splitting helper: any continuous linear map `π : M →L[ℝ] F` with a continuous linear
right inverse `s : F →L[ℝ] M` (`π ∘ s = id`) induces a continuous linear equivalence
`M ≃L[ℝ] F × LinearMap.ker π` whose first component is `π`. -/
noncomputable def continuousLinearEquivOfRightInverse
    {M F : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (π : M →L[ℝ] F) (s : F →L[ℝ] M) (hπs : ∀ u : F, π (s u) = u) :
    M ≃L[ℝ] F × LinearMap.ker π.toLinearMap :=
  let kerProj : M →L[ℝ] LinearMap.ker π.toLinearMap :=
    (ContinuousLinearMap.id ℝ M - s.comp π).codRestrict (LinearMap.ker π.toLinearMap) fun x ↦ by
      change π (x - s (π x)) = 0
      rw [map_sub, hπs, sub_self]
  let fwd : M →L[ℝ] F × LinearMap.ker π.toLinearMap := π.prod kerProj
  let bwd : F × LinearMap.ker π.toLinearMap →L[ℝ] M :=
    s.comp (ContinuousLinearMap.fst ℝ F _) +
      (Submodule.subtypeL (LinearMap.ker π.toLinearMap)).comp (ContinuousLinearMap.snd ℝ F _)
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun x ↦ by
      change s (π x) + (x - s (π x)) = x
      exact add_sub_cancel (s (π x)) x)
    (fun p ↦ by
      have hk : π p.2.1 = 0 := p.2.2
      refine Prod.ext ?_ (Subtype.ext ?_)
      · change π (s p.1 + p.2.1) = p.1
        rw [map_add, hπs, hk, add_zero]
      · change (s p.1 + p.2.1) - s (π (s p.1 + p.2.1)) = p.2.1
        rw [map_add, hπs, hk, add_zero, add_sub_cancel_left])

@[simp]
theorem continuousLinearEquivOfRightInverse_fst
    {M F : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (π : M →L[ℝ] F) (s : F →L[ℝ] M) (hπs : ∀ u : F, π (s u) = u) (x : M) :
    (continuousLinearEquivOfRightInverse π s hπs x).1 = π x :=
  by rfl

/-- For every `d₁ : ℕ` and every effective tuple `E \in \mathcal{E}_{d_1}`, the set
`effectiveFiber E` of shallow networks `\mathbb{W} \in \mathcal{W}^{d_0, d_1, 1}` having effective
tuple `E` forms a `d₁`-dimensional `C^\infty` embedded submanifold of `\mathcal{W}^{d_0, d_1, 1}`
(line 354). -/
theorem isEmbeddedSubmanifold_effectiveFiber {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ParamSpace d₀ d₁) ∞ d₁ (effectiveFiber E) := by
  let πCLM : ParamSpace d₀ d₁ →L[ℝ] (Fin d₁ → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      E.orientations j • ((innerSL ℝ (E.normals j)).comp
        ((ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.fst ℝ (Fin d₁ → InputSpace d₀) _)))
  let sCLM : (Fin d₁ → ℝ) →L[ℝ] ParamSpace d₀ d₁ :=
    (ContinuousLinearMap.pi fun j ↦
      ((ContinuousLinearMap.proj j).smulRight (E.orientations j • E.normals j))).prod
      0
  have hπs : ∀ u : Fin d₁ → ℝ, πCLM (sCLM u) = u := fun u ↦ by
    ext j
    change E.orientations j * ⟪E.normals j, u j • (E.orientations j • E.normals j)⟫_ℝ = u j
    rw [real_inner_smul_right, real_inner_smul_right]
    have hn1 : ⟪E.normals j, E.normals j⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, O.norm_eq_one_of_mem_unitSphere (E.normals_mem j), one_pow]
    have hsq : E.orientations j * E.orientations j = 1 := by
      rcases E.orientations_mem j with h | h <;> simp [h]
    rw [hn1, mul_one]
    calc E.orientations j * (u j * E.orientations j)
        = (E.orientations j * E.orientations j) * u j := by ring
      _ = u j := by rw [hsq, one_mul]
  let L := continuousLinearEquivOfRightInverse πCLM sCLM hπs
  have hdim : Module.finrank ℝ (ParamSpace d₀ d₁) =
      Module.finrank ℝ (Fin d₁ → ℝ) + Module.finrank ℝ (LinearMap.ker πCLM.toLinearMap) := by
    rw [← Module.finrank_prod]
    exact L.toLinearEquiv.finrank_eq
  refine isEmbeddedSubmanifold_of_smoothGraphCharts (Module.finrank_fin_fun ℝ) hdim fun W hW ↦ ?_
  let U : Set (ParamSpace d₀ d₁) := πCLM ⁻¹' posOrthant d₁
  have hU_open : IsOpen U := (isOpen_posOrthant d₁).preimage πCLM.continuous
  obtain ⟨a₀, ha₀, rfl⟩ := (image_psiMap_eq_effectiveFiber E).symm.subset hW
  have hyU : psiMap E a₀ ∈ U := by
    change psiInvCoord E (psiMap E a₀) ∈ posOrthant d₁
    rw [psiInvCoord_psiMap]
    exact ha₀
  refine ⟨U, posOrthant d₁, psiMap E, πCLM, L, hU_open, isOpen_posOrthant d₁, hyU,
    fun x hx ↦ hx, fun u hu ↦ ⟨?_, ?_⟩, fun x hx ↦ ?_,
    continuousLinearEquivOfRightInverse_fst πCLM sCLM hπs,
    contDiffOn_psiMap E, πCLM.contDiff.contDiffOn⟩
  · change psiInvCoord E (psiMap E u) ∈ posOrthant d₁
    rw [psiInvCoord_psiMap]; exact hu
  · change psiInvCoord E (psiMap E u) = u
    exact psiInvCoord_psiMap E u
  · constructor
    · intro hxZ
      obtain ⟨a, _, rfl⟩ := (image_psiMap_eq_effectiveFiber E).symm.subset hxZ
      change psiMap E (psiInvCoord E (psiMap E a)) = psiMap E a
      rw [psiInvCoord_psiMap]
    · intro hgx
      rw [← hgx, ← image_psiMap_eq_effectiveFiber]
      exact ⟨πCLM x, hx, rfl⟩

/-- `effectiveFiber E` has exactly `1` connected component (line 354). -/
theorem natCard_connectedComponents_effectiveFiber {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) :
    Nat.card (ConnectedComponents (effectiveFiber E)) = 1 := by
  have _ : ConnectedSpace (posOrthant d₁) :=
    Subtype.connectedSpace (isConnected_posOrthant d₁)
  have _ : ConnectedSpace (effectiveFiber E) :=
    (psiHomeomorph E).surjective.connectedSpace (psiHomeomorph E).continuous
  exact Nat.card_unique

end Papers.arxiv_2108_05643

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Rueda Zoca, "A characterisation of
   $L_1$-preduals in terms of extending Lipschitz maps", arXiv:2104.06738,
   https://arxiv.org/abs/2104.06738. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06738.Defs

/-!
# Extension Bridges, Universe Transfers, and Witnesses for $L_1$-Preduals

This module develops constant-shift and isometric invariance helpers for `Metric.IsLipschitz` and
`Metric.lipschitzSeminorm`, elementary implications and universe transfers for the nonlinear
extension predicates in `Papers.arxiv_2104_06738.Defs`, and `[Nontrivial]` positive and
negative witnesses (all proved under standard Lean axioms) for Abraham Rueda Zoca, *A
characterisation of $L_1$-preduals in terms of extending Lipschitz maps*
(`main.tex`, `arXiv:2104.06738v1`).

## Main declarations

* `Papers.arxiv_2104_06738.isLipschitz_add_const`,
  `Papers.arxiv_2104_06738.isLipschitz_sub_const`,
  `Papers.arxiv_2104_06738.isLipschitz_add_const_iff`,
  `Papers.arxiv_2104_06738.isLipschitz_sub_const_iff`,
  `Papers.arxiv_2104_06738.lipschitzSeminorm_add_const`,
  `Papers.arxiv_2104_06738.lipschitzSeminorm_sub_const`: constant-shift invariance of
  `Metric.IsLipschitz` and `Metric.lipschitzSeminorm`.
* `Papers.arxiv_2104_06738.isLipschitz_of_finite`,
  `Papers.arxiv_2104_06738.isLipschitz_comp_isometric`,
  `Papers.arxiv_2104_06738.lipschitzSeminorm_comp_isometric`: automatic Lipschitz continuity on
  finite metric spaces and isometric invariance of `Metric.IsLipschitz` and
  `Metric.lipschitzSeminorm`.
* `Papers.arxiv_2104_06738.HasEpsilonFiniteExtensionProperty.mono`,
  `Papers.arxiv_2104_06738.hasEpsilonFiniteExtensionProperty_zero_iff_norm_eq`,
  `Papers.arxiv_2104_06738.hasAlmostFiniteExtensionProperty_iff_forall_finite`,
  `Papers.arxiv_2104_06738.HasLipschitzCompactExtension.hasLipschitzCompactToLipExtension`,
  `Papers.arxiv_2104_06738.HasLipschitzCompactToLipExtension.hasAlmostFiniteExtensionProperty`,
  and `HasEpsilonFiniteExtensionProperty.hasZeroFiniteFourPointExtensionProperty` (in
  `Papers.arxiv_2104_06738`): elementary bridges among the extension predicates
  (`(2) ⇒ (2') ⇒ (4)` and `(5) ⇒ (6)`).
* `Papers.arxiv_2104_06738.HasEpsilonFiniteExtensionProperty.cast_univ`,
  `Papers.arxiv_2104_06738.hasEpsilonFiniteExtensionProperty_univ_iff`,
  `Papers.arxiv_2104_06738.HasAlmostFiniteExtensionProperty.cast_univ`,
  `Papers.arxiv_2104_06738.hasAlmostFiniteExtensionProperty_univ_iff`,
  `Papers.arxiv_2104_06738.HasZeroFiniteFourPointExtensionProperty.cast_univ`,
  `Papers.arxiv_2104_06738.hasZeroFiniteFourPointExtensionProperty_univ_iff`: domain-universe
  invariance of the finite extension properties.
* `Papers.arxiv_2104_06738.real_hasLipschitzCompactExtension`,
  `Papers.arxiv_2104_06738.real_hasLipschitzCompactToLipExtension`,
  `Papers.arxiv_2104_06738.real_hasEpsilonFiniteExtensionProperty_zero`,
  `Papers.arxiv_2104_06738.real_hasAlmostFiniteExtensionProperty`,
  `Papers.arxiv_2104_06738.real_hasZeroFiniteFourPointExtensionProperty`,
  `Papers.arxiv_2104_06738.euclideanTwo_not_hasEpsilonFiniteExtensionProperty_one_tenth`,
  `Papers.arxiv_2104_06738.euclideanTwo_not_hasZeroFiniteFourPointExtensionProperty`,
  `Papers.arxiv_2104_06738.euclideanTwo_not_hasAlmostFiniteExtensionProperty`,
  `Papers.arxiv_2104_06738.euclideanTwo_not_hasLipschitzCompactToLipExtension`,
  `Papers.arxiv_2104_06738.euclideanTwo_not_hasLipschitzCompactExtension`: `[Nontrivial]`
  positive witnesses on `ℝ` and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

namespace Papers.arxiv_2104_06738

open Metric Set NormedSpace
open scoped Finset NNReal

universe u v w

section ShiftAndFiniteHelpers

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Adding a constant vector preserves `Metric.IsLipschitz`. -/
theorem isLipschitz_add_const {f : X → E} (hf : IsLipschitz f) (v : E) :
    IsLipschitz (fun x ↦ f x + v) :=
  hf.add (isLipschitz_const v)

/-- Subtracting a constant vector preserves `Metric.IsLipschitz`. -/
theorem isLipschitz_sub_const {f : X → E} (hf : IsLipschitz f) (v : E) :
    IsLipschitz (fun x ↦ f x - v) :=
  hf.sub (isLipschitz_const v)

/-- Shifting a map by adding a constant vector preserves and reflects `Metric.IsLipschitz`. -/
theorem isLipschitz_add_const_iff (f : X → E) (v : E) :
    IsLipschitz (fun x ↦ f x + v) ↔ IsLipschitz f := by
  simp only [isLipschitz_iff_exists_real, dist_add_right]

/-- Shifting a map by subtracting a constant vector preserves and reflects `Metric.IsLipschitz`. -/
theorem isLipschitz_sub_const_iff (f : X → E) (v : E) :
    IsLipschitz (fun x ↦ f x - v) ↔ IsLipschitz f := by
  simp only [sub_eq_add_neg, isLipschitz_add_const_iff]

/-- Adding a constant vector does not change `Metric.lipschitzSeminorm` (for all maps `f : X → E`,
whether Lipschitz or not). -/
theorem lipschitzSeminorm_add_const (f : X → E) (v : E) :
    lipschitzSeminorm (fun x ↦ f x + v) = lipschitzSeminorm f := by
  simp only [lipschitzSeminorm_def, dist_add_right]

/-- Subtracting a constant vector does not change `Metric.lipschitzSeminorm` (for all maps
`f : X → E`, whether Lipschitz or not). -/
theorem lipschitzSeminorm_sub_const (f : X → E) (v : E) :
    lipschitzSeminorm (fun x ↦ f x - v) = lipschitzSeminorm f := by
  simp only [sub_eq_add_neg, lipschitzSeminorm_add_const]

/-- Every mapping from a finite separated metric space into a pseudometric space is globally
Lipschitz. -/
theorem isLipschitz_of_finite {N Y : Type*} [MetricSpace N] [Finite N] [PseudoMetricSpace Y]
    (f : N → Y) : IsLipschitz f := by
  classical
  let instFin : Fintype N := Fintype.ofFinite N
  rcases isEmpty_or_nonempty N with hEmpty | hNe
  · exact isLipschitz_iff_exists_real.mpr ⟨0, le_rfl, fun x ↦ isEmptyElim x⟩
  · obtain ⟨x₀⟩ := hNe
    have hUnivNe : (Finset.univ : Finset (N × N)).Nonempty :=
      ⟨(x₀, x₀), Finset.mem_univ _⟩
    let q : N × N → ℝ := fun p ↦ if p.1 = p.2 then 0 else dist (f p.1) (f p.2) / dist p.1 p.2
    let L : ℝ := Finset.univ.sup' hUnivNe q
    have hL_nonneg : 0 ≤ L := by
      have h0 : q (x₀, x₀) = 0 := by simp [q]
      exact h0.symm.trans_le (Finset.le_sup' q (Finset.mem_univ (x₀, x₀)))
    refine isLipschitz_iff_exists_real.mpr ⟨L, hL_nonneg, fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hd : 0 < dist x y := dist_pos.mpr hxy
      have hdiv : dist (f x) (f y) / dist x y ≤ L := by
        simpa only [q, hxy, ↓reduceIte] using Finset.le_sup' q (Finset.mem_univ (x, y))
      exact (div_le_iff₀ hd).mp hdiv

/-- Pre-composing a mapping with an isometric equivalence preserves and reflects
`Metric.IsLipschitz` across arbitrary universes. -/
theorem isLipschitz_comp_isometric {M' M Y : Type*} [PseudoMetricSpace M'] [PseudoMetricSpace M]
    [PseudoMetricSpace Y] (f : M → Y) (e : M' ≃ᵢ M) :
    IsLipschitz (f ∘ e) ↔ IsLipschitz f := by
  simp only [isLipschitz_iff_exists_real]
  refine exists_congr fun L ↦ and_congr_right fun _ ↦ ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · simpa only [Function.comp_apply, e.apply_symm_apply, e.symm.dist_eq] using
      h (e.symm x) (e.symm y)
  · simpa only [Function.comp_apply, e.dist_eq] using h (e x) (e y)

/-- Pre-composing a mapping with an isometric equivalence preserves `Metric.lipschitzSeminorm`
across arbitrary universes (valid whether `f` is Lipschitz or not). -/
theorem lipschitzSeminorm_comp_isometric {M' M Y : Type*} [PseudoMetricSpace M']
    [PseudoMetricSpace M] [PseudoMetricSpace Y] (f : M → Y) (e : M' ≃ᵢ M) :
    lipschitzSeminorm (f ∘ e) = lipschitzSeminorm f := by
  rw [lipschitzSeminorm_def, lipschitzSeminorm_def]
  congr 1
  ext L
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · simpa only [Function.comp_apply, e.apply_symm_apply, e.symm.dist_eq] using
      h (e.symm x) (e.symm y)
  · simpa only [Function.comp_apply, e.dist_eq] using h (e x) (e y)

end ShiftAndFiniteHelpers

section BridgesAndUniverseTransfers

/-- Monotonicity of `HasEpsilonFiniteExtensionProperty` in the distortion parameter `ε`. -/
theorem HasEpsilonFiniteExtensionProperty.mono {X : Type u} [SeminormedAddCommGroup X]
    {ε₁ ε₂ : ℝ} (h : HasEpsilonFiniteExtensionProperty.{u, v} X ε₁)
    (hε : ε₁ ≤ ε₂) : HasEpsilonFiniteExtensionProperty.{u, v} X ε₂ := by
  intro M _ _ N f hf
  obtain ⟨F, hFLip, hFExt, hFNorm⟩ := h M N f hf
  refine ⟨F, hFLip, hFExt, hFNorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (lipschitzSeminorm_nonneg f)

/-- The `0`-finite extension property is equivalent to existence of Lipschitz extensions on finite
metric spaces preserving `Metric.lipschitzSeminorm` with exact equality. -/
theorem hasEpsilonFiniteExtensionProperty_zero_iff_norm_eq {X : Type u}
    [SeminormedAddCommGroup X] :
    HasEpsilonFiniteExtensionProperty.{u, v} X 0 ↔
      ∀ (M : Type v) [MetricSpace M] [Finite M] (N : Set M) (f : N → X),
        IsLipschitz f →
          ∃ F : M → X,
            IsLipschitz F ∧
            (∀ x : N, F x = f x) ∧
            lipschitzSeminorm F = lipschitzSeminorm f := by
  rw [hasEpsilonFiniteExtensionProperty_def]
  refine forall_congr' fun M ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun N ↦ forall_congr' fun f ↦ imp_congr_right fun _ ↦
      exists_congr fun F ↦ and_congr_right fun hFLip ↦ and_congr_right fun hFExt ↦ ?_
  rw [add_zero, one_mul]
  refine ⟨fun hle ↦ le_antisymm hle ?_, le_of_eq⟩
  rw [lipschitzSeminorm_congr (fun x : N ↦ (hFExt x).symm)]
  exact lipschitzSeminorm_restrict_le hFLip N

/-- Equivalence between `HasAlmostFiniteExtensionProperty` and the formulation placing `∀ ε > 0`
inside the finite-metric-space and Lipschitz-map quantifiers. -/
theorem hasAlmostFiniteExtensionProperty_iff_forall_finite {X : Type u}
    [SeminormedAddCommGroup X] :
    HasAlmostFiniteExtensionProperty.{u, v} X ↔
      ∀ (M : Type v) [MetricSpace M] [Finite M] (N : Set M) (f : N → X),
        IsLipschitz f →
        ∀ ε : ℝ, 0 < ε →
          ∃ F : M → X,
            IsLipschitz F ∧
            (∀ x : N, F x = f x) ∧
            lipschitzSeminorm F ≤ (1 + ε) * lipschitzSeminorm f :=
  ⟨fun h M _ _ N f hf ε hε ↦ h ε hε M N f hf,
    fun h ε hε M _ _ N f hf ↦ h M N f hf ε hε⟩

/-- Bridge (under standard Lean axioms): the Lipschitz compact extension property implies the
Lipschitz-compact-to-Lipschitz extension property, since every Lipschitz compact map on a metric
space is Lipschitz. -/
theorem HasLipschitzCompactExtension.hasLipschitzCompactToLipExtension {X : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasLipschitzCompactExtension.{u, v} X) :
    HasLipschitzCompactToLipExtension.{u, v} X := by
  intro M _ N f hf ε hε
  obtain ⟨F, hFComp, hFExt, hFNorm⟩ := hX M N f hf ε hε
  exact ⟨F, hFComp.isLipschitz, hFExt, hFNorm⟩

/-- Bridge (under standard Lean axioms): for any real normed space `X`, the
Lipschitz-compact-to-Lipschitz extension property implies the almost finite extension property
because every mapping out of a finite subset is Lipschitz compact. -/
theorem HasLipschitzCompactToLipExtension.hasAlmostFiniteExtensionProperty {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasLipschitzCompactToLipExtension.{u, v} X) :
    HasAlmostFiniteExtensionProperty.{u, v} X := by
  intro ε hε M _ _ N f _
  exact hX M N f (isLipschitzCompact_of_finite f) ε hε

/-- Bridge (under standard Lean axioms): the `0`-finite extension property implies the
`4`-to-`5`-point norm-preserving extension property. -/
theorem HasEpsilonFiniteExtensionProperty.hasZeroFiniteFourPointExtensionProperty {X : Type u}
    [SeminormedAddCommGroup X]
    (hX : HasEpsilonFiniteExtensionProperty.{u, v} X 0) :
    HasZeroFiniteFourPointExtensionProperty.{u, v} X := by
  have h0 := (hasEpsilonFiniteExtensionProperty_zero_iff_norm_eq.{u, v} (X := X)).mp hX
  intro M _ _ N _ _ f hf
  exact h0 M N f hf

private theorem transfer_extension_along_isometric {X : Type u} [SeminormedAddCommGroup X]
    {M : Type v} {M' : Type w} [MetricSpace M] [MetricSpace M']
    (e : M' ≃ᵢ M) {N : Set M} {f : N → X} {F' : M' → X} (hF'Lip : IsLipschitz F')
    (hF'Ext : ∀ y : ↥(e ⁻¹' N), F' y = f ⟨e y.1, y.2⟩) :
    IsLipschitz (F' ∘ e.symm) ∧
      (∀ x : N, (F' ∘ e.symm) x = f x) ∧
      lipschitzSeminorm (F' ∘ e.symm) = lipschitzSeminorm F' := by
  refine ⟨(isLipschitz_comp_isometric F' e.symm).mpr hF'Lip, fun x ↦ ?_,
    lipschitzSeminorm_comp_isometric F' e.symm⟩
  have hx : e.symm x.1 ∈ e ⁻¹' N := by
    simpa only [mem_preimage, e.apply_symm_apply] using x.2
  have hval := hF'Ext ⟨e.symm x.1, hx⟩
  simpa only [Function.comp_apply, Subtype.mk.injEq, e.apply_symm_apply] using hval

/-- Universe transfer for `HasEpsilonFiniteExtensionProperty`: finite metric spaces in `Type v`
are isometric to `ULift.{w} (Fin (Nat.card M))` in `Type w`. -/
theorem HasEpsilonFiniteExtensionProperty.cast_univ {X : Type u} [SeminormedAddCommGroup X]
    {ε : ℝ}
    (h : HasEpsilonFiniteExtensionProperty.{u, w} X ε) :
    HasEpsilonFiniteExtensionProperty.{u, v} X ε := by
  intro M instM _ N f hf
  let e : ULift.{w} (Fin (Nat.card M)) ≃ M := Equiv.ulift.trans (Finite.equivFin M).symm
  let instM' : MetricSpace (ULift.{w} (Fin (Nat.card M))) :=
    MetricSpace.induced e e.injective instM
  let eIso : ULift.{w} (Fin (Nat.card M)) ≃ᵢ M :=
    { toEquiv := e
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  let eNIso : ↥(eIso ⁻¹' N) ≃ᵢ N :=
    { toEquiv := e.subtypeEquiv fun _ ↦ Iff.rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  have hf' : IsLipschitz (f ∘ eNIso) :=
    (isLipschitz_comp_isometric f eNIso).mpr hf
  obtain ⟨F', hF'Lip, hF'Ext, hF'Norm⟩ := h (ULift.{w} (Fin (Nat.card M))) (eIso ⁻¹' N)
    (f ∘ eNIso) hf'
  obtain ⟨hFLip, hFExt, hFSemi⟩ := transfer_extension_along_isometric eIso hF'Lip hF'Ext
  refine ⟨F' ∘ eIso.symm, hFLip, hFExt, ?_⟩
  rw [hFSemi]
  simpa only [lipschitzSeminorm_comp_isometric f eNIso] using hF'Norm

/-- Domain-universe invariance of `HasEpsilonFiniteExtensionProperty`. -/
theorem hasEpsilonFiniteExtensionProperty_univ_iff {X : Type u} [SeminormedAddCommGroup X]
    {ε : ℝ} :
    HasEpsilonFiniteExtensionProperty.{u, v} X ε ↔
      HasEpsilonFiniteExtensionProperty.{u, w} X ε :=
  ⟨HasEpsilonFiniteExtensionProperty.cast_univ, HasEpsilonFiniteExtensionProperty.cast_univ⟩

/-- Universe transfer for `HasAlmostFiniteExtensionProperty`. -/
theorem HasAlmostFiniteExtensionProperty.cast_univ {X : Type u} [SeminormedAddCommGroup X]
    (h : HasAlmostFiniteExtensionProperty.{u, w} X) :
    HasAlmostFiniteExtensionProperty.{u, v} X :=
  fun ε hε ↦ (h ε hε).cast_univ

/-- Domain-universe invariance of `HasAlmostFiniteExtensionProperty`. -/
theorem hasAlmostFiniteExtensionProperty_univ_iff {X : Type u} [SeminormedAddCommGroup X] :
    HasAlmostFiniteExtensionProperty.{u, v} X ↔
      HasAlmostFiniteExtensionProperty.{u, w} X :=
  ⟨HasAlmostFiniteExtensionProperty.cast_univ, HasAlmostFiniteExtensionProperty.cast_univ⟩

/-- Universe transfer for `HasZeroFiniteFourPointExtensionProperty`. -/
theorem HasZeroFiniteFourPointExtensionProperty.cast_univ {X : Type u} [SeminormedAddCommGroup X]
    (h : HasZeroFiniteFourPointExtensionProperty.{u, w} X) :
    HasZeroFiniteFourPointExtensionProperty.{u, v} X := by
  intro M instM _ N hNcard hMcard f hf
  let e : ULift.{w} (Fin (Nat.card M)) ≃ M := Equiv.ulift.trans (Finite.equivFin M).symm
  let instM' : MetricSpace (ULift.{w} (Fin (Nat.card M))) :=
    MetricSpace.induced e e.injective instM
  let eIso : ULift.{w} (Fin (Nat.card M)) ≃ᵢ M :=
    { toEquiv := e
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  let eNIso : ↥(eIso ⁻¹' N) ≃ᵢ N :=
    { toEquiv := e.subtypeEquiv fun _ ↦ Iff.rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  have hN'card : (eIso ⁻¹' N).ncard = 4 := by
    rw [← Nat.card_coe_set_eq, ← hNcard, ← Nat.card_coe_set_eq]
    exact Nat.card_congr eNIso.toEquiv
  have hM'card : Nat.card (ULift.{w} (Fin (Nat.card M))) = 5 :=
    (Nat.card_congr e).trans hMcard
  have hf' : IsLipschitz (f ∘ eNIso) :=
    (isLipschitz_comp_isometric f eNIso).mpr hf
  obtain ⟨F', hF'Lip, hF'Ext, hF'Norm⟩ :=
    h (ULift.{w} (Fin (Nat.card M))) (eIso ⁻¹' N) hN'card hM'card (f ∘ eNIso) hf'
  obtain ⟨hFLip, hFExt, hFSemi⟩ := transfer_extension_along_isometric eIso hF'Lip hF'Ext
  refine ⟨F' ∘ eIso.symm, hFLip, hFExt, ?_⟩
  rw [hFSemi, hF'Norm, lipschitzSeminorm_comp_isometric]

/-- Domain-universe invariance of `HasZeroFiniteFourPointExtensionProperty`. -/
theorem hasZeroFiniteFourPointExtensionProperty_univ_iff {X : Type u} [SeminormedAddCommGroup X] :
    HasZeroFiniteFourPointExtensionProperty.{u, v} X ↔
      HasZeroFiniteFourPointExtensionProperty.{u, w} X :=
  ⟨HasZeroFiniteFourPointExtensionProperty.cast_univ,
    HasZeroFiniteFourPointExtensionProperty.cast_univ⟩

end BridgesAndUniverseTransfers

section PositiveWitnesses

/-- Positive `[Nontrivial]` witness (under standard Lean axioms): `ℝ` satisfies
`HasLipschitzCompactExtension.{0, v} ℝ` for every domain universe `v` by sharp McShane--Whitney
extension and finite-dimensionality of `ℝ`. -/
theorem real_hasLipschitzCompactExtension : HasLipschitzCompactExtension.{0, v} ℝ := by
  intro M _ N f hf ε hε
  obtain ⟨F, hFLip, hFSemi, hFExt⟩ := hf.isLipschitz.exists_extension_lipschitzSeminorm_eq
  refine ⟨F, hFLip.isLipschitzCompact_of_finiteDimensional, hFExt, ?_⟩
  rw [hFSemi]
  exact le_mul_of_one_le_left (lipschitzSeminorm_nonneg f) (by linarith)

/-- Positive `[Nontrivial]` witness (under standard Lean axioms): `ℝ` satisfies
`HasLipschitzCompactToLipExtension.{0, v} ℝ` for every domain universe `v`. -/
theorem real_hasLipschitzCompactToLipExtension : HasLipschitzCompactToLipExtension.{0, v} ℝ :=
  real_hasLipschitzCompactExtension.hasLipschitzCompactToLipExtension

/-- Positive `[Nontrivial]` witness (under standard Lean axioms): `ℝ` satisfies
`HasEpsilonFiniteExtensionProperty.{0, v} ℝ 0` for every domain universe `v`. -/
theorem real_hasEpsilonFiniteExtensionProperty_zero :
    HasEpsilonFiniteExtensionProperty.{0, v} ℝ 0 := by
  refine (hasEpsilonFiniteExtensionProperty_zero_iff_norm_eq.{0, v} (X := ℝ)).mpr ?_
  intro M _ _ N f hf
  obtain ⟨F, hFLip, hFSemi, hFExt⟩ := hf.exists_extension_lipschitzSeminorm_eq
  exact ⟨F, hFLip, hFExt, hFSemi⟩

/-- Positive `[Nontrivial]` witness (under standard Lean axioms): `ℝ` satisfies
`HasAlmostFiniteExtensionProperty.{0, v} ℝ` for every domain universe `v`. -/
theorem real_hasAlmostFiniteExtensionProperty : HasAlmostFiniteExtensionProperty.{0, v} ℝ :=
  fun _ hε ↦ real_hasEpsilonFiniteExtensionProperty_zero.mono hε.le

/-- Positive `[Nontrivial]` witness (under standard Lean axioms): `ℝ` satisfies
`HasZeroFiniteFourPointExtensionProperty.{0, v} ℝ` for every domain universe `v`. -/
theorem real_hasZeroFiniteFourPointExtensionProperty :
    HasZeroFiniteFourPointExtensionProperty.{0, v} ℝ :=
  real_hasEpsilonFiniteExtensionProperty_zero.hasZeroFiniteFourPointExtensionProperty

end PositiveWitnesses

section NegativeWitnesses

private def fivePointVec : Fin 5 → (Fin 3 → ℝ)
  | 0 => ![1, -1, -1]
  | 1 => ![-1, 1, -1]
  | 2 => ![-1, -1, 1]
  | 3 => ![1, 1, 1]
  | 4 => ![0, 0, 0]

private lemma dist_fin3_eq {u v : Fin 3 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hle : ∀ k : Fin 3, |u k - v k| ≤ r) (hex : ∃ k : Fin 3, |u k - v k| = r) :
    dist u v = r := by
  rw [dist_eq_norm]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hr).mpr fun k ↦ ?_) ?_
  · simpa only [Pi.sub_apply, Real.norm_eq_abs] using hle k
  · rcases hex with ⟨k, hk⟩
    calc r
      _ = ‖(u - v) k‖ := by simp only [Pi.sub_apply, Real.norm_eq_abs, hk]
      _ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) k

private lemma dist_fivePointVec_castSucc {i j : Fin 4} (hij : i ≠ j) :
    dist (fivePointVec i.castSucc) (fivePointVec j.castSucc) = 2 := by
  refine dist_fin3_eq (by norm_num) (fun k ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [fivePointVec]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨0, by norm_num [fivePointVec]⟩
    · exact ⟨0, by norm_num [fivePointVec]⟩
    · exact ⟨1, by norm_num [fivePointVec]⟩
    · exact ⟨0, by norm_num [fivePointVec]⟩
    · exact absurd rfl hij
    · exact ⟨1, by norm_num [fivePointVec]⟩
    · exact ⟨0, by norm_num [fivePointVec]⟩
    · exact ⟨0, by norm_num [fivePointVec]⟩
    · exact ⟨1, by norm_num [fivePointVec]⟩
    · exact absurd rfl hij
    · exact ⟨0, by norm_num [fivePointVec]⟩
    · exact ⟨1, by norm_num [fivePointVec]⟩
    · exact ⟨0, by norm_num [fivePointVec]⟩
    · exact ⟨0, by norm_num [fivePointVec]⟩
    · exact absurd rfl hij

private lemma dist_fivePointVec_four (i : Fin 4) :
    dist (fivePointVec 4) (fivePointVec i.castSucc) = 1 := by
  refine dist_fin3_eq zero_le_one (fun k ↦ ?_) ⟨0, ?_⟩
  · fin_cases i <;> fin_cases k <;> norm_num [fivePointVec]
  · fin_cases i <;> norm_num [fivePointVec]

private lemma fivePointVec_injective : Function.Injective fivePointVec := by
  intro i j hij
  by_contra hne
  have hd0 : dist (fivePointVec i) (fivePointVec j) = 0 := by simp [hij]
  have hdpos : 0 < dist (fivePointVec i) (fivePointVec j) := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · have hij' : i' ≠ j' := fun h ↦ hne (congrArg Fin.castSucc h)
      rw [dist_fivePointVec_castSucc hij']
      norm_num
    · rw [dist_comm]
      change 0 < dist (fivePointVec 4) (fivePointVec i'.castSucc)
      rw [dist_fivePointVec_four i']
      exact zero_lt_one
    · change 0 < dist (fivePointVec 4) (fivePointVec j'.castSucc)
      rw [dist_fivePointVec_four j']
      exact zero_lt_one
    · exact absurd rfl hne
  linarith

private noncomputable def eucTriVertex : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![2, 0]
  | 2 => WithLp.toLp 2 ![1, Real.sqrt 3]
  | 3 => WithLp.toLp 2 ![0, 0]

private lemma dist_eucTriVertex_le_two (i j : Fin 4) :
    dist (eucTriVertex i) (eucTriVertex j) ≤ 2 := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h01 : dist (eucTriVertex 0) (eucTriVertex 1) = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [eucTriVertex, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
    norm_num [hsq4]
  have h02 : dist (eucTriVertex 0) (eucTriVertex 2) = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [eucTriVertex, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
    rw [show |(0 : ℝ) - 1| ^ 2 + |(0 : ℝ) - Real.sqrt 3| ^ 2 = 1 + (Real.sqrt 3) ^ 2 by
      simp [sq_abs], hsq3]
    norm_num [hsq4]
  have h12 : dist (eucTriVertex 1) (eucTriVertex 2) = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [eucTriVertex, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
    rw [show |(2 : ℝ) - 1| ^ 2 + |(0 : ℝ) - Real.sqrt 3| ^ 2 = 1 + (Real.sqrt 3) ^ 2 by
      simp [sq_abs]; norm_num, hsq3]
    norm_num [hsq4]
  have heuc_mem : ∀ k : Fin 4,
      eucTriVertex k = eucTriVertex 0 ∨
        eucTriVertex k = eucTriVertex 1 ∨
        eucTriVertex k = eucTriVertex 2 := by
    intro k
    fin_cases k <;> simp [eucTriVertex]
  rcases heuc_mem i with hi | hi | hi <;> rcases heuc_mem j with hj | hj | hj <;> rw [hi, hj]
  · simp
  · exact h01.le
  · exact h02.le
  · rw [dist_comm]
    exact h01.le
  · simp
  · exact h12.le
  · rw [dist_comm]
    exact h02.le
  · rw [dist_comm]
    exact h12.le
  · simp

/-- Core 5-point counterexample in `Fin 3 → ℝ`: mapping the four alternating cube vertices
`m₀, m₁, m₂, m₃` (pairwise at `ℓ^∞`-distance `2`) to the equilateral triangle vertices
`(0, 0), (2, 0), (1, √3), (0, 0)` in `EuclideanSpace ℝ (Fin 2)` gives a `1`-Lipschitz map that
admits no `(1 + ε)`-Lipschitz extension to the center `m₄ = (0, 0, 0)` whenever `0 ≤ 1 + ε` and
`3 * (1 + ε) ^ 2 < 4`. -/
private theorem not_exists_fivePoint_extension_of_three_mul_sq_lt_four {ε : ℝ}
    (hε_nonneg : 0 ≤ 1 + ε) (hε_lt : 3 * (1 + ε) ^ 2 < 4) :
    let M₀ : Set (Fin 3 → ℝ) := range fivePointVec
    let eM : Fin 5 ≃ ↥M₀ := Equiv.ofInjective fivePointVec fivePointVec_injective
    let N₀ : Set ↥M₀ := range (fun i : Fin 4 ↦ eM i.castSucc)
    N₀.ncard = 4 ∧ Nat.card ↥M₀ = 5 ∧
    ∃ f : ↥N₀ → EuclideanSpace ℝ (Fin 2),
      IsLipschitz f ∧
      ¬ ∃ F : ↥M₀ → EuclideanSpace ℝ (Fin 2),
          IsLipschitz F ∧
          (∀ x : ↥N₀, F x = f x) ∧
          lipschitzSeminorm F ≤ (1 + ε) * lipschitzSeminorm f := by
  intro M₀ eM N₀
  have hinjN : Function.Injective (fun i : Fin 4 ↦ eM i.castSucc) :=
    eM.injective.comp (Fin.castSucc_injective 4)
  let eN : Fin 4 ≃ ↥N₀ := Equiv.ofInjective (fun i : Fin 4 ↦ eM i.castSucc) hinjN
  have hNcard : N₀.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr eN.symm).trans (Nat.card_fin 4)
  have hMcard : Nat.card ↥M₀ = 5 := (Nat.card_congr eM.symm).trans (Nat.card_fin 5)
  let f : ↥N₀ → EuclideanSpace ℝ (Fin 2) := eucTriVertex ∘ eN.symm
  have hf_bound : ∀ x y : ↥N₀, dist (f x) (f y) ≤ 1 * dist x y := by
    intro x y
    obtain ⟨i, rfl⟩ := eN.surjective x
    obtain ⟨j, rfl⟩ := eN.surjective y
    simp only [f, Function.comp_apply, eN.symm_apply_apply, one_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · have hdN : dist (eN i) (eN j) = 2 := by
        change dist (fivePointVec i.castSucc) (fivePointVec j.castSucc) = 2
        exact dist_fivePointVec_castSucc hij
      rw [hdN]
      exact dist_eucTriVertex_le_two i j
  have hfLip : IsLipschitz f :=
    isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, hf_bound⟩
  have hfSemi : lipschitzSeminorm f ≤ 1 :=
    lipschitzSeminorm_le_of_forall zero_le_one hf_bound
  refine ⟨hNcard, hMcard, f, hfLip, ?_⟩
  rintro ⟨F, hFLip, hFExt, hFNorm⟩
  have hFBound : lipschitzSeminorm F ≤ 1 + ε :=
    hFNorm.trans ((mul_le_mul_of_nonneg_left hfSemi hε_nonneg).trans_eq (mul_one _))
  let z : EuclideanSpace ℝ (Fin 2) := F (eM 4)
  have hz_dist : ∀ i : Fin 4, dist z (eucTriVertex i) ≤ 1 + ε := by
    intro i
    have hFi : F (eM i.castSucc) = eucTriVertex i := by
      have hco : ((eN i : ↥N₀) : ↥M₀) = eM i.castSucc :=
        congrArg Subtype.val (Equiv.ofInjective_apply _ hinjN i)
      have hval : f (eN i) = eucTriVertex i := by
        simp only [f, Function.comp_apply, eN.symm_apply_apply]
      rw [← hco, hFExt (eN i), hval]
    have hd1 : dist (eM 4) (eM i.castSucc) = 1 := dist_fivePointVec_four i
    calc dist z (eucTriVertex i)
      _ = dist (F (eM 4)) (F (eM i.castSucc)) := by rw [hFi]
      _ ≤ lipschitzSeminorm F * dist (eM 4) (eM i.castSucc) :=
        dist_le_lipschitzSeminorm_mul_dist hFLip (eM 4) (eM i.castSucc)
      _ = lipschitzSeminorm F := by rw [hd1, mul_one]
      _ ≤ 1 + ε := hFBound
  have hsq_le : ∀ i : Fin 4, dist z (eucTriVertex i) ^ 2 ≤ (1 + ε) ^ 2 := by
    intro i
    have hi := hz_dist i
    have hd_nn : 0 ≤ dist z (eucTriVertex i) := dist_nonneg
    nlinarith
  have hs0 : (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 ≤ (1 + ε) ^ 2 := by
    have h0 := hsq_le 0
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at h0
    simpa [eucTriVertex, Real.dist_eq] using h0
  have hs1 : (z.ofLp 0 - 2) ^ 2 + (z.ofLp 1) ^ 2 ≤ (1 + ε) ^ 2 := by
    have h1 := hsq_le 1
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at h1
    simpa [eucTriVertex, Real.dist_eq] using h1
  have hs2 : (z.ofLp 0 - 1) ^ 2 + (z.ofLp 1 - Real.sqrt 3) ^ 2 ≤ (1 + ε) ^ 2 := by
    have h2 := hsq_le 2
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at h2
    simpa [eucTriVertex, Real.dist_eq] using h2
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hid :
      3 * (z.ofLp 0 - 1) ^ 2 + 3 * (z.ofLp 1 - Real.sqrt 3 / 3) ^ 2 + 4 =
        ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2) +
          ((z.ofLp 0 - 2) ^ 2 + (z.ofLp 1) ^ 2) +
          ((z.ofLp 0 - 1) ^ 2 + (z.ofLp 1 - Real.sqrt 3) ^ 2) +
          (2 / 3) * (3 - (Real.sqrt 3) ^ 2) := by
    ring
  have hsum_ge : 4 ≤ 3 * (1 + ε) ^ 2 := by
    have hnn1 : 0 ≤ (z.ofLp 0 - 1) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ (z.ofLp 1 - Real.sqrt 3 / 3) ^ 2 := sq_nonneg _
    linarith
  linarith

/-- Negative `[Nontrivial]` witness (under standard Lean axioms): `EuclideanSpace ℝ (Fin 2)` fails
the `(1 / 10)`-finite extension property in every domain universe `v`. -/
theorem euclideanTwo_not_hasEpsilonFiniteExtensionProperty_one_tenth :
    ¬ HasEpsilonFiniteExtensionProperty.{0, v} (EuclideanSpace ℝ (Fin 2)) (1 / 10) := by
  rw [hasEpsilonFiniteExtensionProperty_univ_iff.{0, v, 0}]
  intro h
  obtain ⟨_, _, f, hfLip, hno⟩ :=
    not_exists_fivePoint_extension_of_three_mul_sq_lt_four (ε := 1 / 10) (by norm_num) (by norm_num)
  exact hno (h _ _ f hfLip)

/-- Negative `[Nontrivial]` witness (under standard Lean axioms): `EuclideanSpace ℝ (Fin 2)` fails
the `4`-to-`5`-point norm-preserving finite extension property in every domain universe `v`. -/
theorem euclideanTwo_not_hasZeroFiniteFourPointExtensionProperty :
    ¬ HasZeroFiniteFourPointExtensionProperty.{0, v} (EuclideanSpace ℝ (Fin 2)) := by
  rw [hasZeroFiniteFourPointExtensionProperty_univ_iff.{0, v, 0}]
  intro h
  obtain ⟨hNcard, hMcard, f, hfLip, hno⟩ :=
    not_exists_fivePoint_extension_of_three_mul_sq_lt_four (ε := 0) (by norm_num) (by norm_num)
  obtain ⟨F, hFLip, hFExt, hFSemi⟩ := h _ _ hNcard hMcard f hfLip
  refine hno ⟨F, hFLip, hFExt, ?_⟩
  rw [hFSemi, add_zero, one_mul]

/-- Negative `[Nontrivial]` witness (under standard Lean axioms): `EuclideanSpace ℝ (Fin 2)` fails
the almost finite extension property in every domain universe `v`. -/
theorem euclideanTwo_not_hasAlmostFiniteExtensionProperty :
    ¬ HasAlmostFiniteExtensionProperty.{0, v} (EuclideanSpace ℝ (Fin 2)) :=
  fun h ↦ euclideanTwo_not_hasEpsilonFiniteExtensionProperty_one_tenth (h (1 / 10) (by norm_num))

/-- Negative `[Nontrivial]` witness (under standard Lean axioms): `EuclideanSpace ℝ (Fin 2)` fails
the Lipschitz-compact-to-Lipschitz extension property in every domain universe `v`. -/
theorem euclideanTwo_not_hasLipschitzCompactToLipExtension :
    ¬ HasLipschitzCompactToLipExtension.{0, v} (EuclideanSpace ℝ (Fin 2)) :=
  mt HasLipschitzCompactToLipExtension.hasAlmostFiniteExtensionProperty
    euclideanTwo_not_hasAlmostFiniteExtensionProperty

/-- Negative `[Nontrivial]` witness (under standard Lean axioms): `EuclideanSpace ℝ (Fin 2)` fails
the Lipschitz compact extension property in every domain universe `v`. -/
theorem euclideanTwo_not_hasLipschitzCompactExtension :
    ¬ HasLipschitzCompactExtension.{0, v} (EuclideanSpace ℝ (Fin 2)) :=
  mt HasLipschitzCompactExtension.hasLipschitzCompactToLipExtension
    euclideanTwo_not_hasLipschitzCompactToLipExtension

end NegativeWitnesses

end Papers.arxiv_2104_06738

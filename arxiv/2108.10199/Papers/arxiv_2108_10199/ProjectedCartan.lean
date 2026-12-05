module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekin Dereli, Keremcan Doğan,
   "'Anti-Commutable' Pre-Leibniz Algebroids and Admissible Connections", arXiv:2108.10199,
   https://arxiv.org/abs/2108.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10199.ProjectedExtDeriv

/-!
# Cartan Structure Equations, Projected `E`-Torsion, and Projected Bianchi Identities

Formalizes Section 3 of `arXiv:2108.10199` (`pc9`–`pc11`, `dc16`, `ec46`–`ec52`,
`main.tex:771–943`):

1. **Cartan structure equations & projected `E`-torsion (`pc9`, `dc16`, `ec46`–`ec49`)**:
   `first_cartan_structure_eq_eConn`, `second_cartan_structure_eq_eConn`, `eProjTorsionOp`,
   `eProjTorsionTwoForm`, and `first_cartan_proj_eConn`.
2. **Projected algebraic Bianchi, Ricci, & differential Bianchi identities (`pc10`–`pc11`,
   `ec50`–`ec52`)**: repaired `eFirstBianchi_projected`, `eSecondBianchi_projected`,
   `eRicciIdentity_projected`, `first_differential_bianchi_eConn`, and
   `second_differential_bianchi_eConn`.

## Source correspondence
* `main.tex` (`arXiv:2108.10199`, Section 3, lines 771–943).
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module VectorField TauCeti
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

section Helpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

private lemma eForm_sum_apply {p : ℕ} {ι : Type*} (s : Finset ι)
    (Φ : ι → EForm I F V p) (v : Fin p → Cₛ^∞⟮I; F, V⟯) :
    (∑ i ∈ s, Φ i) v = ∑ i ∈ s, Φ i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma eForm_section_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → Cₛ^∞⟮I; F, V⟯) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma domDomCongr_finCongr_rfl_pc {p : ℕ} (h : p = p) (η : EForm I F V p) :
    η.domDomCongr (finCongr h) = η := by
  rw [show finCongr h = Equiv.refl _ from Equiv.ext fun _ ↦ Fin.ext rfl,
    AlternatingMap.domDomCongr_refl]

private lemma contMDiffMap_zsmul_apply_pc (z : ℤ) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (z • f) x = (z : ℝ) * f x := by
  rw [← Int.cast_smul_eq_zsmul ℝ z f, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma eForm_nsmul_apply_pc {p : ℕ} (n : ℕ) (η : EForm I F V p)
    (v : Fin p → Cₛ^∞⟮I; F, V⟯) (x : M) :
    (n • η) v x = (n : ℝ) * η v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, add_apply, ContMDiffMap.coe_add, Pi.add_apply, ih, Nat.cast_succ]
    ring

private lemma eWedge_eq_zero_at_right {k l : ℕ} (α : EForm I F V k) (η : EForm I F V l)
    {x : M} (hη : ∀ v : Fin l → Cₛ^∞⟮I; F, V⟯, η v x = 0)
    (w : Fin (k + l) → Cₛ^∞⟮I; F, V⟯) :
    eWedge α η w x = 0 := by
  have hmul : ((k.factorial * l.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hmul
  have hW : AlternatingMap.pairedWedge (LinearMap.mul C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) α η =
      eWedge α η := by
    rw [eWedge_def, AlternatingMap.wedge_def]
  have hpow := congrArg (· x) (AlternatingMap.nsmul_factorial_pairedWedge_apply
    (LinearMap.mul C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) α η w)
  rw [hW, eForm_nsmul_apply_pc, Nat.cast_mul] at hpow
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply, Units.smul_def, contMDiffMap_zsmul_apply_pc,
    LinearMap.mul_apply', ContMDiffMap.coe_mul, Pi.mul_apply] at hpow
  rw [mul_zero, Nat.cast_mul, hpow]
  exact Finset.sum_eq_zero fun σ _ ↦ by
    rw [hη (fun j ↦ w (σ (Fin.natAdd k j))), mul_zero, mul_zero]

private lemma eWedge_eq_zero_at_left {k l : ℕ} (α : EForm I F V k) (η : EForm I F V l)
    {x : M} (hα : ∀ u : Fin k → Cₛ^∞⟮I; F, V⟯, α u x = 0)
    (w : Fin (k + l) → Cₛ^∞⟮I; F, V⟯) :
    eWedge α η w x = 0 := by
  let σ := finCongr (Nat.add_comm k l)
  have hc := congrArg (fun f : EForm I F V (l + k) ↦ f (w ∘ ⇑σ.symm)) (eWedge_comm η α)
  rw [AlternatingMap.domDomCongr_apply] at hc
  have hw : (w ∘ ⇑σ.symm) ∘ ⇑σ = w := by ext i; simp
  rw [hw] at hc
  have h0 := eWedge_eq_zero_at_right η α hα (w ∘ ⇑σ.symm)
  have hx := congrArg (· x) hc
  rw [smul_apply, contMDiffMap_zsmul_apply_pc, h0, mul_zero] at hx
  exact hx

private lemma eWedge_eq_of_pointwise_right {k l : ℕ} (α : EForm I F V k) {η₁ η₂ : EForm I F V l}
    {x : M} (hη : ∀ v : Fin l → Cₛ^∞⟮I; F, V⟯, η₁ v x = η₂ v x)
    (w : Fin (k + l) → Cₛ^∞⟮I; F, V⟯) :
    eWedge α η₁ w x = eWedge α η₂ w x := by
  have hz := eWedge_eq_zero_at_right α (η₁ - η₂) (x := x)
    (fun v ↦ by simp only [sub_apply, ContMDiffMap.coe_sub, Pi.sub_apply, hη v, sub_self]) w
  rw [map_sub, sub_apply, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hz
  exact hz

private lemma eWedge_eq_of_pointwise_left {k l : ℕ} {α₁ α₂ : EForm I F V k} (η : EForm I F V l)
    {x : M} (hα : ∀ u : Fin k → Cₛ^∞⟮I; F, V⟯, α₁ u x = α₂ u x)
    (w : Fin (k + l) → Cₛ^∞⟮I; F, V⟯) :
    eWedge α₁ η w x = eWedge α₂ η w x := by
  have hz := eWedge_eq_zero_at_left (α₁ - α₂) η (x := x)
    (fun u ↦ by simp only [sub_apply, ContMDiffMap.coe_sub, Pi.sub_apply, hα u, sub_self]) w
  rw [map_sub, LinearMap.sub_apply, sub_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
    sub_eq_zero] at hz
  exact hz

end Helpers

/-! ### 1. Cartan structure equations and projected `E`-torsion (`pc9`, `dc16`, `ec46`–`ec49`) -/

section CartanAndProjTorsion

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] {A : AnchoredBundle I F V}

/-- Frame expansion key lemma (`main.tex:781–786`):
`e^a(∇_u v) = ρ(u)(e^a(v)) + ∑ b, ω^a_b(∇)(u) * e^b(v)` on an open dual-frame domain `U`. -/
private lemma eOneForm_eConn_localFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (conn : A.LinearEConn) {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ y ∈ U, ∀ s : Cₛ^∞⟮I; F, V⟯, s y = ∑ i, (α i s y) • X i y)
    (horth : ∀ y ∈ U, ∀ i j : ι, α i (X j) y = if i = j then 1 else 0)
    (a : ι) (u v : Cₛ^∞⟮I; F, V⟯) :
    α a (conn u v) x = A.anchorDeriv u (α a v) x +
      ∑ b : ι, eConnOneForm conn α X a b u x * α b v x := by
  classical
  have hev : ∀ᶠ y in 𝓝 x, v y = (∑ b : ι, α b v • X b) y := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    rw [eForm_section_sum_apply, hdual y hy v]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [ContMDiffSection.smul_apply]
  have hcon : conn u v x = (∑ b : ι, conn u (α b v • X b)) x := by
    rw [eConn_eq_of_eventuallyEq_right conn hev]
    change (conn.nabla u (∑ b : ι, α b v • X b)) x = _
    rw [map_sum, eForm_section_sum_apply]
  rw [eOneForm_eq_of_section_eq (α a) hcon, map_sum, ContMDiffMap.coe_sum, Finset.sum_apply]
  have hterm (b : ι) : α a (conn u (α b v • X b)) x =
      A.anchorDeriv u (α b v) x * α a (X b) x +
        eConnOneForm conn α X a b u x * α b v x := by
    rw [conn.leibniz, map_add, ContMDiffMap.coe_add, Pi.add_apply, LinearMap.map_smul,
      LinearMap.map_smul, smul_eq_mul, smul_eq_mul, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply, eConnOneForm_apply]
    ring
  rw [Finset.sum_congr rfl fun b _ ↦ hterm b, Finset.sum_add_distrib]
  congr 1
  simp only [horth x hxU, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- **First Cartan structure equation (`pc9`, `ec46` top)**:
`T^a(\nabla) = d(\nabla) e^a + \sum_b \omega^a{}_b(\nabla) \wedge e^b` at every `x ∈ U`. -/
theorem first_cartan_structure_eq_eConn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ y ∈ U, ∀ s : Cₛ^∞⟮I; F, V⟯, s y = ∑ i, (α i s y) • X i y)
    (horth : ∀ y ∈ U, ∀ i j : ι, α i (X j) y = if i = j then 1 else 0)
    (a : ι) (w : Fin 2 → Cₛ^∞⟮I; F, V⟯) :
    eTorsionTwoForm B conn α a hadm w x =
      (eExtDeriv B conn hadm (eFormOneEquiv.symm (α a)) +
        ∑ b : ι, eWedge (eFormOneEquiv.symm (eConnOneForm conn α X a b))
          (eFormOneEquiv.symm (α b))) w x := by
  have hw : w = ![w 0, w 1] := (FinVec.etaExpand_eq w).symm
  rw [hw, add_apply, eForm_sum_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sum, Pi.add_apply,
    Finset.sum_apply, eTorsionTwoForm_apply, eTorsionOp_apply, map_sub, map_sub,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_sub, Pi.sub_apply, Pi.sub_apply, eExtDeriv_def,
    bracketExtDeriv_apply_one, modifiedAlmostLie_bracket]
  simp only [eFormOneEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContMDiffMap.coe_sub, Pi.sub_apply, eWedge_apply_one_one, ContMDiffMap.coe_mul, Pi.mul_apply,
    Finset.sum_sub_distrib]
  have h1 := eOneForm_eConn_localFrame conn hU hxU α X hdual horth a (w 0) (w 1)
  have h2 := eOneForm_eConn_localFrame conn hU hxU α X hdual horth a (w 1) (w 0)
  linarith

/-- **Second Cartan structure equation (`pc9`, `ec46` bottom)**:
`R^a{}_b(\nabla) = \hat{d}(\nabla) \omega^a{}_b(\nabla) + \sum_c \omega^a{}_c \wedge \omega^c{}_b`
at every `x ∈ U`. -/
theorem second_cartan_structure_eq_eConn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ y ∈ U, ∀ s : Cₛ^∞⟮I; F, V⟯, s y = ∑ i, (α i s y) • X i y)
    (horth : ∀ y ∈ U, ∀ i j : ι, α i (X j) y = if i = j then 1 else 0)
    (a b : ι) (w : Fin 2 → Cₛ^∞⟮I; F, V⟯) :
    eCurvatureTwoForm B P conn α X a b hadm w x =
      (projEExtDeriv B P conn hadm (eFormOneEquiv.symm (eConnOneForm conn α X a b)) +
        ∑ c : ι, eWedge (eFormOneEquiv.symm (eConnOneForm conn α X a c))
          (eFormOneEquiv.symm (eConnOneForm conn α X c b))) w x := by
  have hw : w = ![w 0, w 1] := (FinVec.etaExpand_eq w).symm
  rw [hw, add_apply, eForm_sum_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sum, Pi.add_apply,
    Finset.sum_apply, eCurvatureTwoForm_apply, eCurvatureOp_apply, map_sub, map_sub,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_sub, Pi.sub_apply, Pi.sub_apply, projEExtDeriv_def,
    bracketExtDeriv_apply_one, projModifiedPreLie_bracket]
  simp only [eFormOneEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContMDiffMap.coe_sub, Pi.sub_apply, eWedge_apply_one_one, ContMDiffMap.coe_mul, Pi.mul_apply,
    Finset.sum_sub_distrib, eConnOneForm_apply]
  have h1 := eOneForm_eConn_localFrame conn hU hxU α X hdual horth a (w 0) (conn (w 1) (X b))
  have h2 := eOneForm_eConn_localFrame conn hU hxU α X hdual horth a (w 1) (conn (w 0) (X b))
  simp only [eConnOneForm_apply] at h1 h2
  linarith

/-- The projected `E`-torsion operator
`\hat{T}(\nabla)(u, v) := \nabla_u v - \nabla_v u - [u, v]_E^{\hat{\nabla}}` (`dc16`, `ec47`). -/
def eProjTorsionOp (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun u v ↦ conn u v - conn v u - projModifiedBracket P conn u v)
    (fun _ _ _ ↦ by simp [AnchoredBundle.EConn.map_add_right]; abel)
    (fun f u v ↦ by
      rw [AnchoredBundle.EConn.map_smul_left, conn.leibniz,
        projModifiedBracket_smul_left B P conn, neg_smul]
      simp only [smul_sub]; abel)
    (fun _ _ _ ↦ by
      rw [AnchoredBundle.EConn.map_add_right, AnchoredBundle.EConn.map_add_left, map_add]; abel)
    (fun f u v ↦ by
      rw [conn.leibniz, AnchoredBundle.EConn.map_smul_left, projModifiedBracket_smul_right]
      simp only [smul_sub]; abel)

@[simp]
theorem eProjTorsionOp_apply (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u v : Cₛ^∞⟮I; F, V⟯) :
    eProjTorsionOp B P conn u v = conn u v - conn v u - projModifiedBracket P conn u v := by
  rw [eProjTorsionOp]; rfl

theorem eProjTorsionOp_eq_eTorsionOp_sub_unprojDefect (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u v : Cₛ^∞⟮I; F, V⟯) :
    eProjTorsionOp B P conn u v =
      eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn u v - unprojDefect P conn u v := by
  rw [eProjTorsionOp_apply, eTorsionOp_apply,
    projModifiedBracket_eq_modifiedBracket_add_unprojDefect]; abel

theorem eProjTorsionOp_skew (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (u v : Cₛ^∞⟮I; F, V⟯) :
    eProjTorsionOp B P conn u v = -eProjTorsionOp B P conn v u := by
  rw [eProjTorsionOp_apply, eProjTorsionOp_apply, projModifiedBracket_antisymm B P hadm u v]; abel

/-- Projected `E`-torsion `2`-forms
`\hat{T}^a(\nabla)(u, v) := \langle e^a, \hat{T}(\nabla)(u, v) \rangle` (`ec48`). -/
def eProjTorsionTwoForm {ι : Type*} (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (α : ι → EOneForm I F V) (a : ι)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) : EForm I F V 2 :=
  LinearMap.IsAlt.toAlternatingMap
    (show (LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (fun u v ↦ α a (eProjTorsionOp B P conn u v))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun _ _ _ ↦ by simp only [map_add])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul])).IsAlt from fun v ↦ by
      have hx := congrArg (α a) (eProjTorsionOp_skew B P conn hadm v v)
      rw [map_neg] at hx
      ext y
      have hy := congrArg (· y) hx
      simp only [LinearMap.mk₂_apply, ContMDiffMap.coe_neg, Pi.neg_apply, ContMDiffMap.coe_zero,
        Pi.zero_apply] at hy ⊢
      linarith)

@[simp]
theorem eProjTorsionTwoForm_apply {ι : Type*} (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (α : ι → EOneForm I F V) (a : ι)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (w : Fin 2 → Cₛ^∞⟮I; F, V⟯) :
    eProjTorsionTwoForm B P conn α a hadm w = α a (eProjTorsionOp B P conn (w 0) (w 1)) := by
  rw [eProjTorsionTwoForm]; simp

/-- **First Cartan structure equation for projected `E`-torsion (`ec49`)**:
`\hat{T}^a(\nabla) = \hat{d}(\nabla) e^a + \sum_b \omega^a{}_b(\nabla) \wedge e^b` on `U`. -/
theorem first_cartan_proj_eConn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ y ∈ U, ∀ s : Cₛ^∞⟮I; F, V⟯, s y = ∑ i, (α i s y) • X i y)
    (horth : ∀ y ∈ U, ∀ i j : ι, α i (X j) y = if i = j then 1 else 0)
    (a : ι) (w : Fin 2 → Cₛ^∞⟮I; F, V⟯) :
    eProjTorsionTwoForm B P conn α a hadm w x =
      (projEExtDeriv B P conn hadm (eFormOneEquiv.symm (α a)) +
        ∑ b : ι, eWedge (eFormOneEquiv.symm (eConnOneForm conn α X a b))
          (eFormOneEquiv.symm (α b))) w x := by
  have hw : w = ![w 0, w 1] := (FinVec.etaExpand_eq w).symm
  rw [hw, add_apply, eForm_sum_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sum, Pi.add_apply,
    Finset.sum_apply, eProjTorsionTwoForm_apply, eProjTorsionOp_apply, map_sub, map_sub,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_sub, Pi.sub_apply, Pi.sub_apply, projEExtDeriv_def,
    bracketExtDeriv_apply_one, projModifiedPreLie_bracket]
  simp only [eFormOneEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContMDiffMap.coe_sub, Pi.sub_apply, eWedge_apply_one_one, ContMDiffMap.coe_mul, Pi.mul_apply,
    Finset.sum_sub_distrib]
  have h1 := eOneForm_eConn_localFrame conn hU hxU α X hdual horth a (w 0) (w 1)
  have h2 := eOneForm_eConn_localFrame conn hU hxU α X hdual horth a (w 1) (w 0)
  linarith

end CartanAndProjTorsion

/-! ### 2. Projected Bianchi, Ricci, and differential Bianchi identities -/

section ProjectedBianchi

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] {A : AnchoredBundle I F V}

/-- `E`-covariant derivative of projected `E`-torsion `\hat{T}(∇)` along `u` (`pc10`, `ec50`). -/
def eCovDerivProjTorsion (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u v w : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ :=
  conn u (eProjTorsionOp B P conn v w) - eProjTorsionOp B P conn (conn u v) w -
    eProjTorsionOp B P conn v (conn u w)

theorem eCovDerivProjTorsion_def (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCovDerivProjTorsion B P conn u v w =
      conn u (eProjTorsionOp B P conn v w) - eProjTorsionOp B P conn (conn u v) w -
        eProjTorsionOp B P conn v (conn u w) := by
  rw [eCovDerivProjTorsion]

/-- **Repaired projected first algebraic Bianchi identity (`pc10`, `ec50` top)**, repairing the sign
on `[[u, v]_E^{\hat{\nabla}}, w]_E^{\hat{\nabla}}` from `+` to `-`. -/
theorem eFirstBianchi_projected (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureTensor B P conn u v w + eCurvatureTensor B P conn v w u +
        eCurvatureTensor B P conn w u v =
      (eCovDerivProjTorsion B P conn u v w +
          eProjTorsionOp B P conn (eProjTorsionOp B P conn u v) w -
          projModifiedBracket P conn (projModifiedBracket P conn u v) w) +
        (eCovDerivProjTorsion B P conn v w u +
          eProjTorsionOp B P conn (eProjTorsionOp B P conn v w) u -
          projModifiedBracket P conn (projModifiedBracket P conn v w) u) +
        (eCovDerivProjTorsion B P conn w u v +
          eProjTorsionOp B P conn (eProjTorsionOp B P conn w u) v -
          projModifiedBracket P conn (projModifiedBracket P conn w u) v) := by
  let br := projModifiedBracket P conn
  let T := eProjTorsionOp B P conn
  have hbr : ∀ x y, br x y = -br y x := projModifiedBracket_antisymm B P hadm
  have hT : ∀ x y, T x y = -T y x := eProjTorsionOp_skew B P conn hadm
  have hR (x y z : Cₛ^∞⟮I; F, V⟯) :
      eCurvatureTensor B P conn x y z =
        conn x (conn y z) - conn y (conn x z) - conn (br x y) z := by
    rw [eCurvatureTensor_apply, eCurvatureOp_apply]
  have hconnT (x y z : Cₛ^∞⟮I; F, V⟯) :
      conn x (T y z) = conn x (conn y z) - conn x (conn z y) - conn x (br y z) := by
    simp only [T, br, eProjTorsionOp_apply, AnchoredBundle.EConn.map_sub_right]
  have hpair (x y z : Cₛ^∞⟮I; F, V⟯) :
      conn x (br y z) - conn (br y z) x = T x (br y z) + br x (br y z) := by
    simp only [T, br, eProjTorsionOp_apply]; abel
  have hTpair (x y z : Cₛ^∞⟮I; F, V⟯) :
      T (conn x y) z + T z (conn y x) - T (T x y) z = T (br x y) z := by
    have hsub : conn x y - conn y x = T x y + br x y := by
      simp only [T, br, eProjTorsionOp_apply]; abel
    have h1 := congrArg (fun s ↦ T s z) hsub
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h1
    rw [hT z (conn y x)]; linear_combination (norm := abel) h1
  have hTcyc := hTpair u v w; have hTcyc' := hTpair v w u; have hTcyc'' := hTpair w u v
  have hTsw1 := hT (br u v) w; have hTsw2 := hT (br v w) u; have hTsw3 := hT (br w u) v
  have hbr1 := hbr (br u v) w; have hbr2 := hbr (br v w) u; have hbr3 := hbr (br w u) v
  have hp1 := hpair u v w; have hp2 := hpair v w u; have hp3 := hpair w u v
  simp only [eCovDerivProjTorsion_def]
  change (eCurvatureTensor B P conn u v w + eCurvatureTensor B P conn v w u +
      eCurvatureTensor B P conn w u v) =
    (conn u (T v w) - T (conn u v) w - T v (conn u w) + T (T u v) w - br (br u v) w) +
      (conn v (T w u) - T (conn v w) u - T w (conn v u) + T (T v w) u - br (br v w) u) +
      (conn w (T u v) - T (conn w u) v - T u (conn w v) + T (T w u) v - br (br w u) v)
  rw [hR u v w, hR v w u, hR w u v, hconnT u v w, hconnT v w u, hconnT w u v]
  linear_combination (norm := abel) hTcyc + hTcyc' + hTcyc'' + hTsw1 + hTsw2 + hTsw3 +
    hbr1 + hbr2 + hbr3 + hp1 + hp2 + hp3

/-- Associator form of the projected first algebraic Bianchi identity (`ec50` top): the cyclic sum
of bracket terms equals `+ bracketAssoc (projModifiedBracket P conn) u v w`. -/
theorem eFirstBianchi_projected_assoc (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureTensor B P conn u v w + eCurvatureTensor B P conn v w u +
        eCurvatureTensor B P conn w u v =
      (eCovDerivProjTorsion B P conn u v w +
          eProjTorsionOp B P conn (eProjTorsionOp B P conn u v) w) +
        (eCovDerivProjTorsion B P conn v w u +
          eProjTorsionOp B P conn (eProjTorsionOp B P conn v w) u) +
        (eCovDerivProjTorsion B P conn w u v +
          eProjTorsionOp B P conn (eProjTorsionOp B P conn w u) v) +
        bracketAssoc (projModifiedBracket P conn) u v w := by
  have hcyc := cyclic_bracket_eq_neg_bracketAssoc (projModifiedBracket P conn)
    (projModifiedBracket_antisymm B P hadm) u v w
  rw [eFirstBianchi_projected B P conn hadm u v w]
  linear_combination (norm := abel) -hcyc

/-- **Projected second algebraic Bianchi identity (`pc10`, `ec50` bottom)**. -/
theorem eSecondBianchi_projected (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (u v w w' : Cₛ^∞⟮I; F, V⟯) :
    eCovDerivCurvature B P conn u v w w' + eCovDerivCurvature B P conn v w u w' +
        eCovDerivCurvature B P conn w u v w' =
      (eCurvatureTensor B P conn u (eProjTorsionOp B P conn v w) w' +
          conn (projModifiedBracket P conn (projModifiedBracket P conn u v) w) w') +
        (eCurvatureTensor B P conn v (eProjTorsionOp B P conn w u) w' +
          conn (projModifiedBracket P conn (projModifiedBracket P conn v w) u) w') +
        (eCurvatureTensor B P conn w (eProjTorsionOp B P conn u v) w' +
          conn (projModifiedBracket P conn (projModifiedBracket P conn w u) v) w') := by
  let brHat := projModifiedBracket P conn
  let R := eCurvatureTensor B P conn
  have hskew (x y z : Cₛ^∞⟮I; F, V⟯) : R x y z = -R y x z := eCurvatureTensor_skew B P hadm x y z
  have hR (x y z : Cₛ^∞⟮I; F, V⟯) :
      R x y z = conn x (conn y z) - conn y (conn x z) - conn (brHat x y) z := by
    simp [R, eCurvatureTensor_apply, eCurvatureOp_apply, brHat]
  have hpairR (x y z : Cₛ^∞⟮I; F, V⟯) : R (conn x y) z w' + R z (conn y x) w' =
      -R z (eProjTorsionOp B P conn x y) w' - R z (brHat x y) w' := by
    have hsub : conn x y - conn y x = eProjTorsionOp B P conn x y + brHat x y := by
      rw [eProjTorsionOp_apply]; abel
    have h1 := congrArg (fun s ↦ R z s w') hsub
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h1
    rw [hskew (conn x y) z w']; linear_combination (norm := abel) -h1
  have hbrR (x y z : Cₛ^∞⟮I; F, V⟯) :
      conn (brHat y z) (conn x w') - conn x (conn (brHat y z) w') =
        -R x (brHat y z) w' + conn (brHat (brHat y z) x) w' := by
    have hr := hR (brHat y z) x w'
    rw [hskew (brHat y z) x w'] at hr
    linear_combination (norm := abel) -hr
  have hcycMid :
      (conn u (R v w w') - R v w (conn u w')) + (conn v (R w u w') - R w u (conn v w')) +
          (conn w (R u v w') - R u v (conn w w')) =
        (conn (brHat v w) (conn u w') - conn u (conn (brHat v w) w')) +
          (conn (brHat w u) (conn v w') - conn v (conn (brHat w u) w')) +
          (conn (brHat u v) (conn w w') - conn w (conn (brHat u v) w')) := by
    rw [hR v w w', hR w u w', hR u v w', hR v w (conn u w'), hR w u (conn v w'),
      hR u v (conn w w')]; simp only [AnchoredBundle.EConn.map_sub_right]; abel
  simp only [eCovDerivCurvature_def]
  have hp1 := hpairR u v w; have hp2 := hpairR v w u; have hp3 := hpairR w u v
  have hb1 := hbrR u v w; have hb2 := hbrR v w u; have hb3 := hbrR w u v
  linear_combination (norm := abel) hcycMid - hp1 - hp2 - hp3 + hb1 + hb2 + hb3

/-- **Projected Ricci identity (`ec51`)**:
`\nabla^2_{u, v} w - \nabla^2_{v, u} w = R(\nabla)(u, v) w - \nabla_{\hat{T}(\nabla)(u, v)} w`. -/
theorem eRicciIdentity_projected (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    AnchoredBundle.eSecondCovDeriv conn u v w - AnchoredBundle.eSecondCovDeriv conn v u w =
      eCurvatureTensor B P conn u v w - conn (eProjTorsionOp B P conn u v) w := by
  simp only [AnchoredBundle.eSecondCovDeriv_apply, eCurvatureTensor_apply, eCurvatureOp_apply,
    eProjTorsionOp_apply, AnchoredBundle.EConn.map_sub_left]; abel

/-- Projected Ricci identity in the `\hat{T}(\nabla) = 0` case (`main.tex:912`). -/
theorem eRicciIdentity_proj_torsionFree (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hT : eProjTorsionOp B P conn = 0) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureTensor B P conn u v w =
      AnchoredBundle.eSecondCovDeriv conn u v w - AnchoredBundle.eSecondCovDeriv conn v u w := by
  have h := eRicciIdentity_projected B P conn u v w
  rw [hT, LinearMap.zero_apply, LinearMap.zero_apply, AnchoredBundle.EConn.map_zero_left,
    sub_zero] at h
  exact h.symm

/-- **First differential Bianchi identity (`pc11`, `ec52` top)** at `x ∈ U`:
`\hat{d}(\nabla)\hat{T}^a(\nabla) + \sum_b \omega^a{}_b \wedge \hat{T}^b(\nabla) =`
`\sum_b R^a{}_b(\nabla) \wedge e^b + \hat{d}(\nabla)^2 e^a`. -/
theorem first_differential_bianchi_eConn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ y ∈ U, ∀ s : Cₛ^∞⟮I; F, V⟯, s y = ∑ i, (α i s y) • X i y)
    (horth : ∀ y ∈ U, ∀ i j : ι, α i (X j) y = if i = j then 1 else 0)
    (a : ι) (w : Fin 3 → Cₛ^∞⟮I; F, V⟯) :
    (projEExtDeriv B P conn hadm (eProjTorsionTwoForm B P conn α a hadm) +
        ∑ b : ι, eWedge (eFormOneEquiv.symm (eConnOneForm conn α X a b))
          (eProjTorsionTwoForm B P conn α b hadm)) w x =
      (∑ b : ι, eWedge (eCurvatureTwoForm B P conn α X a b hadm)
          (eFormOneEquiv.symm (α b)) +
        projEExtDeriv B P conn hadm
          (projEExtDeriv B P conn hadm (eFormOneEquiv.symm (α a)))) w x := by
  let d {p : ℕ} : EForm I F V p →ₗ[ℝ] EForm I F V (p + 1) := projEExtDeriv B P conn hadm
  let θ := fun c d' ↦ eFormOneEquiv.symm (eConnOneForm conn α X c d')
  let e := fun c ↦ eFormOneEquiv.symm (α c)
  have hT_eq (c : ι) : ∀ᶠ y in 𝓝 x, ∀ v : Fin 2 → Cₛ^∞⟮I; F, V⟯,
      eProjTorsionTwoForm B P conn α c hadm v y =
        (d (e c) + ∑ b : ι, eWedge (θ c b) (e b)) v y := by
    filter_upwards [hU.mem_nhds hxU] with y hy v
    exact first_cartan_proj_eConn B P conn hadm hU hy α X hdual horth c v
  have hR_eq (c d' : ι) : ∀ᶠ y in 𝓝 x, ∀ v : Fin 2 → Cₛ^∞⟮I; F, V⟯,
      eCurvatureTwoForm B P conn α X c d' hadm v y =
        (d (θ c d') + ∑ k : ι, eWedge (θ c k) (θ k d')) v y := by
    filter_upwards [hU.mem_nhds hxU] with y hy v
    exact second_cartan_structure_eq_eConn B P conn hadm hU hy α X hdual horth c d' v
  have hdT : d (eProjTorsionTwoForm B P conn α a hadm) w x =
      (d (d (e a)) + ∑ b : ι, d (eWedge (θ a b) (e b))) w x := by
    rw [← map_sum, ← map_add]
    simpa only [d, ← projEExtDeriv_def] using bracketExtDeriv_eq_of_eventuallyEq_form
      (projModifiedPreLie B P conn hadm).toAlmostLieAlgebroid (hT_eq a) w
  have hTerm (b : ι) : d (eWedge (θ a b) (e b)) =
      eWedge (d (θ a b)) (e b) - eWedge (θ a b) (d (e b)) := by
    have hp := projEExtDeriv_wedge B P conn hadm (θ a b) (e b)
    rw [domDomCongr_finCongr_rfl_pc] at hp
    simpa only [pow_one, neg_one_smul, sub_eq_add_neg] using hp
  have hleft (b : ι) : eWedge (θ a b) (eProjTorsionTwoForm B P conn α b hadm) w x =
      (eWedge (θ a b) (d (e b)) + ∑ c : ι, eWedge (θ a b) (eWedge (θ b c) (e c))) w x := by
    rw [eWedge_eq_of_pointwise_right (θ a b) (mem_of_mem_nhds (hT_eq b)) w, map_add, map_sum]
  have hright (b : ι) : eWedge (eCurvatureTwoForm B P conn α X a b hadm) (e b) w x =
      (eWedge (d (θ a b)) (e b) + ∑ k : ι, eWedge (eWedge (θ a k) (θ k b)) (e b)) w x := by
    rw [eWedge_eq_of_pointwise_left (e b) (mem_of_mem_nhds (hR_eq a b)) w]
    simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]
  have hassoc (c k b : ι) : eWedge (eWedge (θ c k) (θ k b)) (e b) =
      eWedge (θ c k) (eWedge (θ k b) (e b)) := by
    have ha := eWedge_assoc (θ c k) (θ k b) (e b)
    rwa [domDomCongr_finCongr_rfl_pc] at ha
  simp only [add_apply, eForm_sum_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sum, Pi.add_apply,
    Finset.sum_apply] at hdT hleft hright ⊢
  rw [hdT, Finset.sum_congr rfl fun b _ ↦ hleft b, Finset.sum_congr rfl fun b _ ↦ hright b]
  simp only [hTerm, sub_apply, ContMDiffMap.coe_sub, Pi.sub_apply, hassoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hswap : ∑ b : ι, ∑ c : ι, eWedge (θ a b) (eWedge (θ b c) (e c)) w x =
      ∑ b : ι, ∑ c : ι, eWedge (θ a c) (eWedge (θ c b) (e b)) w x := Finset.sum_comm
  rw [hswap]; ring

/-- **Second differential Bianchi identity (`pc11`, `ec52` bottom)** at `x ∈ U`:
`\hat{d}(\nabla) R^a{}_b(\nabla) + \sum_c \omega^a{}_c \wedge R^c{}_b(\nabla) =`
`\sum_c R^a{}_c(\nabla) \wedge \omega^c{}_b + \hat{d}(\nabla)^2 \omega^a{}_b`. -/
theorem second_differential_bianchi_eConn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ y ∈ U, ∀ s : Cₛ^∞⟮I; F, V⟯, s y = ∑ i, (α i s y) • X i y)
    (horth : ∀ y ∈ U, ∀ i j : ι, α i (X j) y = if i = j then 1 else 0)
    (a b : ι) (w : Fin 3 → Cₛ^∞⟮I; F, V⟯) :
    (projEExtDeriv B P conn hadm (eCurvatureTwoForm B P conn α X a b hadm) +
        ∑ c : ι, eWedge (eFormOneEquiv.symm (eConnOneForm conn α X a c))
          (eCurvatureTwoForm B P conn α X c b hadm)) w x =
      (∑ c : ι, eWedge (eCurvatureTwoForm B P conn α X a c hadm)
          (eFormOneEquiv.symm (eConnOneForm conn α X c b)) +
        projEExtDeriv B P conn hadm
          (projEExtDeriv B P conn hadm
            (eFormOneEquiv.symm (eConnOneForm conn α X a b)))) w x := by
  let d {p : ℕ} : EForm I F V p →ₗ[ℝ] EForm I F V (p + 1) := projEExtDeriv B P conn hadm
  let θ := fun c d' ↦ eFormOneEquiv.symm (eConnOneForm conn α X c d')
  have hR_eq (c d' : ι) : ∀ᶠ y in 𝓝 x, ∀ v : Fin 2 → Cₛ^∞⟮I; F, V⟯,
      eCurvatureTwoForm B P conn α X c d' hadm v y =
        (d (θ c d') + ∑ k : ι, eWedge (θ c k) (θ k d')) v y := by
    filter_upwards [hU.mem_nhds hxU] with y hy v
    exact second_cartan_structure_eq_eConn B P conn hadm hU hy α X hdual horth c d' v
  have hdR : d (eCurvatureTwoForm B P conn α X a b hadm) w x =
      (d (d (θ a b)) + ∑ c : ι, d (eWedge (θ a c) (θ c b))) w x := by
    rw [← map_sum, ← map_add]
    simpa only [d, ← projEExtDeriv_def] using bracketExtDeriv_eq_of_eventuallyEq_form
      (projModifiedPreLie B P conn hadm).toAlmostLieAlgebroid (hR_eq a b) w
  have hTerm (c : ι) : d (eWedge (θ a c) (θ c b)) =
      eWedge (d (θ a c)) (θ c b) - eWedge (θ a c) (d (θ c b)) := by
    have hp := projEExtDeriv_wedge B P conn hadm (θ a c) (θ c b)
    rw [domDomCongr_finCongr_rfl_pc] at hp
    simpa only [pow_one, neg_one_smul, sub_eq_add_neg] using hp
  have hleft (c : ι) : eWedge (θ a c) (eCurvatureTwoForm B P conn α X c b hadm) w x =
      (eWedge (θ a c) (d (θ c b)) + ∑ k : ι, eWedge (θ a c) (eWedge (θ c k) (θ k b))) w x := by
    rw [eWedge_eq_of_pointwise_right (θ a c) (mem_of_mem_nhds (hR_eq c b)) w, map_add, map_sum]
  have hright (c : ι) : eWedge (eCurvatureTwoForm B P conn α X a c hadm) (θ c b) w x =
      (eWedge (d (θ a c)) (θ c b) + ∑ k : ι, eWedge (eWedge (θ a k) (θ k c)) (θ c b)) w x := by
    rw [eWedge_eq_of_pointwise_left (θ c b) (mem_of_mem_nhds (hR_eq a c)) w]
    simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]
  have hassoc (c k d' : ι) : eWedge (eWedge (θ c k) (θ k d')) (θ d' b) =
      eWedge (θ c k) (eWedge (θ k d') (θ d' b)) := by
    have ha := eWedge_assoc (θ c k) (θ k d') (θ d' b)
    rwa [domDomCongr_finCongr_rfl_pc] at ha
  simp only [add_apply, eForm_sum_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sum, Pi.add_apply,
    Finset.sum_apply] at hdR hleft hright ⊢
  rw [hdR, Finset.sum_congr rfl fun c _ ↦ hleft c, Finset.sum_congr rfl fun c _ ↦ hright c]
  simp only [hTerm, sub_apply, ContMDiffMap.coe_sub, Pi.sub_apply, hassoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hswap : ∑ c : ι, ∑ k : ι, eWedge (θ a c) (eWedge (θ c k) (θ k b)) w x =
      ∑ c : ι, ∑ k : ι, eWedge (θ a k) (eWedge (θ k c) (θ c b)) w x := Finset.sum_comm
  rw [hswap]; ring

end ProjectedBianchi

end Papers.arxiv_2108_10199

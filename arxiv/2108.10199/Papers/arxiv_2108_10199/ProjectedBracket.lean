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

public import Papers.arxiv_2108_10199.AlmostLeibniz

/-!
# Locality Projectors, Projected Modified Bracket, and `E`-Curvature

Formalizes the locality-admissible equivalence `[L]_\nabla`, locality projectors, projected
modified bracket, `E`-curvature tensor, `pc3`, `cc3`, and local-frame curvature formulas from
Section 3 of `arXiv:2108.10199` (`dc8`–`dc9`, `pc3`, `cc3`, `ec22`–`ec28`):

1. **Locality equivalence `[L]_\nabla`**: `LocalityAdmissibleEquiv`,
   `equivalence_localityAdmissibleEquiv`, and `isAdmissibleConn_congr_locality`.
2. **Locality projectors & projected modified bracket** (`dc8`, `ec24`): `LocalityProjector`,
   `LocalityProjector.projLocality` (`\hat{L} = \mathcal{P} \circ L`),
   `projLocality_anchorCoboundary_eq`, `projModifiedBracket`, and germ locality.
3. **`E`-curvature tensor, `pc3`, `cc3`, & local-frame components** (`dc9`, `ec22`–`ec28`):
   `eCurvatureOp`, `eCurvatureTensor`, `projModifiedPreDull`, `projModifiedPreLie`,
   `projLocality_in_equiv`, `eCurvatureOp_skew`, `projModAnholonomyCoeff_localFrame`, and
   `eCurvatureCoeff_localFrame`.

## Source correspondence

* `main.tex` (`arXiv:2108.10199`, Section 3, lines 293, 425–545).
-/

public section

noncomputable section

open Bundle Manifold Module VectorField TauCeti
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

section ProjectedSection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

omit [IsManifold I ∞ M] in
private lemma section_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → Cₛ^∞⟮I; F, V⟯) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContMDiffSection.coe_add, Pi.add_apply, ih]

/-! ### 1. Locality-admissible equivalence `[L]_\nabla` (`main.tex:293`) -/

section LocalityEquiv

variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] {A : AnchoredBundle I F V}

/-- Equivalence relation `L ~_\nabla L'` on locality operators (`main.tex:293`, `[L]_\nabla`). -/
def LocalityAdmissibleEquiv (conn : A.LinearEConn) (L L' : LocalityOp I F V) : Prop :=
  ∀ u v : Cₛ^∞⟮I; F, V⟯,
    traceContractL L conn u v - traceContractL L' conn u v =
      -(traceContractL L conn v u - traceContractL L' conn v u)

theorem localityAdmissibleEquiv_iff (conn : A.LinearEConn) (L L' : LocalityOp I F V) :
    LocalityAdmissibleEquiv conn L L' ↔ ∀ u v : Cₛ^∞⟮I; F, V⟯,
      traceContractL L conn u v - traceContractL L' conn u v =
        -(traceContractL L conn v u - traceContractL L' conn v u) := Iff.rfl

/-- `LocalityAdmissibleEquiv conn` is an equivalence relation on `LocalityOp I F V`. -/
theorem equivalence_localityAdmissibleEquiv (conn : A.LinearEConn) :
    Equivalence (LocalityAdmissibleEquiv (A := A) conn) where
  refl L u v := by simp
  symm {L₁ L₂} h u v := by
    rw [← neg_sub (traceContractL L₁ conn u v), h u v, neg_neg, neg_sub]
  trans {L₁ L₂ L₃} h₁₂ h₂₃ u v := by
    rw [← sub_add_sub_cancel (traceContractL L₁ conn u v) (traceContractL L₂ conn u v),
      h₁₂ u v, h₂₃ u v, ← neg_add, sub_add_sub_cancel]

/-- Admissibility of `conn` is preserved along `LocalityAdmissibleEquiv conn`. -/
theorem isAdmissibleConn_congr_locality (B : AlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    {L L' : LocalityOp I F V} (h : IsAdmissibleConn B L conn) :
    IsAdmissibleConn B L' conn ↔ LocalityAdmissibleEquiv conn L L' := by
  rw [isAdmissibleConn_iff] at h ⊢
  refine ⟨fun h' u v ↦ ?_, fun heq u v ↦ ?_⟩
  · exact eq_neg_of_add_eq_zero_left <| by
      simpa only [sub_add_sub_comm] using sub_eq_zero.mpr ((h u v).symm.trans (h' u v))
  · rw [h u v]; exact sub_eq_zero.mp <| by
      simpa only [sub_add_sub_comm] using add_eq_zero_iff_eq_neg.mpr (heq u v)

end LocalityEquiv

/-! ### 2. Locality projectors and projected modified bracket (`dc8`, `ec24`) -/

/-- A locality projector `\mathcal{P} : \Gamma(E) \to \Gamma(E)` for `B` (`dc8`): a
`C^\infty(M, \mathbb{R})`-linear map with `\mathrm{im}(\mathcal{P} \circ L) \subseteq \ker(\rho)`
and `\mathcal{P}|_{\ker(\rho)} = \mathrm{id}_{\ker(\rho)}`. -/
@[ext]
structure LocalityProjector {A : AnchoredBundle I F V} (B : LocalAlmostLeibnizAlgebroid A) where
  /-- The underlying `C^∞(M, ℝ)`-linear bundle endomorphism `P : Γ(E) → Γ(E)`. -/
  toLinearMap : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯
  /-- Image condition: `ρ(P(L(α, u, v))) = 0`. -/
  proj_locality_mem_ker (α : EOneForm I F V) (u v : Cₛ^∞⟮I; F, V⟯) :
    A.anchorField (toLinearMap (B.locality α u v)) = 0
  /-- Idempotence on `ker ρ`: `ρ(s) = 0 → P(s) = s`. -/
  proj_eq_of_mem_ker (s : Cₛ^∞⟮I; F, V⟯) (hs : A.anchorField s = 0) : toLinearMap s = s

namespace LocalityProjector

/-- Projected locality operator `\hat{L} := \mathcal{P} \circ L` (`dc8`). -/
def projLocality {A : AnchoredBundle I F V} {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) : LocalityOp I F V where
  toFun α := LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun u v ↦ P.toLinearMap (B.locality α u v))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]

@[simp] theorem projLocality_apply {A : AnchoredBundle I F V} {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) (α : EOneForm I F V) (u v : Cₛ^∞⟮I; F, V⟯) :
    P.projLocality α u v = P.toLinearMap (B.locality α u v) := by
  rw [projLocality]; rfl

/-- Canonical identity locality projector when `im(B.locality) ⊆ ker(A.anchorField)`. -/
def ofKerLocality {A : AnchoredBundle I F V} (B : LocalAlmostLeibnizAlgebroid A)
    (hker : ∀ α u v, A.anchorField (B.locality α u v) = 0) : LocalityProjector B where
  toLinearMap := LinearMap.id
  proj_locality_mem_ker := hker
  proj_eq_of_mem_ker _ _ := rfl

end LocalityProjector

/-- On a `LocalPreLeibnizAlgebroid`, `\hat{L}(Df, u, v) = L(Df, u, v)` (`main.tex:502`). -/
theorem projLocality_anchorCoboundary_eq [FiniteDimensional ℝ E] {A : AnchoredBundle I F V}
    (B : LocalPreLeibnizAlgebroid A) (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid)
    (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    P.projLocality (A.anchorCoboundary f) u v = B.locality (A.anchorCoboundary f) u v := by
  rw [LocalityProjector.projLocality_apply]
  exact P.proj_eq_of_mem_ker _ (anchorField_locality_anchorCoboundary_eq_zero B f u v)

section WithFrame

variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] {A : AnchoredBundle I F V}

/-- Factoring `P.toLinearMap` out of `traceContractL P.projLocality conn u v`. -/
theorem traceContractL_projLocality {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL P.projLocality conn u v =
      P.toLinearMap (traceContractL B.locality conn u v) := by
  ext x
  obtain ⟨_, U, _, hxU, X, α, hdual, -⟩ := exists_local_dual_frame (I := I) (F := F) (V := V) x
  have hs : traceContractL B.locality conn u v x = (∑ i, B.locality (α i) (conn (X i) u) v) x := by
    rw [traceContractL_eq_sum_at B.locality conn u v α X (fun s ↦ hdual x hxU s),
      section_sum_apply]
  rw [traceContractL_eq_sum_at P.projLocality conn u v α X (fun s ↦ hdual x hxU s),
    sectionLinear_eq_of_section_eq P.toLinearMap hs, map_sum, section_sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LocalityProjector.projLocality_apply]

/-- The anchor vanishes on `traceContractL P.projLocality conn u v` (`main.tex:505`). -/
theorem anchorField_traceContractL_projLocality {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) :
    A.anchorField (traceContractL P.projLocality conn u v) = 0 := by
  ext x
  obtain ⟨_, U, _, hxU, X, α, hdual, -⟩ := exists_local_dual_frame (I := I) (F := F) (V := V) x
  have hs : traceContractL P.projLocality conn u v x =
      (∑ i, P.projLocality (α i) (conn (X i) u) v) x := by
    rw [traceContractL_eq_sum_at P.projLocality conn u v α X (fun s ↦ hdual x hxU s),
      section_sum_apply]
  rw [sectionLinear_eq_of_section_eq A.anchorField hs, map_sum, section_sum_apply,
    ContMDiffSection.coe_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [LocalityProjector.projLocality_apply, P.proj_locality_mem_ker,
    ContMDiffSection.coe_zero, Pi.zero_apply]

private lemma traceContractL_proj_const_smul_second {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) (conn : A.LinearEConn) (c : ℝ) (u v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL P.projLocality conn u (c • v) = c • traceContractL P.projLocality conn u v := by
  rw [← IsScalarTower.algebraMap_smul C^∞⟮I, M; ℝ⟯ c v, traceContractL_smul_second,
    IsScalarTower.algebraMap_smul]

/-- The projected modified bracket
`[u, v]_E^{\hat{\nabla}} := [u, v]_E - \hat{L}(e^a, \nabla_{X_a} u, v)` (`ec24`). -/
def projModifiedBracket {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ :=
  LinearMap.mk₂ ℝ (fun u v ↦ B.bracket u v - traceContractL P.projLocality conn u v)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, traceContractL_add_first]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, traceContractL_const_smul_first, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, traceContractL_add_second]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, traceContractL_proj_const_smul_second, smul_sub])

@[simp] theorem projModifiedBracket_apply {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) :
    projModifiedBracket P conn u v = B.bracket u v - traceContractL P.projLocality conn u v := by
  rw [projModifiedBracket]; rfl

/-- Equivalent expression `[u, v]_E^{\hat{\nabla}} = [u, v]_E - P(L(e^a, ∇_{X_a} u, v))` (`ec24`).
-/
theorem projModifiedBracket_eq_sub_map {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) :
    projModifiedBracket P conn u v =
      B.bracket u v - P.toLinearMap (traceContractL B.locality conn u v) := by
  rw [projModifiedBracket_apply, traceContractL_projLocality]

theorem projModifiedBracket_smul_right {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯)
    (f : C^∞⟮I, M; ℝ⟯) :
    projModifiedBracket P conn u (f • v) =
      A.anchorDeriv u f • v + f • projModifiedBracket P conn u v := by
  rw [projModifiedBracket_apply, B.bracket_smul_right, traceContractL_smul_second,
    projModifiedBracket_apply, smul_sub]; abel

theorem projModifiedBracket_smul_left (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    projModifiedBracket P conn (f • u) v =
      -A.anchorDeriv v f • u + f • projModifiedBracket P conn u v := by
  rw [projModifiedBracket_apply, B.bracket_smul_left, traceContractL_smul_first,
    projLocality_anchorCoboundary_eq B P f u v, projModifiedBracket_apply, smul_sub]; abel

/-- Germ locality of `projModifiedBracket`. -/
theorem projModifiedBracket_eq_of_eventuallyEq {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) (conn : A.LinearEConn) {x₀ : M} {u u' v v' : Cₛ^∞⟮I; F, V⟯}
    (hu : ∀ᶠ y in 𝓝 x₀, u y = u' y) (hv : ∀ᶠ y in 𝓝 x₀, v y = v' y) :
    projModifiedBracket P conn u v x₀ = projModifiedBracket P conn u' v' x₀ := by
  simp only [projModifiedBracket_apply, ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [localAlmostLeibniz_bracket_eq_of_eventuallyEq B hu hv,
    traceContractL_eq_of_eventuallyEq P.projLocality conn hu (mem_of_mem_nhds hv)]

/-! ### 3. `E`-curvature operator, `E`-curvature tensor, `pc3`, and `cc3` (`dc9`, `ec22`–`ec28`)
-/

/-- The `E`-curvature operator
`R(\nabla)(u, v) w :=`
`\nabla_u (\nabla_v w) - \nabla_v (\nabla_u w) - \nabla_{[u, v]_E^{\hat{\nabla}}} w` (`dc9`,
`ec25`). -/
def eCurvatureOp {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) (u v w : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ :=
  conn u (conn v w) - conn v (conn u w) - conn (projModifiedBracket P conn u v) w

@[simp] theorem eCurvatureOp_apply {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureOp P conn u v w =
      conn u (conn v w) - conn v (conn u w) - conn (projModifiedBracket P conn u v) w := by
  rw [eCurvatureOp]

/-- Unmodified form of `E`-curvature (`ec22`). -/
theorem eCurvatureOp_eq_unmodified {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureOp P conn u v w =
      conn u (conn v w) - conn v (conn u w) - conn (B.bracket u v) w +
        conn (traceContractL P.projLocality conn u v) w := by
  rw [eCurvatureOp_apply, projModifiedBracket_apply, AnchoredBundle.EConn.map_sub_left]; abel

/-- Modified-bracket form of `E`-curvature (`ec23`). -/
theorem eCurvatureOp_eq_modified {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureOp P conn u v w =
      conn u (conn v w) - conn v (conn u w) -
        conn (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v) w -
        conn (traceContractL B.locality conn u v -
          P.toLinearMap (traceContractL B.locality conn u v)) w := by
  rw [eCurvatureOp_apply, projModifiedBracket_eq_sub_map, modifiedBracket_apply,
    AnchoredBundle.EConn.map_sub_left, AnchoredBundle.EConn.map_sub_left,
    AnchoredBundle.EConn.map_sub_left]; abel

/-- On a `LocalPreLeibnizAlgebroid`, the anchor derivation along `[u, v]_E^{\hat{\nabla}}`
equals the commutator `[ρ(u), ρ(v)]`. -/
theorem anchorDeriv_projModifiedBracket (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u v : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv (projModifiedBracket P conn u v) f =
      A.anchorDeriv u (A.anchorDeriv v f) - A.anchorDeriv v (A.anchorDeriv u f) := by
  have hfield : A.anchorField (projModifiedBracket P conn u v) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v) := by
    rw [projModifiedBracket_apply, map_sub, anchorField_traceContractL_projLocality, sub_zero]
    exact B.anchor_bracket u v
  have had (w : Cₛ^∞⟮I; F, V⟯) (g : C^∞⟮I, M; ℝ⟯) :
      (TauCeti.LieAlgebroid.tangent I M).anchorDeriv (A.anchorField w) g = A.anchorDeriv w g := by
    ext x; rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
      AnchoredBundle.anchorDeriv_apply, AnchoredBundle.anchorField_apply]
  have hbr := (TauCeti.LieAlgebroid.tangent I M).anchorDeriv_bracket
    (A.anchorField u) (A.anchorField v) f
  rw [had u, had v, had u, had v] at hbr
  rw [← hbr, AnchoredBundle.anchorDeriv_def, hfield]
  ext x; rw [ContMDiffSection.vectorFieldDerivation_apply_apply, LieAlgebroid.anchorDeriv_apply,
    LieAlgebroid.tangent_anchor_apply]

private lemma eCurvatureOp_smul_first (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (f : C^∞⟮I, M; ℝ⟯) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureOp P conn (f • u) v w = f • eCurvatureOp P conn u v w := by
  rw [eCurvatureOp_apply, eCurvatureOp_apply, AnchoredBundle.EConn.map_smul_left,
    AnchoredBundle.EConn.map_smul_left, conn.leibniz, projModifiedBracket_smul_left B P conn,
    AnchoredBundle.EConn.map_add_left, AnchoredBundle.EConn.map_smul_left,
    AnchoredBundle.EConn.map_smul_left, neg_smul]
  simp only [smul_sub]; abel

private lemma eCurvatureOp_smul_second (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (f : C^∞⟮I, M; ℝ⟯) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureOp P conn u (f • v) w = f • eCurvatureOp P conn u v w := by
  rw [eCurvatureOp_apply, eCurvatureOp_apply, AnchoredBundle.EConn.map_smul_left, conn.leibniz,
    AnchoredBundle.EConn.map_smul_left, projModifiedBracket_smul_right,
    AnchoredBundle.EConn.map_add_left, AnchoredBundle.EConn.map_smul_left,
    AnchoredBundle.EConn.map_smul_left]
  simp only [smul_sub]; abel

private lemma eCurvatureOp_smul_third (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (f : C^∞⟮I, M; ℝ⟯) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureOp P conn u v (f • w) = f • eCurvatureOp P conn u v w := by
  rw [eCurvatureOp_apply, eCurvatureOp_apply, conn.leibniz, AnchoredBundle.EConn.map_add_right,
    conn.leibniz, conn.leibniz, conn.leibniz, AnchoredBundle.EConn.map_add_right, conn.leibniz,
    conn.leibniz, conn.leibniz, anchorDeriv_projModifiedBracket B P conn u v f]
  simp only [sub_smul, smul_sub]; abel

private lemma eCurvatureOp_add_first {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) (conn : A.LinearEConn) (u₁ u₂ v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureOp P conn (u₁ + u₂) v w =
      eCurvatureOp P conn u₁ v w + eCurvatureOp P conn u₂ v w := by
  rw [eCurvatureOp_apply, eCurvatureOp_apply, eCurvatureOp_apply, map_add, LinearMap.add_apply,
    AnchoredBundle.EConn.map_add_left, AnchoredBundle.EConn.map_add_left,
    AnchoredBundle.EConn.map_add_right, AnchoredBundle.EConn.map_add_left]; abel

private lemma eCurvatureOp_add_second {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) (conn : A.LinearEConn) (u v₁ v₂ w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureOp P conn u (v₁ + v₂) w =
      eCurvatureOp P conn u v₁ w + eCurvatureOp P conn u v₂ w := by
  rw [eCurvatureOp_apply, eCurvatureOp_apply, eCurvatureOp_apply, map_add,
    AnchoredBundle.EConn.map_add_left, AnchoredBundle.EConn.map_add_left,
    AnchoredBundle.EConn.map_add_right, AnchoredBundle.EConn.map_add_left]; abel

private lemma eCurvatureOp_add_third {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) (conn : A.LinearEConn) (u v w₁ w₂ : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureOp P conn u v (w₁ + w₂) =
      eCurvatureOp P conn u v w₁ + eCurvatureOp P conn u v w₂ := by
  rw [eCurvatureOp_apply, eCurvatureOp_apply, eCurvatureOp_apply,
    AnchoredBundle.EConn.map_add_right, AnchoredBundle.EConn.map_add_right,
    AnchoredBundle.EConn.map_add_right, AnchoredBundle.EConn.map_add_right,
    AnchoredBundle.EConn.map_add_right]; abel

/-- The `C^∞(M, ℝ)`-trilinear `E`-curvature tensor `R(∇)` on a `LocalPreLeibnizAlgebroid` (`dc9`,
`ec25`). -/
def eCurvatureTensor (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ where
  toFun u := LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun v w ↦ eCurvatureOp P conn u v w)
    (eCurvatureOp_add_second P conn u)
    (fun f v w ↦ eCurvatureOp_smul_second B P conn f u v w)
    (eCurvatureOp_add_third P conn u)
    (fun f v w ↦ eCurvatureOp_smul_third B P conn f u v w)
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    change eCurvatureOp P conn (u₁ + u₂) v w =
      eCurvatureOp P conn u₁ v w + eCurvatureOp P conn u₂ v w
    exact eCurvatureOp_add_first P conn u₁ u₂ v w
  map_smul' f u := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    change eCurvatureOp P conn (f • u) v w = f • eCurvatureOp P conn u v w
    exact eCurvatureOp_smul_first B P conn f u v w

@[simp] theorem eCurvatureTensor_apply (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureTensor B P conn u v w = eCurvatureOp P conn u v w := by
  rw [eCurvatureTensor]; rfl

/-- The projected modified bracket of a `LocalPreLeibnizAlgebroid` forms a `PreDullAlgebroid`
(`pc3`). -/
def projModifiedPreDull (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn) :
    PreDullAlgebroid A where
  bracket := projModifiedBracket P conn
  bracket_smul_smul f₁ f₂ u v := by
    rw [projModifiedBracket_smul_left B P conn, AnchoredBundle.anchorDeriv_smul_left,
      projModifiedBracket_smul_right, smul_add, smul_smul, smul_smul, neg_smul, sub_eq_add_neg]
    abel
  anchor_bracket u v := by
    rw [projModifiedBracket_apply, map_sub, anchorField_traceContractL_projLocality, sub_zero]
    exact B.anchor_bracket u v

@[simp] theorem projModifiedPreDull_bracket (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn) :
    (projModifiedPreDull B P conn).bracket = projModifiedBracket P conn := by
  rw [projModifiedPreDull]

/-- If `conn` is admissible for `(B, B.locality)`, it is also admissible for
`(B, P.projLocality)` (`pc3`, `main.tex:525`). -/
theorem isAdmissibleConn_projLocality (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) {conn : A.LinearEConn}
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) :
    IsAdmissibleConn B.toAlmostLeibnizAlgebroid P.projLocality conn := by
  rw [isAdmissibleConn_iff] at h ⊢
  intro u v
  have hker : A.anchorField (traceContractL B.locality conn u v +
      traceContractL B.locality conn v u) = 0 := by
    rw [← h u v, map_add, B.anchor_bracket u v, B.anchor_bracket v u]
    have hanti := (AlmostLieAlgebroid.ofLieAlgebroid
      (TauCeti.LieAlgebroid.tangent I M)).bracket_antisymm (A.anchorField u) (A.anchorField v)
    simp only [AlmostLieAlgebroid.ofLieAlgebroid_bracket] at hanti
    rw [hanti, neg_add_cancel]
  rw [h u v, traceContractL_projLocality, traceContractL_projLocality, ← map_add,
    P.proj_eq_of_mem_ker _ hker]

/-- If `conn` is admissible for `B`, then `\hat{L} ∈ [L]_\nabla` (`pc3`, `main.tex:527`). -/
theorem projLocality_in_equiv (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) {conn : A.LinearEConn}
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) :
    LocalityAdmissibleEquiv conn B.locality P.projLocality :=
  (isAdmissibleConn_congr_locality B.toAlmostLeibnizAlgebroid conn h).mp
    (isAdmissibleConn_projLocality B P h)

/-- For an admissible `conn`, the projected modified bracket is anti-symmetric (`pc3`). -/
theorem projModifiedBracket_antisymm (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) {conn : A.LinearEConn}
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (u v : Cₛ^∞⟮I; F, V⟯) :
    projModifiedBracket P conn u v = -projModifiedBracket P conn v u := by
  have hadm := (isAdmissibleConn_iff _ _ _).mp (isAdmissibleConn_projLocality B P h) u v
  rw [projModifiedBracket_apply, projModifiedBracket_apply]
  calc B.bracket u v - traceContractL P.projLocality conn u v
      = (B.bracket u v + B.bracket v u) - B.bracket v u -
          traceContractL P.projLocality conn u v := by abel
    _ = -(B.bracket v u - traceContractL P.projLocality conn v u) := by rw [hadm]; abel

/-- For an admissible `conn`, the projected modified bracket forms a `PreLieAlgebroid` (`pc3`). -/
def projModifiedPreLie (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) : PreLieAlgebroid A where
  bracket := projModifiedBracket P conn
  bracket_smul_right u v f := projModifiedBracket_smul_right P conn u v f
  bracket_antisymm := projModifiedBracket_antisymm B P h
  anchor_bracket u v := by
    rw [projModifiedBracket_apply, map_sub, anchorField_traceContractL_projLocality, sub_zero]
    exact B.anchor_bracket u v

@[simp] theorem projModifiedPreLie_bracket (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) :
    (projModifiedPreLie B P conn h).bracket = projModifiedBracket P conn := by
  rw [projModifiedPreLie]

/-- For an admissible linear `E`-connection `∇`, `R(∇)` is anti-symmetric in `(u, v)` (`cc3`,
`ec28`). -/
theorem eCurvatureOp_skew (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) {conn : A.LinearEConn}
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureOp P conn u v w = -eCurvatureOp P conn v u w := by
  rw [eCurvatureOp_apply, eCurvatureOp_apply, projModifiedBracket_antisymm B P h u v,
    AnchoredBundle.EConn.map_neg_left]; abel

/-- `eCurvatureTensor` is anti-symmetric in `(u, v)` when `conn` is admissible (`cc3`, `ec28`). -/
theorem eCurvatureTensor_skew (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) {conn : A.LinearEConn}
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureTensor B P conn u v w = -eCurvatureTensor B P conn v u w := by
  simpa only [eCurvatureTensor_apply] using eCurvatureOp_skew B P h u v w

/-! ### 4. Local-frame formulas (`ec26`–`ec27`) -/

section LocalFrame

variable {ι : Type*}

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] in
/-- Locality projector matrix components `\mathcal{P}^a_f := \langle e^a, \mathcal{P}(X_f) \rangle`.
-/
def projectorCoeff {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) (a f : ι) : ℝ :=
  α a (P.toLinearMap (X f)) x

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] in
theorem projectorCoeff_def {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) (a f : ι) :
    projectorCoeff P α X x a f = α a (P.toLinearMap (X f)) x := by rw [projectorCoeff]

/-- Projected modified anholonomy coefficients
`\hat{\gamma}(\nabla)^a_{b c} := \langle e^a, [X_b, X_c]_E^{\hat{\nabla}} \rangle` (`ec26`). -/
def projModAnholonomyCoeff {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (x : M) (a b c : ι) : ℝ :=
  α a (projModifiedBracket P conn (X b) (X c)) x

theorem projModAnholonomyCoeff_def {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (x : M) (a b c : ι) :
    projModAnholonomyCoeff P conn α X x a b c = α a (projModifiedBracket P conn (X b) (X c)) x := by
  rw [projModAnholonomyCoeff]

/-- `E`-curvature tensor components
`R(\nabla)^a_{b c d} := \langle e^a, R(\nabla)(X_b, X_c) X_d \rangle` (`ec27`). -/
def eCurvatureCoeff {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (x : M) (a b c d : ι) : ℝ :=
  α a (eCurvatureOp P conn (X b) (X c) (X d)) x

theorem eCurvatureCoeff_def {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (x : M) (a b c d : ι) :
    eCurvatureCoeff P conn α X x a b c d = α a (eCurvatureOp P conn (X b) (X c) (X d)) x := by
  rw [eCurvatureCoeff]

/-- Local-frame components of `\hat{L} = \mathcal{P} \circ L`:
`\hat{L}^{a d}_{e c} = \mathcal{P}^a_f L^{f d}_{e c}`. -/
theorem projLocalityCoeff_localFrame {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) {x : M} [Fintype ι] (α : ι → EOneForm I F V)
    (X : ι → Cₛ^∞⟮I; F, V⟯) (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (a d e c : ι) :
    localityCoeff P.projLocality α X x a d e c =
      ∑ f : ι, projectorCoeff P α X x a f * localityCoeff B.locality α X x f d e c := by
  let g (f : ι) : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const (α f (B.locality (α d) (X e) (X c)) x)
  have hloc : B.locality (α d) (X e) (X c) x = (∑ f : ι, g f • X f) x := by
    rw [section_sum_apply, hdual (B.locality (α d) (X e) (X c))]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [ContMDiffSection.smul_apply]; rfl
  have hP : P.projLocality (α d) (X e) (X c) x = (∑ f : ι, g f • P.toLinearMap (X f)) x := by
    rw [LocalityProjector.projLocality_apply, sectionLinear_eq_of_section_eq P.toLinearMap hloc,
      map_sum, section_sum_apply, section_sum_apply]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [LinearMap.map_smul]
  rw [localityCoeff_def, eOneForm_eq_of_section_eq (α a) hP, map_sum, ContMDiffMap.coe_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun f _ ↦ by
    rw [LinearMap.map_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, localityCoeff_def,
      projectorCoeff]
    exact mul_comm _ _

/-- Local-frame formulas for projected modified anholonomy coefficients (`ec26`, with corrected
contraction indices `\mathcal{P}^a_f L^{f d}_{e c}`). -/
theorem projModAnholonomyCoeff_localFrame {B : LocalAlmostLeibnizAlgebroid A}
    (P : LocalityProjector B) (conn : A.LinearEConn) {x : M} [Fintype ι]
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x) (a b c : ι) :
    projModAnholonomyCoeff P conn α X x a b c =
      eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x a b c -
        ∑ d : ι, ∑ e : ι,
          eConnCoeff conn α X x e d b * localityCoeff P.projLocality α X x a d e c ∧
    projModAnholonomyCoeff P conn α X x a b c =
      eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x a b c -
        ∑ d : ι, ∑ e : ι, ∑ f : ι,
          eConnCoeff conn α X x e d b * projectorCoeff P α X x a f *
            localityCoeff B.locality α X x f d e c := by
  have h1 : projModAnholonomyCoeff P conn α X x a b c =
      eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x a b c -
        ∑ d : ι, ∑ e : ι,
          eConnCoeff conn α X x e d b * localityCoeff P.projLocality α X x a d e c := by
    rw [projModAnholonomyCoeff_def, projModifiedBracket_apply, map_sub, ContMDiffMap.coe_sub,
      Pi.sub_apply, traceContractL_coeff_localFrame P.projLocality conn α X hdual,
      eAnholonomyCoeff_def]
  refine ⟨h1, ?_⟩
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  rw [projLocalityCoeff_localFrame P α X hdual, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ ↦ by ring

/-- Local-frame formulas for `E`-curvature tensor components `R(\nabla)^a_{b c d}` (`ec27`).
Here `α a (conn (X c) (X d))` is the smooth coefficient function `y ↦ Γ(\nabla)^a_{c d}(y)`. -/
theorem eCurvatureCoeff_localFrame {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) {x : M} {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) [Fintype ι]
    [DecidableEq ι] (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ y ∈ U, ∀ s : Cₛ^∞⟮I; F, V⟯, s y = ∑ i, (α i s y) • X i y)
    (horth : ∀ y ∈ U, ∀ i j : ι, α i (X j) y = if i = j then 1 else 0) (a b c d : ι) :
    eCurvatureCoeff P conn α X x a b c d =
      A.anchorDeriv (X b) (α a (conn (X c) (X d))) x -
        A.anchorDeriv (X c) (α a (conn (X b) (X d))) x +
        ∑ e : ι, eConnCoeff conn α X x e c d * eConnCoeff conn α X x a b e -
        ∑ e : ι, eConnCoeff conn α X x e b d * eConnCoeff conn α X x a c e -
        ∑ e : ι, projModAnholonomyCoeff P conn α X x e b c * eConnCoeff conn α X x a e d ∧
    eCurvatureCoeff P conn α X x a b c d =
      A.anchorDeriv (X b) (α a (conn (X c) (X d))) x -
        A.anchorDeriv (X c) (α a (conn (X b) (X d))) x +
        ∑ e : ι, eConnCoeff conn α X x e c d * eConnCoeff conn α X x a b e -
        ∑ e : ι, eConnCoeff conn α X x e b d * eConnCoeff conn α X x a c e -
        ∑ e : ι, eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x e b c *
          eConnCoeff conn α X x a e d +
        ∑ g : ι, ∑ e : ι, ∑ f : ι,
          eConnCoeff conn α X x a g d * eConnCoeff conn α X x f e b *
            localityCoeff P.projLocality α X x g e f c := by
  have hsecond (p q r : ι) : α a (conn (X p) (conn (X q) (X r))) x =
      A.anchorDeriv (X p) (α a (conn (X q) (X r))) x +
        ∑ e : ι, eConnCoeff conn α X x e q r * eConnCoeff conn α X x a p e := by
    have hev : ∀ᶠ y in 𝓝 x, conn (X q) (X r) y = (∑ e : ι, α e (conn (X q) (X r)) • X e) y := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      rw [section_sum_apply, hdual y hy (conn (X q) (X r))]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [ContMDiffSection.smul_apply]
    have hcon : conn (X p) (conn (X q) (X r)) x =
        (∑ e : ι, conn (X p) (α e (conn (X q) (X r)) • X e)) x := by
      rw [eConn_eq_of_eventuallyEq_right conn hev]
      change (conn.nabla (X p) (∑ e : ι, α e (conn (X q) (X r)) • X e)) x = _
      rw [map_sum, section_sum_apply]
    rw [eOneForm_eq_of_section_eq (α a) hcon, map_sum, ContMDiffMap.coe_sum, Finset.sum_apply]
    have hterm (e : ι) : α a (conn (X p) (α e (conn (X q) (X r)) • X e)) x =
        A.anchorDeriv (X p) (α e (conn (X q) (X r))) x * α a (X e) x +
          α e (conn (X q) (X r)) x * eConnCoeff conn α X x a p e := by
      rw [conn.leibniz, map_add, ContMDiffMap.coe_add, Pi.add_apply, LinearMap.map_smul,
        LinearMap.map_smul, smul_eq_mul, smul_eq_mul, ContMDiffMap.coe_mul,
        ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply, eConnCoeff_def]
    rw [Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_add_distrib]
    congr 1
    · simp only [horth x hxU, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    · exact Finset.sum_congr rfl fun e _ ↦ by simp only [eConnCoeff_def]
  have hmid : α a (conn (projModifiedBracket P conn (X b) (X c)) (X d)) x =
      ∑ e : ι, projModAnholonomyCoeff P conn α X x e b c * eConnCoeff conn α X x a e d := by
    have hpt : projModifiedBracket P conn (X b) (X c) x =
        (∑ e : ι, α e (projModifiedBracket P conn (X b) (X c)) • X e) x := by
      rw [section_sum_apply, hdual x hxU]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [ContMDiffSection.smul_apply]
    have hcon : conn (projModifiedBracket P conn (X b) (X c)) (X d) x =
        (∑ e : ι, α e (projModifiedBracket P conn (X b) (X c)) • conn (X e) (X d)) x := by
      rw [eConn_eq_of_section_eq_left conn hpt]
      simp only [AnchoredBundle.EConn.apply_eq, map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, section_sum_apply]
    rw [eOneForm_eq_of_section_eq (α a) hcon, map_sum, ContMDiffMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [LinearMap.map_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, eConnCoeff_def,
        projModAnholonomyCoeff_def]
  have hform1 : eCurvatureCoeff P conn α X x a b c d =
      A.anchorDeriv (X b) (α a (conn (X c) (X d))) x -
        A.anchorDeriv (X c) (α a (conn (X b) (X d))) x +
        ∑ e : ι, eConnCoeff conn α X x e c d * eConnCoeff conn α X x a b e -
        ∑ e : ι, eConnCoeff conn α X x e b d * eConnCoeff conn α X x a c e -
        ∑ e : ι, projModAnholonomyCoeff P conn α X x e b c * eConnCoeff conn α X x a e d := by
    rw [eCurvatureCoeff, eCurvatureOp_apply, map_sub, map_sub, ContMDiffMap.coe_sub, Pi.sub_apply,
      ContMDiffMap.coe_sub, Pi.sub_apply, hsecond b c d, hsecond c b d, hmid]
    ring
  refine ⟨hform1, ?_⟩
  rw [hform1]
  have hsub : (∑ g : ι, projModAnholonomyCoeff P conn α X x g b c * eConnCoeff conn α X x a g d) =
      (∑ g : ι, eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x g b c *
        eConnCoeff conn α X x a g d) -
        ∑ g : ι, ∑ e : ι, ∑ f : ι,
          eConnCoeff conn α X x a g d * eConnCoeff conn α X x f e b *
            localityCoeff P.projLocality α X x g e f c := by
    have hsplit (g : ι) :
        projModAnholonomyCoeff P conn α X x g b c * eConnCoeff conn α X x a g d =
          eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x g b c * eConnCoeff conn α X x a g d -
            ∑ e : ι, ∑ f : ι,
              eConnCoeff conn α X x a g d * eConnCoeff conn α X x f e b *
                localityCoeff P.projLocality α X x g e f c := by
      rw [(projModAnholonomyCoeff_localFrame P conn α X (fun s ↦ hdual x hxU s) g b c).1, sub_mul]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun f _ ↦ by ring
    rw [Finset.sum_congr rfl fun g _ ↦ hsplit g, Finset.sum_sub_distrib]
  rw [hsub]; ring

end LocalFrame
end WithFrame
end ProjectedSection
end Papers.arxiv_2108_10199

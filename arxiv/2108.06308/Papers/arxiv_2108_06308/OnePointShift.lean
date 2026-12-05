module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Lei Jin, Alejandro Maass,
   Yixiao Qiao, "Directional mean dimension and continuum-wise expansive ℤ^{𝕜}-actions",
   arXiv:2108.06308v2, https://arxiv.org/abs/2108.06308, DOI: https://doi.org/10.1090/proc/16027.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06308.DirectionalMeanDim
public import PaperLib.Dynamics.Amenable.FullShift
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Full-Shift Mean Dimension Bridge and One-Point Compactification System

Establishes the Følner-cube bridge between `meanDim` and `MulAction.meanDim`, computes the exact
mean dimension of $([0, 1]^D)^{\mathbb{Z}^k}$, and constructs the one-point compactification
$\mathbb{Z}^2$-system on `OnePoint (Z × ℤ)` with its adapted slice open-cover refinements.

## Main declarations

- `Papers.arxiv_2108_06308.meanDim_congr_equivariant`,
  `Papers.arxiv_2108_06308.addActionOfMulEquiv`,
  `Papers.arxiv_2108_06308.addActionFinOneOfMulAction`,
  `Papers.arxiv_2108_06308.meanDim_eq_mulAction_meanDim`,
  `Papers.arxiv_2108_06308.meanDim_one_eq_mulAction_meanDim`.
- `Papers.arxiv_2108_06308.fullShiftCubeAction`,
  `Papers.arxiv_2108_06308.meanDim_fullShift_cube`.
- `Papers.arxiv_2108_06308.onePointTail`, `Papers.arxiv_2108_06308.onePointProdAction`,
  `Papers.arxiv_2108_06308.onePointCover`,
  `Papers.arxiv_2108_06308.exists_onePointCover_refines`,
  `Papers.arxiv_2108_06308.onePoint_slice_partition`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.06308v2`, lines 164, 234–252):
- Full shift (Subsection 2.4, line 164): `fullShiftCubeAction`, `meanDim_fullShift_cube`.
- One-point compactification and slice covers (lines 234–252): `onePointProdAction`,
  `onePointCover`, `exists_onePointCover_refines`, `onePoint_slice_partition`.

## Formalization notes

In Equation `(3.3)` (line 236) of `arXiv:2108.06308v2`, the $\mathbb{Z}^2$
coordinates are written as $(m, n)(x, i) = (\sigma^m x, n + i)$, which swaps the values on
$\langle (\pm 1, 0) \rangle^\perp$ and $\langle (0, \pm 1) \rangle^\perp$; `onePointProdAction`
transposes the $\mathbb{Z}^2$ coordinates to $(m, n)(z, i) = (\sigma^n z, m + i)$ so that
Theorem 1.1 / Theorem 3.3 holds verbatim. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2108_06308

section MeanDimBridge

private lemma dynCoverJoin_coverImage_equivariant {k : ℕ} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [VAdd (Fin k → ℤ) X] [VAdd (Fin k → ℤ) Y] (φ : X ≃ₜ Y)
    (hφ : ∀ (n : Fin k → ℤ) (x : X), φ (n +ᵥ x) = n +ᵥ φ x) (Ω : Finset (Fin k → ℤ))
    (𝒰 : Finset (Set X)) : TopologicalSpace.coverImage φ (dynCoverJoin Ω 𝒰) =
      dynCoverJoin Ω (TopologicalSpace.coverImage φ 𝒰) := by
  ext W; rw [TopologicalSpace.mem_coverImage_iff, mem_dynCoverJoin_iff]
  have himg : ∀ (n : Fin k → ℤ) (U : Set X), φ '' ((n +ᵥ ·) '' U) = (n +ᵥ ·) '' (φ '' U) :=
    fun n U ↦ Set.ext fun y ↦ ⟨fun ⟨w, ⟨x, hx, hxw⟩, hwy⟩ ↦ ⟨φ x, ⟨x, hx, rfl⟩,
      by rw [← hwy, ← hxw, hφ]⟩, fun ⟨w, ⟨x, hx, hxw⟩, hwy⟩ ↦ ⟨n +ᵥ x, ⟨x, hx, rfl⟩,
      by rw [← hwy, ← hxw, hφ]⟩⟩
  refine ⟨fun ⟨V, hV, hVW⟩ ↦ ?_, fun ⟨g, hg, hW⟩ ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := mem_dynCoverJoin_iff.mp hV; subst hVW
    exact ⟨fun n ↦ φ '' f n, fun n ↦ TopologicalSpace.mem_coverImage_iff.mpr ⟨f n, hf n, rfl⟩,
      by rw [Set.image_iInter φ.bijective]; exact iInter_congr fun n ↦ (himg n.1 (f n)).symm⟩
  · choose f hf hfg using fun n : Ω ↦ TopologicalSpace.mem_coverImage_iff.mp (hg n); subst hW
    exact ⟨⋂ n : Ω, (n.1 +ᵥ ·) '' f n, mem_dynCoverJoin_iff.mpr ⟨f, hf, rfl⟩,
      by rw [Set.image_iInter φ.bijective]; exact iInter_congr fun n ↦ by rw [himg, hfg]⟩

private lemma meanDim_le_of_equivariant_homeomorph {k : ℕ} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [AddAction (Fin k → ℤ) X] [AddAction (Fin k → ℤ) Y]
    (φ : X ≃ₜ Y) (hφ : ∀ (n : Fin k → ℤ) (x : X), φ (n +ᵥ x) = n +ᵥ φ x) :
    meanDim k X ≤ meanDim k Y := by
  rw [meanDim_def, meanDim_def]; refine iSup₂_le fun 𝒰 ⟨h𝒰o, h𝒰c⟩ ↦ ?_
  have h𝒱o : ∀ V ∈ TopologicalSpace.coverImage φ 𝒰, IsOpen V := fun V hV ↦ by
    obtain ⟨U, hU, rfl⟩ := TopologicalSpace.mem_coverImage_iff.mp hV; exact φ.isOpenMap U (h𝒰o U hU)
  have h𝒱c : (⋃ V ∈ TopologicalSpace.coverImage φ 𝒰, V) = Set.univ := Set.eq_univ_of_forall
    fun y ↦ let ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰c ▸ Set.mem_univ (φ.symm y))
      Set.mem_iUnion₂.mpr ⟨φ '' U, TopologicalSpace.mem_coverImage_iff.mpr ⟨U, hU, rfl⟩,
        ⟨φ.symm y, hxU, φ.apply_symm_apply y⟩⟩
  refine le_iSup₂_of_le _ ⟨h𝒱o, h𝒱c⟩ (le_of_eq ?_); rw [meanDimCover_def, meanDimCover_def]
  exact congrArg (Filter.liminf · Filter.atTop) (funext fun N ↦ by
    rw [← dynCoverJoin_coverImage_equivariant φ hφ (Dynamics.intCube k N) 𝒰, φ.coverDeg_coverImage])

/-- Invariance of `meanDim k X` under $\mathbb{Z}^k$-equivariant homeomorphisms. -/
theorem meanDim_congr_equivariant {k : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddAction (Fin k → ℤ) X] [AddAction (Fin k → ℤ) Y] (φ : X ≃ₜ Y)
    (hφ : ∀ (n : Fin k → ℤ) (x : X), φ (n +ᵥ x) = n +ᵥ φ x) : meanDim k X = meanDim k Y :=
  le_antisymm (meanDim_le_of_equivariant_homeomorph φ hφ)
    (meanDim_le_of_equivariant_homeomorph φ.symm fun _ _ ↦
      φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply]))

/-- Additive $\mathbb{Z}^k$-action on `Z` induced from a `G`-action via
`Multiplicative (Fin k → ℤ) ≃* G`. -/
@[instance_reducible]
def addActionOfMulEquiv {k : ℕ} {G : Type*} [Group G] (e : Multiplicative (Fin k → ℤ) ≃* G)
    (Z : Type*) [MulAction G Z] : AddAction (Fin k → ℤ) Z where
  vadd p z := e (Multiplicative.ofAdd p) • z
  zero_vadd z := by change e 1 • z = z; rw [map_one, one_smul]
  add_vadd p q z := by
    change e (Multiplicative.ofAdd (p + q)) • z =
      e (Multiplicative.ofAdd p) • (e (Multiplicative.ofAdd q) • z)
    rw [ofAdd_add, map_mul, mul_smul]

/-- Continuity of `addActionOfMulEquiv e Z` from `ContinuousConstSMul G Z`. -/
theorem continuousConstVAdd_of_mulEquiv {k : ℕ} {G : Type*} [Group G]
    (e : Multiplicative (Fin k → ℤ) ≃* G) (Z : Type*) [TopologicalSpace Z] [MulAction G Z]
    [ContinuousConstSMul G Z] :
    @ContinuousConstVAdd (Fin k → ℤ) Z _ (addActionOfMulEquiv e Z).toVAdd :=
  @ContinuousConstVAdd.mk (Fin k → ℤ) Z _ (addActionOfMulEquiv e Z).toVAdd fun p ↦
    continuous_const_smul (e (Multiplicative.ofAdd p))

/-- Canonical multiplicative isomorphism `Multiplicative (Fin 1 → ℤ) ≃* Multiplicative ℤ`. -/
def mulEquivFinOneInt : Multiplicative (Fin 1 → ℤ) ≃* Multiplicative ℤ where
  toFun p := Multiplicative.ofAdd (p.toAdd 0)
  invFun g := Multiplicative.ofAdd fun _ ↦ g.toAdd
  left_inv p := Multiplicative.toAdd.injective <| funext fun i ↦ by fin_cases i; simp
  right_inv _ := Multiplicative.toAdd.injective (by simp)
  map_mul' _ _ := Multiplicative.toAdd.injective (by simp)

/-- Canonical $\mathbb{Z}^1$-action on `Z` induced by a `Multiplicative ℤ`-action. -/
@[instance_reducible]
def addActionFinOneOfMulAction (Z : Type*) [MulAction (Multiplicative ℤ) Z] :
    AddAction (Fin 1 → ℤ) Z := addActionOfMulEquiv mulEquivFinOneInt Z

/-- Continuity of `addActionFinOneOfMulAction Z` from `ContinuousConstSMul (Multiplicative ℤ) Z`. -/
theorem continuousConstVAdd_finOne_of_mulAction (Z : Type*) [TopologicalSpace Z]
    [MulAction (Multiplicative ℤ) Z] [ContinuousConstSMul (Multiplicative ℤ) Z] :
    @ContinuousConstVAdd (Fin 1 → ℤ) Z _ (addActionFinOneOfMulAction Z).toVAdd :=
  continuousConstVAdd_of_mulEquiv mulEquivFinOneInt Z

private lemma coverDeg_add_one_eq_coverDim {Z : Type*} [TopologicalSpace Z] [Nonempty Z]
    {𝒰 : Finset (Set Z)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    TopologicalSpace.coverDeg 𝒰 + 1 = Dynamics.coverDim 𝒰 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒱, h𝒱o, h𝒱c, h𝒱ref, h𝒱ord⟩ := Dynamics.exists_refinement_coverOrder_eq_coverDim h𝒰o h𝒰c
    obtain ⟨z₀⟩ := ‹Nonempty Z›; obtain ⟨V₀, hV₀, hz₀⟩ := Set.mem_iUnion₂.mp (h𝒱c ▸ Set.mem_univ z₀)
    have hfin : {V : Set Z | V ∈ 𝒱 ∧ z₀ ∈ V}.Finite := 𝒱.finite_toSet.subset fun _ h ↦ h.1
    have hdim_pos : 1 ≤ Dynamics.coverDim 𝒰 := h𝒱ord ▸
      (Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr ⟨V₀, hV₀, hz₀⟩)).trans
        (Dynamics.coverOrder_le_iff.mp le_rfl z₀)
    have hord : TopologicalSpace.coverOrd 𝒱 ≤ Dynamics.coverDim 𝒰 - 1 :=
      TopologicalSpace.coverOrd_le_iff.mpr fun z ↦ by
        have hz := Dynamics.coverOrder_le_iff.mp h𝒱ord.le z; omega
    have hdeg := (TopologicalSpace.coverDeg_le_iff h𝒰o h𝒰c).mpr ⟨𝒱, h𝒱o, h𝒱c, h𝒱ref, hord⟩; omega
  · obtain ⟨𝒱, h𝒱o, h𝒱c, h𝒱ref, h𝒱ord⟩ :=
      TopologicalSpace.exists_refinement_coverOrd_eq_coverDeg h𝒰o h𝒰c
    exact (Dynamics.coverDim_le_iff h𝒰o h𝒰c).mpr ⟨𝒱, h𝒱o, h𝒱c, h𝒱ref,
      Dynamics.coverOrder_le_iff.mpr fun z ↦ TopologicalSpace.coverOrd_le_iff.mp h𝒱ord.le z⟩

section MulEquivBridge
variable {k : ℕ} {G : Type*} [Group G] (e : Multiplicative (Fin k → ℤ) ≃* G)

private def toIntVec (g : G) : Fin k → ℤ := -(e.symm g).toAdd
private lemma toIntVec_injective : Function.Injective (toIntVec e) :=
  fun _ _ h ↦ e.symm.injective (Multiplicative.toAdd.injective (neg_injective h))
private lemma mulEquiv_ofAdd_toIntVec (g : G) : e (Multiplicative.ofAdd (toIntVec e g)) = g⁻¹ := by
  rw [toIntVec, ofAdd_neg, ofAdd_toAdd, map_inv, e.apply_symm_apply]
private lemma mulEquiv_ofAdd_neg_toIntVec (g : G) :
    e (Multiplicative.ofAdd (-toIntVec e g)) = g := by
  rw [toIntVec, neg_neg, ofAdd_toAdd, e.apply_symm_apply]
private lemma toIntVec_mulEquiv_ofAdd_neg (p : Fin k → ℤ) :
    toIntVec e (e (Multiplicative.ofAdd (-p))) = p := by simp [toIntVec]

private lemma dynCoverJoin_image_eq_finsetCoverJoin {Z : Type*} [MulAction G Z]
    (S : Finset G) (𝒰 : Finset (Set Z)) :
    @dynCoverJoin k Z (addActionOfMulEquiv e Z).toVAdd (S.image (toIntVec e)) 𝒰 =
      Dynamics.finsetCoverJoin G S 𝒰 := by
  classical
  let _ : VAdd (Fin k → ℤ) Z := (addActionOfMulEquiv e Z).toVAdd
  ext W; rw [mem_dynCoverJoin_iff, Dynamics.mem_finsetCoverJoin_iff]
  have hvadd_pt : ∀ (g : G) (z : Z), toIntVec e g +ᵥ z = g⁻¹ • z := fun g z ↦ by
    change e (Multiplicative.ofAdd (toIntVec e g)) • z = g⁻¹ • z; rw [mulEquiv_ofAdd_toIntVec]
  have hvadd_eq : ∀ (g : G) (U : Set Z), (toIntVec e g +ᵥ ·) '' U = g⁻¹ • U := fun g U ↦
    Set.ext fun z ↦ by
      simp only [Set.mem_image, Set.mem_smul_set_iff_inv_smul_mem, inv_inv, hvadd_pt]
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ by simpa [← hwz] using hw,
        fun hz ↦ ⟨g • z, hz, by rw [← mul_smul, inv_mul_cancel, one_smul]⟩⟩
  refine ⟨fun ⟨f, hf, hW⟩ ↦ ?_, fun ⟨φ, hφ, hW⟩ ↦ ?_⟩
  · subst hW; refine ⟨fun g ↦ f ⟨toIntVec e g.1, Finset.mem_image_of_mem _ g.2⟩, fun _ ↦ hf _,
      Set.ext fun z ↦ ?_⟩; simp only [Set.mem_iInter]
    exact ⟨fun h ⟨g, hg⟩ ↦ by
        have h1 := h ⟨toIntVec e g, Finset.mem_image_of_mem _ hg⟩; rwa [hvadd_eq] at h1,
      fun h ⟨p, hp⟩ ↦ by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp; have h1 := h ⟨g, hg⟩; rwa [← hvadd_eq] at h1⟩
  · subst hW; let f : ↥(S.image (toIntVec e)) → Set Z := fun p ↦
      φ ⟨e (Multiplicative.ofAdd (-p.1)), by
        obtain ⟨g, hg, hgp⟩ := Finset.mem_image.mp p.2; rwa [← hgp, mulEquiv_ofAdd_neg_toIntVec]⟩
    have hf_eq : ∀ (g : G) (hg : g ∈ S) (hp : toIntVec e g ∈ S.image (toIntVec e)),
        f ⟨toIntVec e g, hp⟩ = φ ⟨g, hg⟩ := fun g hg _ ↦
      congrArg φ (Subtype.ext (mulEquiv_ofAdd_neg_toIntVec e g))
    refine ⟨f, fun _ ↦ hφ _, Set.ext fun z ↦ ?_⟩; simp only [Set.mem_iInter]
    exact ⟨fun h ⟨g, hg⟩ ↦ by
        have hp := Finset.mem_image_of_mem (toIntVec e) hg
        have h1 := h ⟨toIntVec e g, hp⟩; rwa [hf_eq g hg hp, hvadd_eq] at h1,
      fun h ⟨p, hp⟩ ↦ by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
        rw [hf_eq g hg hp, hvadd_eq]; exact h ⟨g, hg⟩⟩

private lemma isFolnerInvariant_intCube_image [DecidableEq G] (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let S : Finset G := (Dynamics.intCube k N).image fun p ↦ e (Multiplicative.ofAdd (-p))
      S.Nonempty ∧ (F.Nonempty → (1 - ε) * (S.card : ℝ) <
        (((⋂ g ∈ F, g • (S : Set G)).ncard : ℕ) : ℝ)) := by
  let R : ℕ := F.sup fun g ↦ Finset.univ.sup fun i ↦ ((e.symm g).toAdd i).natAbs
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ ((2 * (N : ℝ) + 1 - 2 * (R : ℝ)) / (2 * (N : ℝ) + 1)) ^ k)
      Filter.atTop (𝓝 1) := by
    have hr : Filter.Tendsto (fun N : ℕ ↦ 1 - (2 * (R : ℝ)) / (2 * (N : ℝ) + 1))
        Filter.atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds))
    rw [sub_zero] at hr
    simpa only [one_pow] using (hr.congr fun N ↦ by
      have hd : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hd]).pow k
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (lt_mem_nhds (by linarith : 1 - ε < 1)))
  refine ⟨max N₁ R, fun N hN ↦ ?_⟩
  have hNN₁ : N₁ ≤ N := (le_max_left N₁ R).trans hN
  have hNR : R ≤ N := (le_max_right N₁ R).trans hN
  let inj_fn : (Fin k → ℤ) → G := fun p ↦ e (Multiplicative.ofAdd (-p))
  have hinj : Function.Injective inj_fn := fun _ _ h ↦
    neg_injective (Multiplicative.ofAdd.injective (e.injective h))
  let S : Finset G := (Dynamics.intCube k N).image inj_fn
  have hS_card : S.card = (2 * N + 1) ^ k := by
    rw [Finset.card_image_of_injective _ hinj, Dynamics.card_intCube]
  refine ⟨(intCube_nonempty k N).image _, fun hFnemp ↦ ?_⟩
  let core : Finset G := (Dynamics.intCube k (N - R)).image inj_fn
  have hcore_card : core.card = (2 * (N - R) + 1) ^ k := by
    rw [Finset.card_image_of_injective _ hinj, Dynamics.card_intCube]
  have hcore_sub : (core : Set G) ⊆ ⋂ g ∈ F, g • (S : Set G) := fun x hx ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [Dynamics.mem_intCube_iff] at hm; refine Set.mem_iInter₂.mpr fun g hg ↦ ?_
    rw [Set.mem_smul_set_iff_inv_smul_mem, Finset.mem_coe, Finset.mem_image]
    refine ⟨m + (e.symm g).toAdd, Dynamics.mem_intCube_iff.mpr fun i ↦ ?_,
      e.symm.injective <| Multiplicative.toAdd.injective <| by simp [inj_fn, smul_eq_mul]⟩
    have hgR1 := Finset.le_sup
      (f := fun h : G ↦ Finset.univ.sup fun j ↦ ((e.symm h).toAdd j).natAbs) hg
    have hgR2 := Finset.le_sup (f := fun j : Fin k ↦ ((e.symm g).toAdd j).natAbs)
      (Finset.mem_univ i)
    have hmi := hm i; dsimp [Pi.add_apply]; omega
  have hncard_ge : core.card ≤ (⋂ g ∈ F, g • (S : Set G)).ncard := by
    rw [← Set.ncard_coe_finset core]; exact Set.ncard_le_ncard hcore_sub
      (((hFnemp.choose • S : Finset G).finite_toSet).subset fun x hx ↦ by
        simpa only [Finset.coe_smul_finset] using
          Set.mem_iInter₂.mp hx hFnemp.choose hFnemp.choose_spec)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by rw [hS_card]; positivity
  have hnum : (2 * (N : ℝ) + 1 - 2 * (R : ℝ)) = ((2 * (N - R) + 1 : ℕ) : ℝ) := by
    rw [show 2 * (N - R) + 1 = (2 * N + 1) - 2 * R by omega, Nat.cast_sub (by omega)]
    push_cast; ring
  have hlt_ratio : 1 - ε < (core.card : ℝ) / (S.card : ℝ) := by
    have h : 1 - ε < ((2 * (N : ℝ) + 1 - 2 * (R : ℝ)) / (2 * (N : ℝ) + 1)) ^ k := hN₁ N hNN₁
    rwa [hnum, show (2 * (N : ℝ) + 1) = ((2 * N + 1 : ℕ) : ℝ) by push_cast; rfl, div_pow,
      ← Nat.cast_pow, ← Nat.cast_pow, ← hcore_card, ← hS_card] at h
  exact ((lt_div_iff₀ hS_pos).mp hlt_ratio).trans_le (by exact_mod_cast hncard_ge)

private lemma meanDim_le_mulAction_meanDim {Z : Type*} [TopologicalSpace Z] [Nonempty Z]
    [MulAction G Z] [ContinuousConstSMul G Z] :
    @meanDim k Z _ (addActionOfMulEquiv e Z) ≤ MulAction.meanDim G Z := by
  classical
  let _ : AddAction (Fin k → ℤ) Z := addActionOfMulEquiv e Z
  have hcc := continuousConstVAdd_of_mulEquiv e Z
  refine le_sInf ?_; rintro _ ⟨M, _, rfl, _, γ, _, hspec⟩; rw [meanDim_def]
  refine iSup₂_le fun 𝒰 ⟨h𝒰o, h𝒰c⟩ ↦ ?_
  obtain ⟨F, ε, hε, hF⟩ := hspec 𝒰 h𝒰o h𝒰c
  obtain ⟨N₀, hN₀⟩ := isFolnerInvariant_intCube_image e F hε
  have hinj : Function.Injective (fun p : Fin k → ℤ ↦ e (Multiplicative.ofAdd (-p))) :=
    fun _ _ h ↦ neg_injective (Multiplicative.ofAdd.injective (e.injective h))
  have hle : ∀ᶠ N in Filter.atTop,
      (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ≥0∞) /
          ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    let S : Finset G := (Dynamics.intCube k N).image fun p ↦ e (Multiplicative.ofAdd (-p))
    obtain ⟨hSnemp, hinv⟩ := hN₀ N hN
    have hS_card : S.card = (2 * N + 1) ^ k := by
      rw [Finset.card_image_of_injective _ hinj, Dynamics.card_intCube]
    have hS_img : S.image (toIntVec e) = Dynamics.intCube k N := by
      ext p; simp only [S, Finset.mem_image]
      exact ⟨fun ⟨g, ⟨q, hq, hgq⟩, hgp⟩ ↦ by
          subst hgq; rw [toIntVec_mulEquiv_ofAdd_neg] at hgp; exact hgp ▸ hq,
        fun hp ↦ ⟨_, ⟨p, hp, rfl⟩, toIntVec_mulEquiv_ofAdd_neg e p⟩⟩
    have hdim_lt := hF S hSnemp hinv
    have hdeg_lt : (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ) ≤
          M * (((2 * N + 1) ^ k : ℕ) : ℝ) := by
      rw [← hS_img, dynCoverJoin_image_eq_finsetCoverJoin e S 𝒰]
      have h1 := coverDeg_add_one_eq_coverDim (𝒰 := Dynamics.finsetCoverJoin G S 𝒰)
        (fun _ hV ↦ Dynamics.isOpen_mem_finsetCoverJoin (G := G) h𝒰o hV)
        (Dynamics.iUnion_finsetCoverJoin_eq_univ (G := G) h𝒰c)
      have h2 : (TopologicalSpace.coverDeg (Dynamics.finsetCoverJoin G S 𝒰) : ℝ) ≤
          (Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) : ℝ) := by
        exact_mod_cast (by omega : TopologicalSpace.coverDeg _ ≤ Dynamics.coverDim _)
      rw [hS_card] at hdim_lt; nlinarith
    have hpow_pos : (0 : ℝ) < (((2 * N + 1) ^ k : ℕ) : ℝ) := by positivity
    rw [show (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ≥0∞) /
        ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞) = ENNReal.ofReal ((TopologicalSpace.coverDeg
          (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ) / (((2 * N + 1) ^ k : ℕ) : ℝ)) by
      rw [ENNReal.ofReal_div_of_pos hpow_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        Nat.cast_pow]]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpow_pos).mpr hdeg_lt)
  rw [meanDimCover_def]
  exact (Filter.liminf_le_liminf hle).trans_eq (Filter.liminf_const (ENNReal.ofReal M))

private lemma block_mem_iff_ediv_eq (N : ℕ) (m q : ℤ) :
    m ∈ Finset.Icc (-(N : ℤ) + q * ((2 * N + 1 : ℕ) : ℤ)) ((N : ℤ) + q * ((2 * N + 1 : ℕ) : ℤ)) ↔
      (m + (N : ℤ)) / ((2 * N + 1 : ℕ) : ℤ) = q := by
  let L : ℤ := ((2 * N + 1 : ℕ) : ℤ); have hL_pos : 0 < L := by dsimp [L]; omega
  have hdiv : (m + (N : ℤ)) / L * L + (m + (N : ℤ)) % L = m + (N : ℤ) := by
    rw [mul_comm]; exact Int.mul_ediv_add_emod (m + (N : ℤ)) L
  have hmod0 := Int.emod_nonneg (m + (N : ℤ)) hL_pos.ne'
  have hmodL := Int.emod_lt_of_pos (m + (N : ℤ)) hL_pos; rw [Finset.mem_Icc]
  exact ⟨fun ⟨hlo, hhi⟩ ↦ by
      have h1 : q * L ≤ m + (N : ℤ) := by dsimp [L] at hlo ⊢; omega
      have h2 : m + (N : ℤ) < (q + 1) * L := by dsimp [L] at hhi ⊢; nlinarith
      nlinarith, fun hq ↦ by rw [← hq]; dsimp [L] at hdiv hmod0 hmodL ⊢; omega⟩

private lemma mulAction_hasMeanDimLT_of_meanDim_lt (hk : 1 ≤ k) {Z : Type*} [PseudoMetricSpace Z]
    [Nonempty Z] [MulAction G Z] [ContinuousConstSMul G Z] {M : ℝ}
    (hM_pos : 0 < M) (hlt_mean : @meanDim k Z _ (addActionOfMulEquiv e Z) < ENNReal.ofReal M) :
    MulAction.HasMeanDimLT G Z M := by
  classical
  let _ : AddAction (Fin k → ℤ) Z := addActionOfMulEquiv e Z
  have hcc := continuousConstVAdd_of_mulEquiv e Z; have htop := ne_top_of_lt hlt_mean
  let M₁ : ℝ := ((meanDim k Z).toReal + M) / 2; let γ : ℝ := (M - M₁) / 2
  have htoReal : (meanDim k Z).toReal < M := (ENNReal.lt_ofReal_iff_toReal_lt htop).mp hlt_mean
  refine ⟨hM_pos.le, γ, by dsimp [γ, M₁]; linarith, fun 𝒰 h𝒰o h𝒰c ↦ ?_⟩
  have hcov_le : meanDimCover k Z 𝒰 ≤ meanDim k Z :=
    le_iSup₂ (f := fun W _ ↦ meanDimCover k Z W) 𝒰 ⟨h𝒰o, h𝒰c⟩
  have hcov_lt : (meanDimCover k Z 𝒰).toReal < M₁ :=
    (ENNReal.toReal_mono htop hcov_le).trans_lt (by dsimp [M₁]; linarith)
  have htend_real : Filter.Tendsto (fun N : ℕ ↦
        ((TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) + 1 : ℕ) : ℝ) /
          (((2 * N + 1) ^ k : ℕ) : ℝ)) Filter.atTop (𝓝 (meanDimCover k Z 𝒰).toReal) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ (TopologicalSpace.coverDeg
          (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ) / (((2 * N + 1) ^ k : ℕ) : ℝ))
        Filter.atTop (𝓝 (meanDimCover k Z 𝒰).toReal) :=
      ((ENNReal.tendsto_toReal (ne_top_of_le_ne_top htop hcov_le)).comp
        (tendsto_coverDeg_intCube_div (k := k) (X := Z) h𝒰o h𝒰c)).congr fun N ↦ by
        dsimp [Function.comp_apply]
        rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ← Nat.cast_pow, ENNReal.toReal_natCast]
    have hpow : Filter.Tendsto (fun N : ℕ ↦ (((2 * N + 1) ^ k : ℕ) : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun N : ℕ ↦ by
        push_cast; exact le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by omega))
        ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
    have h2 := (tendsto_inv_atTop_zero.comp hpow).congr fun N ↦ (one_div _).symm
    simpa [add_zero] using (h1.add h2).congr fun N ↦ by push_cast; ring
  obtain ⟨N, hN_lt⟩ := (htend_real.eventually (gt_mem_nhds hcov_lt)).exists
  let L : ℕ := 2 * N + 1
  let C : ℕ := TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) + 1
  have hLk_pos : 0 < L ^ k := pow_pos (by dsimp [L]; omega) k
  have hC_pos : 0 < C := by dsimp [C]; omega
  let F : Finset G := (Dynamics.intCube k (2 * N)).image fun p ↦ e (Multiplicative.ofAdd p)
  have h1F : (1 : G) ∈ F := Finset.mem_image.mpr ⟨0, zero_mem_intCube k (2 * N), by simp⟩
  let γ₁ : ℝ := M - γ - M₁
  let ε : ℝ := γ₁ / (C : ℝ)
  have hεC : ε * (C : ℝ) ≤ γ₁ := by dsimp [ε]; rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr hC_pos).ne']
  refine ⟨F, ε, div_pos (by dsimp [γ₁, γ, M₁]; linarith) (Nat.cast_pos.mpr hC_pos),
    fun S hSnemp hinv ↦ ?_⟩
  let S_int : Finset (Fin k → ℤ) := S.image (toIntVec e)
  have hS_int_card : S_int.card = S.card := Finset.card_image_of_injective S (toIntVec_injective e)
  let quotVec : (Fin k → ℤ) → (Fin k → ℤ) := fun m i ↦ (m i + (N : ℤ)) / (L : ℤ)
  let block : (Fin k → ℤ) → Finset (Fin k → ℤ) := fun q ↦
    (Dynamics.intCube k N).image (· + (L : ℤ) • q)
  have hblock_card : ∀ q : Fin k → ℤ, (block q).card = L ^ k := fun q ↦ by
    rw [Finset.card_image_of_injective _ (add_left_injective ((L : ℤ) • q)), Dynamics.card_intCube]
  have hblock_mem : ∀ m q : Fin k → ℤ, m ∈ block q ↔ quotVec m = q := fun m q ↦ by
    simp only [block, Finset.mem_image, Dynamics.mem_intCube_iff]
    refine ⟨fun ⟨u, hu, hmu⟩ ↦ funext fun i ↦ ?_, fun hq ↦ ⟨m - (L : ℤ) • q, fun i ↦ ?_,
      sub_add_cancel m ((L : ℤ) • q)⟩⟩
    · subst hmu; refine (block_mem_iff_ediv_eq N _ (q i)).mp (Finset.mem_Icc.mpr ?_)
      have hui := hu i; dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm (L : ℤ) (q i)]; dsimp only [L]; omega
    · have hmi := Finset.mem_Icc.mp ((block_mem_iff_ediv_eq N (m i) (q i)).mpr (congrFun hq i))
      dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm (L : ℤ) (q i)]; dsimp only [L]; omega
  let Q : Finset (Fin k → ℤ) := S_int.image quotVec
  let Q_full : Finset (Fin k → ℤ) := Q.filter fun q ↦ block q ⊆ S_int
  let Q_part : Finset (Fin k → ℤ) := Q.filter fun q ↦ ¬ (block q ⊆ S_int)
  have hQ_card : Q.card = Q_full.card + Q_part.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext q; by_cases h : block q ⊆ S_int <;> simp [h]
  have hQ_full_le : Q_full.card * L ^ k ≤ S.card := by
    have hpw : (Q_full : Set (Fin k → ℤ)).PairwiseDisjoint block := fun q₁ _ q₂ _ hne ↦ by
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro m hm1 hm2
      exact hne (((hblock_mem m q₁).mp hm1).symm.trans ((hblock_mem m q₂).mp hm2))
    rw [← hS_int_card, ← show (Q_full.biUnion block).card = Q_full.card * L ^ k by
      rw [Finset.card_biUnion hpw]; simp [hblock_card]]
    exact Finset.card_le_card fun m hm ↦ by
      obtain ⟨q, hq, hmq⟩ := Finset.mem_biUnion.mp hm; exact (Finset.mem_filter.mp hq).2 hmq
  have hQ_part_lt : (Q_part.card : ℝ) < ε * (S.card : ℝ) := by
    let B_S : Set G := (S : Set G) \ ⋂ g ∈ F, g • (S : Set G)
    have hex_witness : ∀ q : Q_part, ∃ g : G, g ∈ B_S ∧ toIntVec e g ∈ block q.1 := fun q ↦ by
      obtain ⟨hqQ, hqnot⟩ := Finset.mem_filter.mp q.2
      obtain ⟨m, hmS, hmq⟩ := Finset.mem_image.mp hqQ
      have hm_block : m ∈ block q.1 := (hblock_mem m q.1).mpr hmq
      obtain ⟨y, hy_block, hy_not⟩ := Finset.not_subset.mp hqnot
      have hm_g : e (Multiplicative.ofAdd (-m)) ∈ S := by
        obtain ⟨g, hgS, hgm⟩ := Finset.mem_image.mp hmS; rwa [← hgm, mulEquiv_ofAdd_neg_toIntVec]
      have hy_diff : y - m ∈ Dynamics.intCube k (2 * N) := by
        obtain ⟨uy, huy, rfl⟩ := Finset.mem_image.mp hy_block
        obtain ⟨um, hum, rfl⟩ := Finset.mem_image.mp hm_block
        rw [Dynamics.mem_intCube_iff] at huy hum ⊢; intro i; have h1 := huy i; have h2 := hum i
        dsimp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; omega
      refine ⟨e (Multiplicative.ofAdd (-m)), ⟨hm_g, fun hinter ↦ hy_not ?_⟩,
        by rwa [toIntVec_mulEquiv_ofAdd_neg]⟩
      have hj_mem := Set.mem_iInter₂.mp hinter (e (Multiplicative.ofAdd (y - m)))
        (Finset.mem_image_of_mem _ hy_diff)
      rw [Set.mem_smul_set_iff_inv_smul_mem, Finset.mem_coe] at hj_mem
      have hprod : (e (Multiplicative.ofAdd (y - m)))⁻¹ • e (Multiplicative.ofAdd (-m)) =
          e (Multiplicative.ofAdd (-y)) :=
        e.symm.injective <| Multiplicative.toAdd.injective <| by simp [smul_eq_mul]; abel
      rw [hprod] at hj_mem
      exact Finset.mem_image.mpr ⟨_, hj_mem, toIntVec_mulEquiv_ofAdd_neg e y⟩
    choose g_q hgB hgm using hex_witness
    have hg_inj : Function.Injective g_q := fun q₁ q₂ heq ↦ Subtype.ext <| by
      rw [← (hblock_mem (toIntVec e (g_q q₁)) q₁.1).mp (hgm q₁),
        ← (hblock_mem (toIntVec e (g_q q₂)) q₂.1).mp (hgm q₂), heq]
    have hcard_le : Q_part.card ≤ B_S.ncard := by
      rw [← Fintype.card_coe Q_part, ← show (Set.range g_q).ncard = Fintype.card Q_part by
        rw [Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card]]
      exact Set.ncard_le_ncard (Set.range_subset_iff.mpr hgB)
        (S.finite_toSet.subset Set.sdiff_subset)
    have hinter_sub : (⋂ g ∈ F, g • (S : Set G)) ⊆ (S : Set G) := fun x hx ↦ by
      simpa using Set.mem_iInter₂.mp hx (1 : G) h1F
    have hB_ncard : (B_S.ncard : ℝ) + ((⋂ g ∈ F, g • (S : Set G)).ncard : ℝ) = (S.card : ℝ) := by
      have h1 := Set.ncard_sdiff_add_ncard_of_subset hinter_sub S.finite_toSet
      rw [Set.ncard_coe_finset] at h1; dsimp [B_S]; exact_mod_cast h1
    have hinv' := hinv ⟨1, h1F⟩
    have hcard_real : (Q_part.card : ℝ) ≤ (B_S.ncard : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hS_sub : S_int ⊆ Q.biUnion block := fun m hm ↦
    Finset.mem_biUnion.mpr ⟨quotVec m, Finset.mem_image_of_mem _ hm, (hblock_mem m _).mpr rfl⟩
  have hdeg_le : TopologicalSpace.coverDeg (Dynamics.finsetCoverJoin G S 𝒰) ≤
      Q.card * (C - 1) := by
    rw [← dynCoverJoin_image_eq_finsetCoverJoin e S 𝒰]
    calc TopologicalSpace.coverDeg (dynCoverJoin S_int 𝒰)
        ≤ TopologicalSpace.coverDeg (dynCoverJoin (Q.biUnion block) 𝒰) :=
          coverDeg_dynCoverJoin_subset_le (X := Z) hS_sub h𝒰o h𝒰c
      _ ≤ ∑ q ∈ Q, TopologicalSpace.coverDeg (dynCoverJoin (block q) 𝒰) :=
          coverDeg_dynCoverJoin_biUnion_le (X := Z) Q block h𝒰o h𝒰c
      _ = ∑ _q ∈ Q, (C - 1) := Finset.sum_congr rfl fun q _ ↦ by
          dsimp only [block, C]; rw [coverDeg_dynCoverJoin_translate (X := Z)]; simp
      _ = Q.card * (C - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hQ_pos : 1 ≤ Q.card := Finset.card_pos.mpr
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hSnemp.choose_spec)⟩
  have hdim_le : Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) ≤
      (Q_full.card + Q_part.card) * C := by
    rw [← coverDeg_add_one_eq_coverDim (𝒰 := Dynamics.finsetCoverJoin G S 𝒰)
      (fun _ hV ↦ Dynamics.isOpen_mem_finsetCoverJoin (G := G) h𝒰o hV)
      (Dynamics.iUnion_finsetCoverJoin_eq_univ (G := G) h𝒰c), ← hQ_card]
    calc TopologicalSpace.coverDeg (Dynamics.finsetCoverJoin G S 𝒰) + 1
        ≤ Q.card * (C - 1) + Q.card := (Nat.add_le_add_right hdeg_le 1).trans
          (Nat.add_le_add_left hQ_pos _)
      _ = Q.card * (C - 1 + 1) := by ring
      _ = Q.card * C := by rw [Nat.sub_add_cancel hC_pos]
  have hfull_real : (Q_full.card : ℝ) * (C : ℝ) ≤ M₁ * (S.card : ℝ) := by
    have h1 : (Q_full.card : ℝ) * ((L ^ k : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hQ_full_le
    have hLk_real : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr hLk_pos
    have hprod := mul_le_mul h1 hN_lt.le (by positivity) (by positivity)
    have hcancel : ((Q_full.card : ℝ) * ((L ^ k : ℕ) : ℝ)) * ((C : ℝ) / ((L ^ k : ℕ) : ℝ)) =
        (Q_full.card : ℝ) * (C : ℝ) := by field_simp [hLk_real.ne']
    dsimp [C, L] at hcancel hprod ⊢; linarith
  have hpart_real : (Q_part.card : ℝ) * (C : ℝ) < γ₁ * (S.card : ℝ) :=
    (mul_lt_mul_of_pos_right hQ_part_lt (Nat.cast_pos.mpr hC_pos)).trans_le
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hεC (Nat.cast_nonneg _))
  have hdim_real : (Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) : ℝ) ≤
      ((Q_full.card : ℝ) + (Q_part.card : ℝ)) * (C : ℝ) := by exact_mod_cast hdim_le
  dsimp [γ₁] at hpart_real; linarith

/-- **Følner-cube bridge (`k ≥ 1`)**: for any group isomorphism
`e : Multiplicative (Fin k → ℤ) ≃* G` and continuous `G`-action on a nonempty pseudometric space
`Z`, the cube-limit `meanDim k Z` equals `MulAction.meanDim G Z`. -/
theorem meanDim_eq_mulAction_meanDim (hk : 1 ≤ k) {Z : Type*} [PseudoMetricSpace Z]
    [Nonempty Z] [MulAction G Z] [ContinuousConstSMul G Z] :
    @meanDim k Z _ (addActionOfMulEquiv e Z) = MulAction.meanDim G Z := by
  refine le_antisymm (meanDim_le_mulAction_meanDim e) ?_
  by_cases htop : @meanDim k Z _ (addActionOfMulEquiv e Z) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let M : ℝ := (@meanDim k Z _ (addActionOfMulEquiv e Z)).toReal + (δ : ℝ)
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (NNReal.coe_pos.mpr hδ)
  have hlt_mean : @meanDim k Z _ (addActionOfMulEquiv e Z) < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by dsimp [M]; linarith [NNReal.coe_pos.mpr hδ])
  calc MulAction.meanDim G Z ≤ ENNReal.ofReal M :=
        ((MulAction.meanDim_lt_ofReal_iff_of_pos hM_pos).mpr
          (mulAction_hasMeanDimLT_of_meanDim_lt e hk hM_pos hlt_mean)).le
    _ = @meanDim k Z _ (addActionOfMulEquiv e Z) + (δ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_pos.mpr hδ).le,
          ENNReal.ofReal_toReal htop, ENNReal.ofReal_coe_nnreal]

end MulEquivBridge

/-- One-dimensional specialization of `meanDim_eq_mulAction_meanDim` for `Multiplicative ℤ`. -/
theorem meanDim_one_eq_mulAction_meanDim {Z : Type*} [PseudoMetricSpace Z]
    [Nonempty Z] [MulAction (Multiplicative ℤ) Z] [ContinuousConstSMul (Multiplicative ℤ) Z] :
    @meanDim 1 Z _ (addActionFinOneOfMulAction Z) = MulAction.meanDim (Multiplicative ℤ) Z :=
  meanDim_eq_mulAction_meanDim mulEquivFinOneInt le_rfl

/-- Full shift $\mathbb{Z}^k$-action on $([0, 1]^D)^{\mathbb{Z}^k}$ given by
$(n +_v x)_m = x_{m + n}$. -/
@[instance_reducible]
def fullShiftCubeAction (k D : ℕ) :
    AddAction (Fin k → ℤ) ((Fin k → ℤ) → Fin D → unitInterval) where
  vadd n x m := x (m + n)
  zero_vadd x := funext fun m ↦ by change x (m + 0) = x m; rw [add_zero]
  add_vadd p q x := funext fun m ↦ by change x (m + (p + q)) = x (m + p + q); rw [add_assoc]

/-- Coordinate evaluation of `fullShiftCubeAction k D`. -/
@[simp]
theorem fullShiftCubeAction_vadd (k D : ℕ) (n : Fin k → ℤ)
    (x : (Fin k → ℤ) → Fin D → unitInterval) (m : Fin k → ℤ) :
    @VAdd.vadd (Fin k → ℤ) ((Fin k → ℤ) → Fin D → unitInterval)
      (fullShiftCubeAction k D).toVAdd n x m = x (m + n) := rfl

/-- The full shift action `fullShiftCubeAction k D` is continuous in the product topology. -/
theorem continuousConstVAdd_fullShiftCubeAction (k D : ℕ) :
    @ContinuousConstVAdd (Fin k → ℤ) ((Fin k → ℤ) → Fin D → unitInterval) _
      (fullShiftCubeAction k D).toVAdd :=
  @ContinuousConstVAdd.mk (Fin k → ℤ) ((Fin k → ℤ) → Fin D → unitInterval) _
    (fullShiftCubeAction k D).toVAdd fun n ↦ continuous_pi fun m ↦ continuous_apply (m + n)

/-- **Exact mean dimension of the $\mathbb{Z}^k$-full shift on $([0, 1]^D)^{\mathbb{Z}^k}$**:
for every $k \ge 1$ and $D \in \mathbb{N}$, $\mathrm{mdim}(([0, 1]^D)^{\mathbb{Z}^k}, \sigma) = D$.
-/
theorem meanDim_fullShift_cube {k : ℕ} (hk : 1 ≤ k) (D : ℕ) :
    @meanDim k ((Fin k → ℤ) → Fin D → unitInterval) _ (fullShiftCubeAction k D) = D := by
  let G := Multiplicative (Fin k → ℤ); let Y := G → Fin D → unitInterval
  have : Countable G := Function.Injective.countable Multiplicative.toAdd.injective
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let _ : MulAction G Y := Dynamics.shiftMulAction G (Fin D → unitInterval)
  have hccY := Dynamics.continuousConstSMul_shiftMulAction G (Fin D → unitInterval)
  let _ : AddAction (Fin k → ℤ) ((Fin k → ℤ) → Fin D → unitInterval) := fullShiftCubeAction k D
  let _ : AddAction (Fin k → ℤ) Y := addActionOfMulEquiv (MulEquiv.refl G) Y
  let φ : ((Fin k → ℤ) → Fin D → unitInterval) ≃ₜ Y :=
    { toFun := fun x g ↦ x (-g.toAdd), invFun := fun y m ↦ y (Multiplicative.ofAdd (-m))
      left_inv := fun _ ↦ funext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ by simp
      continuous_toFun := continuous_pi fun g ↦ continuous_apply (-g.toAdd)
      continuous_invFun := continuous_pi fun m ↦ continuous_apply (Multiplicative.ofAdd (-m)) }
  have hφ : ∀ (n : Fin k → ℤ) (x : (Fin k → ℤ) → Fin D → unitInterval), φ (n +ᵥ x) = n +ᵥ φ x :=
    fun n x ↦ funext fun g ↦ by
      change x (-g.toAdd + n) = x (-((Multiplicative.ofAdd n)⁻¹ * g).toAdd)
      congr 1; rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]; abel
  rw [meanDim_congr_equivariant φ hφ, meanDim_eq_mulAction_meanDim (MulEquiv.refl G) hk]
  exact MulAction.meanDim_shift_intPow_cube (Nat.pos_of_ne_zero (by omega)) D

end MeanDimBridge

section OnePointSystem

/-- Complement commutation for additive group translation images. -/
theorem vadd_image_compl {G α : Type*} [AddGroup G] [AddAction G α] (g : G) (s : Set α) :
    (g +ᵥ ·) '' sᶜ = ((g +ᵥ ·) '' s)ᶜ := Set.ext fun x ↦ by
  simp only [Set.mem_image, Set.mem_compl_iff]
  exact ⟨fun ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩ ↦ hy (by rwa [← vadd_left_cancel g (hzx.trans hyx.symm)]),
    fun hx ↦ ⟨(-g) +ᵥ x, fun hz ↦ hx ⟨_, hz, by simp⟩, by simp⟩⟩

/-- Open neighbourhood $Z \times (\mathbb{Z} \setminus [-M, M]) \cup \{\infty\}$ of $\infty$ in
`OnePoint (Z × ℤ)`. -/
def onePointTail (Z : Type*) (M : ℕ) : Set (OnePoint (Z × ℤ)) :=
  (OnePoint.some '' (Set.univ ×ˢ (Finset.Icc (-(M : ℤ)) M : Set ℤ)))ᶜ

/-- Definitional formula for `onePointTail`. -/
theorem onePointTail_def (Z : Type*) (M : ℕ) :
    onePointTail Z M = (OnePoint.some '' (Set.univ ×ˢ (Finset.Icc (-(M : ℤ)) M : Set ℤ)))ᶜ := rfl

/-- `onePointTail Z M` is open in `OnePoint (Z × ℤ)` whenever `Z` is compact. -/
theorem isOpen_onePointTail (Z : Type*) [TopologicalSpace Z] [CompactSpace Z] (M : ℕ) :
    IsOpen (onePointTail Z M) :=
  (OnePoint.isOpen_compl_image_coe (s := Set.univ ×ˢ (Finset.Icc (-(M : ℤ)) M : Set ℤ))).mpr
    ⟨isClosed_univ.prod (Finset.finite_toSet _).isClosed,
      isCompact_univ.prod (Finset.finite_toSet _).isCompact⟩

/-- `OnePoint (Z × ℤ)` is second-countable whenever `Z` is compact and second-countable. -/
theorem secondCountable_onePoint_prod_int (Z : Type*) [TopologicalSpace Z] [CompactSpace Z]
    [SecondCountableTopology Z] : SecondCountableTopology (OnePoint (Z × ℤ)) := by
  have hZ2 : SecondCountableTopology ℤ := (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (s := Set.range fun n : ℤ ↦ ({n} : Set ℤ)) (fun _ ⟨_, h⟩ ↦ h ▸ isOpen_discrete _)
      fun n u hnu _ ↦ ⟨{n}, ⟨n, rfl⟩, Set.mem_singleton n, Set.singleton_subset_iff.mpr hnu⟩
    ).secondCountableTopology (Set.countable_range _)
  let B₀ := TopologicalSpace.countableBasis (Z × ℤ)
  have hB₀ := TopologicalSpace.isBasis_countableBasis (Z × ℤ)
  let B : Set (Set (OnePoint (Z × ℤ))) :=
    ((fun W : Set (Z × ℤ) ↦ OnePoint.some '' W) '' B₀) ∪ Set.range (onePointTail Z)
  have hB_open : ∀ t ∈ B, IsOpen t := by
    rintro t (⟨W, hW, rfl⟩ | ⟨M, rfl⟩)
    exacts [OnePoint.isOpen_image_coe.mpr (hB₀.isOpen hW), isOpen_onePointTail Z M]
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.IsTopologicalBasis.of_hasBasis_nhds fun a ↦ ⟨fun U ↦ ⟨?_,
      fun ⟨t, ⟨htB, hat⟩, htU⟩ ↦ mem_of_superset ((hB_open t htB).mem_nhds hat) htU⟩⟩
    intro hU; induction a using OnePoint.rec with
    | infty =>
      obtain ⟨K, ⟨_, hKcomp⟩, hKU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hU
      have hsnd_fin : (Prod.snd '' K).Finite := (hKcomp.image continuous_snd).finite_of_discrete
      let M : ℕ := hsnd_fin.toFinset.sup Int.natAbs
      have hK_sub : K ⊆ Set.univ ×ˢ (Finset.Icc (-(M : ℤ)) M : Set ℤ) := fun ⟨z, i⟩ hzi ↦
        ⟨Set.mem_univ z, Finset.mem_Icc.mpr <| by
          have := Finset.le_sup (f := Int.natAbs) (hsnd_fin.mem_toFinset.mpr ⟨(z, i), hzi, rfl⟩)
          omega⟩
      refine ⟨onePointTail Z M, ⟨Or.inr ⟨M, rfl⟩, ?_⟩, Subset.trans ?_ hKU⟩
      · rw [onePointTail_def]; exact Set.mem_compl OnePoint.infty_notMem_image_coe
      · rw [onePointTail_def, ← OnePoint.compl_image_coe]
        exact Set.compl_subset_compl.mpr (Set.image_mono hK_sub)
    | coe y =>
      have hyU : OnePoint.some ⁻¹' U ∈ 𝓝 y := by rwa [OnePoint.nhds_coe_eq, Filter.mem_map] at hU
      obtain ⟨W, hWB₀, hyW, hWU⟩ := hB₀.mem_nhds_iff.mp hyU
      exact ⟨OnePoint.some '' W, ⟨Or.inl ⟨W, hWB₀, rfl⟩, Set.mem_image_of_mem _ hyW⟩,
        Set.image_subset_iff.mpr hWU⟩
  exact hB_basis.secondCountableTopology
    (((TopologicalSpace.countable_countableBasis (Z × ℤ)).image _).union (Set.countable_range _))

/-- The repaired $\mathbb{Z}^2$-action on `OnePoint (Z × ℤ)` fixing $\infty$ and sending
$(m, n) +_v (z, i) = (\sigma^n z, m + i)$. -/
@[instance_reducible]
def onePointProdAction (Z : Type*) [MulAction (Multiplicative ℤ) Z] :
    AddAction (Fin 2 → ℤ) (OnePoint (Z × ℤ)) where
  vadd p x := match x with
    | OnePoint.infty => OnePoint.infty
    | Option.some (z, i) => OnePoint.some (Multiplicative.ofAdd (p 1) • z, p 0 + i)
  zero_vadd x := by induction x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      rcases p with ⟨z, i⟩; change OnePoint.some ((1 : Multiplicative ℤ) • z, 0 + i) = _; simp
  add_vadd p q x := by induction x using OnePoint.rec with
    | infty => rfl
    | coe r =>
      rcases r with ⟨z, i⟩
      change OnePoint.some (Multiplicative.ofAdd (p 1 + q 1) • z, p 0 + q 0 + i) =
        OnePoint.some (Multiplicative.ofAdd (p 1) • (Multiplicative.ofAdd (q 1) • z),
          p 0 + (q 0 + i))
      rw [ofAdd_add, mul_smul, add_assoc]

/-- Action of `onePointProdAction Z` on finite points `OnePoint.some (z, i)`. -/
@[simp]
theorem onePointProdAction_some {Z : Type*} [MulAction (Multiplicative ℤ) Z]
    (p : Fin 2 → ℤ) (z : Z) (i : ℤ) :
    @VAdd.vadd (Fin 2 → ℤ) (OnePoint (Z × ℤ)) (onePointProdAction Z).toVAdd p
        (OnePoint.some (z, i)) = OnePoint.some (Multiplicative.ofAdd (p 1) • z, p 0 + i) := rfl

/-- `onePointProdAction Z` fixes the point at infinity. -/
@[simp]
theorem onePointProdAction_infty {Z : Type*} [MulAction (Multiplicative ℤ) Z] (p : Fin 2 → ℤ) :
    @VAdd.vadd (Fin 2 → ℤ) (OnePoint (Z × ℤ)) (onePointProdAction Z).toVAdd p OnePoint.infty =
      OnePoint.infty := rfl

/-- Each translation of `onePointProdAction Z` is continuous on `OnePoint (Z × ℤ)`. -/
theorem continuousConstVAdd_onePointProdAction (Z : Type*) [TopologicalSpace Z]
    [MulAction (Multiplicative ℤ) Z] [ContinuousConstSMul (Multiplicative ℤ) Z] :
    @ContinuousConstVAdd (Fin 2 → ℤ) (OnePoint (Z × ℤ)) _ (onePointProdAction Z).toVAdd := by
  let _ : AddAction (Fin 2 → ℤ) (OnePoint (Z × ℤ)) := onePointProdAction Z
  refine @ContinuousConstVAdd.mk (Fin 2 → ℤ) (OnePoint (Z × ℤ)) _ (onePointProdAction Z).toVAdd
    fun p ↦ ?_
  let e : (Z × ℤ) ≃ₜ (Z × ℤ) :=
    { toFun := fun q ↦ (Multiplicative.ofAdd (p 1) • q.1, p 0 + q.2)
      invFun := fun q ↦ (Multiplicative.ofAdd (-p 1) • q.1, -p 0 + q.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp [← mul_smul], right_inv := fun ⟨_, _⟩ ↦ by simp [← mul_smul]
      continuous_toFun := ((continuous_const_smul _).comp continuous_fst).prodMk
        (continuous_const.add continuous_snd)
      continuous_invFun := ((continuous_const_smul _).comp continuous_fst).prodMk
        (continuous_const.add continuous_snd) }
  have heq : (fun x : OnePoint (Z × ℤ) ↦ p +ᵥ x) = Homeomorph.onePointCongr e := by
    ext x; induction x using OnePoint.rec with | infty => rfl | coe q => rcases q with ⟨_, _⟩; rfl
  rw [heq]; exact (Homeomorph.onePointCongr e).continuous

/-- Slice cover $\mathcal{V}_{M, \alpha}$ of `OnePoint (Z × ℤ)` consisting of `onePointTail Z M`
together with `A × {i}` for $A \in \alpha$ and $i \in [-M, M]$. -/
noncomputable def onePointCover {Z : Type*} (M : ℕ) (α : Finset (Set Z)) :
    Finset (Set (OnePoint (Z × ℤ))) :=
  let := Classical.decEq (Set (OnePoint (Z × ℤ)))
  insert (onePointTail Z M)
    ((α ×ˢ Finset.Icc (-(M : ℤ)) M).image fun p ↦ OnePoint.some '' (p.1 ×ˢ {p.2}))

/-- Membership characterization for `onePointCover M α`. -/
theorem mem_onePointCover_iff {Z : Type*} {M : ℕ} {α : Finset (Set Z)}
    {V : Set (OnePoint (Z × ℤ))} : V ∈ onePointCover M α ↔ V = onePointTail Z M ∨
      ∃ A ∈ α, ∃ i ∈ Finset.Icc (-(M : ℤ)) M, OnePoint.some '' (A ×ˢ {i}) = V := by
  classical
  simp only [onePointCover, Finset.mem_insert, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact or_congr_right ⟨fun ⟨A, i, ⟨hA, hi⟩, h⟩ ↦ ⟨A, hA, i, hi, h⟩,
    fun ⟨A, hA, i, hi, h⟩ ↦ ⟨A, i, ⟨hA, hi⟩, h⟩⟩

/-- Every member of `onePointCover M α` is open when `Z` is compact and `α` consists of open sets.
-/
theorem isOpen_mem_onePointCover {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (M : ℕ) {α : Finset (Set Z)} (hαo : ∀ A ∈ α, IsOpen A)
    {V : Set (OnePoint (Z × ℤ))} (hV : V ∈ onePointCover M α) : IsOpen V :=
  (mem_onePointCover_iff.mp hV).elim (fun h ↦ h ▸ isOpen_onePointTail Z M)
    fun ⟨A, hA, _, _, h⟩ ↦ h ▸ OnePoint.isOpen_image_coe.mpr ((hαo A hA).prod (isOpen_discrete _))

/-- `onePointCover M α` covers `OnePoint (Z × ℤ)` whenever `α` covers `Z`. -/
theorem biUnion_onePointCover_eq_univ {Z : Type*} (M : ℕ) {α : Finset (Set Z)}
    (hαc : (⋃ A ∈ α, A) = Set.univ) : (⋃ V ∈ onePointCover M α, V) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ by induction x using OnePoint.rec with
  | infty => exact Set.mem_iUnion₂.mpr ⟨onePointTail Z M, mem_onePointCover_iff.mpr (Or.inl rfl),
      by rw [onePointTail_def]; exact Set.mem_compl OnePoint.infty_notMem_image_coe⟩
  | coe q =>
    rcases q with ⟨z, i⟩; by_cases hi : i ∈ Finset.Icc (-(M : ℤ)) M
    · obtain ⟨A, hA, hzA⟩ := Set.mem_iUnion₂.mp (hαc ▸ Set.mem_univ z)
      exact Set.mem_iUnion₂.mpr ⟨OnePoint.some '' (A ×ˢ {i}),
        mem_onePointCover_iff.mpr (Or.inr ⟨A, hA, i, hi, rfl⟩), ⟨(z, i), ⟨hzA, rfl⟩, rfl⟩⟩
    · refine Set.mem_iUnion₂.mpr ⟨onePointTail Z M, mem_onePointCover_iff.mpr (Or.inl rfl), ?_⟩
      rw [onePointTail_def]
      rintro ⟨⟨_, i'⟩, ⟨_, hi'⟩, hEq⟩; obtain ⟨rfl, rfl⟩ := Option.some.inj hEq; exact hi hi'

/-- Every finite open cover `𝒰` of `OnePoint (Z × ℤ)` is refined by `onePointCover M α` for some
cutoff `M : ℕ` and finite open cover `α` of `Z`. -/
theorem exists_onePointCover_refines {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {𝒰 : Finset (Set (OnePoint (Z × ℤ)))} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    ∃ (M : ℕ) (α : Finset (Set Z)), (∀ A ∈ α, IsOpen A) ∧ (⋃ A ∈ α, A) = Set.univ ∧
      TopologicalSpace.Refines (onePointCover M α) 𝒰 := by
  classical
  obtain ⟨U_inf, hU_inf, hinf_mem⟩ := Set.mem_iUnion₂.mp (h𝒰c ▸ Set.mem_univ OnePoint.infty)
  have hsnd_fin : (Prod.snd '' (OnePoint.some ⁻¹' U_inf : Set (Z × ℤ))ᶜ).Finite :=
    (((OnePoint.isOpen_iff_of_mem hinf_mem).mp (h𝒰o U_inf hU_inf)).2.image
      continuous_snd).finite_of_discrete
  let M : ℕ := hsnd_fin.toFinset.sup Int.natAbs
  have htail_sub : onePointTail Z M ⊆ U_inf := fun x hx ↦ by
    induction x using OnePoint.rec with
    | infty => exact hinf_mem
    | coe q =>
      rcases q with ⟨z, i⟩; by_contra hnot
      have hi_le := Finset.le_sup (f := Int.natAbs) (hsnd_fin.mem_toFinset.mpr ⟨(z, i), hnot, rfl⟩)
      rw [onePointTail_def] at hx
      exact hx ⟨(z, i), ⟨Set.mem_univ z, Finset.mem_Icc.mpr (by omega)⟩, rfl⟩
  choose U_pt hU_pt_mem hU_pt_in using fun (z : Z) (i : ℤ) ↦
    Set.mem_iUnion₂.mp (h𝒰c ▸ Set.mem_univ (OnePoint.some (z, i)))
  let A_z : Z → Set Z := fun z ↦ ⋂ i ∈ Finset.Icc (-(M : ℤ)) M,
    {z' : Z | OnePoint.some (z', i) ∈ U_pt z i}
  have hA_open : ∀ z : Z, IsOpen (A_z z) := fun z ↦ isOpen_biInter_finset fun i _ ↦
    (h𝒰o _ (hU_pt_mem z i)).preimage
      (OnePoint.continuous_coe.comp (continuous_id.prodMk continuous_const))
  obtain ⟨F_Z, hF_cov⟩ := isCompact_univ.elim_finite_subcover A_z hA_open
    fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Set.mem_iInter₂.mpr fun i _ ↦ hU_pt_in z i⟩
  refine ⟨M, F_Z.image A_z, fun A hA ↦ ?_, Set.eq_univ_of_forall fun z ↦ ?_, fun V hV ↦ ?_⟩
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hA; exact hA_open z
  · obtain ⟨z₀, hz₀, hz_in⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ z))
    exact Set.mem_iUnion₂.mpr ⟨A_z z₀, Finset.mem_image_of_mem _ hz₀, hz_in⟩
  · rcases mem_onePointCover_iff.mp hV with rfl | ⟨A, hA, i, hi, rfl⟩
    · exact ⟨U_inf, hU_inf, htail_sub⟩
    · obtain ⟨z₀, _, rfl⟩ := Finset.mem_image.mp hA
      refine ⟨U_pt z₀ i, hU_pt_mem z₀ i, fun _ ⟨⟨z', j⟩, ⟨hz', hj⟩, hEq⟩ ↦ ?_⟩
      subst hEq; rw [Set.mem_singleton_iff] at hj; dsimp at hj; rw [hj]
      exact Set.mem_iInter₂.mp hz' i hi

/-- Clopen slice partition of `OnePoint (Z × ℤ)` into `onePointTail Z M` and the finite slices
`Z × {i}` for $i \in [-M, M]$. -/
theorem onePoint_slice_partition {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (M : ℕ) :
    let I : Finset ℤ := Finset.Icc (-(M : ℤ)) M
    let D : Option I → Set (OnePoint (Z × ℤ)) := fun d ↦ match d with
      | none => onePointTail Z M
      | some i => OnePoint.some '' (Set.univ ×ˢ ({i.1} : Set ℤ))
    (∀ d ∈ (Finset.univ : Finset (Option I)), IsOpen (D d)) ∧
      ((Finset.univ : Finset (Option I)) : Set (Option I)).PairwiseDisjoint D ∧
      (⋃ d ∈ (Finset.univ : Finset (Option I)), D d) = Set.univ := by
  intro I D; refine ⟨fun d _ ↦ ?_, fun d₁ _ d₂ _ hne ↦ ?_, Set.eq_univ_of_forall fun x ↦ ?_⟩
  · cases d <;> [exact isOpen_onePointTail Z M;
      exact OnePoint.isOpen_image_coe.mpr (isOpen_univ.prod (isOpen_discrete _))]
  · rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    have hnone : ∀ (i : I), x ∈ D none → x ∈ D (some i) → False := fun i h0 h1 ↦ by
      rcases h1 with ⟨⟨z, j⟩, ⟨_, hj⟩, rfl⟩; rw [Set.mem_singleton_iff] at hj; subst hj
      dsimp only [D] at h0; rw [onePointTail_def] at h0
      exact h0 ⟨(z, i.1), ⟨Set.mem_univ z, Finset.mem_coe.mpr i.2⟩, rfl⟩
    cases d₁ with
    | none => cases d₂ with | none => exact hne rfl | some i => exact hnone i hx₁ hx₂
    | some i₁ => cases d₂ with
      | none => exact hnone i₁ hx₂ hx₁
      | some i₂ =>
        rcases hx₁ with ⟨⟨_, j₁⟩, ⟨_, hj₁⟩, rfl⟩; rcases hx₂ with ⟨⟨_, j₂⟩, ⟨_, hj₂⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Option.some.inj hEq; rw [Set.mem_singleton_iff] at hj₁ hj₂
        exact hne (congrArg some (Subtype.ext (hj₁.symm.trans hj₂)))
  · induction x using OnePoint.rec with
    | infty =>
      refine Set.mem_iUnion₂.mpr ⟨none, Finset.mem_univ _, ?_⟩
      dsimp only [D]; rw [onePointTail_def]; exact Set.mem_compl OnePoint.infty_notMem_image_coe
    | coe q =>
      rcases q with ⟨z, i⟩; by_cases hi : i ∈ I
      · exact Set.mem_iUnion₂.mpr ⟨some ⟨i, hi⟩, Finset.mem_univ _,
          ⟨(z, i), ⟨Set.mem_univ z, rfl⟩, rfl⟩⟩
      · refine Set.mem_iUnion₂.mpr ⟨none, Finset.mem_univ _, ?_⟩; dsimp only [D]
        rw [onePointTail_def]; rintro ⟨⟨_, j⟩, ⟨_, hj⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Option.some.inj hEq; exact hi hj

end OnePointSystem

end Papers.arxiv_2108_06308

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge Field
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpecialHolonomy.G2Decomp

/-!
# Pointwise $G_2$ Convention Bridge on $\mathbb{R}^7$

Bridges Hu–Zong's standard $G_2$ $3$-form convention (`main.tex` L406):
`\varphi_0 = e^{123} + e^{145} + e^{246} + e^{347} - e^{167} + e^{257} - e^{356}`
to the canonical `PaperLib.Geometry.SpecialHolonomy` exterior-algebra carriers on
`EuclideanSpace ℝ (Fin 7)` via the orientation-reversing reflection `paperFlip7`.

## Main declarations

- Pointwise pullback and Hodge-star functoriality:
  `compCLM_add`, `compCLM_sub`, `compCLM_neg`, `compCLM_smul`, `compCLM_curryLeft`,
  `compCLM_symm_comp`, `compCLM_comp_symm`, `alternatingFormInner_compLinearIsometryEquiv`,
  `orientation_map_eq_of_volumeFormL_comp`, `volumeFormL_comp_of_orientation_map`,
  `formHodgeStar_compLinearIsometryEquiv`.
- Hu–Zong pointwise $G_2$ forms and eigenspace splittings on `EuclideanSpace ℝ (Fin 7)`:
  `paperFlip7`, `paperStdG2Form`, `paperStdG2Form_eq`, `paperStdG2DualForm`,
  `paperWedgeStarTwo`, `paperWedgeStarTwo_sq`, `paperLambdaTwo1`, `paperLambdaTwo2`,
  `paperProjTwo1`, `paperProjTwo2`, `isCompl_paperLambdaTwo1_paperLambdaTwo2`,
  `paperLambdaThree1`, `paperLambdaThree2`, `paperLambdaThree3`,
  `paperLambdaFour1`, `paperLambdaFour2`, `paperLambdaFour3`.
-/

public section

namespace Papers.arxiv_2102_05578

private def sign6Int (i : Fin 7) : ℤ := if i = 6 then -1 else 1

noncomputable section

open Module exteriorPower TauCeti SpecialHolonomy Set
open scoped RealInnerProductSpace

/-! ### Functoriality helpers for alternating forms and Hodge star -/

section PointwiseFunctoriality

private lemma wedge_zero_right {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) : α.wedge (0 : V [⋀^Fin l]→L[ℝ] ℝ) = 0 := by
  rw [← zero_smul ℝ (0 : V [⋀^Fin l]→L[ℝ] ℝ), ContinuousAlternatingMap.wedge_smul_right,
    zero_smul]

private lemma wedge_neg_left {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) (β : V [⋀^Fin l]→L[ℝ] ℝ) :
    (-α).wedge β = -(α.wedge β) := by
  rw [← neg_one_smul ℝ α, ContinuousAlternatingMap.wedge_smul_left]
  exact neg_one_smul ℝ (α.wedge β)

private lemma wedge_neg_right {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) (β : V [⋀^Fin l]→L[ℝ] ℝ) :
    α.wedge (-β) = -(α.wedge β) := by
  rw [← neg_one_smul ℝ β, ContinuousAlternatingMap.wedge_smul_right]
  exact neg_one_smul ℝ (α.wedge β)

private lemma wedge_sub_right {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) (β₁ β₂ : V [⋀^Fin l]→L[ℝ] ℝ) :
    α.wedge (β₁ - β₂) = α.wedge β₁ - α.wedge β₂ := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.wedge_add_right, wedge_neg_right, ← sub_eq_add_neg]

/-- Pullback along a continuous linear map distributes over addition of alternating forms. -/
@[simp]
theorem compCLM_add {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} (f g : W [⋀^Fin k]→L[ℝ] ℝ)
    (L : V →L[ℝ] W) :
    (f + g).compContinuousLinearMap L =
      f.compContinuousLinearMap L + g.compContinuousLinearMap L := by
  ext v; rfl

/-- Pullback along a continuous linear map preserves subtraction of alternating forms. -/
@[simp]
theorem compCLM_sub {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} (f g : W [⋀^Fin k]→L[ℝ] ℝ)
    (L : V →L[ℝ] W) :
    (f - g).compContinuousLinearMap L =
      f.compContinuousLinearMap L - g.compContinuousLinearMap L := by
  ext v; rfl

/-- Pullback along a continuous linear map commutes with negation. -/
@[simp]
theorem compCLM_neg {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} (f : W [⋀^Fin k]→L[ℝ] ℝ)
    (L : V →L[ℝ] W) :
    (-f).compContinuousLinearMap L = -(f.compContinuousLinearMap L) := by
  ext v; rfl

/-- Pullback along a continuous linear map commutes with scalar multiplication. -/
@[simp]
theorem compCLM_smul {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} (c : ℝ) (f : W [⋀^Fin k]→L[ℝ] ℝ)
    (L : V →L[ℝ] W) :
    (c • f).compContinuousLinearMap L = c • f.compContinuousLinearMap L := by
  ext v; rfl

/-- Pullback along a continuous linear map commutes with `curryLeft`. -/
theorem compCLM_curryLeft {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} (α : W [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (L : V →L[ℝ] W) (v : V) :
    (α.compContinuousLinearMap L).curryLeft v =
      (α.curryLeft (L v)).compContinuousLinearMap L := by
  ext w
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Pulling back by `e.symm` and then by `e` is the identity on alternating forms. -/
theorem compCLM_symm_comp {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {k : ℕ} (e : V ≃ₗᵢ[ℝ] W)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.compContinuousLinearMap
      (α.compContinuousLinearMap e.symm.toLinearIsometry.toContinuousLinearMap)
      e.toLinearIsometry.toContinuousLinearMap = α := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i
  exact e.symm_apply_apply (v i)

/-- Pulling back by `e` and then by `e.symm` is the identity on alternating forms. -/
theorem compCLM_comp_symm {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {k : ℕ} (e : V ≃ₗᵢ[ℝ] W)
    (α : W [⋀^Fin k]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.compContinuousLinearMap
      (α.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap)
      e.symm.toLinearIsometry.toContinuousLinearMap = α := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i
  exact e.apply_symm_apply (v i)

/-- Pulling back along a linear isometry equivalence preserves the inner product of forms. -/
theorem alternatingFormInner_compLinearIsometryEquiv {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (e : V ≃ₗᵢ[ℝ] W) {k : ℕ}
    (α β : W [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k (α.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap)
        (β.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap) =
      alternatingFormInner W k α β := by
  classical
  let _ : Fact (finrank ℝ V = finrank ℝ V) := ⟨rfl⟩
  let bV : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr rfl)
  let bW : OrthonormalBasis (Fin (finrank ℝ V)) ℝ W := bV.map e
  rw [alternatingFormInner_eq_sum bV, alternatingFormInner_eq_sum bW]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmap (γ : W [⋀^Fin k]→L[ℝ] ℝ) :
      (γ.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap)
          (bV ∘ powersetCard.ofFinEmbEquiv.symm s) =
        γ (bW ∘ powersetCard.ofFinEmbEquiv.symm s) := by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
  rw [hmap α, hmap β]

/-- A linear isometric equivalence pulling back `oW.volumeFormL` to `oV.volumeFormL` maps `oV` to
`oW`. -/
theorem orientation_map_eq_of_volumeFormL_comp {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {n : ℕ}
    [Fact (finrank ℝ V = n)] [Fact (finrank ℝ W = n)]
    (oV : _root_.Orientation ℝ V (Fin n)) (oW : _root_.Orientation ℝ W (Fin n))
    (e : V ≃ₗᵢ[ℝ] W)
    (hvol : oW.volumeFormL.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap =
      oV.volumeFormL) :
    _root_.Orientation.map (Fin n) e.toLinearEquiv oV = oW := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := congrArg (fun α : V [⋀^Fin 0]→L[ℝ] ℝ ↦ α ![]) hvol
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      _root_.Orientation.volumeFormL_apply] at h0
    have hmap0 : _root_.Orientation.map (Fin 0) e.toLinearEquiv
        (positiveOrientation : _root_.Orientation ℝ V (Fin 0)) = positiveOrientation :=
      _root_.Orientation.map_positiveOrientation_of_isEmpty (Fin 0) e.toLinearEquiv
    have hVW : (positiveOrientation : _root_.Orientation ℝ W (Fin 0)).volumeForm
        (e.toLinearIsometry.toContinuousLinearMap ∘ ![]) =
        (positiveOrientation : _root_.Orientation ℝ V (Fin 0)).volumeForm ![] := by
      rw [← hmap0, _root_.Orientation.volumeForm_map]
      congr 1; exact Subsingleton.elim _ _
    have hne : (positiveOrientation : _root_.Orientation ℝ V (Fin 0)).volumeForm ![] ≠ 0 := by
      let b0 : OrthonormalBasis (Fin 0) ℝ V :=
        (stdOrthonormalBasis ℝ V).reindex (finCongr Fact.out)
      have hv : b0.toBasis.orientation.volumeFormL b0 = 1 :=
        _root_.Orientation.volumeFormL_apply_orthonormal b0.toBasis.orientation b0 rfl
      rw [_root_.Orientation.volumeFormL_apply, Subsingleton.elim (⇑b0) ![]] at hv
      rcases b0.toBasis.orientation.eq_or_eq_neg_of_isEmpty with h | h <;> rw [h] at hv
      · linarith
      · simp only [_root_.Orientation.volumeForm_neg_orientation, neg_apply] at hv; linarith
    rcases oV.eq_or_eq_neg_of_isEmpty with rfl | rfl <;>
      rcases oW.eq_or_eq_neg_of_isEmpty with rfl | rfl
    · simp
    · exfalso
      simp only [_root_.Orientation.volumeForm_neg_orientation, neg_apply, hVW] at h0
      exact hne (by linarith)
    · exfalso
      simp only [_root_.Orientation.volumeForm_neg_orientation, neg_apply, hVW] at h0
      exact hne (by linarith)
    · simp
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let bV := ((stdOrthonormalBasis ℝ V).reindex (finCongr Fact.out)).adjustToOrientation oV
    have hbV : bV.toBasis.orientation = oV := OrthonormalBasis.orientation_adjustToOrientation _ _
    have hmap : (bV.map e).toBasis = bV.toBasis.map e.toLinearEquiv := rfl
    have hor_map : (bV.map e).toBasis.orientation =
        _root_.Orientation.map (Fin n) e.toLinearEquiv oV := by
      rw [hmap, Module.Basis.orientation_map, hbV]
    have hpos : 0 < oW.volumeForm (bV.map e).toBasis := by
      have hv1 : oV.volumeFormL bV = 1 := oV.volumeFormL_apply_orthonormal bV hbV
      have hv2 : (oW.volumeFormL.compContinuousLinearMap
          e.toLinearIsometry.toContinuousLinearMap) bV = 1 := by
        rw [hvol]; exact hv1
      have hv3 : oW.volumeForm (bV.map e).toBasis = 1 := by
        have harg : (⇑(bV.map e).toBasis : Fin n → W) =
            e.toLinearIsometry.toContinuousLinearMap ∘ ⇑bV := funext fun _ ↦ rfl
        rw [harg]
        simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          _root_.Orientation.volumeFormL_apply] using hv2
      rw [hv3]; norm_num
    rw [← hor_map]
    exact _root_.Orientation.volumeForm_apply_pos_iff.1 hpos

/-- An orientation-preserving linear isometric equivalence intertwines `Orientation.volumeFormL`. -/
theorem volumeFormL_comp_of_orientation_map {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {n : ℕ}
    [Fact (finrank ℝ V = n)] [Fact (finrank ℝ W = n)]
    (oV : _root_.Orientation ℝ V (Fin n)) (oW : _root_.Orientation ℝ W (Fin n))
    (e : V ≃ₗᵢ[ℝ] W) (hmap : _root_.Orientation.map (Fin n) e.toLinearEquiv oV = oW) :
    oW.volumeFormL.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap =
      oV.volumeFormL := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    _root_.Orientation.volumeFormL_apply]
  rw [← hmap, oV.volumeForm_map]
  have hcomp : (fun i ↦ e.symm (e.toLinearIsometry.toContinuousLinearMap (v i))) = v :=
    funext fun i ↦ e.symm_apply_apply (v i)
  exact congrArg oV.volumeForm hcomp

/-- An orientation-preserving linear isometric equivalence intertwines the pointwise Hodge star
of continuous alternating forms. -/
theorem formHodgeStar_compLinearIsometryEquiv {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {n k l : ℕ}
    [Fact (finrank ℝ V = n)] [Fact (finrank ℝ W = n)]
    (oV : _root_.Orientation ℝ V (Fin n)) (oW : _root_.Orientation ℝ W (Fin n))
    (e : V ≃ₗᵢ[ℝ] W) (hmap : _root_.Orientation.map (Fin n) e.toLinearEquiv oV = oW)
    (hV : k + l = finrank ℝ V) (hW : k + l = finrank ℝ W) (α : W [⋀^Fin k]→L[ℝ] ℝ) :
    oV.formHodgeStar hV (α.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap) =
      (oW.formHodgeStar hW α).compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk : k = 0 := by have hv : finrank ℝ V = 0 := Fact.out; omega
    have hl : l = 0 := by have hv : finrank ℝ V = 0 := Fact.out; omega
    subst hk; subst hl
    have hV0 : finrank ℝ V = 0 := Fact.out
    have hW0 : finrank ℝ W = 0 := Fact.out
    have hsubV : Subsingleton V := finrank_zero_iff.1 hV0
    have hsubW : Subsingleton W := finrank_zero_iff.1 hW0
    ext v
    obtain ⟨c, rfl⟩ : ∃ c : ℝ, α = ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) c :=
      ⟨α ![], by ext w; simp [Subsingleton.elim w ![]]⟩
    have hcomp_c : (ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) c).compContinuousLinearMap
        e.toLinearIsometry.toContinuousLinearMap =
        ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c := by
      ext w; rfl
    rw [hcomp_c]
    have h0V := congrArg (fun η : V [⋀^Fin 0]→L[ℝ] ℝ ↦ η v)
      (oV.formHodgeStar_constOfIsEmpty hV c)
    have h0W := congrArg (fun η : W [⋀^Fin 0]→L[ℝ] ℝ ↦
      η (e.toLinearIsometry.toContinuousLinearMap ∘ v))
      (oW.formHodgeStar_constOfIsEmpty hW c)
    rw [h0V, ContinuousAlternatingMap.compContinuousLinearMap_apply, h0W]
    have hv0 := congrArg (fun η : V [⋀^Fin 0]→L[ℝ] ℝ ↦ η v)
      (volumeFormL_comp_of_orientation_map oV oW e hmap)
    simpa [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using congrArg (c * ·) hv0.symm
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    set β : V [⋀^Fin l]→L[ℝ] ℝ := oV.formHodgeStar hV
      (α.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap)
    set β' : V [⋀^Fin l]→L[ℝ] ℝ :=
      (oW.formHodgeStar hW α).compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap
    have hlk : l + k = finrank ℝ V := by omega
    let bV := ((stdOrthonormalBasis ℝ V).reindex (finCongr Fact.out)).adjustToOrientation oV
    have hbV : bV.toBasis.orientation = oV := OrthonormalBasis.orientation_adjustToOrientation _ _
    let eCLM : V →L[ℝ] W := e.toLinearIsometry.toContinuousLinearMap
    have hw (θ : V [⋀^Fin k]→L[ℝ] ℝ) :
        (θ.wedge β) (bV ∘ finCongr (hV.trans Fact.out)) =
          (θ.wedge β') (bV ∘ finCongr (hV.trans Fact.out)) := by
      let θ' : W [⋀^Fin k]→L[ℝ] ℝ :=
        θ.compContinuousLinearMap e.symm.toLinearIsometry.toContinuousLinearMap
      have hθ : θ'.compContinuousLinearMap eCLM = θ := compCLM_symm_comp e θ
      have h1 := oV.wedge_formHodgeStar_apply hV θ (α.compContinuousLinearMap eCLM)
        (bV ∘ finCongr (hV.trans Fact.out))
      have h2 : (θ.wedge β') (bV ∘ finCongr (hV.trans Fact.out)) =
          (θ'.wedge (oW.formHodgeStar hW α))
            (eCLM ∘ (bV ∘ finCongr (hV.trans Fact.out))) := by
        conv_lhs => rw [← hθ]
        rw [show β' = (oW.formHodgeStar hW α).compContinuousLinearMap eCLM from rfl,
          ContinuousAlternatingMap.wedge_compContinuousLinearMap]
        rfl
      rw [h2, oW.wedge_formHodgeStar_apply hW θ' α]
      have hin : alternatingFormInner V k θ (α.compContinuousLinearMap eCLM) =
          alternatingFormInner W k θ' α := by
        rw [← hθ]; exact alternatingFormInner_compLinearIsometryEquiv e θ' α
      have hvol : oW.volumeForm ((eCLM ∘ (bV ∘ finCongr (hV.trans Fact.out))) ∘
          finCongr (hW.trans Fact.out).symm) =
          oV.volumeForm ((bV ∘ finCongr (hV.trans Fact.out)) ∘
            finCongr (hV.trans Fact.out).symm) := by
        have hv := congrArg (fun η : V [⋀^Fin n]→L[ℝ] ℝ ↦ η bV)
          (volumeFormL_comp_of_orientation_map oV oW e hmap)
        simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          _root_.Orientation.volumeFormL_apply, Function.comp_def, finCongr_apply,
          Fin.cast_cast, Fin.cast_eq_self] using hv
      rw [h1, hin, hvol]
    set δ : V [⋀^Fin l]→L[ℝ] ℝ := β - β'
    set θ : V [⋀^Fin k]→L[ℝ] ℝ := oV.formHodgeStar hlk δ
    have hθ0 : (θ.wedge δ) (bV ∘ finCongr (hV.trans Fact.out)) = 0 := by
      have hsub : θ.wedge δ = θ.wedge β - θ.wedge β' := wedge_sub_right θ β β'
      rw [hsub, ContinuousAlternatingMap.sub_apply, hw θ, sub_self]
    have hcomm : (θ.wedge δ) (bV ∘ finCongr (hV.trans Fact.out)) =
        (-1 : ℝ) ^ (k * l) * (δ.wedge θ) (bV ∘ finCongr (hlk.trans Fact.out)) := by
      have hc := θ.wedge_comm δ (bV ∘ finCongr (hV.trans Fact.out))
      simpa [smul_eq_mul, Function.comp_def] using hc
    have hwedge : (δ.wedge θ) (bV ∘ finCongr (hlk.trans Fact.out)) =
        alternatingFormInner V l δ δ := by
      rw [oV.wedge_formHodgeStar_apply hlk δ δ]
      have hvol1 : oV.volumeForm ((bV ∘ finCongr (hlk.trans Fact.out)) ∘
          finCongr (hlk.trans Fact.out).symm) = 1 := by
        have hv := oV.volumeFormL_apply_orthonormal bV hbV
        simpa [_root_.Orientation.volumeFormL_apply, Function.comp_def, finCongr_apply,
          Fin.cast_cast, Fin.cast_eq_self] using hv
      rw [hvol1, mul_one]
    rw [hcomm, hwedge] at hθ0
    have hpow : (-1 : ℝ) ^ (k * l) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hnorm0 : alternatingFormInner V l δ δ = 0 := (mul_eq_zero.1 hθ0).resolve_left hpow
    exact sub_eq_zero.1 (alternatingFormInner_self_eq_zero.1 hnorm0)

end PointwiseFunctoriality

/-! ### Pointwise Hu–Zong $\varphi_0$ bridge on `V₇ := EuclideanSpace ℝ (Fin 7)` -/

section PointwisePaperG2

local notation "V₇" => EuclideanSpace ℝ (Fin 7)
local notation "Ω[" k "]" => (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ

local notation "⋆₂₅" => stdOrientation7.formHodgeStar (by simp : 2 + 5 = finrank ℝ V₇)
local notation "⋆₅₂" => stdOrientation7.formHodgeStar (by simp : 5 + 2 = finrank ℝ V₇)
local notation "⋆₃₄" => stdOrientation7.formHodgeStar (by simp : 3 + 4 = finrank ℝ V₇)
local notation "⋆₄₃" => stdOrientation7.formHodgeStar (by simp : 4 + 3 = finrank ℝ V₇)

private lemma eq_of_apply_stdBasis7 {k : ℕ} {α β : Ω[k]}
    (h : ∀ f : Fin k → Fin 7, StrictMono f → α (stdBasis7 ∘ f) = β (stdBasis7 ∘ f)) : α = β := by
  apply (alternatingFormEquiv V₇ k).symm.injective
  refine InnerProductSpace.ext_inner_right_basis (stdBasis7.toBasis.exteriorPower k) fun s ↦ ?_
  have hs : stdBasis7.toBasis.exteriorPower k s =
      ιMulti ℝ k (stdBasis7 ∘ powersetCard.ofFinEmbEquiv.symm s) := by
    rw [basis_apply, ιMulti_family, OrthonormalBasis.coe_toBasis]
  rw [hs, inner_alternatingFormEquiv_symm_ιMulti, inner_alternatingFormEquiv_symm_ιMulti]
  exact h _ (powersetCard.ofFinEmbEquiv.symm s).strictMono

/-- Reflection of coordinate `6` (`x_7 ↦ -x_7` in 1-based coordinates) bridging
`SpecialHolonomy.stdG2Form` and Hu–Zong's standard $3$-form `\varphi_0` (`main.tex` L406). -/
def paperFlip7 : V₇ ≃ₗᵢ[ℝ] V₇ where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 6 then -v i else v i
  invFun v := WithLp.toLp 2 fun i ↦ if i = 6 then -v i else v i
  left_inv v := by
    ext i; dsimp; split_ifs <;> simp
  right_inv v := by
    ext i; dsimp; split_ifs <;> simp
  map_add' u v := by
    ext i; dsimp; split_ifs <;> simp; ring
  map_smul' c v := by
    ext i; dsimp; split_ifs <;> simp
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp; split_ifs <;> simp

@[simp]
theorem paperFlip7_apply (v : V₇) (i : Fin 7) :
    paperFlip7 v i = if i = 6 then -v i else v i := by
  rw [paperFlip7.eq_def]; rfl

@[simp]
theorem paperFlip7_symm : paperFlip7.symm = paperFlip7 := by
  ext v i; rfl

@[simp]
theorem paperFlip7_comp_self (v : V₇) : paperFlip7 (paperFlip7 v) = v := by
  ext i; simp only [paperFlip7_apply]; split_ifs <;> simp

local notation "flipL" => paperFlip7.toLinearIsometry.toContinuousLinearMap

@[simp]
private lemma flipL_comp_self :
    ContinuousLinearMap.comp flipL flipL = ContinuousLinearMap.id ℝ V₇ := by
  ext v i; simp

@[simp]
private lemma compCLM_id {k : ℕ} (α : Ω[k]) :
    α.compContinuousLinearMap (ContinuousLinearMap.id ℝ V₇) = α := by
  ext v; rfl

private lemma compCLM_flip_flip {k : ℕ} (α : Ω[k]) :
    (α.compContinuousLinearMap flipL).compContinuousLinearMap flipL = α := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i
  exact paperFlip7_comp_self (v i)

@[simp]
theorem paperFlip7_stdBasis7 (i : Fin 7) :
    paperFlip7 (stdBasis7 i) = if i = 6 then -stdBasis7 i else stdBasis7 i := by
  ext j
  rw [paperFlip7_apply]
  simp only [stdBasis7_def, EuclideanSpace.basisFun_apply]
  by_cases hi : i = 6 <;> by_cases hj : j = 6 <;> simp [hi, hj]

private lemma paperFlip7_stdBasis7_smul (i : Fin 7) :
    paperFlip7 (stdBasis7 i) = (if i = 6 then (-1 : ℝ) else 1) • stdBasis7 i := by
  rw [paperFlip7_stdBasis7]
  split_ifs <;> simp

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) : f = id := by
  cases n with
  | zero =>
    funext i; exact Fin.elim0 i
  | succ m =>
    have hge : ∀ i : Fin (m + 1), i.val ≤ (f i).val := by
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : (f k.castSucc).val < (f k.succ).val := hf k.castSucc_lt_succ
        rw [Fin.val_castSucc] at ih
        change k.val + 1 ≤ (f k.succ).val
        omega
    have hmono : ∀ (d : ℕ) (i : Fin (m + 1)) (h : i.val + d < m + 1),
        (f i).val + d ≤ (f ⟨i.val + d, h⟩).val := by
      intro d
      induction d with
      | zero => intro i _; simp
      | succ d ihd =>
        intro i hd
        have hd' : i.val + d < m + 1 := by omega
        have hlt : (f ⟨i.val + d, hd'⟩).val < (f ⟨i.val + d + 1, hd⟩).val :=
          hf (by simp [Fin.lt_def])
        have hprev := ihd i hd'
        change (f i).val + (d + 1) ≤ (f ⟨i.val + d + 1, hd⟩).val
        omega
    funext i
    have hd : i.val + (m - i.val) < m + 1 := by omega
    have hm := hmono (m - i.val) i hd
    have hle : (f ⟨i.val + (m - i.val), hd⟩).val ≤ m := Nat.lt_succ_iff.1 (f _).isLt
    have hgi := hge i
    ext; simp only [id_eq]; omega

private lemma stdVol7_comp_paperFlip7 :
    stdVol7.compContinuousLinearMap flipL = -stdVol7 := by
  refine eq_of_apply_stdBasis7 fun f hf ↦ ?_
  have hfid : f = id := strictMono_fin_eq_id hf
  subst hfid
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.neg_apply]
  have hfun : (fun i : Fin 7 ↦ flipL (stdBasis7 i)) =
      Function.update stdBasis7 6 ((-1 : ℝ) • stdBasis7 6) := by
    funext i
    change paperFlip7 (stdBasis7 i) = _
    rw [paperFlip7_stdBasis7]
    by_cases hi : i = 6
    · subst hi; simp
    · simp [hi]
  change stdVol7 (fun i ↦ flipL (stdBasis7 i)) = -stdVol7 stdBasis7
  rw [hfun]
  have hup := stdVol7.map_update_smul stdBasis7 6 (-1 : ℝ) (stdBasis7 6)
  have hus : Function.update stdBasis7 6 (stdBasis7 6) = stdBasis7 :=
    Function.update_eq_self 6 stdBasis7
  rw [hus] at hup
  simpa [smul_eq_mul] using hup

private lemma orientation_map_paperFlip7 :
    _root_.Orientation.map (Fin 7) paperFlip7.toLinearEquiv (-stdOrientation7) =
      stdOrientation7 := by
  refine orientation_map_eq_of_volumeFormL_comp (-stdOrientation7) stdOrientation7 paperFlip7 ?_
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    _root_.Orientation.volumeFormL_apply, _root_.Orientation.volumeForm_neg_orientation,
    neg_apply]
  have hv := congrArg (fun α : Ω[7] ↦ α v) stdVol7_comp_paperFlip7
  simpa [stdVol7_def, _root_.Orientation.volumeFormL_apply] using hv

/-- Hu–Zong's standard $G_2$ $3$-form `\varphi_0` on `EuclideanSpace ℝ (Fin 7)`, defined as the
pullback of `SpecialHolonomy.stdG2Form` under the orientation-reversing reflection `paperFlip7`. -/
def paperStdG2Form : Ω[3] :=
  stdG2Form.compContinuousLinearMap flipL

theorem paperStdG2Form_def :
    paperStdG2Form = stdG2Form.compContinuousLinearMap flipL :=
  paperStdG2Form.eq_def

private lemma paperStdG2Form_apply_basis (i j k : Fin 7) :
    paperStdG2Form ![stdBasis7 i, stdBasis7 j, stdBasis7 k] =
      ((sign6Int i * sign6Int j * sign6Int k * g2TripleSign i j k : ℤ) : ℝ) := by
  rw [paperStdG2Form_def, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  let s : Fin 7 → ℝ := fun x ↦ if x = 6 then -1 else 1
  have hcomp : flipL ∘ ![stdBasis7 i, stdBasis7 j, stdBasis7 k] =
      ![s i • stdBasis7 i, s j • stdBasis7 j, s k • stdBasis7 k] := by
    funext r; fin_cases r <;> exact paperFlip7_stdBasis7_smul _
  rw [hcomp]
  have hp0 : Function.update ![stdBasis7 i, s j • stdBasis7 j, s k • stdBasis7 k] 0
      (s i • stdBasis7 i) = ![s i • stdBasis7 i, s j • stdBasis7 j, s k • stdBasis7 k] := by
    funext r; fin_cases r <;> rfl
  have hp1 : Function.update ![stdBasis7 i, stdBasis7 j, s k • stdBasis7 k] 1
      (s j • stdBasis7 j) = ![stdBasis7 i, s j • stdBasis7 j, s k • stdBasis7 k] := by
    funext r; fin_cases r <;> rfl
  have hp2 : Function.update ![stdBasis7 i, stdBasis7 j, stdBasis7 k] 2
      (s k • stdBasis7 k) = ![stdBasis7 i, stdBasis7 j, s k • stdBasis7 k] := by
    funext r; fin_cases r <;> rfl
  have h1 := stdG2Form.map_update_smul ![stdBasis7 i, s j • stdBasis7 j, s k • stdBasis7 k] 0
    (s i) (stdBasis7 i)
  have h2 := stdG2Form.map_update_smul ![stdBasis7 i, stdBasis7 j, s k • stdBasis7 k] 1
    (s j) (stdBasis7 j)
  have h3 := stdG2Form.map_update_smul ![stdBasis7 i, stdBasis7 j, stdBasis7 k] 2
    (s k) (stdBasis7 k)
  have h1' : stdG2Form ![stdBasis7 i, s j • stdBasis7 j, s k • stdBasis7 k] =
      s j * stdG2Form ![stdBasis7 i, stdBasis7 j, s k • stdBasis7 k] := by
    have hp1' : Function.update ![stdBasis7 i, stdBasis7 j, s k • stdBasis7 k] 1 (stdBasis7 j) =
        ![stdBasis7 i, stdBasis7 j, s k • stdBasis7 k] := by funext r; fin_cases r <;> rfl
    rw [hp1, hp1', smul_eq_mul] at h2; exact h2
  have h2' : stdG2Form ![stdBasis7 i, stdBasis7 j, s k • stdBasis7 k] =
      s k * stdG2Form ![stdBasis7 i, stdBasis7 j, stdBasis7 k] := by
    have hp2' : Function.update ![stdBasis7 i, stdBasis7 j, stdBasis7 k] 2 (stdBasis7 k) =
        ![stdBasis7 i, stdBasis7 j, stdBasis7 k] := by funext r; fin_cases r <;> rfl
    rw [hp2, hp2', smul_eq_mul] at h3; exact h3
  have h0' : stdG2Form ![s i • stdBasis7 i, s j • stdBasis7 j, s k • stdBasis7 k] =
      s i * stdG2Form ![stdBasis7 i, s j • stdBasis7 j, s k • stdBasis7 k] := by
    have hp0' : Function.update ![stdBasis7 i, s j • stdBasis7 j, s k • stdBasis7 k] 0
        (stdBasis7 i) = ![stdBasis7 i, s j • stdBasis7 j, s k • stdBasis7 k] := by
      funext r; fin_cases r <;> rfl
    rw [hp0, hp0', smul_eq_mul] at h1; exact h1
  rw [h0', h1', h2', stdG2Form_apply_basis]
  have hs6 (x : Fin 7) : s x = (sign6Int x : ℝ) := by
    dsimp [s]; unfold sign6Int; split_ifs <;> norm_num
  rw [hs6 i, hs6 j, hs6 k]
  push_cast; ring

/-- Explicit coordinate formula matching `main.tex` L406 (`\eqref{opi}`):
`\varphi_0 = e^{123} + e^{145} + e^{246} + e^{347} - e^{167} + e^{257} - e^{356}` (0-indexed). -/
theorem paperStdG2Form_eq :
    paperStdG2Form =
      stdBasisForm ![0, 1, 2] + stdBasisForm ![0, 3, 4] + stdBasisForm ![1, 3, 5] +
      stdBasisForm ![2, 3, 6] - stdBasisForm ![0, 5, 6] + stdBasisForm ![1, 4, 6] -
      stdBasisForm ![2, 4, 5] := by
  refine eq_of_apply_stdBasis7 fun f _ ↦ ?_
  have hf : stdBasis7 ∘ f = ![stdBasis7 (f 0), stdBasis7 (f 1), stdBasis7 (f 2)] := by
    funext r; fin_cases r <;> rfl
  rw [hf, paperStdG2Form_apply_basis]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    stdBasisForm_apply_three]
  norm_cast
  have hdec : ∀ a b c : Fin 7,
      sign6Int a * sign6Int b * sign6Int c * g2TripleSign a b c =
        det3Int 0 1 2 a b c + det3Int 0 3 4 a b c + det3Int 1 3 5 a b c +
        det3Int 2 3 6 a b c - det3Int 0 5 6 a b c + det3Int 1 4 6 a b c -
        det3Int 2 4 5 a b c := by
    intro a b c; revert b c; fin_cases a <;> decide
  exact hdec (f 0) (f 1) (f 2)

/-- The Hodge dual $4$-form `⋆\varphi_0` for Hu–Zong's `paperStdG2Form` under `stdOrientation7`. -/
def paperStdG2DualForm : Ω[4] := ⋆₃₄ paperStdG2Form

theorem paperStdG2DualForm_def : paperStdG2DualForm = ⋆₃₄ paperStdG2Form :=
  paperStdG2DualForm.eq_def

/-- `paperStdG2DualForm` equals the negated pullback of `stdG2DualForm` under `paperFlip7`. -/
theorem paperStdG2DualForm_eq_neg_comp_flip :
    paperStdG2DualForm = -stdG2DualForm.compContinuousLinearMap flipL := by
  rw [paperStdG2DualForm_def, paperStdG2Form_def]
  have hmap := formHodgeStar_compLinearIsometryEquiv (-stdOrientation7) stdOrientation7 paperFlip7
    orientation_map_paperFlip7 (by simp : 3 + 4 = finrank ℝ V₇) (by simp : 3 + 4 = finrank ℝ V₇)
    stdG2Form
  rw [_root_.Orientation.formHodgeStar_neg_orientation] at hmap
  have hneg := congrArg Neg.neg hmap
  rw [neg_neg, ← stdG2DualForm_def] at hneg
  exact hneg

@[simp]
theorem formHodgeStar_paperStdG2DualForm : ⋆₄₃ paperStdG2DualForm = paperStdG2Form := by
  rw [paperStdG2DualForm_def]
  exact formHodgeStar_invol (by simp) (by simp) paperStdG2Form

@[simp]
theorem paperStdG2Form_wedge_paperStdG2DualForm :
    paperStdG2Form.wedge paperStdG2DualForm = (7 : ℝ) • stdVol7 := by
  rw [paperStdG2Form_def, paperStdG2DualForm_eq_neg_comp_flip, wedge_neg_right,
    ContinuousAlternatingMap.wedge_compContinuousLinearMap, stdG2Form_wedge_stdG2DualForm,
    compCLM_smul, stdVol7_comp_paperFlip7, smul_neg, neg_neg]

@[simp]
theorem paperStdG2Form_wedge_self : paperStdG2Form.wedge paperStdG2Form = 0 := by
  rw [paperStdG2Form_def, ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    stdG2Form_wedge_stdG2Form]
  ext v; rfl

@[simp]
theorem alternatingFormInner_paperStdG2Form_self :
    alternatingFormInner V₇ 3 paperStdG2Form paperStdG2Form = 7 := by
  rw [paperStdG2Form_def, alternatingFormInner_compLinearIsometryEquiv]
  exact alternatingFormInner_stdG2Form_self

/-- Metric recovery identity for Hu–Zong's `paperStdG2Form` against `stdVol7`
(note the sign `(-inner ℝ X Y) • stdVol7` because `paperFlip7` reverses orientation). -/
theorem paperStdG2Form_metric_recovery (X Y : V₇) :
    (1 / 6 : ℝ) • ((paperStdG2Form.curryLeft X).wedge
        (paperStdG2Form.curryLeft Y)).wedge paperStdG2Form =
      (-inner ℝ X Y) • stdVol7 := by
  rw [paperStdG2Form_def, compCLM_curryLeft, compCLM_curryLeft,
    ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    ContinuousAlternatingMap.wedge_compContinuousLinearMap, ← compCLM_smul,
    stdG2Form_metric_recovery, compCLM_smul, stdVol7_comp_paperFlip7]
  have hin : inner ℝ (flipL X) (flipL Y) = inner ℝ X Y := paperFlip7.inner_map_map X Y
  rw [hin, smul_neg, ← neg_smul]

/-- The $G_2$ operator `T(β) = ⋆(φ₀ ∧ β)` on $2$-forms over `EuclideanSpace ℝ (Fin 7)`
for Hu–Zong's `paperStdG2Form`. -/
def paperWedgeStarTwo : Ω[2] →ₗ[ℝ] Ω[2] where
  toFun β := ⋆₅₂ (paperStdG2Form.wedge β)
  map_add' α β := by rw [ContinuousAlternatingMap.wedge_add_right, map_add]
  map_smul' c β := by rw [ContinuousAlternatingMap.wedge_smul_right, map_smul, RingHom.id_apply]

@[simp]
theorem paperWedgeStarTwo_apply (β : Ω[2]) :
    paperWedgeStarTwo β = ⋆₅₂ (paperStdG2Form.wedge β) := by
  dsimp only [paperWedgeStarTwo]; rfl

private lemma wedge_comm_three_two (α : Ω[3]) (β : Ω[2]) : α.wedge β = β.wedge α := by
  ext v; have h := α.wedge_comm β v
  simp only [show (-1 : ℝ) ^ (3 * 2) = 1 by norm_num, one_smul] at h
  exact h

/-- Conjugation relating `paperWedgeStarTwo` to `SpecialHolonomy.g2WedgeStarTwo`
via `paperFlip7`. -/
theorem paperWedgeStarTwo_conj (β : Ω[2]) :
    paperWedgeStarTwo β =
      -(g2WedgeStarTwo (β.compContinuousLinearMap flipL)).compContinuousLinearMap flipL := by
  rw [paperWedgeStarTwo_apply, wedge_comm_three_two, paperStdG2Form_def]
  have hβ : β = (β.compContinuousLinearMap flipL).compContinuousLinearMap flipL :=
    (compCLM_flip_flip β).symm
  conv_lhs =>
    arg 2; arg 1; rw [hβ]
  rw [ContinuousAlternatingMap.wedge_compContinuousLinearMap]
  have hmap := formHodgeStar_compLinearIsometryEquiv (-stdOrientation7) stdOrientation7 paperFlip7
    orientation_map_paperFlip7 (by simp : 5 + 2 = finrank ℝ V₇) (by simp : 5 + 2 = finrank ℝ V₇)
    ((β.compContinuousLinearMap flipL).wedge stdG2Form)
  rw [_root_.Orientation.formHodgeStar_neg_orientation] at hmap
  have hneg := congrArg Neg.neg hmap
  rw [neg_neg] at hneg
  simpa [g2WedgeStarTwo_apply] using hneg

/-- Minimal polynomial identity for `paperWedgeStarTwo`: `T(T(β)) = -T(β) + 2 • β`. -/
theorem paperWedgeStarTwo_sq (β : Ω[2]) :
    paperWedgeStarTwo (paperWedgeStarTwo β) = -paperWedgeStarTwo β + (2 : ℝ) • β := by
  rw [paperWedgeStarTwo_conj, paperWedgeStarTwo_conj]
  simp only [compCLM_neg, compCLM_flip_flip, map_neg, neg_neg, g2WedgeStarTwo_sq, compCLM_add,
    compCLM_smul]

/-- Pointwise $7$-dimensional eigenspace `Λ²_{(1)}` (`T(β) = -2 β`). -/
def paperLambdaTwo1 : Submodule ℝ Ω[2] := Module.End.eigenspace paperWedgeStarTwo (-2)

/-- Pointwise $14$-dimensional eigenspace `Λ²_{(2)}` (`T(β) = β`). -/
def paperLambdaTwo2 : Submodule ℝ Ω[2] := Module.End.eigenspace paperWedgeStarTwo 1

@[simp]
theorem mem_paperLambdaTwo1_iff {β : Ω[2]} :
    β ∈ paperLambdaTwo1 ↔ paperWedgeStarTwo β = (-2 : ℝ) • β :=
  Module.End.mem_eigenspace_iff

@[simp]
theorem mem_paperLambdaTwo2_iff {β : Ω[2]} :
    β ∈ paperLambdaTwo2 ↔ paperWedgeStarTwo β = β := by
  rw [paperLambdaTwo2, Module.End.mem_eigenspace_iff, one_smul]

theorem mem_paperLambdaTwo1_iff_comp_flip {β : Ω[2]} :
    β ∈ paperLambdaTwo1 ↔ β.compContinuousLinearMap flipL ∈ g2LambdaTwo7 := by
  rw [mem_paperLambdaTwo1_iff, mem_g2LambdaTwo7_iff, paperWedgeStarTwo_conj]
  constructor
  · intro h
    have h' := congrArg (fun α : Ω[2] ↦ -(α.compContinuousLinearMap flipL)) h
    simpa [compCLM_flip_flip, neg_smul, neg_neg] using h'
  · intro h
    have h' := congrArg (fun α : Ω[2] ↦ -(α.compContinuousLinearMap flipL)) h
    simpa [compCLM_flip_flip, ← neg_smul] using h'

theorem mem_paperLambdaTwo2_iff_comp_flip {β : Ω[2]} :
    β ∈ paperLambdaTwo2 ↔ β.compContinuousLinearMap flipL ∈ g2LambdaTwo14 := by
  rw [mem_paperLambdaTwo2_iff, mem_g2LambdaTwo14_iff, paperWedgeStarTwo_conj]
  constructor
  · intro h
    have h' := congrArg (fun α : Ω[2] ↦ -(α.compContinuousLinearMap flipL)) h
    simpa [compCLM_flip_flip] using h'
  · intro h
    have h' := congrArg (fun α : Ω[2] ↦ -(α.compContinuousLinearMap flipL)) h
    simpa [compCLM_flip_flip] using h'

theorem mem_paperLambdaTwo2_iff_wedge_dual {β : Ω[2]} :
    β ∈ paperLambdaTwo2 ↔ β.wedge paperStdG2DualForm = 0 := by
  rw [mem_paperLambdaTwo2_iff_comp_flip, ← isG2InstantonForm_iff_mem_g2LambdaTwo14,
    isG2InstantonForm_def, paperStdG2DualForm_eq_neg_comp_flip, wedge_neg_right, neg_eq_zero]
  constructor
  · intro h
    have h' : ((β.compContinuousLinearMap flipL).wedge stdG2DualForm).compContinuousLinearMap
        flipL = 0 := by
      rw [h]; ext v; rfl
    rwa [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, compCLM_flip_flip] at h'
  · intro h
    have h' : (β.wedge (stdG2DualForm.compContinuousLinearMap flipL)).compContinuousLinearMap
        flipL = 0 := by
      rw [h]; ext v; rfl
    rwa [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, compCLM_flip_flip] at h'

/-- Orthogonal projector onto `paperLambdaTwo1`: `β ↦ (1/3) • (β - T β)`. -/
def paperProjTwo1 : Ω[2] →ₗ[ℝ] Ω[2] := (1 / 3 : ℝ) • (LinearMap.id - paperWedgeStarTwo)

/-- Orthogonal projector onto `paperLambdaTwo2`: `β ↦ (1/3) • (2 • β + T β)`. -/
def paperProjTwo2 : Ω[2] →ₗ[ℝ] Ω[2] := (1 / 3 : ℝ) • ((2 : ℝ) • LinearMap.id + paperWedgeStarTwo)

theorem paperProjTwo1_apply (β : Ω[2]) :
    paperProjTwo1 β = (1 / 3 : ℝ) • (β - paperWedgeStarTwo β) := by
  rw [paperProjTwo1.eq_def]; rfl

theorem paperProjTwo2_apply (β : Ω[2]) :
    paperProjTwo2 β = (1 / 3 : ℝ) • ((2 : ℝ) • β + paperWedgeStarTwo β) := by
  rw [paperProjTwo2.eq_def]; rfl

theorem paperProjTwo1_add_paperProjTwo2 (β : Ω[2]) :
    paperProjTwo1 β + paperProjTwo2 β = β := by
  rw [paperProjTwo1_apply, paperProjTwo2_apply]; module

theorem paperProjTwo1_mem (β : Ω[2]) : paperProjTwo1 β ∈ paperLambdaTwo1 := by
  rw [mem_paperLambdaTwo1_iff, paperProjTwo1_apply, map_smul, map_sub, paperWedgeStarTwo_sq]
  module

theorem paperProjTwo2_mem (β : Ω[2]) : paperProjTwo2 β ∈ paperLambdaTwo2 := by
  rw [mem_paperLambdaTwo2_iff, paperProjTwo2_apply, map_smul, map_add, map_smul,
    paperWedgeStarTwo_sq]
  module

theorem isCompl_paperLambdaTwo1_paperLambdaTwo2 :
    IsCompl paperLambdaTwo1 paperLambdaTwo2 := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]; intro β ⟨h1, h2⟩
    have e1 := mem_paperLambdaTwo1_iff.1 h1
    have e2 := mem_paperLambdaTwo2_iff.1 h2
    ext v; have hv := congrArg (fun α : Ω[2] ↦ α v) (e1.symm.trans e2)
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hv
    change β v = 0; linarith
  · rw [codisjoint_iff, eq_top_iff]; intro β _
    rw [← paperProjTwo1_add_paperProjTwo2 β]
    exact Submodule.add_mem_sup (paperProjTwo1_mem β) (paperProjTwo2_mem β)

/-- Pointwise $1$-dimensional $3$-form space `Λ³_{(1)}` spanned by `paperStdG2Form`. -/
def paperLambdaThree1 : Submodule ℝ Ω[3] := Submodule.span ℝ {paperStdG2Form}

/-- Linear map `X ↦ X ⌟ ⋆φ₀` on `V₇`. -/
def paperCurriedDual (X : V₇) : Ω[3] := paperStdG2DualForm.curryLeft X

theorem paperCurriedDual_apply (X : V₇) :
    paperCurriedDual X = paperStdG2DualForm.curryLeft X :=
  paperCurriedDual.eq_def X

private def paperCurriedDualLM : V₇ →ₗ[ℝ] Ω[3] where
  toFun := paperCurriedDual
  map_add' X Y := by
    ext v
    change paperStdG2DualForm (Matrix.vecCons (X + Y) v) =
      paperStdG2DualForm (Matrix.vecCons X v) + paperStdG2DualForm (Matrix.vecCons Y v)
    exact paperStdG2DualForm.toAlternatingMap.map_vecCons_add v X Y
  map_smul' c X := by
    ext v
    change paperStdG2DualForm (Matrix.vecCons (c • X) v) =
      c * paperStdG2DualForm (Matrix.vecCons X v)
    exact paperStdG2DualForm.toAlternatingMap.map_vecCons_smul v c X

/-- Pointwise $7$-dimensional $3$-form space `Λ³_{(2)} = {X ⌟ ⋆φ₀ | X ∈ V₇}`. -/
def paperLambdaThree2 : Submodule ℝ Ω[3] := LinearMap.range paperCurriedDualLM

/-- Pointwise $27$-dimensional $3$-form space `Λ³_{(3)} = {γ | φ₀ ∧ γ = 0 ∧ ⋆φ₀ ∧ γ = 0}`. -/
def paperLambdaThree3 : Submodule ℝ Ω[3] where
  carrier := {γ | paperStdG2Form.wedge γ = 0 ∧ paperStdG2DualForm.wedge γ = 0}
  zero_mem' := ⟨wedge_zero_right _, wedge_zero_right _⟩
  add_mem' {γ₁ γ₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, ContinuousAlternatingMap.wedge_add_right, h₁.1, h₂.1, h₁.2, h₂.2,
      add_zero, and_self]
  smul_mem' c {γ} h := by
    simp only [Set.mem_ofPred_eq, ContinuousAlternatingMap.wedge_smul_right, h.1, h.2, smul_zero,
      and_self]

@[simp]
theorem mem_paperLambdaThree1_iff {γ : Ω[3]} :
    γ ∈ paperLambdaThree1 ↔ ∃ c : ℝ, c • paperStdG2Form = γ :=
  Submodule.mem_span_singleton

@[simp]
theorem mem_paperLambdaThree2_iff {γ : Ω[3]} :
    γ ∈ paperLambdaThree2 ↔ ∃ X : V₇, paperStdG2DualForm.curryLeft X = γ :=
  LinearMap.mem_range

@[simp]
theorem mem_paperLambdaThree3_iff {γ : Ω[3]} :
    γ ∈ paperLambdaThree3 ↔ paperStdG2Form.wedge γ = 0 ∧ paperStdG2DualForm.wedge γ = 0 :=
  Iff.rfl

private lemma wedge_comm_four_three (α : Ω[4]) (β : Ω[3]) : α.wedge β = β.wedge α := by
  ext v; have h := α.wedge_comm β v
  simp only [show (-1 : ℝ) ^ (4 * 3) = 1 by norm_num, one_smul] at h
  exact h

private lemma stdG2DualForm_curryLeft_eq (u : V₇) :
    stdG2DualForm.curryLeft u =
      -g2OneToThree7Map (alternatingFormEquiv V₇ 1 (ιMulti ℝ 1 ![u])) := by
  set αu : Ω[1] := alternatingFormEquiv V₇ 1 (ιMulti ℝ 1 ![u])
  set rhs : Ω[3] := -g2OneToThree7Map αu
  rw [← sub_eq_zero, ← alternatingFormInner_self_eq_zero (V := V₇) (k := 3)]
  have hpair (γ : Ω[3]) :
      alternatingFormInner V₇ 3 (stdG2DualForm.curryLeft u) γ =
        alternatingFormInner V₇ 3 rhs γ := by
    obtain ⟨c, rfl⟩ := (alternatingFormEquiv V₇ 3).surjective γ
    set x : ⋀[ℝ]^4 V₇ := (alternatingFormEquiv V₇ 4).symm stdG2DualForm
    have hx : alternatingFormEquiv V₇ 4 x = stdG2DualForm := LinearEquiv.apply_symm_apply _ _
    have hc1 : stdG2DualForm.curryLeft u =
        alternatingFormEquiv V₇ 3 (koszulDifferential (innerₗ V₇ u) 3 x) := by
      rw [alternatingFormEquiv_koszulDifferential, hx]
    rw [hc1, alternatingFormInner_alternatingFormEquiv, real_inner_comm,
      ← inner_wedgeLeft_eq_inner_koszulDifferential, real_inner_comm]
    have hwl : alternatingFormEquiv V₇ 4 (ExteriorAlgebra.wedgeLeft u 3 c) =
        αu.wedge (alternatingFormEquiv V₇ 3 c) := by
      rw [← alternatingFormEquiv_wedge]; congr 1; apply Subtype.ext
      rw [coe_wedge, ExteriorAlgebra.coe_wedgeLeft_apply, ιMulti_apply_coe]
      simp [ExteriorAlgebra.ιMulti]
    rw [← alternatingFormInner_alternatingFormEquiv, hx, hwl]
    have hw4 : alternatingFormInner V₇ 4 stdG2DualForm (αu.wedge (alternatingFormEquiv V₇ 3 c)) =
        ((αu.wedge (alternatingFormEquiv V₇ 3 c)).wedge stdG2Form) stdBasis7 := by
      have hw := stdOrientation7.wedge_formHodgeStar_apply (by simp : 4 + 3 = finrank ℝ V₇)
        (αu.wedge (alternatingFormEquiv V₇ 3 c)) stdG2DualForm stdBasis7
      rw [formHodgeStar_stdG2DualForm] at hw
      have hvol : stdOrientation7.volumeForm (stdBasis7 ∘ finCongr (by simp)) = 1 := by
        have h1 := stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm
        simpa [_root_.Orientation.volumeFormL_apply] using h1
      rw [hw, hvol, mul_one, alternatingFormInner_comm]
    have hcomm : αu.wedge (alternatingFormEquiv V₇ 3 c) =
        -((alternatingFormEquiv V₇ 3 c).wedge αu) := by
      ext v; have hc := αu.wedge_comm (alternatingFormEquiv V₇ 3 c) v
      simpa [show (-1 : ℝ) ^ (1 * 3) = -1 by norm_num, neg_smul] using hc
    have hassoc : ((αu.wedge (alternatingFormEquiv V₇ 3 c)).wedge stdG2Form) stdBasis7 =
        -((alternatingFormEquiv V₇ 3 c).wedge (αu.wedge stdG2Form)) stdBasis7 := by
      rw [hcomm, wedge_neg_left, ContinuousAlternatingMap.neg_apply]
      congr 1; exact ContinuousAlternatingMap.wedge_assoc _ _ _ _
    have hrhs : alternatingFormInner V₇ 3 rhs (alternatingFormEquiv V₇ 3 c) =
        -((alternatingFormEquiv V₇ 3 c).wedge (αu.wedge stdG2Form)) stdBasis7 := by
      simp only [rhs, map_neg, LinearMap.neg_apply, g2OneToThree7Map_apply]
      congr 1
      have hw := stdOrientation7.wedge_formHodgeStar_apply (by simp : 3 + 4 = finrank ℝ V₇)
        (alternatingFormEquiv V₇ 3 c) (⋆₄₃ (αu.wedge stdG2Form)) stdBasis7
      rw [formHodgeStar_invol (by simp) (by simp)] at hw
      have hvol : stdOrientation7.volumeForm (stdBasis7 ∘ finCongr (by simp)) = 1 := by
        have h1 := stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm
        simpa [_root_.Orientation.volumeFormL_apply] using h1
      rw [hw, hvol, mul_one, alternatingFormInner_comm]
    rw [hw4, hassoc, hrhs]
  simp only [map_sub, LinearMap.sub_apply, hpair, sub_self]

theorem mem_paperLambdaThree1_iff_comp_flip {γ : Ω[3]} :
    γ ∈ paperLambdaThree1 ↔ γ.compContinuousLinearMap flipL ∈ g2LambdaThree1 := by
  rw [mem_paperLambdaThree1_iff, mem_g2LambdaThree1_iff, paperStdG2Form_def]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [compCLM_smul, compCLM_flip_flip]⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h' := congrArg (fun α : Ω[3] ↦ α.compContinuousLinearMap flipL) hc
    simpa [compCLM_flip_flip] using h'

theorem mem_paperLambdaThree2_iff_comp_flip {γ : Ω[3]} :
    γ ∈ paperLambdaThree2 ↔ γ.compContinuousLinearMap flipL ∈ g2LambdaThree7 := by
  rw [mem_paperLambdaThree2_iff, mem_g2LambdaThree7_iff]
  constructor
  · rintro ⟨X, rfl⟩
    rw [paperStdG2DualForm_eq_neg_comp_flip]
    have hc : ((-stdG2DualForm.compContinuousLinearMap flipL).curryLeft X).compContinuousLinearMap
        flipL = -(stdG2DualForm.curryLeft (paperFlip7 X)) := by
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.neg_apply]
      congr 1
      refine congrArg stdG2DualForm (funext fun i ↦ ?_)
      refine Fin.cases rfl (fun j ↦ ?_) i
      exact paperFlip7_comp_self (v j)
    rw [hc, stdG2DualForm_curryLeft_eq, neg_neg, g2OneToThree7Map_apply]
    exact ⟨alternatingFormEquiv V₇ 1 (ιMulti ℝ 1 ![paperFlip7 X]), rfl⟩
  · rintro ⟨α, hα⟩
    obtain ⟨a, ha⟩ := (alternatingFormEquiv V₇ 1).surjective α
    let u : V₇ := exteriorPower.oneEquiv ℝ V₇ a
    have hau : α = alternatingFormEquiv V₇ 1 (ιMulti ℝ 1 ![u]) := by
      rw [← ha]; congr 1; apply (oneEquiv ℝ V₇).injective; simp [u]
    refine ⟨paperFlip7 u, ?_⟩
    rw [paperStdG2DualForm_eq_neg_comp_flip]
    have hLHS : ((-stdG2DualForm.compContinuousLinearMap flipL).curryLeft (paperFlip7 u)) =
        -((stdG2DualForm.curryLeft u).compContinuousLinearMap flipL) := by
      ext v
      simp only [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.neg_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1
      refine congrArg stdG2DualForm (funext fun i ↦ ?_)
      refine Fin.cases ?_ (fun _ ↦ rfl) i
      exact paperFlip7_comp_self u
    rw [hLHS, stdG2DualForm_curryLeft_eq, ← hau, g2OneToThree7Map_apply, hα, compCLM_neg, neg_neg,
      compCLM_flip_flip]

theorem mem_paperLambdaThree3_iff_comp_flip {γ : Ω[3]} :
    γ ∈ paperLambdaThree3 ↔ γ.compContinuousLinearMap flipL ∈ g2LambdaThree27 := by
  rw [mem_paperLambdaThree3_iff, mem_g2LambdaThree27_iff, paperStdG2Form_def,
    paperStdG2DualForm_eq_neg_comp_flip, wedge_neg_left, neg_eq_zero]
  have hw3 (η : Ω[3]) :
      (η.compContinuousLinearMap flipL).wedge γ = 0 ↔
        (γ.compContinuousLinearMap flipL).wedge η = 0 := by
    have hcomm : η.wedge (γ.compContinuousLinearMap flipL) =
        (-1 : ℝ) ^ (3 * 3) • ((γ.compContinuousLinearMap flipL).wedge η) := by
      ext v; exact η.wedge_comm _ v
    constructor
    · intro h
      have h1 : ((η.compContinuousLinearMap flipL).wedge γ).compContinuousLinearMap flipL = 0 := by
        rw [h]; ext v; rfl
      rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, compCLM_flip_flip, hcomm] at h1
      exact (smul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (by norm_num))
    · intro h
      have h1 : η.wedge (γ.compContinuousLinearMap flipL) = 0 := by
        rw [hcomm, h, smul_zero]
      have h2 : (η.wedge (γ.compContinuousLinearMap flipL)).compContinuousLinearMap flipL = 0 := by
        rw [h1]; ext v; rfl
      rwa [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, compCLM_flip_flip] at h2
  have hw4 (η : Ω[4]) :
      (η.compContinuousLinearMap flipL).wedge γ = 0 ↔
        (γ.compContinuousLinearMap flipL).wedge η = 0 := by
    have hcomm : ∀ v, (η.wedge (γ.compContinuousLinearMap flipL)) v =
        ((γ.compContinuousLinearMap flipL).wedge η) (v ∘ Fin.cast (Nat.add_comm 3 4)) := fun v ↦ by
      have hc := η.wedge_comm (γ.compContinuousLinearMap flipL) v
      simpa [show (-1 : ℝ) ^ (4 * 3) = 1 by norm_num] using hc
    constructor
    · intro h
      have h1 : ((η.compContinuousLinearMap flipL).wedge γ).compContinuousLinearMap flipL = 0 := by
        rw [h]; ext v; rfl
      rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, compCLM_flip_flip] at h1
      ext v
      have hv := congrArg (fun α : Ω[4 + 3] ↦ α (v ∘ Fin.cast (Nat.add_comm 4 3))) h1
      rw [hcomm] at hv
      simpa [Function.comp_def, Fin.cast_cast, Fin.cast_eq_self] using hv
    · intro h
      have h1 : η.wedge (γ.compContinuousLinearMap flipL) = 0 := by
        ext v; rw [hcomm, h]; rfl
      have h2 : (η.wedge (γ.compContinuousLinearMap flipL)).compContinuousLinearMap flipL = 0 := by
        rw [h1]; ext v; rfl
      rwa [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, compCLM_flip_flip] at h2
  rw [hw3 stdG2Form, hw4 stdG2DualForm]

/-- Pointwise $1$-dimensional $4$-form space `Λ⁴_{(1)}` spanned by `paperStdG2DualForm`. -/
def paperLambdaFour1 : Submodule ℝ Ω[4] := Submodule.span ℝ {paperStdG2DualForm}

/-- Pointwise $7$-dimensional $4$-form space `Λ⁴_{(2)} = {α ∧ φ₀ | α ∈ Λ¹}`. -/
def paperLambdaFour2 : Submodule ℝ Ω[4] :=
  LinearMap.range
    { toFun := fun α : Ω[1] ↦ α.wedge paperStdG2Form
      map_add' := fun _ _ ↦ ContinuousAlternatingMap.wedge_add_left _ _ _
      map_smul' := fun c α ↦ by rw [ContinuousAlternatingMap.wedge_smul_left, RingHom.id_apply] }

/-- Pointwise $27$-dimensional $4$-form space `Λ⁴_{(3)} = {η | φ₀ ∧ η = 0 ∧ φ₀ ∧ ⋆η = 0}`. -/
def paperLambdaFour3 : Submodule ℝ Ω[4] where
  carrier := {η | paperStdG2Form.wedge η = 0 ∧ paperStdG2Form.wedge (⋆₄₃ η) = 0}
  zero_mem' := ⟨wedge_zero_right _, by rw [map_zero]; exact wedge_zero_right _⟩
  add_mem' {η₁ η₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, ContinuousAlternatingMap.wedge_add_right, map_add, h₁.1, h₂.1,
      h₁.2, h₂.2, add_zero, and_self]
  smul_mem' c {η} h := by
    simp only [Set.mem_ofPred_eq, ContinuousAlternatingMap.wedge_smul_right, map_smul, h.1, h.2,
      smul_zero, and_self]

@[simp]
theorem mem_paperLambdaFour1_iff {ξ : Ω[4]} :
    ξ ∈ paperLambdaFour1 ↔ ∃ c : ℝ, c • paperStdG2DualForm = ξ :=
  Submodule.mem_span_singleton

@[simp]
theorem mem_paperLambdaFour2_iff {ξ : Ω[4]} :
    ξ ∈ paperLambdaFour2 ↔ ∃ α : Ω[1], α.wedge paperStdG2Form = ξ := by
  simp only [paperLambdaFour2, LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem mem_paperLambdaFour3_iff {ξ : Ω[4]} :
    ξ ∈ paperLambdaFour3 ↔
      paperStdG2Form.wedge ξ = 0 ∧ paperStdG2Form.wedge (⋆₄₃ ξ) = 0 :=
  Iff.rfl

private lemma paperStdG2DualForm_wedge_hodgeStar (ξ : Ω[4]) :
    paperStdG2DualForm.wedge (⋆₄₃ ξ) = paperStdG2Form.wedge ξ := by
  ext v
  rw [paperStdG2DualForm_def, stdOrientation7.wedge_formHodgeStar_apply (by simp)]
  have hw := stdOrientation7.wedge_formHodgeStar_apply (by simp : 4 + 3 = finrank ℝ V₇)
    ξ (⋆₃₄ paperStdG2Form) v
  rw [formHodgeStar_invol (by simp) (by simp), wedge_comm_four_three ξ paperStdG2Form] at hw
  rw [hw, alternatingFormInner_comm]

theorem mem_paperLambdaFour3_iff_hodgeStar {ξ : Ω[4]} :
    ξ ∈ paperLambdaFour3 ↔ ⋆₄₃ ξ ∈ paperLambdaThree3 := by
  rw [mem_paperLambdaFour3_iff, mem_paperLambdaThree3_iff, paperStdG2DualForm_wedge_hodgeStar,
    and_comm]

theorem mem_paperLambdaFour1_iff_comp_flip {ξ : Ω[4]} :
    ξ ∈ paperLambdaFour1 ↔ ξ.compContinuousLinearMap flipL ∈ g2LambdaFour1 := by
  rw [mem_paperLambdaFour1_iff, mem_g2LambdaFour1_iff, paperStdG2DualForm_eq_neg_comp_flip]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨-c, ?_⟩
    rw [compCLM_smul, compCLM_neg, compCLM_flip_flip, smul_neg]
    exact neg_smul c stdG2DualForm
  · rintro ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    have h' := congrArg (fun α : Ω[4] ↦ α.compContinuousLinearMap flipL) hc
    simp only [compCLM_smul, compCLM_flip_flip] at h'
    rw [smul_neg, neg_smul, neg_neg]
    exact h'

theorem mem_paperLambdaFour2_iff_comp_flip {ξ : Ω[4]} :
    ξ ∈ paperLambdaFour2 ↔ ξ.compContinuousLinearMap flipL ∈ g2LambdaFour7 := by
  rw [mem_paperLambdaFour2_iff, mem_g2LambdaFour7_iff, paperStdG2Form_def]
  constructor
  · rintro ⟨α, rfl⟩
    refine ⟨α.compContinuousLinearMap flipL, ?_⟩
    rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, compCLM_flip_flip]
  · rintro ⟨α, hα⟩
    refine ⟨α.compContinuousLinearMap flipL, ?_⟩
    have h' := congrArg (fun η : Ω[4] ↦ η.compContinuousLinearMap flipL) hα
    rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, compCLM_flip_flip] at h'
    exact h'

theorem mem_paperLambdaFour3_iff_comp_flip {ξ : Ω[4]} :
    ξ ∈ paperLambdaFour3 ↔ ξ.compContinuousLinearMap flipL ∈ g2LambdaFour27 := by
  rw [mem_paperLambdaFour3_iff_hodgeStar, mem_g2LambdaFour27_iff,
    mem_paperLambdaThree3_iff_comp_flip]
  have hmap := formHodgeStar_compLinearIsometryEquiv (-stdOrientation7) stdOrientation7 paperFlip7
    orientation_map_paperFlip7 (by simp : 4 + 3 = finrank ℝ V₇) (by simp : 4 + 3 = finrank ℝ V₇)
    (ξ.compContinuousLinearMap flipL)
  rw [_root_.Orientation.formHodgeStar_neg_orientation, compCLM_flip_flip] at hmap
  have hneg : (⋆₄₃ ξ).compContinuousLinearMap flipL =
      -(⋆₄₃ (ξ.compContinuousLinearMap flipL)) := by
    have h1 := congrArg (fun α : Ω[3] ↦ α.compContinuousLinearMap flipL) hmap
    simp only [compCLM_neg, compCLM_flip_flip] at h1
    exact neg_eq_iff_eq_neg.1 h1
  rw [hneg]
  exact Submodule.neg_mem_iff g2LambdaThree27

end PointwisePaperG2

end

end Papers.arxiv_2102_05578

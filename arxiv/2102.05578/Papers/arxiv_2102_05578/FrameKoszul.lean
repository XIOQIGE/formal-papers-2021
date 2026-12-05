module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.G2FrameTransitivity
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Orthonormal Frame Koszul Formula and Parallel $3$-Form Criterion

Provides general orthonormal-frame Riemannian geometry helpers on smooth $7$-manifolds used in the
curved Gibbons–Hawking $G_2$-manifold and $7$-dimensional Heisenberg counterexample constructions
for Hu–Zong (`arXiv:2102.05578v1`):

- `two_inner_leviCivitaConnection_localOrthonormalFrame`: the Koszul formula specialized to a smooth
  local orthonormal $7$-frame `{Eᵢ}` on an open neighborhood of `x`.
- `tangent_eq_sum_orthonormal`: pointwise expansion `w = ∑ k, ⟪w, v k⟫ • v k` in an orthonormal
  $7$-frame.
- `covariantDerivForm3_eq_zero_iff_orthonormalFrame`: for a smooth $3$-form `φ` with constant
  components in a global smooth orthonormal $7$-frame `{Eᵢ}`, `(∇_X φ)(Y, Z, W) = 0` holds at `x`
  for all smooth vector fields if and only if the connection endomorphism `∇_v` acts as a
  derivation annihilating `φ_x` on `{Eᵢ}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module TauCeti SpecialHolonomy Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Orthonormal frame Koszul formula and parallel $3$-form criterion -/

section OrthonormalFrameHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Koszul formula for a smooth local orthonormal frame `{Eᵢ}` on an open neighborhood `u` of `x`:
all directional derivatives of `⟪Eₐ, E_b⟫ = δ_{ab}` vanish, leaving only the three Lie-bracket
structure functions. -/
theorem two_inner_leviCivitaConnection_localOrthonormalFrame
    {u : Set M} (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (frame : Fin 7 → Π y : M, TangentSpace I y)
    (hmd : ∀ i : Fin 7, MDifferentiableAt I I.tangent
      (fun y ↦ (⟨y, frame i y⟩ : TangentBundle I M)) x)
    (horth : ∀ y ∈ u, ∀ i j : Fin 7,
      inner ℝ (frame i y) (frame j y) = if i = j then 1 else 0)
    (i j k : Fin 7) :
    2 * inner ℝ ((CovariantDerivative.leviCivitaConnection I M) (frame j) x (frame i x))
        (frame k x) =
      inner ℝ (VectorField.mlieBracket I (frame i) (frame j) x) (frame k x) -
      inner ℝ (VectorField.mlieBracket I (frame i) (frame k) x) (frame j x) -
      inner ℝ (VectorField.mlieBracket I (frame j) (frame k) x) (frame i x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
    (I := I) (M := M) (hmd i) (hmd j) (hmd k)
  rw [TauCeti.Manifold.koszul_apply] at h
  have hd (a b : Fin 7) (v : TangentSpace I x) :
      mvfderiv I (fun y ↦ inner ℝ (frame a y) (frame b y)) x v = 0 := by
    have hev : (fun y ↦ inner ℝ (frame a y) (frame b y)) =ᶠ[𝓝 x]
        fun _ ↦ (if a = b then (1 : ℝ) else 0) := by
      filter_upwards [hu.mem_nhds hx] with y hy using horth y hy a b
    rw [mvfderiv, hev.mfderiv_eq]
    simp
  rw [hd j k (frame i x), hd k i (frame j x), hd i j (frame k x)] at h
  linarith

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Expansion of any tangent vector in a pointwise orthonormal $7$-frame when `finrank ℝ E = 7`. -/
theorem tangent_eq_sum_orthonormal {x : M} (v : Fin 7 → TangentSpace I x)
    (hdim : finrank ℝ E = 7)
    (horth : ∀ i j : Fin 7, inner ℝ (v i) (v j) = if i = j then 1 else 0)
    (w : TangentSpace I x) :
    w = ∑ k : Fin 7, inner ℝ w (v k) • v k := by
  have hon : Orthonormal ℝ v := orthonormal_iff_ite.2 horth
  let bLin : Module.Basis (Fin 7) ℝ (TangentSpace I x) :=
    _root_.basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent
      (by rw [TauCeti.finrank_tangentSpace, hdim, Fintype.card_fin])
  have hbcoe : (bLin : Fin 7 → TangentSpace I x) = v :=
    _root_.coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let b : OrthonormalBasis (Fin 7) ℝ (TangentSpace I x) :=
    bLin.toOrthonormalBasis (by rwa [hbcoe])
  refine (b.sum_repr' w).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hbk : b k = v k := by
    rw [Module.Basis.coe_toOrthonormalBasis, hbcoe]
  rw [hbk, real_inner_comm]

private lemma alt3_swap01_aux {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (η : AlternatingMap ℝ V W (Fin 3)) (a b c : V) :
    η ![a, b, c] = -η ![b, a, c] := by
  have hs := η.map_swap ![a, b, c] (by decide : (0 : Fin 3) ≠ 1)
  have hfn : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
    funext r; fin_cases r <;> rfl
  rw [hfn] at hs
  exact neg_eq_iff_eq_neg.mp hs.symm

private lemma alt3_cyc_aux {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (η : AlternatingMap ℝ V W (Fin 3)) (a b c : V) :
    η ![a, b, c] = η ![b, c, a] := by
  rw [alt3_swap01_aux η a b c]
  have h2 := η.map_swap ![b, a, c] (by decide : (1 : Fin 3) ≠ 2)
  have hfn : ![b, a, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![b, c, a] := by
    funext r; fin_cases r <;> rfl
  rw [hfn] at h2
  exact h2.symm

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiff_evalForm3_aux (φ : SmoothForm I M ℝ 3)
    {W₁ W₂ W₃ : Π y : M, TangentSpace I y}
    (hW₁ : CMDiff ∞ (T% W₁)) (hW₂ : CMDiff ∞ (T% W₂)) (hW₃ : CMDiff ∞ (T% W₃)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y : M ↦ (φ.1 y ![W₁ y, W₂ y, W₃ y] : ℝ)) := by
  have h := φ.contMDiff.continuousAlternatingMap_bundle_apply (b := id)
    (v := fun i y ↦ ![W₁, W₂, W₃] i y)
    (fun i ↦ by fin_cases i <;> assumption)
  have hfn : (fun y : M ↦ (φ.1 y (fun i ↦ ![W₁, W₂, W₃] i y) : ℝ)) =
      fun y : M ↦ (φ.1 y ![W₁ y, W₂ y, W₃ y] : ℝ) :=
    funext fun y ↦ congrArg (φ.1 y) (funext fun r ↦ by fin_cases r <;> rfl)
  rw [← hfn]
  intro x₀
  have hx := (Bundle.contMDiffAt_totalSpace_iff (IM := I) (IB := I) (n := ∞)).mp (h x₀)
  simpa [Bundle.Trivial.eq_trivialization] using hx.2

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma covariantDerivForm3_cyc (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (φ : SmoothForm I M ℝ 3) (X Y Z W : Π y : M, TangentSpace I y) (x : M) :
    covariantDerivForm3 cov φ X Y Z W x = covariantDerivForm3 cov φ X Z W Y x := by
  rw [covariantDerivForm3_def, covariantDerivForm3_def]
  have hfun : (fun y ↦ (φ.1 y ![Y y, Z y, W y] : ℝ)) =
      fun y ↦ (φ.1 y ![Z y, W y, Y y] : ℝ) :=
    funext fun y ↦ alt3_cyc_aux (φ.1 y).toAlternatingMap (Y y) (Z y) (W y)
  have h1 : (φ.1 x ![cov Y x (X x), Z x, W x] : ℝ) = φ.1 x ![Z x, W x, cov Y x (X x)] :=
    alt3_cyc_aux (φ.1 x).toAlternatingMap (cov Y x (X x)) (Z x) (W x)
  have h2 : (φ.1 x ![Y x, cov Z x (X x), W x] : ℝ) = φ.1 x ![cov Z x (X x), W x, Y x] :=
    alt3_cyc_aux (φ.1 x).toAlternatingMap (Y x) (cov Z x (X x)) (W x)
  have h3 : (φ.1 x ![Y x, Z x, cov W x (X x)] : ℝ) = φ.1 x ![Z x, cov W x (X x), Y x] :=
    alt3_cyc_aux (φ.1 x).toAlternatingMap (Y x) (Z x) (cov W x (X x))
  change mvfderiv I (fun y ↦ (φ.1 y ![Y y, Z y, W y] : ℝ)) x (X x) -
      (φ.1 x ![cov Y x (X x), Z x, W x] : ℝ) -
      (φ.1 x ![Y x, cov Z x (X x), W x] : ℝ) -
      (φ.1 x ![Y x, Z x, cov W x (X x)] : ℝ) =
    mvfderiv I (fun y ↦ (φ.1 y ![Z y, W y, Y y] : ℝ)) x (X x) -
      (φ.1 x ![cov Z x (X x), W x, Y x] : ℝ) -
      (φ.1 x ![Z x, cov W x (X x), Y x] : ℝ) -
      (φ.1 x ![Z x, W x, cov Y x (X x)] : ℝ)
  rw [hfun, h1, h2, h3]
  ring

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma covariantDerivForm3_smul_first
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (φ : SmoothForm I M ℝ 3) {f : M → ℝ} {X Y Z W : Π y : M, TangentSpace I y} {x : M}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) :
    covariantDerivForm3 cov φ X (f • Y) Z W x = f x * covariantDerivForm3 cov φ X Y Z W x := by
  rw [covariantDerivForm3_def, covariantDerivForm3_def]
  have hfn : (fun y : M ↦ (φ.1 y ![(f • Y) y, Z y, W y] : ℝ)) =
      fun y : M ↦ f y * (φ.1 y ![Y y, Z y, W y] : ℝ) := by
    funext y
    exact (φ.1 y).toAlternatingMap.map_vecCons_smul ![Z y, W y] (f y) (Y y)
  have hm1 : MDiffAt f x := (hf.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hm2 : MDifferentiableAt I 𝓘(ℝ) (fun y : M ↦ (φ.1 y ![Y y, Z y, W y] : ℝ)) x :=
    ((contMDiff_evalForm3_aux φ hY hZ hW).contMDiffAt).mdifferentiableAt (by simp)
  have hY' : MDiffAt (T% Y) x := (hY.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hleib := congrArg (fun L ↦ L (X x))
    ((cov.isCovariantDerivativeOn (s := Set.univ)).leibniz hY' hm1)
  change mvfderiv I (fun y : M ↦ (φ.1 y ![(f • Y) y, Z y, W y] : ℝ)) x (X x) -
      φ.1 x ![cov (f • Y) x (X x), Z x, W x] -
      φ.1 x ![(f • Y) x, cov Z x (X x), W x] -
      φ.1 x ![(f • Y) x, Z x, cov W x (X x)] =
    f x * (mvfderiv I (fun y : M ↦ (φ.1 y ![Y y, Z y, W y] : ℝ)) x (X x) -
      φ.1 x ![cov Y x (X x), Z x, W x] -
      φ.1 x ![Y x, cov Z x (X x), W x] -
      φ.1 x ![Y x, Z x, cov W x (X x)])
  rw [hfn, mvfderiv_fun_mul hm1 hm2, hleib]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have hadd : φ.1 x ![f x • cov Y x (X x) + mvfderiv I f x (X x) • Y x, Z x, W x] =
      f x * φ.1 x ![cov Y x (X x), Z x, W x] +
        mvfderiv I f x (X x) * φ.1 x ![Y x, Z x, W x] := by
    have ha := (φ.1 x).toAlternatingMap.map_vecCons_add ![Z x, W x]
      (f x • cov Y x (X x)) (mvfderiv I f x (X x) • Y x)
    have hs1 := (φ.1 x).toAlternatingMap.map_vecCons_smul ![Z x, W x] (f x) (cov Y x (X x))
    have hs2 := (φ.1 x).toAlternatingMap.map_vecCons_smul ![Z x, W x]
      (mvfderiv I f x (X x)) (Y x)
    exact ha.trans (congrArg₂ (· + ·) hs1 hs2)
  have hsZ : φ.1 x ![(f • Y) x, cov Z x (X x), W x] =
      f x * φ.1 x ![Y x, cov Z x (X x), W x] :=
    (φ.1 x).toAlternatingMap.map_vecCons_smul ![cov Z x (X x), W x] (f x) (Y x)
  have hsW : φ.1 x ![(f • Y) x, Z x, cov W x (X x)] =
      f x * φ.1 x ![Y x, Z x, cov W x (X x)] :=
    (φ.1 x).toAlternatingMap.map_vecCons_smul ![Z x, cov W x (X x)] (f x) (Y x)
  rw [hadd, hsZ, hsW]
  ring

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma covariantDerivForm3_add_first
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (φ : SmoothForm I M ℝ 3) {X Y₁ Y₂ Z W : Π y : M, TangentSpace I y} {x : M}
    (hY₁ : CMDiff ∞ (T% Y₁)) (hY₂ : CMDiff ∞ (T% Y₂))
    (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) :
    covariantDerivForm3 cov φ X (Y₁ + Y₂) Z W x =
      covariantDerivForm3 cov φ X Y₁ Z W x + covariantDerivForm3 cov φ X Y₂ Z W x := by
  rw [covariantDerivForm3_def, covariantDerivForm3_def, covariantDerivForm3_def]
  have hfn : (fun y : M ↦ (φ.1 y ![(Y₁ + Y₂) y, Z y, W y] : ℝ)) =
      fun y : M ↦ (φ.1 y ![Y₁ y, Z y, W y] : ℝ) + (φ.1 y ![Y₂ y, Z y, W y] : ℝ) := by
    funext y
    exact (φ.1 y).toAlternatingMap.map_vecCons_add ![Z y, W y] (Y₁ y) (Y₂ y)
  have hm1 : MDifferentiableAt I 𝓘(ℝ) (fun y : M ↦ (φ.1 y ![Y₁ y, Z y, W y] : ℝ)) x :=
    ((contMDiff_evalForm3_aux φ hY₁ hZ hW).contMDiffAt).mdifferentiableAt (by simp)
  have hm2 : MDifferentiableAt I 𝓘(ℝ) (fun y : M ↦ (φ.1 y ![Y₂ y, Z y, W y] : ℝ)) x :=
    ((contMDiff_evalForm3_aux φ hY₂ hZ hW).contMDiffAt).mdifferentiableAt (by simp)
  have hcov := congrArg (fun L ↦ L (X x)) ((cov.isCovariantDerivativeOn (s := Set.univ)).add
    ((hY₁.contMDiffAt (x := x)).mdifferentiableAt (by simp))
    ((hY₂.contMDiffAt (x := x)).mdifferentiableAt (by simp)))
  change mvfderiv I (fun y : M ↦ (φ.1 y ![(Y₁ + Y₂) y, Z y, W y] : ℝ)) x (X x) -
      φ.1 x ![cov (Y₁ + Y₂) x (X x), Z x, W x] -
      φ.1 x ![(Y₁ + Y₂) x, cov Z x (X x), W x] -
      φ.1 x ![(Y₁ + Y₂) x, Z x, cov W x (X x)] = _
  rw [hfn, mvfderiv_fun_add hm1 hm2, add_apply, hcov, add_apply]
  have ha1 := (φ.1 x).toAlternatingMap.map_vecCons_add ![Z x, W x]
    (cov Y₁ x (X x)) (cov Y₂ x (X x))
  have ha2 := (φ.1 x).toAlternatingMap.map_vecCons_add ![cov Z x (X x), W x] (Y₁ x) (Y₂ x)
  have ha3 := (φ.1 x).toAlternatingMap.map_vecCons_add ![Z x, cov W x (X x)] (Y₁ x) (Y₂ x)
  change (mvfderiv I (fun y ↦ φ.1 y ![Y₁ y, Z y, W y]) x (X x) +
      mvfderiv I (fun y ↦ φ.1 y ![Y₂ y, Z y, W y]) x (X x)) -
      (φ.1 x).toAlternatingMap (Matrix.vecCons (cov Y₁ x (X x) + cov Y₂ x (X x)) ![Z x, W x]) -
      (φ.1 x).toAlternatingMap (Matrix.vecCons (Y₁ x + Y₂ x) ![cov Z x (X x), W x]) -
      (φ.1 x).toAlternatingMap (Matrix.vecCons (Y₁ x + Y₂ x) ![Z x, cov W x (X x)]) = _
  rw [ha1, ha2, ha3]
  change _ = (mvfderiv I (fun y ↦ φ.1 y ![Y₁ y, Z y, W y]) x (X x) -
      (φ.1 x).toAlternatingMap (Matrix.vecCons (cov Y₁ x (X x)) ![Z x, W x]) -
      (φ.1 x).toAlternatingMap (Matrix.vecCons (Y₁ x) ![cov Z x (X x), W x]) -
      (φ.1 x).toAlternatingMap (Matrix.vecCons (Y₁ x) ![Z x, cov W x (X x)])) +
      (mvfderiv I (fun y ↦ φ.1 y ![Y₂ y, Z y, W y]) x (X x) -
      (φ.1 x).toAlternatingMap (Matrix.vecCons (cov Y₂ x (X x)) ![Z x, W x]) -
      (φ.1 x).toAlternatingMap (Matrix.vecCons (Y₂ x) ![cov Z x (X x), W x]) -
      (φ.1 x).toAlternatingMap (Matrix.vecCons (Y₂ x) ![Z x, cov W x (X x)]))
  ring

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiff_sum_section {ι : Type*} (s : Finset ι)
    {Y : ι → Π y : M, TangentSpace I y}
    (hY : ∀ i ∈ s, ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, Y i y⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, ∑ i ∈ s, Y i y⟩ : TangentBundle I M)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun y : M ↦ (⟨y, ∑ i ∈ (∅ : Finset ι), Y i y⟩ : TangentBundle I M)) =
        zeroSection E (fun y : M ↦ TangentSpace I y) := by
      funext y; simp [zeroSection]
    rw [h0]
    exact contMDiff_zeroSection ℝ (fun y : M ↦ TangentSpace I y)
  | insert b t hb iht =>
    let S : Π y : M, TangentSpace I y := fun y ↦ ∑ i ∈ t, Y i y
    have hSt : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)) :=
      iht fun i hi ↦ hY i (Finset.mem_insert_of_mem hi)
    have hYb : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, Y b y⟩ : TangentBundle I M)) :=
      hY b (Finset.mem_insert_self b t)
    have heq : (fun y : M ↦ (⟨y, ∑ i ∈ insert b t, Y i y⟩ : TangentBundle I M)) =
        fun y : M ↦ (⟨y, (Y b + S) y⟩ : TangentBundle I M) := by
      funext y; simp [S, Finset.sum_insert hb]
    rw [heq]
    exact hYb.add_section hSt

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma covariantDerivForm3_sum_first {ι : Type*} (s : Finset ι)
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (φ : SmoothForm I M ℝ 3) {X Z W : Π y : M, TangentSpace I y}
    {Y : ι → Π y : M, TangentSpace I y} {x : M}
    (hY : ∀ i ∈ s, ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, Y i y⟩ : TangentBundle I M)))
    (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) :
    covariantDerivForm3 cov φ X (fun y ↦ ∑ i ∈ s, Y i y) Z W x =
      ∑ i ∈ s, covariantDerivForm3 cov φ X (Y i) Z W x := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    have hz : (fun y : M ↦ ∑ i ∈ (∅ : Finset ι), Y i y) = (fun _ : M ↦ (0 : ℝ)) • Z := by
      funext y; simp
    rw [hz, covariantDerivForm3_smul_first cov φ contMDiff_const hZ hZ hW]
    simp
  | insert a s ha ih =>
    have hsum : (fun y : M ↦ ∑ i ∈ insert a s, Y i y) =
        Y a + (fun y : M ↦ ∑ i ∈ s, Y i y) := by
      funext y; exact Finset.sum_insert ha
    have hYa := hY a (Finset.mem_insert_self a s)
    have hYs := contMDiff_sum_section s (fun i hi ↦ hY i (Finset.mem_insert_of_mem hi))
    rw [hsum, Finset.sum_insert ha,
      covariantDerivForm3_add_first cov φ hYa hYs hZ hW,
      ih (fun i hi ↦ hY i (Finset.mem_insert_of_mem hi))]

/-- In a smooth global orthonormal frame `{Eᵢ}` on which a smooth $3$-form `φ` has constant
components, `(∇_X φ)(Y, Z, W) = 0` holds at `x` for all smooth vector fields if and only if
the connection endomorphism `A ↦ ∇_v A` acts as a derivation annihilating `φ_x` on `{Eᵢ}` for
every tangent direction `v`. -/
theorem covariantDerivForm3_eq_zero_iff_orthonormalFrame [T2Space M]
    (hdim : finrank ℝ E = 7)
    (frame : Fin 7 → Π y : M, TangentSpace I y)
    (hcmd : ∀ i : Fin 7, ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, frame i y⟩ : TangentBundle I M)))
    (horth : ∀ y : M, ∀ i j : Fin 7,
      inner ℝ (frame i y) (frame j y) = if i = j then 1 else 0)
    (φ : SmoothForm I M ℝ 3) (x : M)
    (hconst : ∀ (y : M) (a b c : Fin 7),
      φ.1 y ![frame a y, frame b y, frame c y] = φ.1 x ![frame a x, frame b x, frame c x]) :
    (∀ (X Y Z W : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) →
        covariantDerivForm3 (CovariantDerivative.leviCivitaConnection I M) φ X Y Z W x = 0) ↔
    (∀ (v : TangentSpace I x) (a b c : Fin 7),
      let cov := CovariantDerivative.leviCivitaConnection I M
      (∑ k : Fin 7, inner ℝ (cov (frame a) x v) (frame k x) *
        φ.1 x ![frame k x, frame b x, frame c x]) +
      (∑ k : Fin 7, inner ℝ (cov (frame b) x v) (frame k x) *
        φ.1 x ![frame a x, frame k x, frame c x]) +
      (∑ k : Fin 7, inner ℝ (cov (frame c) x v) (frame k x) *
        φ.1 x ![frame a x, frame b x, frame k x]) = 0) := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hexp_cov (v : TangentSpace I x) (a b c : Fin 7) :
      φ.1 x ![cov (frame a) x v, frame b x, frame c x] +
      φ.1 x ![frame a x, cov (frame b) x v, frame c x] +
      φ.1 x ![frame a x, frame b x, cov (frame c) x v] =
      (∑ k : Fin 7, inner ℝ (cov (frame a) x v) (frame k x) *
        φ.1 x ![frame k x, frame b x, frame c x]) +
      (∑ k : Fin 7, inner ℝ (cov (frame b) x v) (frame k x) *
        φ.1 x ![frame a x, frame k x, frame c x]) +
      (∑ k : Fin 7, inner ℝ (cov (frame c) x v) (frame k x) *
        φ.1 x ![frame a x, frame b x, frame k x]) := by
    have he (d : Fin 7) := tangent_eq_sum_orthonormal (fun k ↦ frame k x) hdim (horth x)
      (cov (frame d) x v)
    have ht1 : φ.1 x ![cov (frame a) x v, frame b x, frame c x] =
        ∑ k : Fin 7, inner ℝ (cov (frame a) x v) (frame k x) *
          φ.1 x ![frame k x, frame b x, frame c x] := by
      conv_lhs => rw [he a]
      have hup (w : TangentSpace I x) :
          ![w, frame b x, frame c x] = Function.update ![frame a x, frame b x, frame c x] 0 w := by
        funext r; fin_cases r <;> rfl
      rw [hup]
      change (φ.1 x).toAlternatingMap (Function.update _ 0 _) = _
      rw [(φ.1 x).toAlternatingMap.map_update_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(φ.1 x).toAlternatingMap.map_update_smul, ← hup]; rfl
    have ht2 : φ.1 x ![frame a x, cov (frame b) x v, frame c x] =
        ∑ k : Fin 7, inner ℝ (cov (frame b) x v) (frame k x) *
          φ.1 x ![frame a x, frame k x, frame c x] := by
      conv_lhs => rw [he b]
      have hup (w : TangentSpace I x) :
          ![frame a x, w, frame c x] = Function.update ![frame a x, frame b x, frame c x] 1 w := by
        funext r; fin_cases r <;> rfl
      rw [hup]
      change (φ.1 x).toAlternatingMap (Function.update _ 1 _) = _
      rw [(φ.1 x).toAlternatingMap.map_update_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(φ.1 x).toAlternatingMap.map_update_smul, ← hup]; rfl
    have ht3 : φ.1 x ![frame a x, frame b x, cov (frame c) x v] =
        ∑ k : Fin 7, inner ℝ (cov (frame c) x v) (frame k x) *
          φ.1 x ![frame a x, frame b x, frame k x] := by
      conv_lhs => rw [he c]
      have hup (w : TangentSpace I x) :
          ![frame a x, frame b x, w] = Function.update ![frame a x, frame b x, frame c x] 2 w := by
        funext r; fin_cases r <;> rfl
      rw [hup]
      change (φ.1 x).toAlternatingMap (Function.update _ 2 _) = _
      rw [(φ.1 x).toAlternatingMap.map_update_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(φ.1 x).toAlternatingMap.map_update_smul, ← hup]; rfl
    rw [ht1, ht2, ht3]
  have hframe_eval (X : Π y : M, TangentSpace I y) (a b c : Fin 7) :
      covariantDerivForm3 cov φ X (frame a) (frame b) (frame c) x =
        -(φ.1 x ![cov (frame a) x (X x), frame b x, frame c x] +
          φ.1 x ![frame a x, cov (frame b) x (X x), frame c x] +
          φ.1 x ![frame a x, frame b x, cov (frame c) x (X x)]) := by
    rw [covariantDerivForm3_def]
    have hfn : (fun y ↦ φ.1 y ![frame a y, frame b y, frame c y]) =
        fun _ ↦ φ.1 x ![frame a x, frame b x, frame c x] :=
      funext fun y ↦ hconst y a b c
    rw [hfn, mvfderiv_const, zero_apply]
    ring
  constructor
  · intro h v a b c
    obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (I := I) (F := E) ∞ v
    have hz := h X (frame a) (frame b) (frame c) hX (hcmd a) (hcmd b) (hcmd c)
    rw [hframe_eval, neg_eq_zero, hexp_cov] at hz
    exact hz
  · intro h X Y Z W _ hY hZ hW
    have hbasis (a b c : Fin 7) :
        covariantDerivForm3 cov φ X (frame a) (frame b) (frame c) x = 0 := by
      rw [hframe_eval, hexp_cov, h (X x) a b c, neg_zero]
    have hcoeff_cmd {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (i : Fin 7) :
        ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (U y) (frame i y)) :=
      ContMDiff.inner_bundle hU (hcmd i)
    have hexp_sec (U : Π y : M, TangentSpace I y) :
        U = fun y ↦ ∑ i : Fin 7, ((fun z ↦ inner ℝ (U z) (frame i z)) • frame i) y :=
      funext fun y ↦ tangent_eq_sum_orthonormal (fun i ↦ frame i y) hdim (horth y) (U y)
    have hstep1 (a b : Fin 7) :
        covariantDerivForm3 cov φ X (frame a) (frame b) W x = 0 := by
      rw [covariantDerivForm3_cyc cov φ X (frame a) (frame b) W x,
        covariantDerivForm3_cyc cov φ X (frame b) W (frame a) x]
      conv_lhs => arg 4; rw [hexp_sec W]
      rw [covariantDerivForm3_sum_first Finset.univ cov φ
        (fun i _ ↦ (hcoeff_cmd hW i).smul_section (hcmd i)) (hcmd a) (hcmd b)]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [covariantDerivForm3_smul_first cov φ (hcoeff_cmd hW c) (hcmd c) (hcmd a) (hcmd b),
        covariantDerivForm3_cyc cov φ X (frame c) (frame a) (frame b) x, hbasis a b c, mul_zero]
    have hstep2 (a : Fin 7) :
        covariantDerivForm3 cov φ X (frame a) Z W x = 0 := by
      rw [covariantDerivForm3_cyc cov φ X (frame a) Z W x]
      conv_lhs => arg 4; rw [hexp_sec Z]
      rw [covariantDerivForm3_sum_first Finset.univ cov φ
        (fun i _ ↦ (hcoeff_cmd hZ i).smul_section (hcmd i)) hW (hcmd a)]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [covariantDerivForm3_smul_first cov φ (hcoeff_cmd hZ b) (hcmd b) hW (hcmd a),
        covariantDerivForm3_cyc cov φ X (frame b) W (frame a) x,
        covariantDerivForm3_cyc cov φ X W (frame a) (frame b) x, hstep1 a b, mul_zero]
    conv_lhs => arg 4; rw [hexp_sec Y]
    rw [covariantDerivForm3_sum_first Finset.univ cov φ
      (fun i _ ↦ (hcoeff_cmd hY i).smul_section (hcmd i)) hZ hW]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [covariantDerivForm3_smul_first cov φ (hcoeff_cmd hY a) (hcmd a) hZ hW, hstep2 a, mul_zero]

end OrthonormalFrameHelpers

end Papers.arxiv_2102_05578
end
end

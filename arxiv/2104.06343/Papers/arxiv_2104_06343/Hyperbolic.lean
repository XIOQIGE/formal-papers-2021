module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Lassak, "A note on some
   generalizations of Monge's theorem", arXiv:2104.06343, https://arxiv.org/abs/2104.06343.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06343.Defs

import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

/-!
# Hyperbolic Analogon of Monge's Theorem

Formalizes Section 3 (hyperbolic case) of Marek Lassak's note *A note on some generalizations of
Monge's theorem* (`arXiv:2104.06343`) on `TauCeti.HyperboloidSpace`.

## Source correspondence

* `MongeV2.TEX`, Section 3 (hyperbolic hyperplanes, independence,
  ratios $\lambda_{ij}$, and Proposition 2 for $H^n$; see `Papers/arxiv_2104_06343/README.md` for
  formalization notes).
-/

public section

noncomputable section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2104_06343

private lemma independent_union_zero_iff {ι W : Type*} [AddCommGroup W] [Module ℝ W]
    (a : ι → W) :
    AffineIndependent ℝ (fun x : Option ι ↦ Option.elim x (0 : W) a) ↔ LinearIndependent ℝ a := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ
    (fun x : Option ι ↦ Option.elim x (0 : W) a) none]
  constructor
  · intro hind; simpa [Function.comp_def] using hind.comp
      (fun i : ι ↦ (⟨some i, Option.some_ne_none i⟩ : {x : Option ι // x ≠ none}))
      (fun i j h ↦ Option.some.inj (Subtype.ext_iff.mp h))
  · intro hind
    have heq : (fun x : {x : Option ι // x ≠ none} ↦
        Option.elim x.1 (0 : W) a -ᵥ Option.elim none (0 : W) a) =
        fun x : {x : Option ι // x ≠ none} ↦
          a (Option.get x.1 (Option.ne_none_iff_isSome.mp x.2)) := by
      ext ⟨o, ho⟩; cases o with | none => exact False.elim (ho rfl) | some i => simp
    rw [heq]; exact hind.comp _ fun x y h ↦ Subtype.ext <|
      (Option.some_get (Option.ne_none_iff_isSome.mp x.2)).symm.trans <|
        (congrArg some h).trans (Option.some_get (Option.ne_none_iff_isSome.mp y.2))

section Hyperbolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma lor_add_l (u₁ u₂ v : ℝ × E) :
    TauCeti.lorentzForm (u₁ + u₂) v = TauCeti.lorentzForm u₁ v + TauCeti.lorentzForm u₂ v := by
  simp only [TauCeti.lorentzForm_apply, Prod.fst_add, Prod.snd_add, inner_add_left]; ring

private lemma lor_add_r (u v₁ v₂ : ℝ × E) :
    TauCeti.lorentzForm u (v₁ + v₂) = TauCeti.lorentzForm u v₁ + TauCeti.lorentzForm u v₂ := by
  rw [TauCeti.lorentzForm_comm, lor_add_l, TauCeti.lorentzForm_comm v₁, TauCeti.lorentzForm_comm v₂]

private lemma lor_sub_l (u₁ u₂ v : ℝ × E) :
    TauCeti.lorentzForm (u₁ - u₂) v = TauCeti.lorentzForm u₁ v - TauCeti.lorentzForm u₂ v := by
  simp only [TauCeti.lorentzForm_apply, Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring

private lemma lor_sub_r (u v₁ v₂ : ℝ × E) :
    TauCeti.lorentzForm u (v₁ - v₂) = TauCeti.lorentzForm u v₁ - TauCeti.lorentzForm u v₂ := by
  rw [TauCeti.lorentzForm_comm, lor_sub_l, TauCeti.lorentzForm_comm v₁, TauCeti.lorentzForm_comm v₂]

private lemma lor_smul_l (c : ℝ) (u v : ℝ × E) :
    TauCeti.lorentzForm (c • u) v = c * TauCeti.lorentzForm u v := by
  simp only [TauCeti.lorentzForm_apply, Prod.smul_fst, Prod.smul_snd,
    real_inner_smul_left, smul_eq_mul]; ring

private lemma lor_smul_r (c : ℝ) (u v : ℝ × E) :
    TauCeti.lorentzForm u (c • v) = c * TauCeti.lorentzForm u v := by
  rw [TauCeti.lorentzForm_comm, lor_smul_l, TauCeti.lorentzForm_comm]

private lemma lor_sum_l {ι : Type*} (s : Finset ι) (u : ι → ℝ × E) (v : ℝ × E) :
    TauCeti.lorentzForm (∑ i ∈ s, u i) v = ∑ i ∈ s, TauCeti.lorentzForm (u i) v := by
  rw [TauCeti.lorentzForm_comm, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ TauCeti.lorentzForm_comm v (u i)

private lemma lor_sum_r {ι : Type*} (s : Finset ι) (u : ℝ × E) (v : ι → ℝ × E) :
    TauCeti.lorentzForm u (∑ i ∈ s, v i) = ∑ i ∈ s, TauCeti.lorentzForm u (v i) := map_sum _ _ _

/-- In an `n`-dimensional inner product space `E`, a subset `S` of `TauCeti.HyperboloidSpace E`
is a hyperbolic hyperplane (`IsHyperbolicHyperplane n S`) if and only if `S` is nonempty and is the
zero locus on the hyperboloid of a nonzero linear functional `φ : (ℝ × E) →ₗ[ℝ] ℝ`. -/
theorem isHyperbolicHyperplane_iff_exists_linearMap [FiniteDimensional ℝ E] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (S : Set (TauCeti.HyperboloidSpace E)) :
    IsHyperbolicHyperplane n S ↔ S.Nonempty ∧ ∃ φ : (ℝ × E) →ₗ[ℝ] ℝ, φ ≠ 0 ∧
      S = {x : TauCeti.HyperboloidSpace E | φ (x.toHyperboloid : ℝ × E) = 0} := by
  have hdim_prod : Module.finrank ℝ (ℝ × E) = n + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]; omega
  constructor
  · rintro ⟨hne, W, hWdim, rfl⟩
    have hcodim : Module.finrank ℝ ((ℝ × E) ⧸ W) = 1 := by
      have hsum := Submodule.finrank_quotient_add_finrank W; omega
    let φ : (ℝ × E) →ₗ[ℝ] ℝ := (LinearEquiv.ofFinrankEq ((ℝ × E) ⧸ W) ℝ
      (by rw [hcodim, Module.finrank_self])).toLinearMap.comp (Submodule.mkQ W)
    have hker : LinearMap.ker φ = W := by ext v; simp [φ]
    have hφ : φ ≠ 0 := fun h0 ↦ by
      have htop : W = ⊤ := by rw [← hker, h0, LinearMap.ker_zero]
      rw [htop, finrank_top, hdim_prod] at hWdim; omega
    exact ⟨hne, φ, hφ, Set.ext fun x ↦ by simp [← hker]⟩
  · rintro ⟨hne, φ, hφ, rfl⟩
    refine ⟨hne, LinearMap.ker φ, ?_, rfl⟩
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ × E, φ v₀ ≠ 0 := by
      by_contra h; push Not at h; exact hφ (LinearMap.ext h)
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hrng : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      have hle := (Submodule.finrank_le (LinearMap.range φ)).trans_eq (Module.finrank_self ℝ)
      have hpos : 0 < Module.finrank ℝ (LinearMap.range φ) :=
        Module.finrank_pos_iff.mpr ⟨⟨⟨φ v₀, ⟨v₀, rfl⟩⟩, 0, fun h0 ↦ hv₀ (congrArg Subtype.val h0)⟩⟩
      omega
    omega

private lemma time_add_tangent_pos {p₀ : TauCeti.HyperboloidSpace E}
    {v : TauCeti.Hyperboloid.tangent p₀.toHyperboloid} {t r : ℝ} (ht : 0 < t)
    (ht_sq : t ^ 2 - r ^ 2 = 1) (hv_lor : TauCeti.lorentzForm (v : ℝ × E) (v : ℝ × E) = r ^ 2) :
    0 < (t • (p₀.toHyperboloid : ℝ × E) + (v : ℝ × E)).1 := by
  have hp0_pos := p₀.time_pos; have hp0_sq := p₀.time_sq
  have hv_time := TauCeti.Hyperboloid.time_eq p₀.toHyperboloid v
  have hv_bound := TauCeti.Hyperboloid.norm_snd_sq_div_le_lorentzForm_self p₀.toHyperboloid v
  have hcs := abs_real_inner_le_norm (p₀.toHyperboloid : ℝ × E).2 (v : ℝ × E).2
  have hv1_sq : (v : ℝ × E).1 ^ 2 ≤ r ^ 2 * (p₀.toHyperboloid : ℝ × E).1 ^ 2 := by
    rw [hv_time, div_pow, div_le_iff₀ (sq_pos_of_pos hp0_pos)]
    rw [div_le_iff₀ (sq_pos_of_pos hp0_pos), hv_lor] at hv_bound
    have habs_sq : ⟪(p₀.toHyperboloid : ℝ × E).2, (v : ℝ × E).2⟫ ^ 2 ≤
        (‖(p₀.toHyperboloid : ℝ × E).2‖ * ‖(v : ℝ × E).2‖) ^ 2 := by
      rw [← sq_abs, sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) hcs
    nlinarith [sq_nonneg ‖(v : ℝ × E).2‖, sq_nonneg (p₀.toHyperboloid : ℝ × E).1]
  have hsum_pos : 0 < t * (p₀.toHyperboloid : ℝ × E).1 + (v : ℝ × E).1 := by
    by_contra hle0; push Not at hle0
    have htp0 := mul_pos ht hp0_pos
    have hmul := mul_lt_mul_of_pos_right (by linarith : r ^ 2 < t ^ 2) (sq_pos_of_pos hp0_pos)
    nlinarith
  simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using hsum_pos

private lemma pos_of_eq_smul_add_tangent {p₀ z : TauCeti.HyperboloidSpace E}
    {v : TauCeti.Hyperboloid.tangent p₀.toHyperboloid} {t r : ℝ} (ht_sq : t ^ 2 - r ^ 2 = 1)
    (hv_lor : TauCeti.lorentzForm (v : ℝ × E) (v : ℝ × E) = r ^ 2)
    (hz : (z.toHyperboloid : ℝ × E) = t • (p₀.toHyperboloid : ℝ × E) + (v : ℝ × E)) : 0 < t := by
  by_contra hle0; push Not at hle0
  have ht_ne : t ≠ 0 := fun ht0 ↦ by rw [ht0] at ht_sq; nlinarith [sq_nonneg r]
  have hpos_neg := time_add_tangent_pos (v := -v) (neg_pos.mpr (lt_of_le_of_ne hle0 ht_ne))
    (by linarith : (-t) ^ 2 - r ^ 2 = 1) (by
      change TauCeti.lorentzForm (-(v : ℝ × E)) (-(v : ℝ × E)) = r ^ 2
      rw [map_neg, TauCeti.lorentzForm_comm (-(v : ℝ × E)), map_neg, neg_neg, hv_lor])
  have hz1_pos := z.time_pos
  have hz1_eq : (z.toHyperboloid : ℝ × E).1 = -((-t • (p₀.toHyperboloid : ℝ × E) +
      ((-v : TauCeti.Hyperboloid.tangent p₀.toHyperboloid) : ℝ × E)).1) := by
    rw [hz]; simp only [Submodule.coe_neg, Prod.fst_add, Prod.fst_neg, Prod.smul_fst,
      smul_eq_mul]; ring
  linarith

private lemma lor_add_tangent {p₀ : TauCeti.HyperboloidSpace E} {v₁ v₂ : ℝ × E}
    (hv₁ : v₁ ∈ TauCeti.Hyperboloid.tangent p₀.toHyperboloid)
    (hv₂ : v₂ ∈ TauCeti.Hyperboloid.tangent p₀.toHyperboloid) (t₁ t₂ : ℝ) :
    TauCeti.lorentzForm (t₁ • p₀.toHyperboloid.1 + v₁) (t₂ • p₀.toHyperboloid.1 + v₂) =
      -(t₁ * t₂) + TauCeti.lorentzForm v₁ v₂ := by
  have h1 := TauCeti.Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p₀.toHyperboloid hv₁
  have h2 := TauCeti.Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p₀.toHyperboloid hv₂
  have h1' : TauCeti.lorentzForm v₁ p₀.toHyperboloid.1 = 0 := by
    rw [TauCeti.lorentzForm_comm]; exact h1
  rw [lor_add_l, lor_add_r, lor_add_r, lor_smul_l, lor_smul_l, lor_smul_r, lor_smul_r,
    p₀.lorentzForm_self_eq_neg_one, h2, h1']; ring

private noncomputable def hyperboloidIsoOfTangentMap
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p₀ : TauCeti.HyperboloidSpace E) (W : Submodule ℝ (ℝ × E))
    (hp₀W : (p₀.toHyperboloid : ℝ × E) ∈ W) {S : Set (TauCeti.HyperboloidSpace E)}
    (hS_eq : S = {x : TauCeti.HyperboloidSpace E | (x.toHyperboloid : ℝ × E) ∈ W})
    (ψ : F →ₗ[ℝ] ℝ × E) (hψ_tan : ∀ u : F, ψ u ∈ TauCeti.Hyperboloid.tangent p₀.toHyperboloid)
    (hψ_W : ∀ u : F, ψ u ∈ W) (hψ_lor : ∀ u v : F, TauCeti.lorentzForm (ψ u) (ψ v) = ⟪u, v⟫)
    (hψ_surj : ∀ w ∈ W, w ∈ TauCeti.Hyperboloid.tangent p₀.toHyperboloid → ∃ u : F, ψ u = w) :
    TauCeti.HyperboloidSpace F ≃ᵢ S := by
  let toS : TauCeti.HyperboloidSpace F → S := fun q ↦
    ⟨TauCeti.HyperboloidSpace.ofHyperboloid
      ⟨q.toHyperboloid.1.1 • p₀.toHyperboloid.1 + ψ q.toHyperboloid.1.2, by
        rw [TauCeti.mem_hyperboloid]
        have hm := q.minkowskiNormSq_eq_one; rw [TauCeti.minkowskiNormSq_def] at hm
        have hself := TauCeti.lorentzForm_self
          (q.toHyperboloid.1.1 • p₀.toHyperboloid.1 + ψ q.toHyperboloid.1.2)
        rw [lor_add_tangent (hψ_tan _) (hψ_tan _), hψ_lor, real_inner_self_eq_norm_sq] at hself
        exact ⟨time_add_tangent_pos (v := ⟨_, hψ_tan _⟩) q.time_pos hm
          (by rw [hψ_lor, real_inner_self_eq_norm_sq]), by linarith⟩⟩,
      by rw [hS_eq]; exact Submodule.add_mem W (Submodule.smul_mem W _ hp₀W) (hψ_W _)⟩
  have htoS_iso : Isometry toS := fun q₁ q₂ ↦ by
    rw [edist_dist, edist_dist]; congr 1
    have hcosh_eq : Real.cosh (dist (toS q₁) (toS q₂)) = Real.cosh (dist q₁ q₂) := by
      change Real.cosh (dist (toS q₁).1 (toS q₂).1) = Real.cosh (dist q₁ q₂)
      rw [TauCeti.HyperboloidSpace.cosh_dist, TauCeti.HyperboloidSpace.cosh_dist]
      simp only [toS, TauCeti.HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
        lor_add_tangent (hψ_tan _) (hψ_tan _), hψ_lor, TauCeti.lorentzForm_apply]; ring
    rw [← Real.arcosh_cosh (dist_nonneg (x := toS q₁) (y := toS q₂)),
      ← Real.arcosh_cosh (dist_nonneg (x := q₁) (y := q₂)), hcosh_eq]
  have htoS_surj : Function.Surjective toS := fun ⟨x, hxS⟩ ↦ by
    have hxW : x.toHyperboloid.1 ∈ W := by rwa [hS_eq] at hxS
    let t := -TauCeti.lorentzForm p₀.toHyperboloid.1 x.toHyperboloid.1
    let v := x.toHyperboloid.1 - t • p₀.toHyperboloid.1
    have hv_tan : v ∈ TauCeti.Hyperboloid.tangent p₀.toHyperboloid := by
      rw [TauCeti.Hyperboloid.mem_tangent, ← sub_eq_zero, ← TauCeti.lorentzForm_apply]
      dsimp only [v, t]; rw [lor_sub_r, lor_smul_r, p₀.lorentzForm_self_eq_neg_one]; ring
    obtain ⟨u, hu⟩ := hψ_surj v (Submodule.sub_mem W hxW (Submodule.smul_mem W t hp₀W)) hv_tan
    have hx_eq : x.toHyperboloid.1 = t • p₀.toHyperboloid.1 + ψ u := by
      rw [hu]; dsimp only [v]; abel
    have hlor := congrArg (fun z ↦ TauCeti.lorentzForm z z) hx_eq
    rw [x.lorentzForm_self_eq_neg_one, lor_add_tangent (hψ_tan _) (hψ_tan _), hψ_lor,
      real_inner_self_eq_norm_sq] at hlor
    have ht_sq : t ^ 2 - ‖u‖ ^ 2 = 1 := by linarith
    have ht_pos := pos_of_eq_smul_add_tangent (v := ⟨ψ u, hψ_tan u⟩) ht_sq
      (by rw [hψ_lor, real_inner_self_eq_norm_sq]) hx_eq
    refine ⟨TauCeti.HyperboloidSpace.ofHyperboloid ⟨(t, u), by
      rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]; exact ⟨ht_pos, ht_sq⟩⟩,
      Subtype.ext (TauCeti.HyperboloidSpace.ext ?_)⟩
    simp only [toS, TauCeti.HyperboloidSpace.val_toHyperboloid_ofHyperboloid]; exact hx_eq.symm
  exact IsometryEquiv.mk' toS (Function.surjInv htoS_surj)
    (Function.rightInverse_surjInv htoS_surj) htoS_iso

private lemma exists_linearMap_of_innerProductSpace
    {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (hdim : Module.finrank ℝ F = Module.finrank ℝ G) :
    ∃ ψ : F →ₗ[ℝ] G, Function.Surjective ψ ∧
      ∀ u v : F, ⟪ψ u, ψ v⟫ = ⟪u, v⟫ := by
  let bF := (stdOrthonormalBasis ℝ F).reindex (finCongr hdim)
  let bG := stdOrthonormalBasis ℝ G
  let ψ := bF.repr.trans bG.repr.symm
  exact ⟨ψ.toLinearMap, ψ.surjective, fun u v ↦ ψ.inner_map_map u v⟩

/-- Every hyperbolic hyperplane `S` (`IsHyperbolicHyperplane n S`, `1 ≤ n`) is isometric to
`TauCeti.HyperboloidSpace W'` for an `(n - 1)`-dimensional subspace `W' ≤ E`. -/
theorem hyperbolicHyperplane_isometric_hyperboloid [FiniteDimensional ℝ E] {n : ℕ}
    (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = n) {S : Set (TauCeti.HyperboloidSpace E)}
    (hS : IsHyperbolicHyperplane n S) :
    ∃ (W' : Submodule ℝ E), Module.finrank ℝ W' = n - 1 ∧
      Nonempty (TauCeti.HyperboloidSpace W' ≃ᵢ S) := by
  obtain ⟨⟨p₀, hp₀⟩, W, hWdim, hS_eq⟩ := hS
  have hp₀W : (p₀.toHyperboloid : ℝ × E) ∈ W := by rwa [hS_eq] at hp₀
  let T : Submodule ℝ (ℝ × E) := W ⊓ TauCeti.Hyperboloid.tangent p₀.toHyperboloid
  let W' : Submodule ℝ E := W.comap (TauCeti.Hyperboloid.tangentLift p₀.toHyperboloid).toLinearMap
  have hc_symm : ∀ u : TauCeti.Hyperboloid.tangent p₀.toHyperboloid,
      TauCeti.Hyperboloid.tangentLift p₀.toHyperboloid
        (TauCeti.Hyperboloid.tangentEquiv p₀.toHyperboloid u) = u.1 := fun u ↦ by
    have hc := TauCeti.Hyperboloid.coe_tangentEquiv_symm p₀.toHyperboloid
      (TauCeti.Hyperboloid.tangentEquiv p₀.toHyperboloid u)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hc.symm
  let eT : W' ≃ₗ[ℝ] ↥T :=
    { toFun := fun v ↦ ⟨TauCeti.Hyperboloid.tangentLift p₀.toHyperboloid v.1, v.2,
        TauCeti.Hyperboloid.tangentLift_mem p₀.toHyperboloid v.1⟩
      invFun := fun u ↦ ⟨TauCeti.Hyperboloid.tangentEquiv p₀.toHyperboloid ⟨u.1, u.2.2⟩, by
        change TauCeti.Hyperboloid.tangentLift p₀.toHyperboloid _ ∈ W; rw [hc_symm]; exact u.2.1⟩
      left_inv := fun v ↦ Subtype.ext (by
        have h1 : (⟨TauCeti.Hyperboloid.tangentLift p₀.toHyperboloid v.1,
            TauCeti.Hyperboloid.tangentLift_mem p₀.toHyperboloid v.1⟩ :
            TauCeti.Hyperboloid.tangent p₀.toHyperboloid) =
            (TauCeti.Hyperboloid.tangentEquiv p₀.toHyperboloid).symm v.1 :=
          Subtype.ext (by rw [TauCeti.Hyperboloid.coe_tangentEquiv_symm])
        dsimp only; rw [h1, ContinuousLinearEquiv.apply_symm_apply])
      right_inv := fun u ↦ Subtype.ext (hc_symm ⟨u.1, u.2.2⟩)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hT_dim : Module.finrank ℝ ↥T = n - 1 := by
    let φ : ↥W →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ -TauCeti.lorentzForm p₀.toHyperboloid.1 (w : ℝ × E)
        map_add' := fun u v ↦ by simp only [Submodule.coe_add, lor_add_r]; ring
        map_smul' := fun r u ↦ by
          simp only [Submodule.coe_smul, lor_smul_r, smul_eq_mul, RingHom.id_apply]; ring }
    have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ ↥T :=
      LinearEquiv.finrank_eq
        { toFun := fun w ↦ ⟨(w : ℝ × E), w.1.2, by
            change (w.1 : ℝ × E) ∈ TauCeti.Hyperboloid.tangent p₀.toHyperboloid
            rw [TauCeti.Hyperboloid.mem_tangent, ← sub_eq_zero, ← TauCeti.lorentzForm_apply]
            have hw : φ w.1 = 0 := w.2; change -TauCeti.lorentzForm _ _ = 0 at hw; linarith⟩
          invFun := fun u ↦ ⟨⟨u.1, u.2.1⟩, by
            change -TauCeti.lorentzForm p₀.toHyperboloid.1 u.1 = 0
            rw [TauCeti.Hyperboloid.lorentzForm_eq_zero_of_mem_tangent _ u.2.2, neg_zero]⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hrng : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      have hle := (Submodule.finrank_le (LinearMap.range φ)).trans_eq (Module.finrank_self ℝ)
      have hpos : 0 < Module.finrank ℝ (LinearMap.range φ) := by
        refine Module.finrank_pos_iff.mpr ⟨⟨⟨φ ⟨_, hp₀W⟩, ⟨⟨_, hp₀W⟩, rfl⟩⟩, 0, fun h0 ↦ ?_⟩⟩
        have hv : φ ⟨_, hp₀W⟩ = 0 := congrArg Subtype.val h0
        change -TauCeti.lorentzForm p₀.toHyperboloid.1 _ = 0 at hv
        rw [p₀.lorentzForm_self_eq_neg_one] at hv; norm_num at hv
      omega
    omega
  have hW'_dim : Module.finrank ℝ W' = n - 1 := by rw [eT.finrank_eq, hT_dim]
  let core : InnerProductSpace.Core ℝ ↥T :=
    { inner := fun u v ↦ TauCeti.lorentzForm u.1 v.1
      conj_inner_symm := fun u v ↦ by simp [TauCeti.lorentzForm_comm v.1 u.1]
      re_inner_nonneg := fun u ↦ by
        simp only [RCLike.re_to_real]
        by_cases hu : (⟨u.1, u.2.2⟩ : TauCeti.Hyperboloid.tangent p₀.toHyperboloid) = 0
        · rw [congrArg (fun x : TauCeti.Hyperboloid.tangent p₀.toHyperboloid ↦ (x : ℝ × E)) hu,
            ZeroMemClass.coe_zero]; simp
        · exact (TauCeti.Hyperboloid.lorentzForm_self_pos p₀.toHyperboloid ⟨u.1, u.2.2⟩ hu).le
      add_left := fun u v w ↦ lor_add_l u.1 v.1 w.1
      smul_left := fun u v r ↦ by simp
      definite := fun u hu ↦ by
        by_contra hne
        have hne' : (⟨u.1, u.2.2⟩ : TauCeti.Hyperboloid.tangent p₀.toHyperboloid) ≠ 0 := fun h0 ↦
          hne (Subtype.ext (congrArg
            (fun x : TauCeti.Hyperboloid.tangent p₀.toHyperboloid ↦ (x : ℝ × E)) h0))
        exact (TauCeti.Hyperboloid.lorentzForm_self_pos p₀.toHyperboloid _ hne').ne' hu }
  let instN : NormedAddCommGroup ↥T := core.toNormedAddCommGroup
  let instI : @InnerProductSpace ℝ ↥T _ instN.toSeminormedAddCommGroup :=
    InnerProductSpace.ofCore core.toCore
  obtain ⟨ψ, hψ_surj, hψ_inner⟩ :=
    @exists_linearMap_of_innerProductSpace W' ↥T _ _ _ instN instI
      (inferInstanceAs (FiniteDimensional ℝ ↥T)) (by rw [hW'_dim, hT_dim])
  let ψLin : W' →ₗ[ℝ] ℝ × E := T.subtype.comp ψ
  exact ⟨W', hW'_dim, ⟨hyperboloidIsoOfTangentMap p₀ W hp₀W hS_eq ψLin
    (fun u ↦ (ψ u).2.2) (fun u ↦ (ψ u).2.1) hψ_inner
    (fun w hw hw_tan ↦ let ⟨u, hu⟩ := hψ_surj ⟨w, hw, hw_tan⟩; ⟨u, congrArg Subtype.val hu⟩)⟩⟩

private noncomputable def hyperboloidMapOfLinearIsometryEquiv
    {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (e : F ≃ₗᵢ[ℝ] G)
    (p : TauCeti.HyperboloidSpace F) : TauCeti.HyperboloidSpace G :=
  TauCeti.HyperboloidSpace.ofHyperboloid ⟨(p.toHyperboloid.1.1, e p.toHyperboloid.1.2), by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, e.norm_map]
    have hm := p.minkowskiNormSq_eq_one; rw [TauCeti.minkowskiNormSq_def] at hm
    exact ⟨p.time_pos, hm⟩⟩

private noncomputable def hyperboloidSpaceOfLinearIsometryEquiv {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (e : F ≃ₗᵢ[ℝ] G) :
    TauCeti.HyperboloidSpace F ≃ᵢ TauCeti.HyperboloidSpace G where
  toFun := hyperboloidMapOfLinearIsometryEquiv e
  invFun := hyperboloidMapOfLinearIsometryEquiv e.symm
  left_inv p := TauCeti.HyperboloidSpace.ext (by
    simp only [hyperboloidMapOfLinearIsometryEquiv,
      TauCeti.HyperboloidSpace.val_toHyperboloid_ofHyperboloid, e.symm_apply_apply, Prod.mk.eta])
  right_inv q := TauCeti.HyperboloidSpace.ext (by
    simp only [hyperboloidMapOfLinearIsometryEquiv,
      TauCeti.HyperboloidSpace.val_toHyperboloid_ofHyperboloid, e.apply_symm_apply, Prod.mk.eta])
  isometry_toFun p₁ p₂ := by
    rw [edist_dist, edist_dist]; congr 1
    have hcosh : Real.cosh (dist (hyperboloidMapOfLinearIsometryEquiv e p₁)
        (hyperboloidMapOfLinearIsometryEquiv e p₂)) = Real.cosh (dist p₁ p₂) := by
      rw [TauCeti.HyperboloidSpace.cosh_dist, TauCeti.HyperboloidSpace.cosh_dist]
      simp only [hyperboloidMapOfLinearIsometryEquiv,
        TauCeti.HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
        TauCeti.lorentzForm_apply, e.inner_map_map]
    rw [← Real.arcosh_cosh (dist_nonneg (x := hyperboloidMapOfLinearIsometryEquiv e p₁)
        (y := hyperboloidMapOfLinearIsometryEquiv e p₂)),
      ← Real.arcosh_cosh (dist_nonneg (x := p₁) (y := p₂)), hcosh]

/-- A subset `S` of `TauCeti.HyperboloidSpace E` (`dim E = n`, `1 ≤ n`) is a hyperbolic
hyperplane if and only if it is isometric to
`TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin (n - 1)))`. -/
theorem isHyperbolicHyperplane_iff_nonempty_isometryEquiv [FiniteDimensional ℝ E] {n : ℕ}
    (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = n) (S : Set (TauCeti.HyperboloidSpace E)) :
    IsHyperbolicHyperplane n S ↔
      Nonempty (TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin (n - 1))) ≃ᵢ S) := by
  constructor
  · intro hS; obtain ⟨W', hW', ⟨f⟩⟩ := hyperbolicHyperplane_isometric_hyperboloid hn hdim hS
    have : FiniteDimensional ℝ W' := Submodule.finiteDimensional_of_le (le_top : W' ≤ ⊤)
    exact ⟨(hyperboloidSpaceOfLinearIsometryEquiv
      ((stdOrthonormalBasis ℝ W').reindex (finCongr hW')).repr.symm).trans f⟩
  · rintro ⟨f⟩; let F := EuclideanSpace ℝ (Fin (n - 1))
    let y₀ := (f TauCeti.HyperboloidSpace.origin).1
    let eVec : Fin (n - 1) → F := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let q : Fin (n - 1) → TauCeti.HyperboloidSpace F := fun i ↦
      TauCeti.HyperboloidSpace.ofHyperboloid ⟨(Real.cosh 1, Real.sinh 1 • eVec i), by
        rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, norm_smul,
          Real.norm_of_nonneg (Real.sinh_nonneg_iff.mpr zero_le_one),
          show ‖eVec i‖ = 1 by
            dsimp only [eVec, EuclideanSpace.single]
            rw [PiLp.norm_single (2 : ENNReal) (fun _ ↦ ℝ), norm_one],
          mul_one]
        exact ⟨Real.cosh_pos 1, Real.cosh_sq_sub_sinh_sq 1⟩⟩
    have hsinh1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
    let w : Fin (n - 1) → ℝ × E := fun i ↦
      (Real.sinh 1)⁻¹ • ((f (q i)).1.toHyperboloid.1 - Real.cosh 1 • y₀.toHyperboloid.1)
    have hlor_f : ∀ p₁ p₂, TauCeti.lorentzForm (f p₁).1.toHyperboloid.1 (f p₂).1.toHyperboloid.1 =
        TauCeti.lorentzForm p₁.toHyperboloid.1 p₂.toHyperboloid.1 := fun p₁ p₂ ↦ by
      have hc := congrArg Real.cosh (f.dist_eq p₁ p₂)
      simp only [Subtype.dist_eq, TauCeti.HyperboloidSpace.cosh_dist] at hc; linarith
    have hlor_y₀_q : ∀ i, TauCeti.lorentzForm y₀.toHyperboloid.1 (f (q i)).1.toHyperboloid.1 =
        -Real.cosh 1 := fun i ↦ by
      change TauCeti.lorentzForm (f TauCeti.HyperboloidSpace.origin).1.toHyperboloid.1
        (f (q i)).1.toHyperboloid.1 = -Real.cosh 1
      rw [hlor_f, TauCeti.lorentzForm_apply, TauCeti.HyperboloidSpace.val_origin]; simp [q]
    have hlor_y₀_w : ∀ i, TauCeti.lorentzForm y₀.toHyperboloid.1 (w i) = 0 := fun i ↦ by
      simp only [w, lor_smul_r, lor_sub_r, hlor_y₀_q, y₀.lorentzForm_self_eq_neg_one]; ring
    have hlor_w_w : ∀ i j, TauCeti.lorentzForm (w i) (w j) = if i = j then 1 else 0 := fun i j ↦ by
      have hij : TauCeti.lorentzForm (f (q i)).1.toHyperboloid.1 (f (q j)).1.toHyperboloid.1 =
          Real.sinh 1 ^ 2 * (if i = j then 1 else 0) - Real.cosh 1 ^ 2 := by
        rw [hlor_f, TauCeti.lorentzForm_apply]
        simp only [q, TauCeti.HyperboloidSpace.val_toHyperboloid_ofHyperboloid, eVec,
          real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
          map_one, one_mul]
        by_cases h : i = j <;> simp [h, sq]
      have hcomm : TauCeti.lorentzForm (f (q i)).1.toHyperboloid.1 y₀.toHyperboloid.1 =
          -Real.cosh 1 := by rw [TauCeti.lorentzForm_comm]; exact hlor_y₀_q i
      simp only [w, lor_smul_l, lor_smul_r, lor_sub_l, lor_sub_r, hij, hcomm, hlor_y₀_q,
        y₀.lorentzForm_self_eq_neg_one]
      have hhyp := Real.cosh_sq_sub_sinh_sq 1
      by_cases h : i = j <;> simp [h] <;> field_simp <;> nlinarith [hhyp]
    let gen : Option (Fin (n - 1)) → ℝ × E := fun x ↦ Option.elim x y₀.toHyperboloid.1 w
    have hgen_ind : LinearIndependent ℝ gen := by
      rw [Fintype.linearIndependent_iff]; intro c hc x; rcases x with _ | j
      · have h0 := congrArg (TauCeti.lorentzForm y₀.toHyperboloid.1) hc
        rw [map_zero, lor_sum_r] at h0
        simp only [lor_smul_r, Fintype.sum_option, gen, Option.elim_none, Option.elim_some,
          y₀.lorentzForm_self_eq_neg_one, hlor_y₀_w, mul_zero, Finset.sum_const_zero,
          add_zero] at h0; linarith
      · have hj := congrArg (TauCeti.lorentzForm (w j)) hc; rw [map_zero, lor_sum_r] at hj
        have hwy : TauCeti.lorentzForm (w j) y₀.toHyperboloid.1 = 0 := by
          rw [TauCeti.lorentzForm_comm]; exact hlor_y₀_w j
        simp only [lor_smul_r, Fintype.sum_option, gen, Option.elim_none, Option.elim_some, hwy,
          mul_zero, zero_add, hlor_w_w, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte] at hj; exact hj
    let W := Submodule.span ℝ (Set.range gen)
    have hW_dim : Module.finrank ℝ W = n := by
      rw [finrank_span_eq_card hgen_ind, Fintype.card_option, Fintype.card_fin]; omega
    let wVec : F → ℝ × E := fun u ↦ ∑ i : Fin (n - 1), u.ofLp i • w i
    have hw_tan : ∀ u : F, wVec u ∈ TauCeti.Hyperboloid.tangent y₀.toHyperboloid := fun u ↦
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (by
        rw [TauCeti.Hyperboloid.mem_tangent, ← sub_eq_zero, ← TauCeti.lorentzForm_apply]
        exact hlor_y₀_w i)
    have hw_lor : ∀ u v : F, TauCeti.lorentzForm (wVec u) (wVec v) = ⟪u, v⟫ := fun u v ↦ by
      simp only [wVec, lor_sum_l, lor_sum_r, lor_smul_l, lor_smul_r, hlor_w_w, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
    have hfp_eq : ∀ p : TauCeti.HyperboloidSpace F, (f p).1.toHyperboloid.1 =
        p.toHyperboloid.1.1 • y₀.toHyperboloid.1 + wVec p.toHyperboloid.1.2 := fun p ↦ by
      let t := p.toHyperboloid.1.1; let u := p.toHyperboloid.1.2
      let rhs := t • y₀.toHyperboloid.1 + wVec u; let z := (f p).1.toHyperboloid.1 - rhs
      have hfp_y₀ : TauCeti.lorentzForm (f p).1.toHyperboloid.1 y₀.toHyperboloid.1 = -t := by
        rw [TauCeti.lorentzForm_comm]
        change TauCeti.lorentzForm (f TauCeti.HyperboloidSpace.origin).1.toHyperboloid.1
          (f p).1.toHyperboloid.1 = -t
        rw [hlor_f, TauCeti.lorentzForm_apply, TauCeti.HyperboloidSpace.val_origin]; simp [t]
      have hfp_w : ∀ i, TauCeti.lorentzForm (f p).1.toHyperboloid.1 (w i) = u.ofLp i := fun i ↦ by
        have hfp_q : TauCeti.lorentzForm (f p).1.toHyperboloid.1 (f (q i)).1.toHyperboloid.1 =
            Real.sinh 1 * u.ofLp i - t * Real.cosh 1 := by
          rw [hlor_f, TauCeti.lorentzForm_apply]
          simp only [q, TauCeti.HyperboloidSpace.val_toHyperboloid_ofHyperboloid, eVec,
            real_inner_smul_right, t, u]
          rw [real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul]
        simp only [w, lor_smul_r, lor_sub_r, hfp_q, hfp_y₀]; field_simp; ring
      have hz_tan : z ∈ TauCeti.Hyperboloid.tangent y₀.toHyperboloid := by
        have h2 : TauCeti.lorentzForm (wVec u) y₀.toHyperboloid.1 = 0 := by
          rw [TauCeti.lorentzForm_comm]
          exact TauCeti.Hyperboloid.lorentzForm_eq_zero_of_mem_tangent _ (hw_tan u)
        rw [TauCeti.Hyperboloid.mem_tangent, ← sub_eq_zero, ← TauCeti.lorentzForm_apply,
          TauCeti.lorentzForm_comm, lor_sub_l, hfp_y₀]
        simp only [rhs, lor_add_l, lor_smul_l, y₀.lorentzForm_self_eq_neg_one, h2]; ring
      have hfp_wVec : TauCeti.lorentzForm (f p).1.toHyperboloid.1 (wVec u) = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [wVec, lor_sum_r, lor_smul_r, hfp_w, Real.norm_eq_abs, sq, abs_mul_abs_self]
      have hp_sq : t ^ 2 = 1 + ‖u‖ ^ 2 := p.time_sq
      have hz_lor : TauCeti.lorentzForm z z = 0 := by
        have hfp_rhs : TauCeti.lorentzForm (f p).1.toHyperboloid.1 rhs = -1 := by
          rw [lor_add_r, lor_smul_r, hfp_y₀, hfp_wVec]; linarith
        have hrhs_rhs : TauCeti.lorentzForm rhs rhs = -1 := by
          rw [lor_add_tangent (hw_tan u) (hw_tan u), hw_lor, real_inner_self_eq_norm_sq]; linarith
        rw [lor_sub_l, lor_sub_r, lor_sub_r, TauCeti.lorentzForm_comm rhs (f p).1.toHyperboloid.1,
          (f p).1.lorentzForm_self_eq_neg_one, hfp_rhs, hrhs_rhs]; ring
      have hz0 : (⟨z, hz_tan⟩ : TauCeti.Hyperboloid.tangent y₀.toHyperboloid) = 0 := by
        by_contra hne
        exact (TauCeti.Hyperboloid.lorentzForm_self_pos y₀.toHyperboloid ⟨z, hz_tan⟩ hne).ne'
          hz_lor
      exact sub_eq_zero.mp (congrArg (fun x : TauCeti.Hyperboloid.tangent y₀.toHyperboloid ↦
        (x : ℝ × E)) hz0)
    refine ⟨⟨y₀, (f TauCeti.HyperboloidSpace.origin).2⟩, W, hW_dim, Set.ext fun r ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]; constructor
    · intro hrS; obtain ⟨p, hp⟩ := f.surjective ⟨r, hrS⟩
      rw [← congrArg (fun s : S ↦ s.1.toHyperboloid.1) hp, hfp_eq p]
      exact Submodule.add_mem W (Submodule.smul_mem W _ (Submodule.subset_span ⟨none, rfl⟩))
        (Submodule.sum_mem W fun i _ ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨some i, rfl⟩))
    · intro hrW; rw [Submodule.mem_span_range_iff_exists_fun] at hrW; obtain ⟨c, hc⟩ := hrW
      let t := c none; let u : F := ∑ i : Fin (n - 1), c (some i) • eVec i
      have hr_eq : r.toHyperboloid.1 = t • y₀.toHyperboloid.1 + wVec u := by
        rw [← hc, Fintype.sum_option]; dsimp only [wVec]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [u, eVec, gen]; rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp_rw [PiLp.smul_apply (fun _ ↦ ℝ), EuclideanSpace.single, PiLp.single_apply]; simp
      have hr_lor := congrArg (fun z ↦ TauCeti.lorentzForm z z) hr_eq
      rw [r.lorentzForm_self_eq_neg_one, lor_add_tangent (hw_tan u) (hw_tan u), hw_lor,
        real_inner_self_eq_norm_sq] at hr_lor
      have ht_sq : t ^ 2 - ‖u‖ ^ 2 = 1 := by linarith
      have ht_pos := pos_of_eq_smul_add_tangent (v := ⟨wVec u, hw_tan u⟩) ht_sq
        (by rw [hw_lor, real_inner_self_eq_norm_sq]) hr_eq
      let p : TauCeti.HyperboloidSpace F := TauCeti.HyperboloidSpace.ofHyperboloid ⟨(t, u), by
        rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]; exact ⟨ht_pos, ht_sq⟩⟩
      have hfp_r : (f p).1 = r := TauCeti.HyperboloidSpace.ext (by rw [hfp_eq p, hr_eq]; rfl)
      rw [← hfp_r]; exact (f p).2

/-- Every hyperbolic geodesic line `hyperbolicGeodesic x y` (`x ≠ y`) is isometric to
`TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 1))`. -/
theorem hyperbolicGeodesic_isometric_hyperboloid_one
    {x y : TauCeti.HyperboloidSpace E} (hxy : x ≠ y) :
    Nonempty (TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 1)) ≃ᵢ hyperbolicGeodesic x y) := by
  let d := dist x y
  have hsinh_ne : Real.sinh d ≠ 0 := (Real.sinh_pos_iff.mpr (dist_pos.mpr hxy)).ne'
  let v₀ := (Real.sinh d)⁻¹ • (y.toHyperboloid.1 - Real.cosh d • x.toHyperboloid.1)
  have hlor_xy : TauCeti.lorentzForm x.toHyperboloid.1 y.toHyperboloid.1 = -Real.cosh d := by
    have hc := TauCeti.HyperboloidSpace.cosh_dist x y; linarith
  have hv₀_tan : v₀ ∈ TauCeti.Hyperboloid.tangent x.toHyperboloid := by
    rw [TauCeti.Hyperboloid.mem_tangent, ← sub_eq_zero, ← TauCeti.lorentzForm_apply]
    simp only [v₀, lor_smul_r, lor_sub_r, hlor_xy, x.lorentzForm_self_eq_neg_one]; ring
  have hv₀_lor : TauCeti.lorentzForm v₀ v₀ = 1 := by
    have hlor_yx : TauCeti.lorentzForm y.toHyperboloid.1 x.toHyperboloid.1 = -Real.cosh d := by
      rw [TauCeti.lorentzForm_comm]; exact hlor_xy
    simp only [v₀, lor_smul_l, lor_smul_r, lor_sub_l, lor_sub_r, y.lorentzForm_self_eq_neg_one,
      x.lorentzForm_self_eq_neg_one, hlor_xy, hlor_yx]
    have hhyp := Real.cosh_sq_sub_sinh_sq d; field_simp; nlinarith [hhyp]
  let W := Submodule.span ℝ ({x.toHyperboloid.1, y.toHyperboloid.1} : Set (ℝ × E))
  let ψ : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ × E :=
    { toFun := fun u ↦ u.ofLp 0 • v₀
      map_add' := fun _ _ ↦ by simp [add_smul], map_smul' := fun _ _ ↦ by simp [smul_smul] }
  refine ⟨hyperboloidIsoOfTangentMap x W (Submodule.subset_span (by simp)) rfl ψ
    (fun u ↦ Submodule.smul_mem _ _ hv₀_tan)
    (fun u ↦ Submodule.smul_mem W _ <| Submodule.smul_mem W _ <| Submodule.sub_mem W
      (Submodule.subset_span (by simp)) (Submodule.smul_mem W _ (Submodule.subset_span (by simp))))
    (fun u v ↦ by
      change TauCeti.lorentzForm (u.ofLp 0 • v₀) (v.ofLp 0 • v₀) = ⟪u, v⟫
      rw [lor_smul_l, lor_smul_r, hv₀_lor, PiLp.inner_apply, Fin.sum_univ_one]
      simp [RCLike.inner_apply, mul_comm])
    (fun w hw hw_tan ↦ ?_)⟩
  rw [Submodule.mem_span_pair] at hw; obtain ⟨α, β, hab⟩ := hw
  have hy_repr : y.toHyperboloid.1 = Real.cosh d • x.toHyperboloid.1 + Real.sinh d • v₀ := by
    dsimp only [v₀]; rw [smul_smul, mul_inv_cancel₀ hsinh_ne, one_smul]; abel
  have hw_eq : w = (α + β * Real.cosh d) • x.toHyperboloid.1 + (β * Real.sinh d) • v₀ := by
    rw [← hab, hy_repr]; module
  have hlor := TauCeti.Hyperboloid.lorentzForm_eq_zero_of_mem_tangent x.toHyperboloid hw_tan
  rw [hw_eq, lor_add_r, lor_smul_r, lor_smul_r, x.lorentzForm_self_eq_neg_one,
    TauCeti.Hyperboloid.lorentzForm_eq_zero_of_mem_tangent _ hv₀_tan] at hlor
  refine ⟨EuclideanSpace.single 0 (β * Real.sinh d), ?_⟩
  change (EuclideanSpace.single 0 (β * Real.sinh d)).ofLp 0 • v₀ = w
  simp [hw_eq, (by linarith : α + β * Real.cosh d = 0)]

/-- On the hyperbolic geodesic through two distinct points `aᵢ, aⱼ` of
`TauCeti.HyperboloidSpace E`, if `b ≠ aⱼ` and `aⱼ` lies on the hyperbolic geodesic arc `aᵢ b`
(`IsHyperbolicBetween aᵢ aⱼ b`), then
`b = -(sinh |b aⱼ| / sinh |aᵢ aⱼ|) • aᵢ + (sinh |aᵢ b| / sinh |aᵢ aⱼ|) • aⱼ`. -/
theorem hyperbolic_between_formula {aᵢ aⱼ b : TauCeti.HyperboloidSpace E}
    (hij_ne : aᵢ ≠ aⱼ) (hgeo : b ∈ hyperbolicGeodesic aᵢ aⱼ) (hbj : b ≠ aⱼ)
    (hbet : IsHyperbolicBetween aᵢ aⱼ b) :
    (b.toHyperboloid : ℝ × E) =
      -(Real.sinh (dist b aⱼ) / Real.sinh (dist aᵢ aⱼ)) • (aᵢ.toHyperboloid : ℝ × E) +
        (Real.sinh (dist aᵢ b) / Real.sinh (dist aᵢ aⱼ)) • (aⱼ.toHyperboloid : ℝ × E) := by
  have hsinh_d := Real.sinh_pos_iff.mpr (dist_pos.mpr hij_ne); have _hbj_pos := dist_pos.mpr hbj
  have hsp : b.toHyperboloid.1 ∈ Submodule.span ℝ ({aᵢ.toHyperboloid.1, aⱼ.toHyperboloid.1} :
      Set (ℝ × E)) := hgeo
  rw [Submodule.mem_span_pair] at hsp; obtain ⟨α, β, hab⟩ := hsp
  have hcos : ∀ p q : TauCeti.HyperboloidSpace E,
      TauCeti.lorentzForm p.toHyperboloid.1 q.toHyperboloid.1 = -Real.cosh (dist p q) :=
    fun p q ↦ by have h := TauCeti.HyperboloidSpace.cosh_dist p q; linarith
  have h1 : α + β * Real.cosh (dist aᵢ aⱼ) = Real.cosh (dist aᵢ b) := by
    have hi := congrArg (TauCeti.lorentzForm aᵢ.toHyperboloid.1) hab
    rw [lor_add_r, lor_smul_r, lor_smul_r, aᵢ.lorentzForm_self_eq_neg_one, hcos, hcos] at hi
    linarith
  have h2 : α * Real.cosh (dist aᵢ aⱼ) + β = Real.cosh (dist aⱼ b) := by
    have hj := congrArg (TauCeti.lorentzForm aⱼ.toHyperboloid.1) hab
    rw [lor_add_r, lor_smul_r, lor_smul_r, aⱼ.lorentzForm_self_eq_neg_one,
      TauCeti.lorentzForm_comm aⱼ.toHyperboloid.1 aᵢ.toHyperboloid.1, hcos, hcos] at hj; linarith
  have hb : dist aᵢ b = dist aᵢ aⱼ + dist aⱼ b := hbet.symm
  have hcosh_sum : Real.cosh (dist aᵢ b) = Real.cosh (dist aᵢ aⱼ) * Real.cosh (dist aⱼ b) +
      Real.sinh (dist aᵢ aⱼ) * Real.sinh (dist aⱼ b) := by rw [hb, Real.cosh_add]
  have hsinh_sum : Real.sinh (dist aᵢ b) = Real.sinh (dist aᵢ aⱼ) * Real.cosh (dist aⱼ b) +
      Real.cosh (dist aᵢ aⱼ) * Real.sinh (dist aⱼ b) := by rw [hb, Real.sinh_add]
  have hhyp := Real.cosh_sq_sub_sinh_sq (dist aᵢ aⱼ)
  have halpha_sq : α * Real.sinh (dist aᵢ aⱼ) ^ 2 =
      -Real.sinh (dist aⱼ b) * Real.sinh (dist aᵢ aⱼ) := by
    linear_combination (h2 * Real.cosh (dist aᵢ aⱼ) - h1 - α * hhyp - hcosh_sum)
  have hbeta_sq : β * Real.sinh (dist aᵢ aⱼ) ^ 2 =
      Real.sinh (dist aᵢ b) * Real.sinh (dist aᵢ aⱼ) := by
    linear_combination (h1 * Real.cosh (dist aᵢ aⱼ) - h2 - β * hhyp +
      Real.cosh (dist aᵢ aⱼ) * hcosh_sum + Real.cosh (dist aⱼ b) * hhyp -
      Real.sinh (dist aᵢ aⱼ) * hsinh_sum)
  have halpha : α = -(Real.sinh (dist b aⱼ) / Real.sinh (dist aᵢ aⱼ)) := by
    rw [dist_comm b aⱼ, ← neg_div, eq_div_iff hsinh_d.ne']
    exact mul_right_cancel₀ hsinh_d.ne' (by linear_combination halpha_sq)
  have hbeta : β = Real.sinh (dist aᵢ b) / Real.sinh (dist aᵢ aⱼ) := by
    rw [eq_div_iff hsinh_d.ne']
    exact mul_right_cancel₀ hsinh_d.ne' (by linear_combination hbeta_sq)
  rw [← hab, halpha, hbeta]

/-- **Proposition 2 (Hyperbolic Case)** (Lassak, `arXiv:2104.06343`, Section 3). -/
theorem proposition_2_hyperbolic [FiniteDimensional ℝ E] {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = n)
    {a : Fin (n + 1) → TauCeti.HyperboloidSpace E}
    (ha : AffineIndependent ℝ (fun x : Option (Fin (n + 1)) ↦
      Option.elim x (0 : ℝ × E) (fun i ↦ (a i).toHyperboloid.1)))
    {b : ∀ (i j : Fin (n + 1)), i < j → TauCeti.HyperboloidSpace E}
    (hb_geo : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ hyperbolicGeodesic (a i) (a j))
    (hb_ne_left : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ≠ a i)
    (hb_ne_right : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ≠ a j)
    (hb_bet : ∀ (i j : Fin (n + 1)) (hij : i < j), IsHyperbolicBetween (a i) (a j) (b i j hij)) :
    let lam : ∀ (i j : Fin (n + 1)), i < j → ℝ := fun i j hij ↦
      hyperbolicRatio (a i) (b i j hij) (a j)
    (∃ S : Set (TauCeti.HyperboloidSpace E), IsHyperbolicHyperplane n S ∧
      ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ S) ↔
      ∀ (i j k : Fin (n + 1)) (hij : i < j) (hjk : j < k),
        (lam i j hij)⁻¹ * lam i k (hij.trans hjk) * (lam j k hjk)⁻¹ = 1 := by
  intro lam
  have hdim_prod : Module.finrank ℝ (ℝ × E) = n + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]; omega
  have hlind : LinearIndependent ℝ (fun i ↦ (a i).toHyperboloid.1) :=
    (independent_union_zero_iff _).mp ha
  have hformula := fun (i j : Fin (n + 1)) (hij : i < j) ↦ hyperbolic_between_formula
    (fun h ↦ hlind.injective.ne hij.ne (congrArg (fun p ↦ p.toHyperboloid.1) h))
    (hb_geo i j hij) (hb_ne_right i j hij) (hb_bet i j hij)
  have hsinh_ab := fun (i j : Fin (n + 1)) (hij : i < j) ↦
    Real.sinh_pos_iff.mpr (dist_pos.mpr (hb_ne_left i j hij).symm)
  have hsinh_bj := fun (i j : Fin (n + 1)) (hij : i < j) ↦
    Real.sinh_pos_iff.mpr (dist_pos.mpr (hb_ne_right i j hij))
  have hsinh_ij := fun (i j : Fin (n + 1)) (hij : i < j) ↦ Real.sinh_pos_iff.mpr
    (dist_pos.mpr fun h ↦ hlind.injective.ne hij.ne
      (congrArg (fun p : TauCeti.HyperboloidSpace E ↦ p.toHyperboloid.1) h))
  have hlam_ne : ∀ (i j : Fin (n + 1)) (hij : i < j), lam i j hij ≠ 0 := fun i j hij ↦
    (div_pos (hsinh_ab i j hij) (hsinh_bj i j hij)).ne'
  rw [← exists_real_ratio_div_eq_iff lam hlam_ne]
  let bP : Module.Basis (Fin (n + 1)) ℝ (ℝ × E) :=
    basisOfLinearIndependentOfCardEqFinrank hlind (by simp [hdim_prod])
  have hbP : ∀ i, bP i = (a i).toHyperboloid.1 := fun i ↦ by
    dsimp only [bP]; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  constructor
  · rintro ⟨S, hS, hbS⟩
    obtain ⟨_, φ, hφ, rfl⟩ := (isHyperbolicHyperplane_iff_exists_linearMap hdim S).mp hS
    have hker_step : ∀ (i j : Fin (n + 1)) (hij : i < j),
        φ (a i).toHyperboloid.1 = lam i j hij * φ (a j).toHyperboloid.1 := fun i j hij ↦ by
      have heq := congrArg φ (hformula i j hij)
      rw [show φ (b i j hij).toHyperboloid.1 = 0 from hbS i j hij, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul] at heq
      have hs1 := hsinh_ij i j hij; have hs2 := hsinh_bj i j hij
      dsimp only [lam]; rw [hyperbolicRatio_def, div_mul_eq_mul_div, eq_div_iff hs2.ne']
      have hmul := congrArg (· * Real.sinh (dist (a i) (a j))) heq.symm
      simp only [zero_mul, add_mul, neg_mul] at hmul; field_simp [hs1.ne'] at hmul; linarith
    have hfa_ne : ∀ m, φ (a m).toHyperboloid.1 ≠ 0 := fun m hfm ↦ by
      apply hφ; apply bP.ext; intro j; rw [hbP j, LinearMap.zero_apply]
      rcases lt_trichotomy m j with hmj | rfl | hjm
      · exact (mul_eq_zero.mp ((hker_step m j hmj).symm.trans (by rw [hfm]))).resolve_left
          (hlam_ne m j hmj)
      · exact hfm
      · rw [hker_step j m hjm, hfm, mul_zero]
    exact ⟨fun i ↦ φ (a i).toHyperboloid.1, hfa_ne, fun i j hij ↦
      (eq_div_iff (hfa_ne j)).mpr (hker_step i j hij).symm⟩
  · rintro ⟨c, hc, hdiv⟩
    let φ : (ℝ × E) →ₗ[ℝ] ℝ := bP.constr ℝ c
    have hφ_a : ∀ i, φ (a i).toHyperboloid.1 = c i := fun i ↦ by simp [φ, ← hbP i]
    have hφ : φ ≠ 0 := fun h0 ↦ hc 0 <| by
      have h00 : φ (a 0).toHyperboloid.1 = 0 := by rw [h0, LinearMap.zero_apply]
      rwa [hφ_a 0] at h00
    let S : Set (TauCeti.HyperboloidSpace E) :=
      {x : TauCeti.HyperboloidSpace E | φ (x.toHyperboloid : ℝ × E) = 0}
    have hmem_S : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ S := fun i j hij ↦ by
      change φ (b i j hij).toHyperboloid.1 = 0
      rw [hformula i j hij, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφ_a i, hφ_a j]
      have hs1 := hsinh_ij i j hij; have hs2 := hsinh_bj i j hij
      have hci : c i = lam i j hij * c j := (div_eq_iff (hc j)).mp (hdiv i j hij).symm
      dsimp only [lam] at hci; rw [hyperbolicRatio_def] at hci
      have hcross : Real.sinh (dist (b i j hij) (a j)) * c i =
          Real.sinh (dist (a i) (b i j hij)) * c j := by rw [hci]; field_simp [hs2.ne']
      field_simp [hs1.ne']; linarith
    exact ⟨S, (isHyperbolicHyperplane_iff_exists_linearMap hdim S).mpr
      ⟨⟨b ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one, hmem_S _ _ _⟩, φ, hφ, rfl⟩, hmem_S⟩

end Hyperbolic

/-! ### Counterexample to Literal Geodesic-Distance Ratios on $H^2$ -/

section Counterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def hypPt (t u c : ℝ) (h : 0 < t ∧ t ^ 2 - u ^ 2 - c ^ 2 = 1) :
    TauCeti.HyperboloidSpace E2 :=
  TauCeti.HyperboloidSpace.ofHyperboloid ⟨(t, !₂[u, c]), by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; exact ⟨h.1, by linarith [h.2]⟩⟩

private noncomputable def hypSecant (p q : TauCeti.HyperboloidSpace E2) (ci cj : ℝ)
    (hv : -cj • p.toHyperboloid.1 + ci • q.toHyperboloid.1 ∈ TauCeti.futureCone E2) :
    TauCeti.HyperboloidSpace E2 :=
  TauCeti.HyperboloidSpace.ofHyperboloid
    ⟨TauCeti.hyperboloidNormalize (-cj • p.toHyperboloid.1 + ci • q.toHyperboloid.1),
      TauCeti.hyperboloidNormalize_mem hv⟩

private lemma hypSecant_props {p q : TauCeti.HyperboloidSpace E2} {ci cj : ℝ}
    (hcj : 0 < cj) (hci : cj < ci) (hpq : p ≠ q)
    (hv : -cj • p.toHyperboloid.1 + ci • q.toHyperboloid.1 ∈ TauCeti.futureCone E2) :
    let b := hypSecant p q ci cj hv
    let s := Real.sqrt (TauCeti.minkowskiNormSq (-cj • p.toHyperboloid.1 + ci • q.toHyperboloid.1))
    b ∈ hyperbolicGeodesic p q ∧ b ≠ p ∧ b ≠ q ∧ IsHyperbolicBetween p q b ∧
      hyperbolicRatio p b q = ci / cj ∧ Real.sinh (dist p q) = (s / cj) * Real.sinh (dist b q) := by
  intro b s
  have hs_pos := Real.sqrt_pos.mpr (TauCeti.minkowskiNormSq_pos hv)
  have hnorm_b : b.toHyperboloid.1 = s⁻¹ • (-cj • p.toHyperboloid.1 + ci • q.toHyperboloid.1) := by
    simp only [b, hypSecant, s, TauCeti.HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
      TauCeti.hyperboloidNormalize_def]
  have hlor_pq :
      TauCeti.lorentzForm p.toHyperboloid.1 q.toHyperboloid.1 = -Real.cosh (dist p q) := by
    have hc := TauCeti.HyperboloidSpace.cosh_dist p q; linarith
  have hlor_qp :
      TauCeti.lorentzForm q.toHyperboloid.1 p.toHyperboloid.1 = -Real.cosh (dist p q) := by
    rw [TauCeti.lorentzForm_comm]; exact hlor_pq
  have hs_sq : s ^ 2 = ci ^ 2 + cj ^ 2 - 2 * ci * cj * Real.cosh (dist p q) := by
    dsimp only [s]; rw [Real.sq_sqrt (TauCeti.minkowskiNormSq_pos hv).le]
    have hself := TauCeti.lorentzForm_self (-cj • p.toHyperboloid.1 + ci • q.toHyperboloid.1)
    simp only [lor_add_l, lor_add_r, lor_smul_l, lor_smul_r, p.lorentzForm_self_eq_neg_one,
      q.lorentzForm_self_eq_neg_one, hlor_pq, hlor_qp] at hself
    linarith
  have hcosh_pb : Real.cosh (dist p b) = (ci * Real.cosh (dist p q) - cj) / s := by
    rw [TauCeti.HyperboloidSpace.cosh_dist, hnorm_b, lor_smul_r, lor_add_r, lor_smul_r,
      lor_smul_r, p.lorentzForm_self_eq_neg_one, hlor_pq]; ring
  have hcosh_bq : Real.cosh (dist b q) = (ci - cj * Real.cosh (dist p q)) / s := by
    rw [TauCeti.HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_comm, hnorm_b, lor_smul_r,
      lor_add_r, lor_smul_r, lor_smul_r, q.lorentzForm_self_eq_neg_one, hlor_qp]; ring
  have hsinh_of : ∀ {x y : TauCeti.HyperboloidSpace E2} {c₁ c₂ : ℝ}, 0 ≤ c₁ →
      Real.cosh (dist x y) = (c₁ * Real.cosh (dist p q) - c₂) / s ∨
        Real.cosh (dist x y) = (c₂ - c₁ * Real.cosh (dist p q)) / s →
      (c₁ * Real.cosh (dist p q) - c₂) ^ 2 - s ^ 2 = c₁ ^ 2 * (Real.cosh (dist p q) ^ 2 - 1) →
      Real.sinh (dist x y) = c₁ * Real.sinh (dist p q) / s := fun {x y c₁ c₂} hc₁ hcos hsq' ↦ by
    have h1 := Real.cosh_sq_sub_sinh_sq (dist x y); have h2 := Real.cosh_sq_sub_sinh_sq (dist p q)
    have hcos_sq : Real.cosh (dist x y) ^ 2 = (c₁ * Real.cosh (dist p q) - c₂) ^ 2 / s ^ 2 := by
      rcases hcos with h | h <;> rw [h] <;> ring
    have hsq : Real.sinh (dist x y) ^ 2 = (c₁ * Real.sinh (dist p q) / s) ^ 2 := by
      have h1' : (c₁ * Real.cosh (dist p q) - c₂) ^ 2 - Real.sinh (dist x y) ^ 2 * s ^ 2 =
          s ^ 2 := by
        rw [hcos_sq] at h1
        have hm := congrArg (· * s ^ 2) h1
        simp only [sub_mul, one_mul] at hm
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hs_pos.ne')] at hm
        linarith
      have hs_sq_eq : s ^ 2 * Real.sinh (dist x y) ^ 2 = c₁ ^ 2 * Real.sinh (dist p q) ^ 2 := by
        linear_combination -h1' + hsq' + c₁ ^ 2 * h2
      rw [div_pow, eq_div_iff (pow_ne_zero 2 hs_pos.ne')]
      linear_combination hs_sq_eq
    have hs1 := Real.sinh_nonneg_iff.mpr (dist_nonneg (x := x) (y := y))
    have hs2 : 0 ≤ c₁ * Real.sinh (dist p q) / s :=
      div_nonneg (mul_nonneg hc₁ (Real.sinh_nonneg_iff.mpr dist_nonneg)) hs_pos.le
    exact (sq_eq_sq₀ hs1 hs2).mp hsq
  have hsinh_bq : Real.sinh (dist b q) = cj * Real.sinh (dist p q) / s :=
    hsinh_of hcj.le (Or.inr hcosh_bq) (by rw [hs_sq]; ring)
  have hsinh_pb : Real.sinh (dist p b) = ci * Real.sinh (dist p q) / s :=
    hsinh_of (hcj.trans hci).le (Or.inl hcosh_pb) (by rw [hs_sq]; ring)
  have hsinh_d := Real.sinh_pos_iff.mpr (dist_pos.mpr hpq)
  refine ⟨by rw [mem_hyperbolicGeodesic, hnorm_b]; exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))),
    fun h ↦ by
      have h0 : Real.sinh (dist p b) = 0 := by rw [h, dist_self, Real.sinh_zero]
      rw [hsinh_pb] at h0; linarith [div_pos (mul_pos (hcj.trans hci) hsinh_d) hs_pos],
    fun h ↦ by
      have h0 : Real.sinh (dist b q) = 0 := by rw [h, dist_self, Real.sinh_zero]
      rw [hsinh_bq] at h0; linarith [div_pos (mul_pos hcj hsinh_d) hs_pos],
    ?_, ?_, ?_⟩
  · rw [isHyperbolicBetween_def, dist_comm q b]
    have hcosh_sum : Real.cosh (dist p q + dist b q) = Real.cosh (dist p b) := by
      rw [Real.cosh_add, hcosh_bq, hsinh_bq, hcosh_pb]
      have hnum : Real.cosh (dist p q) * (ci - cj * Real.cosh (dist p q)) +
          Real.sinh (dist p q) * (cj * Real.sinh (dist p q)) =
          ci * Real.cosh (dist p q) - cj := by
        linear_combination -cj * Real.cosh_sq_sub_sinh_sq (dist p q)
      calc Real.cosh (dist p q) * ((ci - cj * Real.cosh (dist p q)) / s) +
            Real.sinh (dist p q) * (cj * Real.sinh (dist p q) / s)
          = (Real.cosh (dist p q) * (ci - cj * Real.cosh (dist p q)) +
              Real.sinh (dist p q) * (cj * Real.sinh (dist p q))) / s := by ring
        _ = (ci * Real.cosh (dist p q) - cj) / s := by rw [hnum]
    exact Real.cosh_strictMonoOn.injOn
      (Set.mem_Ici.mpr (add_nonneg dist_nonneg dist_nonneg)) (Set.mem_Ici.mpr dist_nonneg)
      hcosh_sum
  · rw [hyperbolicRatio_def, hsinh_pb, hsinh_bq]
    field_simp [hs_pos.ne', hsinh_d.ne']; exact mul_div_cancel_right₀ ci hs_pos.ne'
  · rw [hsinh_bq]; field_simp [hs_pos.ne', hcj.ne']; exact (div_self hs_pos.ne').symm

/-- **Sharpness of `hyperbolicRatio` vs. literal geodesic distance ratio on $H^2$**. -/
theorem hyperbolic_literal_homothety_ratio_counterexample :
    ∃ (a : Fin 3 → TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))
      (b : ∀ (i j : Fin 3), i < j → TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))),
      AffineIndependent ℝ (fun x : Option (Fin 3) ↦
        Option.elim x (0 : ℝ × EuclideanSpace ℝ (Fin 2)) (fun i ↦ (a i).toHyperboloid.1)) ∧
      (∀ (i j : Fin 3) (hij : i < j), b i j hij ∈ hyperbolicGeodesic (a i) (a j)) ∧
      (∀ (i j : Fin 3) (hij : i < j), b i j hij ≠ a i) ∧
      (∀ (i j : Fin 3) (hij : i < j), b i j hij ≠ a j) ∧
      (∀ (i j : Fin 3) (hij : i < j), IsHyperbolicBetween (a i) (a j) (b i j hij)) ∧
      (∃ S : Set (TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))),
        IsHyperbolicHyperplane 2 S ∧ ∀ (i j : Fin 3) (hij : i < j), b i j hij ∈ S) ∧
      (hyperbolicRatio (a 0) (b 0 1 (by decide)) (a 1))⁻¹ *
        hyperbolicRatio (a 0) (b 0 2 (by decide)) (a 2) *
        (hyperbolicRatio (a 1) (b 1 2 (by decide)) (a 2))⁻¹ = 1 ∧
      let r : ∀ (i j : Fin 3), i < j → ℝ := fun i j hij ↦
        dist (a i) (b i j hij) / dist (b i j hij) (a j)
      (r 0 1 (by decide))⁻¹ * r 0 2 (by decide) * (r 1 2 (by decide))⁻¹ ≠ 1 := by
  let c0 : ℝ := 9 / 64; let c1 : ℝ := 3 / 64; let c2 : ℝ := 1 / 64
  let a0 := hypPt (1 + c0 ^ 2 / 2) (c0 ^ 2 / 2) c0 ⟨by norm_num [c0], by ring⟩
  let a1 := hypPt ((11 / 4 + (1 + c1 ^ 2) / (11 / 4)) / 2)
    (((1 + c1 ^ 2) / (11 / 4) - 11 / 4) / 2) c1 ⟨by norm_num [c1], by ring⟩
  let a2 := hypPt (1 + c2 ^ 2 / 2) (c2 ^ 2 / 2) c2 ⟨by norm_num [c2], by ring⟩
  let a : Fin 3 → TauCeti.HyperboloidSpace E2 := ![a0, a1, a2]
  let c : Fin 3 → ℝ := ![c0, c1, c2]
  have hc_pos : ∀ i : Fin 3, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c, c0, c1, c2]
  have hc_lt : ∀ i j : Fin 3, i < j → c j < c i := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [c, c0, c1, c2] <;> norm_num
  have ha_ind : LinearIndependent ℝ (fun i : Fin 3 ↦ (a i).toHyperboloid.1) := by
    rw [Fintype.linearIndependent_iff]; intro k hk i
    have h0 := congrArg Prod.fst hk; have h1 := congrArg (fun v : ℝ × E2 ↦ v.2.ofLp 0) hk
    have h2 := congrArg (fun v : ℝ × E2 ↦ v.2.ofLp 1) hk
    simp [Fin.sum_univ_three, a, a0, a1, a2, hypPt, c0, c1, c2] at h0 h1 h2
    norm_num at h0 h1 h2
    have hk0 : k 0 = 0 := by linarith
    have hk1 : k 1 = 0 := by linarith
    have hk2 : k 2 = 0 := by linarith
    fin_cases i <;> first | exact hk0 | exact hk1 | exact hk2
  have ha_ne : ∀ i j : Fin 3, i < j → a i ≠ a j := fun i j hij h ↦
    ha_ind.injective.ne hij.ne
      (congrArg (fun p : TauCeti.HyperboloidSpace E2 ↦ p.toHyperboloid.1) h)
  have hv_mem : ∀ (i j : Fin 3) (hij : i < j),
      -c j • (a i).toHyperboloid.1 + c i • (a j).toHyperboloid.1 ∈ TauCeti.futureCone E2 := by
    intro i j hij; rw [TauCeti.mem_futureCone]
    have hsq : 0 < (-c j • (a i).toHyperboloid.1 + c i • (a j).toHyperboloid.1).1 ^ 2 -
        ‖(-c j • (a i).toHyperboloid.1 + c i • (a j).toHyperboloid.1).2‖ ^ 2 ∧
        0 < (-c j • (a i).toHyperboloid.1 + c i • (a j).toHyperboloid.1).1 := by
      fin_cases i <;> fin_cases j <;> simp_all <;>
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, a, c,
          a0, a1, a2, hypPt, TauCeti.HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
          c0, c1, c2, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply] <;> norm_num
    nlinarith [norm_nonneg (-c j • (a i).toHyperboloid.1 + c i • (a j).toHyperboloid.1).2]
  let b : ∀ (i j : Fin 3), i < j → TauCeti.HyperboloidSpace E2 :=
    fun i j hij ↦ hypSecant (a i) (a j) (c i) (c j) (hv_mem i j hij)
  have hprops := fun i j hij ↦
    hypSecant_props (hc_pos j) (hc_lt i j hij) (ha_ne i j hij) (hv_mem i j hij)
  refine ⟨a, b, (independent_union_zero_iff _).mpr ha_ind,
    fun i j hij ↦ (hprops i j hij).1, fun i j hij ↦ (hprops i j hij).2.1,
    fun i j hij ↦ (hprops i j hij).2.2.1, fun i j hij ↦ (hprops i j hij).2.2.2.1, ?_, ?_, ?_⟩
  · let φ : (ℝ × E2) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v.2.ofLp 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hφ : φ ≠ 0 := fun h0 ↦ by
      have hv := LinearMap.congr_fun h0 (0, EuclideanSpace.single 1 (1 : ℝ))
      change (EuclideanSpace.single 1 (1 : ℝ)).ofLp 1 = 0 at hv
      simp [EuclideanSpace.single] at hv
    let S := {x : TauCeti.HyperboloidSpace E2 | φ (x.toHyperboloid : ℝ × E2) = 0}
    refine ⟨S, (isHyperbolicHyperplane_iff_exists_linearMap (n := 2) (by simp) S).mpr
      ⟨⟨TauCeti.HyperboloidSpace.origin, by
        simp only [S, Set.mem_ofPred_eq, TauCeti.HyperboloidSpace.val_origin]
        change (0 : E2).ofLp 1 = 0; simp⟩, φ, hφ, rfl⟩,
      fun i j hij ↦ ?_⟩
    change (b i j hij).toHyperboloid.1.2.ofLp 1 = 0
    have ha_x1 : ∀ k : Fin 3, (a k).toHyperboloid.1.2.ofLp 1 = c k := fun k ↦ by
      fin_cases k <;> simp [a, c, a0, a1, a2, hypPt]
    simp [b, hypSecant, TauCeti.hyperboloidNormalize_def, PiLp.smul_apply (fun _ ↦ ℝ),
      PiLp.add_apply, PiLp.neg_apply, ha_x1]; ring
  · rw [(hprops 0 1 (by decide)).2.2.2.2.1, (hprops 0 2 (by decide)).2.2.2.2.1,
      (hprops 1 2 (by decide)).2.2.2.2.1]
    have hc0 := (hc_pos 0).ne'; have hc1 := (hc_pos 1).ne'; have hc2 := (hc_pos 2).ne'; field_simp
  · intro r
    have hr_lt2 : ∀ (i j : Fin 3) (hij : i < j),
        TauCeti.minkowskiNormSq (-c j • (a i).toHyperboloid.1 + c i • (a j).toHyperboloid.1) <
          c j ^ 2 → r i j hij < 2 := fun i j hij hlt ↦ by
      have hbet : dist (a i) (b i j hij) = dist (a i) (a j) + dist (b i j hij) (a j) := by
        rw [dist_comm (b i j hij) (a j)]; exact ((hprops i j hij).2.2.2.1).symm
      have hs_lt : Real.sqrt (TauCeti.minkowskiNormSq
          (-c j • (a i).toHyperboloid.1 + c i • (a j).toHyperboloid.1)) / c j < 1 := by
        rw [div_lt_one (hc_pos j), Real.sqrt_lt' (hc_pos j)]; exact hlt
      have hd_lt : dist (a i) (a j) < dist (b i j hij) (a j) := Real.sinh_lt_sinh.mp <| by
        rw [(hprops i j hij).2.2.2.2.2]
        exact (mul_lt_iff_lt_one_left (Real.sinh_pos_iff.mpr (dist_pos.mpr
          (hprops i j hij).2.2.1))).mpr hs_lt
      dsimp only [r]; rw [hbet, div_lt_iff₀ (dist_pos.mpr (hprops i j hij).2.2.1)]; linarith
    have hr01 : r 0 1 (by decide) < 2 := hr_lt2 0 1 (by decide) (by
      rw [TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [a, c, a0, a1, hypPt, c0, c1]; norm_num)
    have hr12 : r 1 2 (by decide) < 2 := hr_lt2 1 2 (by decide) (by
      rw [TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [a, c, a1, a2, hypPt, c1, c2]; norm_num)
    have hr02 : 4 < r 0 2 (by decide) := by
      have hbet : dist (a 0) (b 0 2 (by decide)) =
          dist (a 0) (a 2) + dist (b 0 2 (by decide)) (a 2) := by
        rw [dist_comm (b 0 2 (by decide)) (a 2)]; exact ((hprops 0 2 (by decide)).2.2.2.1).symm
      let s02 := Real.sqrt (TauCeti.minkowskiNormSq
        (-c 2 • (a 0).toHyperboloid.1 + c 0 • (a 2).toHyperboloid.1))
      have hs02_pos := Real.sqrt_pos.mpr (TauCeti.minkowskiNormSq_pos (hv_mem 0 2 (by decide)))
      have hs02_gt : (1 / 128 : ℝ) < s02 ^ 2 := by
        rw [Real.sq_sqrt (TauCeti.minkowskiNormSq_pos (hv_mem 0 2 (by decide))).le,
          TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [a, c, a0, a2, hypPt, c0, c2]; norm_num
      have hcosh02 : Real.cosh (dist (a 0) (a 2)) = 129 / 128 := by
        rw [TauCeti.HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_apply]
        simp [a, a0, a2, hypPt, c0, c2, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two,
          dotProduct]; norm_num
      have hsinh_d_sq : Real.sinh (dist (a 0) (a 2)) ^ 2 < 1 / 32 := by
        have h1 := Real.cosh_sq_sub_sinh_sq (dist (a 0) (a 2)); rw [hcosh02] at h1; linarith
      have hc2_div : c 2 / s02 < 1 / 4 := by
        rw [show c 2 = 1 / 64 by simp [c, c2], div_lt_iff₀ hs02_pos]; nlinarith
      have hsinh_bq_eq : Real.sinh (dist (b 0 2 (by decide)) (a 2)) =
          (c 2 / s02) * Real.sinh (dist (a 0) (a 2)) := by
        have h02 := (hprops 0 2 (by decide)).2.2.2.2.2
        change Real.sinh (dist (a 0) (a 2)) =
          (s02 / c 2) * Real.sinh (dist (b 0 2 (by decide)) (a 2)) at h02
        rw [h02, ← mul_assoc, div_mul_div_comm, mul_comm (c 2) s02,
          div_self (mul_ne_zero hs02_pos.ne' (hc_pos 2).ne'), one_mul]
      have hsinh_lt : Real.sinh (3 * dist (b 0 2 (by decide)) (a 2)) <
          Real.sinh (dist (a 0) (a 2)) := by
        rw [Real.sinh_three_mul, hsinh_bq_eq]
        have hc3 : (c 2 / s02) ^ 3 < 1 / 64 := by
          have h1 : (c 2 / s02) ^ 2 < (1 / 4) ^ 2 := by
            have := div_pos (hc_pos 2) hs02_pos; nlinarith
          have := div_pos (hc_pos 2) hs02_pos; nlinarith
        have hterm : 3 * (c 2 / s02) +
            4 * (c 2 / s02) ^ 3 * Real.sinh (dist (a 0) (a 2)) ^ 2 < 1 := by
          have := div_pos (hc_pos 2) hs02_pos; nlinarith
        nlinarith [mul_lt_mul_of_pos_right hterm
          (Real.sinh_pos_iff.mpr (dist_pos.mpr (ha_ne 0 2 (by decide))))]
      have hd_gt := Real.sinh_lt_sinh.mp hsinh_lt
      dsimp only [r]; rw [hbet, lt_div_iff₀ (dist_pos.mpr (hprops 0 2 (by decide)).2.2.1)]; linarith
    have hr01_pos : 0 < r 0 1 (by decide) := div_pos
      (dist_pos.mpr (hprops 0 1 (by decide)).2.1.symm) (dist_pos.mpr (hprops 0 1 (by decide)).2.2.1)
    have hr12_pos : 0 < r 1 2 (by decide) := div_pos
      (dist_pos.mpr (hprops 1 2 (by decide)).2.1.symm) (dist_pos.mpr (hprops 1 2 (by decide)).2.2.1)
    intro heq
    have hprod : r 0 2 (by decide) = r 0 1 (by decide) * r 1 2 (by decide) := by
      have h := congrArg (· * (r 0 1 (by decide) * r 1 2 (by decide))) heq
      field_simp [hr01_pos.ne', hr12_pos.ne'] at h; linarith
    nlinarith

end Counterexample

end Papers.arxiv_2104_06343

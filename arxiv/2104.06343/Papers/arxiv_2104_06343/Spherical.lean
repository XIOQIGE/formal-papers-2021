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

/-!
# Spherical Analogon of Monge's Theorem

This module formalizes the spherical case of Section 3 of Marek Lassak's note *A note on some
generalizations of Monge's theorem* (`arXiv:2104.06343`):

* `independent_union_zero_iff_linearIndependent`: equivalence between Lassak's independence
  condition in $X^n \subset E^{n+1}$ ($A \cup \{o\}$ affinely independent in $E^{n+1}$) and
  `LinearIndependent ℝ a`.
* `isGreatSubsphere_iff_exists_linearMap`, `isGreatSubsphere_iff_nonempty_isometryEquiv`, and
  `isGreatSubsphere_iff_exists_sphericalDist_isometry`: characterizations of spherical hyperplanes
  (`Metric.IsGreatSubsphere 1 (n - 1) S`) as zero loci of nonzero linear functionals, via
  ambient isometries onto `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, and via intrinsic
  geodesic distance isometries.
* `isGreatSubsphere_sphericalGreatCircle` and `sphericalGreatCircle_isometric_sphere_one`:
  characterizations of Lassak's spherical lines (`sphericalGreatCircle x y`) as great
  $1$-subspheres isometric to `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`.
* `spherical_between_formula`: exact geodesic linear combination formula for $b_{ij}$ along the
  great circle through $a_i$ and $a_j$ when $a_j$ lies on the spherical arc $a_i b_{ij}$.
* `proposition_2_sphere` (Proposition 2, spherical case): for $n + 1$ independent points
  $a_1, \dots, a_{n+1} \in S^n$ and external points $b_{ij} \neq -a_i$ on the great circle through
  $a_i, a_j$ with $a_j \in a_i b_{ij}$, the $n(n+1)/2$ points $b_{ij}$ lie in a single great
  subsphere of $S^n$ if and only if $\lambda_{ij}^{-1}\lambda_{ik}\lambda_{jk}^{-1} = 1$ for all
  $i < j < k$, where $\lambda_{ij} = \sin |a_i b_{ij}| / \sin |b_{ij} a_j|$.
* `spherical_literal_homothety_ratio_counterexample`: explicit counterexample on $S^2$ showing
  that replacing the sine ratio `sphericalRatio` by the literal geodesic distance ratio
  $|a_i b_{ij}| / |b_{ij} a_j|$ violates the triple-product condition even when $b_{01}, b_{12},
  b_{02}$ lie on a single great circle.

## Main declarations

* `Papers.arxiv_2104_06343.independent_union_zero_iff_linearIndependent`
* `Papers.arxiv_2104_06343.isGreatSubsphere_iff_exists_linearMap`
* `Papers.arxiv_2104_06343.isGreatSubsphere_iff_nonempty_isometryEquiv`
* `Papers.arxiv_2104_06343.isGreatSubsphere_iff_exists_sphericalDist_isometry`
* `Papers.arxiv_2104_06343.isGreatSubsphere_sphericalGreatCircle`
* `Papers.arxiv_2104_06343.sphericalGreatCircle_isometric_sphere_one`
* `Papers.arxiv_2104_06343.spherical_between_formula`
* `Papers.arxiv_2104_06343.proposition_2_sphere`
* `Papers.arxiv_2104_06343.spherical_literal_homothety_ratio_counterexample`

## Source correspondence

* `MongeV2.TEX`, Section 3 (definitions of $S^n$-hyperplanes,
  independence in $S^n$, ratios $\lambda_{ij}$, and Proposition 2 for $S^n$; see
  `Papers/arxiv_2104_06343/README.md` for formalization notes).
-/

public section

noncomputable section

open Metric Set
open scoped Affine RealInnerProductSpace

namespace Papers.arxiv_2104_06343

/-! ### Independence in $E^{n+1}$ -/

/-- A family `a : ι → W` in a real vector space `W` is linearly independent if and only if
adjoining the origin `0 : W` produces an affinely independent family `Option.elim 0 a`. -/
theorem independent_union_zero_iff_linearIndependent {ι W : Type*} [AddCommGroup W] [Module ℝ W]
    (a : ι → W) :
    AffineIndependent ℝ (fun x : Option ι ↦ Option.elim x (0 : W) a) ↔ LinearIndependent ℝ a := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ
    (fun x : Option ι ↦ Option.elim x (0 : W) a) none]
  constructor
  · intro hind
    have hcomp := hind.comp
      (fun i : ι ↦ (⟨some i, Option.some_ne_none i⟩ : {x : Option ι // x ≠ none}))
      (fun i j h ↦ Option.some.inj (Subtype.ext_iff.mp h))
    simpa [Function.comp_def] using hcomp
  · intro hind
    have heq : (fun x : {x : Option ι // x ≠ none} ↦
        Option.elim x.1 (0 : W) a -ᵥ Option.elim none (0 : W) a) =
        fun x : {x : Option ι // x ≠ none} ↦
          a (Option.get x.1 (Option.ne_none_iff_isSome.mp x.2)) := by
      ext ⟨o, ho⟩
      cases o with
      | none => exact False.elim (ho rfl)
      | some i => simp
    rw [heq]
    exact hind.comp _ fun x y h ↦ by
      have hx := Option.some_get (Option.ne_none_iff_isSome.mp x.2)
      have hy := Option.some_get (Option.ne_none_iff_isSome.mp y.2)
      exact Subtype.ext (hx.symm.trans ((congrArg some h).trans hy))

/-! ### Great Subspheres and Geodesic Arc Formula -/

section Spherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In an `(n + 1)`-dimensional inner product space `E` (`1 ≤ n`), a subset `S` of the unit
sphere is a great `(n - 1)`-subsphere (`Metric.IsGreatSubsphere 1 (n - 1) S`) if and only if
`S` is the zero locus on the sphere of a nonzero linear functional `φ : E →ₗ[ℝ] ℝ`. -/
theorem isGreatSubsphere_iff_exists_linearMap [FiniteDimensional ℝ E] {n : ℕ}
    (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = n + 1) (S : Set (Metric.sphere (0 : E) 1)) :
    Metric.IsGreatSubsphere 1 (n - 1) S ↔
      ∃ φ : E →ₗ[ℝ] ℝ, φ ≠ 0 ∧ S = {x : Metric.sphere (0 : E) 1 | φ (x : E) = 0} := by
  rw [Metric.isGreatSubsphere_iff]
  constructor
  · rintro ⟨W, hWdim, rfl⟩
    have hcodim : Module.finrank ℝ (E ⧸ W) = 1 := by
      have hsum := Submodule.finrank_quotient_add_finrank W
      omega
    let e : (E ⧸ W) ≃ₗ[ℝ] ℝ :=
      LinearEquiv.ofFinrankEq (E ⧸ W) ℝ (by rw [hcodim, Module.finrank_self])
    let φ : E →ₗ[ℝ] ℝ := e.toLinearMap.comp (Submodule.mkQ W)
    have hker : LinearMap.ker φ = W := by ext v; simp [φ]
    have hφ : φ ≠ 0 := by
      intro h0
      have htop : W = ⊤ := by rw [← hker, h0, LinearMap.ker_zero]
      rw [htop, finrank_top, hdim] at hWdim
      omega
    refine ⟨φ, hφ, ?_⟩
    ext x; simp [← hker]
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨LinearMap.ker φ, ?_, rfl⟩
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, φ v₀ ≠ 0 := by
      by_contra h; push Not at h; exact hφ (LinearMap.ext h)
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hrng : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      have hle : Module.finrank ℝ (LinearMap.range φ) ≤ 1 :=
        (Submodule.finrank_le _).trans_eq (Module.finrank_self ℝ)
      have hpos : 0 < Module.finrank ℝ (LinearMap.range φ) := by
        rw [Module.finrank_pos_iff]
        refine ⟨⟨⟨φ v₀, ⟨v₀, rfl⟩⟩, 0, fun h0 ↦ hv₀ (congrArg Subtype.val h0)⟩⟩
      omega
    omega

private lemma inner_eq_of_isometry_sphere {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {S : Set (Metric.sphere (0 : E) 1)}
    (f : Metric.sphere (0 : F) 1 ≃ᵢ S) (p q : Metric.sphere (0 : F) 1) :
    ⟪((f p).1 : E), ((f q).1 : E)⟫ = ⟪(p : F), (q : F)⟫ := by
  have hd : dist (f p) (f q) = dist p q := f.dist_eq p q
  simp only [Subtype.dist_eq, dist_eq_norm] at hd
  have hsq : ‖((f p).1 : E) - ((f q).1 : E)‖ ^ 2 = ‖(p : F) - (q : F)‖ ^ 2 := by rw [hd]
  rw [norm_sub_sq_real, norm_sub_sq_real,
    norm_eq_of_mem_sphere (f p).1, norm_eq_of_mem_sphere (f q).1,
    norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q] at hsq
  linarith

private lemma isGreatSubsphere_of_isometryEquiv {n : ℕ} (hn : 1 ≤ n)
    {S : Set (Metric.sphere (0 : E) 1)}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵢ S) :
    Metric.IsGreatSubsphere 1 (n - 1) S := by
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  let x : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun i ↦
    ⟨b i, mem_sphere_zero_iff_norm.2 (b.orthonormal.1 i)⟩
  let v : Fin n → E := fun i ↦ ((f (x i)).1 : E)
  have hv_orth : Orthonormal ℝ v := by
    refine ⟨fun i ↦ norm_eq_of_mem_sphere (f (x i)).1, fun i j hij ↦ ?_⟩
    change ⟪((f (x i)).1 : E), ((f (x j)).1 : E)⟫ = 0
    rw [inner_eq_of_isometry_sphere f (x i) (x j)]
    exact b.orthonormal.2 hij
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hWdim : Module.finrank ℝ W = (n - 1) + 1 := by
    rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
    omega
  have hvv : ∀ i j : Fin n, ⟪v i, v j⟫ = if i = j then 1 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [hv_orth.1 i]
    · simp [hv_orth.2 hij, hij]
  have hfp_eq : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ((f p).1 : E) = ∑ i : Fin n, ⟪(p : EuclideanSpace ℝ (Fin n)), b i⟫ • v i := by
    intro p
    let z : E := ((f p).1 : E) - ∑ i : Fin n, ⟪(p : EuclideanSpace ℝ (Fin n)), b i⟫ • v i
    have hz_inner : ⟪z, z⟫ = 0 := by
      have hp_repr : ∑ i : Fin n, ⟪(p : EuclideanSpace ℝ (Fin n)), b i⟫ • b i =
          (p : EuclideanSpace ℝ (Fin n)) := by
        simpa [b.repr_apply_apply, real_inner_comm] using b.sum_repr (p : EuclideanSpace ℝ (Fin n))
      have hp_norm_sq : ∑ i : Fin n, ⟪(p : EuclideanSpace ℝ (Fin n)), b i⟫ ^ 2 = 1 := by
        have h1 : ⟪(p : EuclideanSpace ℝ (Fin n)),
            ∑ i : Fin n, ⟪(p : EuclideanSpace ℝ (Fin n)), b i⟫ • b i⟫ = 1 := by
          rw [hp_repr, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
        simpa [inner_sum, real_inner_smul_right, sq] using h1
      have hfv : ∀ i : Fin n, ⟪((f p).1 : E), v i⟫ = ⟪(p : EuclideanSpace ℝ (Fin n)), b i⟫ :=
        fun i ↦ inner_eq_of_isometry_sphere f p (x i)
      have hsum_v : ⟪∑ i : Fin n, ⟪(p : EuclideanSpace ℝ (Fin n)), b i⟫ • v i,
          ∑ j : Fin n, ⟪(p : EuclideanSpace ℝ (Fin n)), b j⟫ • v j⟫ = 1 := by
        simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
          hvv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← sq]
        exact hp_norm_sq
      have hcross : ⟪((f p).1 : E),
          ∑ i : Fin n, ⟪(p : EuclideanSpace ℝ (Fin n)), b i⟫ • v i⟫ = 1 := by
        simp only [inner_sum, real_inner_smul_right, hfv, ← sq]
        exact hp_norm_sq
      have hcross' : ⟪∑ i : Fin n, ⟪(p : EuclideanSpace ℝ (Fin n)), b i⟫ • v i,
          ((f p).1 : E)⟫ = 1 := by rw [real_inner_comm]; exact hcross
      dsimp only [z]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (f p).1, one_pow,
        hcross, hcross', hsum_v]
      ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz_inner)
  rw [Metric.isGreatSubsphere_iff]
  refine ⟨W, hWdim, ?_⟩
  ext q
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hqS
    obtain ⟨p, hp⟩ := f.surjective ⟨q, hqS⟩
    have hq_eq : (q : E) = ((f p).1 : E) := congrArg (fun r : S ↦ (r.1 : E)) hp.symm
    rw [hq_eq, hfp_eq p]
    exact Submodule.sum_mem W fun i _ ↦ W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hqW
    rw [Submodule.mem_span_range_iff_exists_fun] at hqW
    obtain ⟨c, hc⟩ := hqW
    let u : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n, c i • b i
    have hbb : ∀ i j : Fin n, ⟪b i, b j⟫ = if i = j then 1 else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [b.orthonormal.1 i]
      · simp [b.orthonormal.2 hij, hij]
    have hu_norm : ‖u‖ = 1 := by
      have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin n, c i ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [u]
        simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
          hbb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← sq]
      have hq_sq : ‖(q : E)‖ ^ 2 = ∑ i : Fin n, c i ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← hc]
        simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
          hvv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← sq]
      rw [norm_eq_of_mem_sphere q, one_pow] at hq_sq
      nlinarith [norm_nonneg u]
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨u, mem_sphere_zero_iff_norm.2 hu_norm⟩
    have hfp_q : (f p).1 = q := by
      apply Subtype.ext
      rw [hfp_eq p, ← hc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hu_coord : ⟪u, b i⟫ = c i := by
        dsimp only [u]
        rw [sum_inner]
        simp only [real_inner_smul_left, hbb, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      change ⟪u, b i⟫ • v i = c i • v i
      rw [hu_coord]
    rw [← hfp_q]
    exact (f p).2

/-- A subset `S` of the unit sphere in an inner product space `E` (`1 ≤ n`) is a great
`(n - 1)`-subsphere (`Metric.IsGreatSubsphere 1 (n - 1) S`) if and only if it is isometric
(for the ambient Euclidean metric) to `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
theorem isGreatSubsphere_iff_nonempty_isometryEquiv {n : ℕ}
    (hn : 1 ≤ n) (S : Set (Metric.sphere (0 : E) 1)) :
    Metric.IsGreatSubsphere 1 (n - 1) S ↔
      Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵢ S) := by
  constructor
  · intro hS
    obtain ⟨W, hW, rfl⟩ := Metric.isGreatSubsphere_iff.mp hS
    have hW' : Module.finrank ℝ W = n := by omega
    have : FiniteDimensional ℝ W := Module.finite_of_finrank_eq_succ hW
    let eW : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] W :=
      ((stdOrthonormalBasis ℝ W).reindex (finCongr hW')).repr.symm
    let eS : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃
        {p : Metric.sphere (0 : E) 1 // (p : E) ∈ W} :=
      { toFun := fun x ↦ ⟨⟨(eW x.1 : E), by
          rw [mem_sphere_zero_iff_norm, Submodule.norm_coe, eW.norm_map,
            norm_eq_of_mem_sphere x]⟩, (eW x.1).2⟩
        invFun := fun p ↦ ⟨eW.symm ⟨(p.1 : E), p.2⟩, by
          rw [mem_sphere_zero_iff_norm, eW.symm.norm_map]
          exact norm_eq_of_mem_sphere p.1⟩
        left_inv := fun x ↦ Subtype.ext (by simp)
        right_inv := fun p ↦ Subtype.ext (Subtype.ext (by simp)) }
    refine ⟨⟨eS, Isometry.of_dist_eq fun x y ↦ ?_⟩⟩
    change dist (eW x.1) (eW y.1) = dist x.1 y.1
    exact eW.dist_map x.1 y.1
  · rintro ⟨f⟩
    exact isGreatSubsphere_of_isometryEquiv hn f

/-- A subset `S` of the unit sphere in an inner product space `E` (`1 ≤ n`) is a great
`(n - 1)`-subsphere if and only if there is a bijection from
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` onto `S` preserving intrinsic spherical distance
`Metric.sphericalDist 1`. -/
theorem isGreatSubsphere_iff_exists_sphericalDist_isometry {n : ℕ}
    (hn : 1 ≤ n) (S : Set (Metric.sphere (0 : E) 1)) :
    Metric.IsGreatSubsphere 1 (n - 1) S ↔
      ∃ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ S,
        ∀ x y, Metric.sphericalDist 1 (e x).1 (e y).1 = Metric.sphericalDist 1 x y := by
  rw [isGreatSubsphere_iff_nonempty_isometryEquiv hn S]
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toEquiv, fun x y ↦ ?_⟩
    have hcos : Real.cos (Metric.sphericalDist 1 (f x).1 (f y).1) =
        Real.cos (Metric.sphericalDist 1 x y) := by
      rw [cos_sphericalDist_one, cos_sphericalDist_one]
      exact inner_eq_of_isometry_sphere f x y
    exact Real.injOn_cos
      ⟨Metric.sphericalDist_nonneg zero_le_one _ _,
        (Metric.sphericalDist_le_mul_pi zero_le_one _ _).trans_eq (one_mul Real.pi)⟩
      ⟨Metric.sphericalDist_nonneg zero_le_one _ _,
        (Metric.sphericalDist_le_mul_pi zero_le_one _ _).trans_eq (one_mul Real.pi)⟩
      hcos
  · rintro ⟨e, he⟩
    refine ⟨⟨e, Isometry.of_dist_eq fun x y ↦ ?_⟩⟩
    simp only [Subtype.dist_eq, dist_eq_norm]
    have hcos : ⟪((e x).1 : E), ((e y).1 : E)⟫ =
        ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ := by
      rw [← cos_sphericalDist_one, ← cos_sphericalDist_one, he x y]
    have hsq : ‖((e x).1 : E) - ((e y).1 : E)‖ ^ 2 =
        ‖(x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real,
        norm_eq_of_mem_sphere (e x).1, norm_eq_of_mem_sphere (e y).1,
        norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, hcos]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For any two linearly independent unit vectors `x, y : Metric.sphere (0 : E) 1`, the great
circle `sphericalGreatCircle x y` is a great `1`-subsphere (`Metric.IsGreatSubsphere 1 1`). -/
theorem isGreatSubsphere_sphericalGreatCircle {x y : Metric.sphere (0 : E) 1}
    (hxy : LinearIndependent ℝ ![(x : E), (y : E)]) :
    Metric.IsGreatSubsphere 1 1 (sphericalGreatCircle x y) := by
  have hrange : Set.range ![(x : E), (y : E)] = ({(x : E), (y : E)} : Set E) := by
    ext z
    simp
    tauto
  have hWdim : Module.finrank ℝ (Submodule.span ℝ ({(x : E), (y : E)} : Set E)) = 1 + 1 := by
    rw [← hrange, finrank_span_eq_card hxy, Fintype.card_fin]
  exact Metric.isGreatSubsphere_of_finrank_eq 1 hWdim

/-- For any two linearly independent unit vectors `x, y : Metric.sphere (0 : E) 1`, the great
circle `sphericalGreatCircle x y` is isometric to `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`,
matching Lassak's definition of a spherical line. -/
theorem sphericalGreatCircle_isometric_sphere_one {x y : Metric.sphere (0 : E) 1}
    (hxy : LinearIndependent ℝ ![(x : E), (y : E)]) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ᵢ sphericalGreatCircle x y) := by
  have hrange : Set.range ![(x : E), (y : E)] = ({(x : E), (y : E)} : Set E) := by
    ext z
    simp
    tauto
  have hWdim : Module.finrank ℝ (Submodule.span ℝ ({(x : E), (y : E)} : Set E)) = 1 + 1 := by
    rw [← hrange, finrank_span_eq_card hxy, Fintype.card_fin]
  exact ⟨(Metric.greatSubsphereIsometryEquivSphere 1 (k := 1) _ hWdim).symm⟩

/-- On the great circle through two linearly independent unit vectors `aᵢ, aⱼ`, if `b ≠ aⱼ`,
`Metric.sphericalDist 1 aᵢ b < Real.pi`, and `aⱼ` lies on the spherical arc `aᵢ b`
(`IsSphericalBetween aᵢ aⱼ b`), then
`b = -(sin |b aⱼ| / sin |aᵢ aⱼ|) • aᵢ + (sin |aᵢ b| / sin |aᵢ aⱼ|) • aⱼ`. -/
theorem spherical_between_formula {aᵢ aⱼ b : Metric.sphere (0 : E) 1}
    (hind : LinearIndependent ℝ ![(aᵢ : E), (aⱼ : E)])
    (hgc : b ∈ sphericalGreatCircle aᵢ aⱼ)
    (hbj : b ≠ aⱼ)
    (hlt_pi : Metric.sphericalDist 1 aᵢ b < Real.pi)
    (hbet : IsSphericalBetween aᵢ aⱼ b) :
    (b : E) =
      -(Real.sin (Metric.sphericalDist 1 b aⱼ) / Real.sin (Metric.sphericalDist 1 aᵢ aⱼ)) •
          (aᵢ : E) +
        (Real.sin (Metric.sphericalDist 1 aᵢ b) / Real.sin (Metric.sphericalDist 1 aᵢ aⱼ)) •
          (aⱼ : E) := by
  have hij_ne : aᵢ ≠ aⱼ := fun h ↦
    hind.ne_zero 0 (by
      have h01 := hind.injective
        (by simp [h] : (![(aᵢ : E), (aⱼ : E)] 0) = (![(aᵢ : E), (aⱼ : E)] 1))
      exact absurd h01 (by decide))
  have htheta_pos : 0 < Metric.sphericalDist 1 aᵢ aⱼ := by
    rcases eq_or_lt_of_le (Metric.sphericalDist_nonneg zero_le_one aᵢ aⱼ) with h0 | hpos
    · have hcos1 : ⟪(aᵢ : E), (aⱼ : E)⟫ = 1 := by
        rw [← cos_sphericalDist_one, ← h0, Real.cos_zero]
      exact False.elim (hij_ne (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
        (norm_eq_of_mem_sphere aᵢ) (norm_eq_of_mem_sphere aⱼ)).mp hcos1)))
    · exact hpos
  have hphi_pos : 0 < Metric.sphericalDist 1 aⱼ b := by
    rcases eq_or_lt_of_le (Metric.sphericalDist_nonneg zero_le_one aⱼ b) with h0 | hpos
    · have hcos1 : ⟪(aⱼ : E), (b : E)⟫ = 1 := by
        rw [← cos_sphericalDist_one, ← h0, Real.cos_zero]
      exact False.elim (hbj (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
        (norm_eq_of_mem_sphere aⱼ) (norm_eq_of_mem_sphere b)).mp hcos1).symm))
    · exact hpos
  have htheta_lt_pi : Metric.sphericalDist 1 aᵢ aⱼ < Real.pi := by
    have : Metric.sphericalDist 1 aᵢ aⱼ + Metric.sphericalDist 1 aⱼ b =
        Metric.sphericalDist 1 aᵢ b := hbet
    linarith
  have hsin_theta : 0 < Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) :=
    Real.sin_pos_of_pos_of_lt_pi htheta_pos htheta_lt_pi
  have hsp : (b : E) ∈ Submodule.span ℝ ({(aᵢ : E), (aⱼ : E)} : Set E) := hgc
  rw [Submodule.mem_span_pair] at hsp
  obtain ⟨α, β, hab⟩ := hsp
  have h1 : α + β * Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) =
      Real.cos (Metric.sphericalDist 1 aᵢ b) := by
    have hi := congrArg (fun v : E ↦ ⟪v, (aᵢ : E)⟫) hab
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, one_pow, mul_one] at hi
    rw [cos_sphericalDist_one, cos_sphericalDist_one,
      ← real_inner_comm (x := (aᵢ : E)) (y := (aⱼ : E)),
      ← real_inner_comm (x := (aᵢ : E)) (y := (b : E))]
    exact hi
  have h2 : α * Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) + β =
      Real.cos (Metric.sphericalDist 1 aⱼ b) := by
    have hj := congrArg (fun v : E ↦ ⟪v, (aⱼ : E)⟫) hab
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, one_pow, mul_one] at hj
    rw [cos_sphericalDist_one, cos_sphericalDist_one,
      ← real_inner_comm (x := (aⱼ : E)) (y := (b : E))]
    exact hj
  have hb_sum : Metric.sphericalDist 1 aᵢ b =
      Metric.sphericalDist 1 aᵢ aⱼ + Metric.sphericalDist 1 aⱼ b := hbet.symm
  have hcos_sum : Real.cos (Metric.sphericalDist 1 aᵢ b) =
      Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) * Real.cos (Metric.sphericalDist 1 aⱼ b) -
        Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) * Real.sin (Metric.sphericalDist 1 aⱼ b) := by
    rw [hb_sum, Real.cos_add]
  have hsin_sum : Real.sin (Metric.sphericalDist 1 aᵢ b) =
      Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) * Real.cos (Metric.sphericalDist 1 aⱼ b) +
        Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) * Real.sin (Metric.sphericalDist 1 aⱼ b) := by
    rw [hb_sum, Real.sin_add]
  have hpyth : Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) ^ 2 +
      Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have halpha_sq : α * Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) ^ 2 =
      -Real.sin (Metric.sphericalDist 1 aⱼ b) * Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) := by
    calc α * Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) ^ 2
        = (α + β * Real.cos (Metric.sphericalDist 1 aᵢ aⱼ)) -
            (α * Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) + β) *
              Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) +
            α * (Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) ^ 2 +
              Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) ^ 2 - 1) := by ring
      _ = Real.cos (Metric.sphericalDist 1 aᵢ b) -
            Real.cos (Metric.sphericalDist 1 aⱼ b) *
              Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) := by rw [h1, h2, hpyth]; ring
      _ = (Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) * Real.cos (Metric.sphericalDist 1 aⱼ b) -
            Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) * Real.sin (Metric.sphericalDist 1 aⱼ b)) -
            Real.cos (Metric.sphericalDist 1 aⱼ b) *
              Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) := by rw [hcos_sum]
      _ = -Real.sin (Metric.sphericalDist 1 aⱼ b) * Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) := by
          ring
  have hbeta_sq : β * Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) ^ 2 =
      Real.sin (Metric.sphericalDist 1 aᵢ b) * Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) := by
    calc β * Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) ^ 2
        = (α * Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) + β) -
            (α + β * Real.cos (Metric.sphericalDist 1 aᵢ aⱼ)) *
              Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) +
            β * (Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) ^ 2 +
              Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) ^ 2 - 1) := by ring
      _ = Real.cos (Metric.sphericalDist 1 aⱼ b) -
            Real.cos (Metric.sphericalDist 1 aᵢ b) *
              Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) := by rw [h1, h2, hpyth]; ring
      _ = Real.cos (Metric.sphericalDist 1 aⱼ b) *
            (Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) ^ 2 +
              Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) ^ 2) -
            (Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) * Real.cos (Metric.sphericalDist 1 aⱼ b) -
              Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) * Real.sin (Metric.sphericalDist 1 aⱼ b)) *
              Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) := by rw [hpyth, hcos_sum]; ring
      _ = (Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) * Real.cos (Metric.sphericalDist 1 aⱼ b) +
            Real.cos (Metric.sphericalDist 1 aᵢ aⱼ) * Real.sin (Metric.sphericalDist 1 aⱼ b)) *
            Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) := by ring
      _ = Real.sin (Metric.sphericalDist 1 aᵢ b) * Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) := by
          rw [← hsin_sum]
  have halpha : α =
      -(Real.sin (Metric.sphericalDist 1 b aⱼ) / Real.sin (Metric.sphericalDist 1 aᵢ aⱼ)) := by
    rw [Metric.sphericalDist_comm 1 b aⱼ, ← neg_div, eq_div_iff hsin_theta.ne']
    exact mul_right_cancel₀ hsin_theta.ne' (by linear_combination halpha_sq)
  have hbeta : β =
      Real.sin (Metric.sphericalDist 1 aᵢ b) / Real.sin (Metric.sphericalDist 1 aᵢ aⱼ) := by
    rw [eq_div_iff hsin_theta.ne']
    exact mul_right_cancel₀ hsin_theta.ne' (by linear_combination hbeta_sq)
  rw [← hab, halpha, hbeta]

/-- **Proposition 2 (Spherical Case)** (Lassak, `arXiv:2104.06343`, Section 3):
Let $a_1, \dots, a_{n+1} \in S^n \subset E^{n+1}$ (`1 ≤ n`, `dim E = n + 1`) be independent points
(meaning $A \cup \{0\}$ is affinely independent in $E^{n+1}$, i.e. $a_1, \dots, a_{n+1}$ are
linearly independent). For each $i < j$, let $b_{ij}$ be a point on the great circle $L_{ij}$
through $a_i, a_j$ with $b_{ij} \neq a_i, a_j$, $b_{ij} \neq -a_i$, and $a_j$ lying on the
spherical arc $a_i b_{ij}$, and let $\lambda_{ij} = \sin |a_i b_{ij}| / \sin |b_{ij} a_j|$.
Then the $n(n+1)/2$ points $b_{ij}$ lie in a single great subsphere of $S^n$ if and only if
$\lambda_{ij}^{-1}\lambda_{ik}\lambda_{jk}^{-1} = 1$ for all $i < j < k$. -/
theorem proposition_2_sphere [FiniteDimensional ℝ E] {n : ℕ}
    (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = n + 1)
    {a : Fin (n + 1) → Metric.sphere (0 : E) 1}
    (ha : AffineIndependent ℝ
      (fun x : Option (Fin (n + 1)) ↦ Option.elim x (0 : E) (fun i ↦ (a i : E))))
    {b : ∀ (i j : Fin (n + 1)), i < j → Metric.sphere (0 : E) 1}
    (hb_gc : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ sphericalGreatCircle (a i) (a j))
    (hb_ne_left : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ≠ a i)
    (hb_ne_right : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ≠ a j)
    (hb_not_opp : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ≠ -a i)
    (hb_bet : ∀ (i j : Fin (n + 1)) (hij : i < j), IsSphericalBetween (a i) (a j) (b i j hij)) :
    let lam : ∀ (i j : Fin (n + 1)), i < j → ℝ := fun i j hij ↦
      sphericalRatio (a i) (b i j hij) (a j)
    (∃ S : Set (Metric.sphere (0 : E) 1), Metric.IsGreatSubsphere 1 (n - 1) S ∧
      ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ S) ↔
      ∀ (i j k : Fin (n + 1)) (hij : i < j) (hjk : j < k),
        (lam i j hij)⁻¹ * lam i k (hij.trans hjk) * (lam j k hjk)⁻¹ = 1 := by
  intro lam
  have hb_lt_pi : ∀ (i j : Fin (n + 1)) (hij : i < j),
      Metric.sphericalDist 1 (a i) (b i j hij) < Real.pi := fun i j hij ↦
    (sphericalDist_one_lt_pi_iff (a i) (b i j hij)).mpr (hb_not_opp i j hij)
  have hlind : LinearIndependent ℝ (fun i ↦ (a i : E)) :=
    (independent_union_zero_iff_linearIndependent _).mp ha
  have hpair_ind : ∀ (i j : Fin (n + 1)), i < j →
      LinearIndependent ℝ ![(a i : E), (a j : E)] := by
    intro i j hij
    have hcomp := hlind.comp (![i, j] : Fin 2 → Fin (n + 1)) fun x y h ↦ by
      fin_cases x <;> fin_cases y <;> simp_all [hij.ne, hij.ne.symm]
    convert hcomp using 1
    ext k; fin_cases k <;> rfl
  have hformula : ∀ (i j : Fin (n + 1)) (hij : i < j),
      (b i j hij : E) =
        -(Real.sin (Metric.sphericalDist 1 (b i j hij) (a j)) /
            Real.sin (Metric.sphericalDist 1 (a i) (a j))) • (a i : E) +
          (Real.sin (Metric.sphericalDist 1 (a i) (b i j hij)) /
            Real.sin (Metric.sphericalDist 1 (a i) (a j))) • (a j : E) := fun i j hij ↦
    spherical_between_formula (hpair_ind i j hij) (hb_gc i j hij)
      (hb_ne_right i j hij) (hb_lt_pi i j hij) (hb_bet i j hij)
  have hsin_ab_pos : ∀ (i j : Fin (n + 1)) (hij : i < j),
      0 < Real.sin (Metric.sphericalDist 1 (a i) (b i j hij)) := by
    intro i j hij
    apply Real.sin_pos_of_pos_of_lt_pi _ (hb_lt_pi i j hij)
    rcases eq_or_lt_of_le (Metric.sphericalDist_nonneg zero_le_one (a i) (b i j hij)) with
      h0 | hpos
    · have hcos1 : ⟪(a i : E), (b i j hij : E)⟫ = 1 := by
        rw [← cos_sphericalDist_one, ← h0, Real.cos_zero]
      exact False.elim (hb_ne_left i j hij (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
        (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)).mp hcos1).symm))
    · exact hpos
  have hsin_bj_pos : ∀ (i j : Fin (n + 1)) (hij : i < j),
      0 < Real.sin (Metric.sphericalDist 1 (b i j hij) (a j)) := by
    intro i j hij
    have hlt : Metric.sphericalDist 1 (b i j hij) (a j) < Real.pi := by
      have hb : Metric.sphericalDist 1 (a i) (a j) + Metric.sphericalDist 1 (a j) (b i j hij) =
          Metric.sphericalDist 1 (a i) (b i j hij) := hb_bet i j hij
      rw [Metric.sphericalDist_comm 1 (b i j hij) (a j)]
      linarith [Metric.sphericalDist_nonneg zero_le_one (a i) (a j), hb_lt_pi i j hij]
    apply Real.sin_pos_of_pos_of_lt_pi _ hlt
    rcases eq_or_lt_of_le (Metric.sphericalDist_nonneg zero_le_one (b i j hij) (a j)) with
      h0 | hpos
    · have hcos1 : ⟪(b i j hij : E), (a j : E)⟫ = 1 := by
        rw [← cos_sphericalDist_one, ← h0, Real.cos_zero]
      exact False.elim (hb_ne_right i j hij (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
        (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)).mp hcos1)))
    · exact hpos
  have hsin_ij_pos : ∀ (i j : Fin (n + 1)) (hij : i < j),
      0 < Real.sin (Metric.sphericalDist 1 (a i) (a j)) := by
    intro i j hij
    have hlt : Metric.sphericalDist 1 (a i) (a j) < Real.pi := by
      have hb : Metric.sphericalDist 1 (a i) (a j) + Metric.sphericalDist 1 (a j) (b i j hij) =
          Metric.sphericalDist 1 (a i) (b i j hij) := hb_bet i j hij
      linarith [Metric.sphericalDist_nonneg zero_le_one (a j) (b i j hij), hb_lt_pi i j hij]
    apply Real.sin_pos_of_pos_of_lt_pi _ hlt
    rcases eq_or_lt_of_le (Metric.sphericalDist_nonneg zero_le_one (a i) (a j)) with h0 | hpos
    · have hcos1 : ⟪(a i : E), (a j : E)⟫ = 1 := by
        rw [← cos_sphericalDist_one, ← h0, Real.cos_zero]
      exact False.elim (hlind.injective.ne hij.ne ((inner_eq_one_iff_of_norm_eq_one
        (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)).mp hcos1))
    · exact hpos
  have hlam_ne_zero : ∀ (i j : Fin (n + 1)) (hij : i < j), lam i j hij ≠ 0 := fun i j hij ↦
    (div_pos (hsin_ab_pos i j hij) (hsin_bj_pos i j hij)).ne'
  rw [← exists_real_ratio_div_eq_iff lam hlam_ne_zero]
  constructor
  · rintro ⟨S, hS, hbS⟩
    obtain ⟨φ, hφ, rfl⟩ := (isGreatSubsphere_iff_exists_linearMap hn hdim S).mp hS
    have hker_step : ∀ (i j : Fin (n + 1)) (hij : i < j),
        φ (a i : E) = lam i j hij * φ (a j : E) := by
      intro i j hij
      have hfb : φ (b i j hij : E) = 0 := hbS i j hij
      have heq := congrArg φ (hformula i j hij)
      rw [hfb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at heq
      have hs1 := hsin_ij_pos i j hij
      have hs2 := hsin_bj_pos i j hij
      dsimp only [lam]
      rw [sphericalRatio_def, div_mul_eq_mul_div, eq_div_iff hs2.ne']
      have heq' : -(Real.sin (Metric.sphericalDist 1 (b i j hij) (a j)) * φ (a i : E)) +
          Real.sin (Metric.sphericalDist 1 (a i) (b i j hij)) * φ (a j : E) = 0 := by
        have hmul := congrArg (· * Real.sin (Metric.sphericalDist 1 (a i) (a j))) heq.symm
        simp only [zero_mul, add_mul, neg_mul] at hmul
        field_simp [hs1.ne'] at hmul
        linarith
      linarith
    have hfa_ne : ∀ m : Fin (n + 1), φ (a m : E) ≠ 0 := by
      intro m hfm
      have hall0 : ∀ j : Fin (n + 1), φ (a j : E) = 0 := by
        intro j
        rcases lt_trichotomy m j with hmj | rfl | hjm
        · have hs := hker_step m j hmj
          rw [hfm] at hs
          exact (mul_eq_zero.mp hs.symm).resolve_left (hlam_ne_zero m j hmj)
        · exact hfm
        · have hs := hker_step j m hjm
          rw [hfm, mul_zero] at hs
          exact hs
      let bE : Module.Basis (Fin (n + 1)) ℝ E :=
        basisOfLinearIndependentOfCardEqFinrank hlind (by simp [hdim])
      apply hφ
      apply bE.ext
      intro i
      have hbi : bE i = (a i : E) := by
        dsimp only [bE]; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      rw [hbi, LinearMap.zero_apply]
      exact hall0 i
    refine ⟨fun i ↦ φ (a i : E), hfa_ne, fun i j hij ↦ ?_⟩
    rw [eq_div_iff (hfa_ne j)]
    exact (hker_step i j hij).symm
  · rintro ⟨c, hc, hdiv⟩
    let bE : Module.Basis (Fin (n + 1)) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank hlind (by simp [hdim])
    let φ : E →ₗ[ℝ] ℝ := bE.constr ℝ c
    have hφ_a : ∀ i : Fin (n + 1), φ (a i : E) = c i := by
      intro i
      have hbi : bE i = (a i : E) := by
        dsimp only [bE]; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      simp [φ, ← hbi]
    have hφ : φ ≠ 0 := by
      intro h0
      have h00 : φ (a 0 : E) = 0 := by rw [h0, LinearMap.zero_apply]
      rw [hφ_a 0] at h00
      exact hc 0 h00
    refine ⟨{x : Metric.sphere (0 : E) 1 | φ (x : E) = 0},
      (isGreatSubsphere_iff_exists_linearMap hn hdim _).mpr ⟨φ, hφ, rfl⟩,
      fun i j hij ↦ ?_⟩
    change φ (b i j hij : E) = 0
    rw [hformula i j hij, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hφ_a i, hφ_a j]
    have hs1 := hsin_ij_pos i j hij
    have hs2 := hsin_bj_pos i j hij
    have hci : c i = lam i j hij * c j := (div_eq_iff (hc j)).mp (hdiv i j hij).symm
    dsimp only [lam] at hci
    rw [sphericalRatio_def] at hci
    have hcross : Real.sin (Metric.sphericalDist 1 (b i j hij) (a j)) * c i =
        Real.sin (Metric.sphericalDist 1 (a i) (b i j hij)) * c j := by
      calc Real.sin (Metric.sphericalDist 1 (b i j hij) (a j)) * c i
          = Real.sin (Metric.sphericalDist 1 (b i j hij) (a j)) *
              ((Real.sin (Metric.sphericalDist 1 (a i) (b i j hij)) /
                Real.sin (Metric.sphericalDist 1 (b i j hij) (a j))) * c j) := by rw [hci]
        _ = Real.sin (Metric.sphericalDist 1 (a i) (b i j hij)) * c j := by field_simp [hs2.ne']
    field_simp [hs1.ne']
    linarith

end Spherical

/-! ### Counterexample to Literal Geodesic-Distance Ratios on $S^2$ -/

section Counterexample

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def stdSphericalBasis (i : Fin 3) : Metric.sphere (0 : E3) 1 :=
  ⟨EuclideanSpace.single i (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩

private def extSphericalMid (i j : Fin 3) (hij : i < j) : Metric.sphere (0 : E3) 1 :=
  ⟨(1 / Real.sqrt 2) •
      (-(stdSphericalBasis i : E3) + (stdSphericalBasis j : E3)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm_sq : ‖-(stdSphericalBasis i : E3) + (stdSphericalBasis j : E3)‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [stdSphericalBasis, inner_add_left, inner_add_right, inner_neg_left,
        inner_neg_right, EuclideanSpace.inner_single_left, PiLp.single_apply, hij.ne,
        hij.ne.symm, ↓reduceIte]
      norm_num
    have hnorm : ‖-(stdSphericalBasis i : E3) + (stdSphericalBasis j : E3)‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
    rw [hnorm, one_div_mul_cancel (by positivity)]⟩

private lemma dist_std_std {i j : Fin 3} (hij : i < j) :
    Metric.sphericalDist 1 (stdSphericalBasis i) (stdSphericalBasis j) = Real.pi / 2 := by
  have hcos : Real.cos (Metric.sphericalDist 1 (stdSphericalBasis i) (stdSphericalBasis j)) =
      Real.cos (Real.pi / 2) := by
    rw [cos_sphericalDist_one, Real.cos_pi_div_two]
    simp [stdSphericalBasis, EuclideanSpace.inner_single_left, hij.ne.symm]
  exact Real.injOn_cos
    ⟨Metric.sphericalDist_nonneg zero_le_one _ _,
      (Metric.sphericalDist_le_mul_pi zero_le_one _ _).trans_eq (one_mul Real.pi)⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos

private lemma dist_right_mid {i j : Fin 3} (hij : i < j) :
    Metric.sphericalDist 1 (stdSphericalBasis j) (extSphericalMid i j hij) = Real.pi / 4 := by
  have hcos : Real.cos (Metric.sphericalDist 1 (stdSphericalBasis j) (extSphericalMid i j hij)) =
      Real.cos (Real.pi / 4) := by
    rw [cos_sphericalDist_one, Real.cos_pi_div_four]
    change ⟪EuclideanSpace.single j (1 : ℝ),
      (1 / Real.sqrt 2) • (-EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))⟫ =
      Real.sqrt 2 / 2
    rw [real_inner_smul_right, inner_add_right, inner_neg_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [hij.ne.symm]
    field_simp
    norm_num
  exact Real.injOn_cos
    ⟨Metric.sphericalDist_nonneg zero_le_one _ _,
      (Metric.sphericalDist_le_mul_pi zero_le_one _ _).trans_eq (one_mul Real.pi)⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos

private lemma dist_left_mid {i j : Fin 3} (hij : i < j) :
    Metric.sphericalDist 1 (stdSphericalBasis i) (extSphericalMid i j hij) = 3 * Real.pi / 4 := by
  have hcos : Real.cos (Metric.sphericalDist 1 (stdSphericalBasis i) (extSphericalMid i j hij)) =
      Real.cos (3 * Real.pi / 4) := by
    rw [cos_sphericalDist_one]
    have hcos34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      have h1 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]
    rw [hcos34]
    change ⟪EuclideanSpace.single i (1 : ℝ),
      (1 / Real.sqrt 2) • (-EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))⟫ =
      -(Real.sqrt 2 / 2)
    rw [real_inner_smul_right, inner_add_right, inner_neg_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [hij.ne]
    field_simp
    norm_num
  exact Real.injOn_cos
    ⟨Metric.sphericalDist_nonneg zero_le_one _ _,
      (Metric.sphericalDist_le_mul_pi zero_le_one _ _).trans_eq (one_mul Real.pi)⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos

/-- **Sharpness of `sphericalRatio` vs. literal geodesic distance ratio on $S^2$**:
For the standard orthonormal vertices $a_0 = e_0, a_1 = e_1, a_2 = e_2 \in S^2 \subset \mathbb{R}^3$
and $b_{ij} = \frac{1}{\sqrt{2}}(-a_i + a_j)$ ($0 \le i < j \le 2$), all hypotheses of
`proposition_2_sphere` hold, $b_{01}, b_{12}, b_{02}$ lie on the great circle $\{x \in S^2 \mid
x_0 + x_1 + x_2 = 0\}$, and the sine ratio `sphericalRatio` has triple product $1$, whereas the
literal geodesic-distance ratio $|a_i b_{ij}| / |b_{ij} a_j|$ equals $3$ for every $i < j$ so its
triple product is $3^{-1} \cdot 3 \cdot 3^{-1} = 1/3 \neq 1$. -/
theorem spherical_literal_homothety_ratio_counterexample :
    ∃ (a : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (b : ∀ (i j : Fin 3), i < j → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      AffineIndependent ℝ (fun x : Option (Fin 3) ↦
        Option.elim x (0 : EuclideanSpace ℝ (Fin 3)) (fun i ↦ (a i : EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ (i j : Fin 3) (hij : i < j), b i j hij ∈ sphericalGreatCircle (a i) (a j)) ∧
      (∀ (i j : Fin 3) (hij : i < j), b i j hij ≠ a i) ∧
      (∀ (i j : Fin 3) (hij : i < j), b i j hij ≠ a j) ∧
      (∀ (i j : Fin 3) (hij : i < j), b i j hij ≠ -a i) ∧
      (∀ (i j : Fin 3) (hij : i < j), IsSphericalBetween (a i) (a j) (b i j hij)) ∧
      (∃ S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Metric.IsGreatSubsphere 1 1 S ∧
        ∀ (i j : Fin 3) (hij : i < j), b i j hij ∈ S) ∧
      (sphericalRatio (a 0) (b 0 1 (by decide)) (a 1))⁻¹ *
        sphericalRatio (a 0) (b 0 2 (by decide)) (a 2) *
        (sphericalRatio (a 1) (b 1 2 (by decide)) (a 2))⁻¹ = 1 ∧
      (∀ (i j : Fin 3) (hij : i < j),
        Metric.sphericalDist 1 (a i) (b i j hij) /
          Metric.sphericalDist 1 (b i j hij) (a j) = 3) ∧
      let r : ∀ (i j : Fin 3), i < j → ℝ := fun i j hij ↦
        Metric.sphericalDist 1 (a i) (b i j hij) / Metric.sphericalDist 1 (b i j hij) (a j)
      (r 0 1 (by decide))⁻¹ * r 0 2 (by decide) * (r 1 2 (by decide))⁻¹ ≠ 1 := by
  refine ⟨stdSphericalBasis, extSphericalMid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [independent_union_zero_iff_linearIndependent]
    have hfun : (fun i : Fin 3 ↦ (stdSphericalBasis i : E3)) =
        ⇑(EuclideanSpace.basisFun (Fin 3) ℝ) := by
      ext i j
      change (EuclideanSpace.single i (1 : ℝ)).ofLp j =
        ((EuclideanSpace.basisFun (Fin 3) ℝ) i).ofLp j
      rw [EuclideanSpace.basisFun_apply]
    rw [hfun]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.linearIndependent
  · intro i j hij
    rw [mem_sphericalGreatCircle, Submodule.mem_span_pair]
    refine ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2, ?_⟩
    change -(1 / Real.sqrt 2) • (stdSphericalBasis i : E3) +
      (1 / Real.sqrt 2) • (stdSphericalBasis j : E3) =
      (1 / Real.sqrt 2) • (-(stdSphericalBasis i : E3) + (stdSphericalBasis j : E3))
    module
  · intro i j hij h
    have hd := congrArg (Metric.sphericalDist 1 (stdSphericalBasis i)) h
    rw [dist_left_mid hij, Metric.sphericalDist_self zero_le_one] at hd
    linarith [Real.pi_pos]
  · intro i j hij h
    have hd := congrArg (Metric.sphericalDist 1 (stdSphericalBasis j)) h
    rw [dist_right_mid hij, Metric.sphericalDist_self zero_le_one] at hd
    linarith [Real.pi_pos]
  · intro i j hij h
    have hc := congrArg (fun x : Metric.sphere (0 : E3) 1 ↦ (x : E3).ofLp i) h
    change (1 / Real.sqrt 2) *
        (-(EuclideanSpace.single i (1 : ℝ)).ofLp i + (EuclideanSpace.single j (1 : ℝ)).ofLp i) =
      -(EuclideanSpace.single i (1 : ℝ)).ofLp i at hc
    simp only [PiLp.single_apply, hij.ne, ↓reduceIte] at hc
    have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
    have h1 : (1 / Real.sqrt 2) = 1 := by linarith
    have h2 : Real.sqrt 2 = 1 := by
      rw [one_div, inv_eq_one] at h1
      exact h1
    have hsq : Real.sqrt 2 ^ 2 = 1 ^ 2 := by rw [h2]
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · intro i j hij
    rw [isSphericalBetween_def, dist_std_std hij, dist_right_mid hij, dist_left_mid hij]
    ring
  · let φ : E3 →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v.ofLp 0 + v.ofLp 1 + v.ofLp 2
        map_add' := fun u v ↦ by simp; ring
        map_smul' := fun c v ↦ by simp; ring }
    have hφ : φ ≠ 0 := by
      intro h0
      have hv := LinearMap.congr_fun h0 (EuclideanSpace.single 0 1)
      simp [φ] at hv
    refine ⟨{x : Metric.sphere (0 : E3) 1 | φ (x : E3) = 0},
      (isGreatSubsphere_iff_exists_linearMap (n := 2) (by decide) (by simp) _).mpr ⟨φ, hφ, rfl⟩,
      fun i j hij ↦ ?_⟩
    change φ (extSphericalMid i j hij : E3) = 0
    dsimp only [φ, extSphericalMid, stdSphericalBasis]
    fin_cases i <;> fin_cases j <;> simp_all
  · have hsin_eq : ∀ (i j : Fin 3) (hij : i < j),
        sphericalRatio (stdSphericalBasis i) (extSphericalMid i j hij) (stdSphericalBasis j) =
          1 := by
      intro i j hij
      rw [sphericalRatio_def, Metric.sphericalDist_comm 1 (extSphericalMid i j hij) _,
        dist_left_mid hij, dist_right_mid hij]
      have hsin34 : Real.sin (3 * Real.pi / 4) = Real.sin (Real.pi / 4) := by
        have h1 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
        rw [h1, Real.sin_pi_sub]
      rw [hsin34, div_self (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])).ne']
    rw [hsin_eq 0 1 _, hsin_eq 0 2 _, hsin_eq 1 2 _]
    norm_num
  · intro i j hij
    rw [Metric.sphericalDist_comm 1 (extSphericalMid i j hij) _,
      dist_left_mid hij, dist_right_mid hij]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  · intro r
    have hr_eq : ∀ (i j : Fin 3) (hij : i < j), r i j hij = 3 := by
      intro i j hij
      dsimp only [r]
      rw [Metric.sphericalDist_comm 1 (extSphericalMid i j hij) _,
        dist_left_mid hij, dist_right_mid hij]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [hr_eq 0 1 _, hr_eq 0 2 _, hr_eq 1 2 _]
    norm_num

end Counterexample

end Papers.arxiv_2104_06343

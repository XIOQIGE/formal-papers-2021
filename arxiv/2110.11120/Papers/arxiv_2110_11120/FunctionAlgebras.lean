module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Cueto-Avellaneda, Daisuke Hirota,
   Takeshi Miura, Antonio M. Peralta, "Exploring new solutions to Tingley's problem for function
   algebras", arXiv:2110.11120, https://arxiv.org/abs/2110.11120. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11120.ChoquetBoundary
public import Papers.arxiv_2110_11120.Defs

/-!
# Tingley's Problem for Function Algebras: Peak-Set Invariance (`arXiv:2110.11120`, Section 2)

Formalization of Lemmas 2.2–2.11 (`\ref{lem1}`–`\ref{lem10}`) and the induced point and circle
maps `(α, φ)` on `𝕋 × Ch(A)` from Section 2 of Cueto-Avellaneda, Hirota, Miura, and Peralta (2021),
*Exploring new solutions to Tingley's problem for function algebras* (`arXiv:2110.11120`), proved
entirely under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_11120

open scoped ZeroAtInfty

section FunctionAlgebrasPart1

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Scalar multiplication of an element of the unit sphere `Metric.sphere (0 : A) 1` by
`lam : Circle`. -/
private noncomputable def circleSmulSphere {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    (lam : Circle) (f : Metric.sphere (0 : A) 1) : Metric.sphere (0 : A) 1 :=
  ⟨lam • (f : A), by
    rw [mem_sphere_zero_iff_norm, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
    exact norm_eq_of_mem_sphere f⟩

private lemma coe_circleSmulSphere {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    (lam : Circle) (f : Metric.sphere (0 : A) 1) :
    (circleSmulSphere lam f : A) = lam • (f : A) :=
  rfl

private lemma circleSmulSphere_apply {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    (lam : Circle) (f : Metric.sphere (0 : A) 1) (x : X) :
    ((circleSmulSphere lam f : A) : C₀(X, ℂ)) x =
      (lam : ℂ) * ((f : A) : C₀(X, ℂ)) x := by
  change ((lam : ℂ) • ((f : A) : C₀(X, ℂ))) x = _
  rw [smul_apply, smul_eq_mul]

private lemma norm_sub_le_two_of_mem_sphere {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    (f g : Metric.sphere (0 : A) 1) :
    dist f g ≤ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  calc ‖(f : A) - (g : A)‖ ≤ ‖(f : A)‖ + ‖(g : A)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [norm_eq_of_mem_sphere f, norm_eq_of_mem_sphere g]
    _ = 2 := by norm_num

private lemma norm_eval_le_one_of_mem_sphere {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    (f : Metric.sphere (0 : A) 1) (x : X) :
    ‖((f : A) : C₀(X, ℂ)) x‖ ≤ 1 := by
  calc ‖((f : A) : C₀(X, ℂ)) x‖ ≤ ‖((f : A) : C₀(X, ℂ))‖ :=
        ZeroAtInftyContinuousMap.norm_coe_le_norm _ x
    _ = ‖(f : A)‖ := rfl
    _ = 1 := norm_eq_of_mem_sphere f

/-- If `Metric.sphere (0 : A) 1` is inhabited, then the underlying space `X` is nonempty. -/
private lemma nonempty_of_mem_sphere {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    (f : Metric.sphere (0 : A) 1) : Nonempty X := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hf0 : ((f : A) : C₀(X, ℂ)) = 0 := by ext x; exact False.elim (hemp.false x)
  have hnorm : ‖(f : A)‖ = 0 := by
    change ‖((f : A) : C₀(X, ℂ))‖ = 0
    rw [hf0, norm_zero]
  have h1 : (1 : ℝ) = 0 := (norm_eq_of_mem_sphere f).symm.trans hnorm
  norm_num at h1

/-- Strict convexity at the boundary of the closed unit disk in `ℂ`: if `‖z‖ ≤ 1`, `‖w‖ ≤ 1`, and
`‖z + w‖ = 2`, then `z = w` and `‖z‖ = 1`. -/
private lemma eq_of_norm_add_eq_two {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hsum : ‖z + w‖ = 2) :
    z = w ∧ ‖z‖ = 1 := by
  have hz2 : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hw2 : w.re * w.re + w.im * w.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hsum2 : (z + w).re * (z + w).re + (z + w).im * (z + w).im = 4 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hsum]; norm_num
  simp only [Complex.add_re, Complex.add_im] at hsum2
  have hzw : z = w := Complex.ext
    (by nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)])
    (by nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)])
  refine ⟨hzw, ?_⟩
  subst hzw
  rw [← two_mul, norm_mul, Complex.norm_ofNat] at hsum
  linarith

/-- For `f ∈ C₀(X, ℂ)`, if `‖f x‖ < C` for all `x : X` with `0 < C`, then `‖f‖ < C`. -/
private lemma norm_lt_of_forall_eval_lt {f : C₀(X, ℂ)} {C : ℝ} (hC : 0 < C)
    (hpt : ∀ x : X, ‖f x‖ < C) :
    ‖f‖ < C := by
  by_cases hf : f = 0
  · simpa [hf] using hC
  · have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let K : Set X := {x : X | ‖f‖ / 2 ≤ ‖f x‖}
    have hKcomp : IsCompact K := by
      rcases Filter.mem_cocompact.mp
        (ZeroAtInftyContinuousMapClass.zero_at_infty f
          (Metric.ball_mem_nhds (0 : ℂ) (half_pos hpos))) with ⟨C₀, hC₀comp, hC₀sub⟩
      refine hC₀comp.of_isClosed_subset
        (isClosed_le continuous_const (continuous_norm.comp f.continuous)) fun x hx => ?_
      by_contra hxnC₀
      have hball : f x ∈ Metric.ball (0 : ℂ) (‖f‖ / 2) := hC₀sub hxnC₀
      rw [Metric.mem_ball, dist_zero_right] at hball
      exact not_lt.mpr hx hball
    have hKne : K.Nonempty := by
      by_contra hKempty
      rw [Set.not_nonempty_iff_eq_empty] at hKempty
      have hle : ‖f‖ ≤ ‖f‖ / 2 :=
        (ZeroAtInftyContinuousMap.norm_le (half_pos hpos).le).mpr fun x =>
          le_of_lt (not_le.mp (by simp [hKempty] : x ∉ K))
      linarith
    rcases hKcomp.exists_isMaxOn hKne (continuous_norm.comp f.continuous).continuousOn with
      ⟨x₀, hx₀K, hx₀max⟩
    have hnorm_eq : ‖f‖ = ‖f x₀‖ := by
      refine le_antisymm ?_ (ZeroAtInftyContinuousMap.norm_coe_le_norm f x₀)
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (f x₀))).mpr fun x => ?_
      exact if hxK : x ∈ K then hx₀max hxK else (not_le.mp hxK).le.trans hx₀K
    rw [hnorm_eq]
    exact hpt x₀

/-- Helper constructing the quadratic peaking function `2⁻¹ • (lam̄² f² + lam̄ f)` from an element
`f ∈ valAtSet A lam x₀`. -/
private lemma exists_rotPeakingAt_agree_on_peakAtSet
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {lam : Circle} {x₀ : X}
    {f : Metric.sphere (0 : A) 1} (hf : f ∈ valAtSet A lam x₀) :
    ∃ g ∈ rotPeakingAt A lam x₀,
      ∀ z ∈ peakAtSet A g, ((f : A) : C₀(X, ℂ)) z = ((g : A) : C₀(X, ℂ)) z := by
  let f₀ : C₀(X, ℂ) := ((f : A) : C₀(X, ℂ))
  have hf₀A : f₀ ∈ A := (f : A).2
  have hf₀x₀ : f₀ x₀ = (lam : ℂ) := mem_valAtSet_iff.mp hf
  have hf₀le : ∀ z : X, ‖f₀ z‖ ≤ 1 := fun z => norm_eval_le_one_of_mem_sphere f z
  let c : ℂ := star (lam : ℂ)
  have hc_norm : ‖c‖ = 1 := by simp [c]
  have hc_mul : c * (lam : ℂ) = 1 := by
    change starRingEnd ℂ (lam : ℂ) * (lam : ℂ) = 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
  let u : C₀(X, ℂ) := (2 : ℂ)⁻¹ • ((c ^ 2) • (f₀ * f₀) + c • f₀)
  have huA : u ∈ A :=
    A.smul_mem (2 : ℂ)⁻¹ (A.add_mem (A.smul_mem (c ^ 2) (A.mul_mem hf₀A hf₀A)) (A.smul_mem c hf₀A))
  have hu_eval : ∀ z : X, u z = (2 : ℂ)⁻¹ * (c * f₀ z * (c * f₀ z) + c * f₀ z) := fun z => by
    simp only [u, smul_apply, add_apply, mul_apply, smul_eq_mul]
    ring
  have hux₀ : u x₀ = 1 := by
    rw [hu_eval, hf₀x₀, hc_mul]; norm_num
  have hule : ∀ z : X, ‖u z‖ ≤ 1 := fun z => by
    rw [hu_eval, norm_mul, norm_inv, Complex.norm_ofNat]
    have hcf : ‖c * f₀ z‖ ≤ 1 := by
      rw [norm_mul, hc_norm, one_mul]; exact hf₀le z
    have h1 : ‖c * f₀ z * (c * f₀ z) + c * f₀ z‖ ≤ 2 := by
      calc ‖c * f₀ z * (c * f₀ z) + c * f₀ z‖
        _ ≤ ‖c * f₀ z * (c * f₀ z)‖ + ‖c * f₀ z‖ := norm_add_le _ _
        _ = ‖c * f₀ z‖ * ‖c * f₀ z‖ + ‖c * f₀ z‖ := by rw [norm_mul]
        _ ≤ 1 * 1 + 1 := by nlinarith [norm_nonneg (c * f₀ z)]
        _ = 2 := by norm_num
    linarith
  have hunorm : ‖u‖ = 1 := le_antisymm ((ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr hule)
    (by simpa [hux₀] using ZeroAtInftyContinuousMap.norm_coe_le_norm u x₀)
  have huuniq : ∀ z : X, ‖u z‖ = 1 → u z = 1 := fun z hz => by
    have hsum2 : ‖c * f₀ z * (c * f₀ z) + c * f₀ z‖ = 2 := by
      rw [hu_eval, norm_mul, norm_inv, Complex.norm_ofNat] at hz; linarith
    have hcf : ‖c * f₀ z‖ ≤ 1 := by
      rw [norm_mul, hc_norm, one_mul]; exact hf₀le z
    have hcf2 : ‖c * f₀ z * (c * f₀ z)‖ ≤ 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg (c * f₀ z)]
    rcases eq_of_norm_add_eq_two hcf2 hcf hsum2 with ⟨heq, hn1⟩
    have hne0 : c * f₀ z ≠ 0 := fun h0 => by simp [h0] at hn1
    have hcf1 : c * f₀ z = 1 := mul_left_cancel₀ hne0 (heq.trans (mul_one _).symm)
    rw [hu_eval, hcf1]; norm_num
  have hupeak : IsPeakingFunction A u :=
    isPeakingFunction_iff.mpr ⟨huA, hunorm, ⟨x₀, hux₀⟩, huuniq⟩
  let uSph : Metric.sphere (0 : A) 1 := ⟨⟨u, huA⟩, hunorm⟩
  have huMem : uSph ∈ peakingAt A x₀ :=
    mem_peakingAt_iff.mpr ⟨hupeak, hux₀⟩
  let g : Metric.sphere (0 : A) 1 := circleSmulSphere lam uSph
  refine ⟨g, mem_rotPeakingAt_iff.mpr ⟨uSph, huMem, rfl⟩, fun z hz => ?_⟩
  have hgz : ((g : A) : C₀(X, ℂ)) z = (lam : ℂ) :=
    ((Set.ext_iff.mp (peakAtSet_eq_preimage_eq (mem_rotPeakingAt_iff.mpr ⟨uSph, huMem, rfl⟩)) z).mp
      hz).2
  have huz : u z = 1 := by
    rw [circleSmulSphere_apply] at hgz
    exact mul_left_cancel₀ (Circle.coe_ne_zero lam) (hgz.trans (mul_one (lam : ℂ)).symm)
  have h2 : ‖(2 : ℂ)⁻¹ * (c * f₀ z * (c * f₀ z) + c * f₀ z)‖ = 1 := by
    rw [← hu_eval, huz, norm_one]
  have hsum2 : ‖c * f₀ z * (c * f₀ z) + c * f₀ z‖ = 2 := by
    rw [norm_mul, norm_inv, Complex.norm_ofNat] at h2; linarith
  have hcf : ‖c * f₀ z‖ ≤ 1 := by
    rw [norm_mul, hc_norm, one_mul]; exact hf₀le z
  have hcf2 : ‖c * f₀ z * (c * f₀ z)‖ ≤ 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg (c * f₀ z)]
  rcases eq_of_norm_add_eq_two hcf2 hcf hsum2 with ⟨heq, hn1⟩
  have hne0 : c * f₀ z ≠ 0 := fun h0 => by simp [h0] at hn1
  have hcf1 : c * f₀ z = 1 := mul_left_cancel₀ hne0 (heq.trans (mul_one _).symm)
  have hf₀z : f₀ z = (lam : ℂ) := by
    calc f₀ z = (lam : ℂ) * (c * f₀ z) := by rw [← mul_assoc, mul_comm (lam : ℂ) c, hc_mul, one_mul]
      _ = (lam : ℂ) := by rw [hcf1, mul_one]
  exact hf₀z.trans hgz.symm

/-- **Lemma 2.2** (`\ref{lem1}`): Let `f, g ∈ S(A)` and `x₀ ∈ M_f`. If `f(x₀) ≠ g(x₀)`, then there
exists `h ∈ S(A)` such that `‖f - h‖ = 2 > ‖g - h‖`. -/
theorem lem1_dist_eq_two_gt_of_ne [T2Space X]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    {f g : Metric.sphere (0 : A) 1} {x₀ : X}
    (hx₀ : x₀ ∈ peakAtSet A f)
    (hne : ((f : A) : C₀(X, ℂ)) x₀ ≠ ((g : A) : C₀(X, ℂ)) x₀) :
    ∃ h : Metric.sphere (0 : A) 1, dist f h = 2 ∧ dist g h < 2 := by
  rcases mem_peakAtSet_iff.mp hx₀ with ⟨hx₀Ch, hfx₀norm⟩
  let δ : ℝ := ‖((f : A) : C₀(X, ℂ)) x₀ - ((g : A) : C₀(X, ℂ)) x₀‖ / 2
  have hδ : 0 < δ := half_pos (norm_sub_pos_iff.mpr hne)
  let O : Set X := {x : X | ‖((g : A) : C₀(X, ℂ)) x - ((g : A) : C₀(X, ℂ)) x₀‖ < δ}
  have hO : IsOpen O :=
    isOpen_lt (continuous_norm.comp (((g : A) : C₀(X, ℂ)).continuous.sub continuous_const))
      continuous_const
  have hx₀O : x₀ ∈ O := by simp [O, hδ]
  rcases exists_peakingFunction_lt_of_isOpen (by norm_num : (0 : ℝ) < 1 / 2) hx₀Ch hO hx₀O with
    ⟨u, hupeak, hux₀, huout⟩
  rcases isPeakingFunction_iff.mp hupeak with ⟨huA, hunorm, -, huuniq⟩
  let c : ℂ := -(((f : A) : C₀(X, ℂ)) x₀)
  have hc_norm : ‖c‖ = 1 := by simp [c, hfx₀norm]
  let hA : A := c • ⟨u, huA⟩
  have hhAnorm : ‖hA‖ = 1 := by
    change ‖c • u‖ = 1
    rw [norm_smul, hc_norm, hunorm, mul_one]
  let h : Metric.sphere (0 : A) 1 := ⟨hA, hhAnorm⟩
  have hh_eval : ∀ x : X, ((h : A) : C₀(X, ℂ)) x = c * u x := fun x => by
    change (c • u) x = _; rw [smul_apply, smul_eq_mul]
  refine ⟨h, le_antisymm (norm_sub_le_two_of_mem_sphere f h) ?_, ?_⟩
  · calc (2 : ℝ) = ‖(2 : ℂ) * ((f : A) : C₀(X, ℂ)) x₀‖ := by
          rw [norm_mul, Complex.norm_ofNat, hfx₀norm, mul_one]
      _ = ‖(((f : A) : C₀(X, ℂ)) - ((h : A) : C₀(X, ℂ))) x₀‖ := by
          rw [sub_apply, hh_eval, hux₀]; congr 1; simp [c]; ring
      _ ≤ ‖((f : A) : C₀(X, ℂ)) - ((h : A) : C₀(X, ℂ))‖ :=
          ZeroAtInftyContinuousMap.norm_coe_le_norm
            (((f : A) : C₀(X, ℂ)) - ((h : A) : C₀(X, ℂ))) x₀
      _ = dist f h := by rw [Subtype.dist_eq, dist_eq_norm]; rfl
  · rw [Subtype.dist_eq, dist_eq_norm]
    refine norm_lt_of_forall_eval_lt two_pos fun x => ?_
    change ‖((g : A) : C₀(X, ℂ)) x - ((h : A) : C₀(X, ℂ)) x‖ < 2
    by_cases hxO : x ∈ O
    · by_contra hge
      push Not at hge
      have hle2 : ‖((g : A) : C₀(X, ℂ)) x - ((h : A) : C₀(X, ℂ)) x‖ ≤ 2 := by
        calc ‖((g : A) : C₀(X, ℂ)) x - ((h : A) : C₀(X, ℂ)) x‖
          _ ≤ ‖((g : A) : C₀(X, ℂ)) x‖ + ‖((h : A) : C₀(X, ℂ)) x‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_eval_le_one_of_mem_sphere g x)
              (norm_eval_le_one_of_mem_sphere h x)
          _ = 2 := by norm_num
      have heq2 : ‖((g : A) : C₀(X, ℂ)) x - ((h : A) : C₀(X, ℂ)) x‖ = 2 := le_antisymm hle2 hge
      have hux_norm : ‖u x‖ = 1 := by
        have h1 : ‖u x‖ ≤ 1 := (ZeroAtInftyContinuousMap.norm_coe_le_norm u x).trans hunorm.le
        have h2 : 1 ≤ ‖u x‖ := by
          have htri := norm_sub_le (((g : A) : C₀(X, ℂ)) x) (((h : A) : C₀(X, ℂ)) x)
          rw [heq2, hh_eval, norm_mul, hc_norm, one_mul] at htri
          linarith [norm_eval_le_one_of_mem_sphere g x]
        exact le_antisymm h1 h2
      have hux1 : u x = 1 := huuniq x hux_norm
      have hsum_eq2 : ‖((g : A) : C₀(X, ℂ)) x + ((f : A) : C₀(X, ℂ)) x₀‖ = 2 := by
        convert heq2 using 2
        rw [hh_eval, hux1]; simp [c, sub_eq_add_neg]
      rcases eq_of_norm_add_eq_two (norm_eval_le_one_of_mem_sphere g x) hfx₀norm.le hsum_eq2 with
        ⟨hgx_eq, -⟩
      have hxO' : ‖((g : A) : C₀(X, ℂ)) x - ((g : A) : C₀(X, ℂ)) x₀‖ < δ := hxO
      rw [hgx_eq] at hxO'
      have h2δ : 2 * δ = ‖((f : A) : C₀(X, ℂ)) x₀ - ((g : A) : C₀(X, ℂ)) x₀‖ := by
        dsimp [δ]; ring
      linarith
    · calc ‖((g : A) : C₀(X, ℂ)) x - ((h : A) : C₀(X, ℂ)) x‖
        _ ≤ ‖((g : A) : C₀(X, ℂ)) x‖ + ‖((h : A) : C₀(X, ℂ)) x‖ := norm_sub_le _ _
        _ = ‖((g : A) : C₀(X, ℂ)) x‖ + ‖u x‖ := by rw [hh_eval, norm_mul, hc_norm, one_mul]
        _ < 1 + 1 / 2 := add_lt_add_of_le_of_lt (norm_eval_le_one_of_mem_sphere g x) (huout x hxO)
        _ < 2 := by norm_num

/-- **Lemma 2.3** (`\ref{lem2}`): Let `f, g ∈ S(A)`. If `f = g` on `M_f`, then `Δ(f) = Δ(g)` on
`M_{Δ(f)}`. -/
theorem lem2_eqOn_peakAtSet_image [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    {f g : Metric.sphere (0 : A) 1}
    (heq : ∀ x ∈ peakAtSet A f, ((f : A) : C₀(X, ℂ)) x = ((g : A) : C₀(X, ℂ)) x) :
    ∀ y ∈ peakAtSet B (del f),
      ((del f : B) : C₀(Y, ℂ)) y = ((del g : B) : C₀(Y, ℂ)) y := by
  have : Nonempty X := nonempty_of_mem_sphere f
  intro y₀ hy₀
  by_contra hne
  rcases lem1_dist_eq_two_gt_of_ne hy₀ hne with ⟨k, hk1, hk2⟩
  let h : Metric.sphere (0 : A) 1 := del.symm k
  have hfh : dist f h = 2 := by
    rw [← del.dist_eq f h, del.apply_symm_apply]; exact hk1
  have hgh : dist g h < 2 := by
    rw [← del.dist_eq g h, del.apply_symm_apply]; exact hk2
  rcases exists_mem_choquetBoundary_norm_eq hA ((f : A) - (h : A)).2 with ⟨x₀, hx₀Ch, hx₀norm⟩
  have hdiff2 : ‖((f : A) : C₀(X, ℂ)) x₀ - ((h : A) : C₀(X, ℂ)) x₀‖ = 2 := by
    have hnorm : ‖((f : A) : C₀(X, ℂ)) - ((h : A) : C₀(X, ℂ))‖ = 2 := by
      change ‖(f : A) - (h : A)‖ = 2
      rw [← dist_eq_norm, ← Subtype.dist_eq]; exact hfh
    exact hx₀norm.trans hnorm
  have hfx₀1 : ‖((f : A) : C₀(X, ℂ)) x₀‖ = 1 := by
    have h1 := norm_eval_le_one_of_mem_sphere f x₀
    have h2 := norm_eval_le_one_of_mem_sphere h x₀
    have htri := norm_sub_le (((f : A) : C₀(X, ℂ)) x₀) (((h : A) : C₀(X, ℂ)) x₀)
    linarith
  have hx₀Mf : x₀ ∈ peakAtSet A f := mem_peakAtSet_iff.mpr ⟨hx₀Ch, hfx₀1⟩
  have hcontra : (2 : ℝ) ≤ dist g h := by
    calc (2 : ℝ) = ‖((f : A) : C₀(X, ℂ)) x₀ - ((h : A) : C₀(X, ℂ)) x₀‖ := hdiff2.symm
      _ = ‖(((g : A) : C₀(X, ℂ)) - ((h : A) : C₀(X, ℂ))) x₀‖ := by
          rw [sub_apply, heq x₀ hx₀Mf]
      _ ≤ ‖((g : A) : C₀(X, ℂ)) - ((h : A) : C₀(X, ℂ))‖ :=
          ZeroAtInftyContinuousMap.norm_coe_le_norm
            (((g : A) : C₀(X, ℂ)) - ((h : A) : C₀(X, ℂ))) x₀
      _ = dist g h := by rw [Subtype.dist_eq, dist_eq_norm]; rfl
  linarith

/-- **Lemma 2.4** (`\ref{lem3}`): For `x ∈ Ch(A)`, `lam ∈ 𝕋`, and `f_0, ..., f_n ∈ lam P_x`, their
average `g = (n + 1)⁻¹ ∑_{j=0}^n f_j` lies in `lam P_x` and satisfies
`M_g = ⋂_{j=0}^n M_{f_j}`. -/
theorem lem3_avg_mem_rotPeakingAt
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {x : X} {lam : Circle} {n : ℕ}
    {f : Fin (n + 1) → Metric.sphere (0 : A) 1}
    (hf : ∀ i : Fin (n + 1), f i ∈ rotPeakingAt A lam x) :
    ∃ g : Metric.sphere (0 : A) 1,
      (g : A) = (((n + 1 : ℕ) : ℂ)⁻¹) • ∑ i : Fin (n + 1), (f i : A) ∧
      g ∈ rotPeakingAt A lam x ∧
      peakAtSet A g = ⋂ i : Fin (n + 1), peakAtSet A (f i) := by
  choose u hu hfu using fun i => mem_rotPeakingAt_iff.mp (hf i)
  let c : ℂ := ((n + 1 : ℕ) : ℂ)
  have hc_norm : ‖c‖ = (n + 1 : ℕ) := Complex.norm_natCast (n + 1)
  have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hc_ne0 : c ≠ 0 := by
    rw [← norm_ne_zero_iff, hc_norm]; exact hnpos.ne'
  let uAvg : A := c⁻¹ • ∑ i : Fin (n + 1), (u i : A)
  have hcoe_sum : ∀ v : Fin (n + 1) → A,
      ((∑ i : Fin (n + 1), v i : A) : C₀(X, ℂ)) = ∑ i : Fin (n + 1), (v i : C₀(X, ℂ)) := fun v =>
    map_sum (NonUnitalSubalgebraClass.subtype A) v Finset.univ
  have huAvg_eval : ∀ z : X,
      ((uAvg : A) : C₀(X, ℂ)) z =
        c⁻¹ * ∑ i : Fin (n + 1), ((u i : A) : C₀(X, ℂ)) z := by
    intro z
    simp only [uAvg, NonUnitalSubalgebra.coe_smul, hcoe_sum, smul_apply,
      ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]
  have huAvg_x : ((uAvg : A) : C₀(X, ℂ)) x = 1 := by
    rw [huAvg_eval]
    simp_rw [fun i => (mem_peakingAt_iff.mp (hu i)).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hc_ne0
  have huAvg_le : ∀ z : X, ‖((uAvg : A) : C₀(X, ℂ)) z‖ ≤ 1 := by
    intro z
    rw [huAvg_eval, norm_mul, norm_inv, hc_norm]
    have hsum_le : ‖∑ i : Fin (n + 1), ((u i : A) : C₀(X, ℂ)) z‖ ≤ ((n + 1 : ℕ) : ℝ) := by
      calc ‖∑ i : Fin (n + 1), ((u i : A) : C₀(X, ℂ)) z‖
        _ ≤ ∑ i : Fin (n + 1), ‖((u i : A) : C₀(X, ℂ)) z‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (n + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => norm_eval_le_one_of_mem_sphere (u i) z
        _ = ((n + 1 : ℕ) : ℝ) := by simp
    rw [inv_mul_le_iff₀ hnpos, mul_one]
    exact hsum_le
  have huAvg_norm : ‖uAvg‖ = 1 :=
    le_antisymm ((ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr huAvg_le)
      (by simpa [huAvg_x] using ZeroAtInftyContinuousMap.norm_coe_le_norm (uAvg : C₀(X, ℂ)) x)
  have huAvg_uniq : ∀ z : X, ‖((uAvg : A) : C₀(X, ℂ)) z‖ = 1 →
      ((uAvg : A) : C₀(X, ℂ)) z = 1 := by
    intro z hz
    rw [huAvg_eval, norm_mul, norm_inv, hc_norm,
      inv_mul_eq_iff_eq_mul₀ hnpos.ne', mul_one] at hz
    have hsum_eq : ∑ i : Fin (n + 1), ‖((u i : A) : C₀(X, ℂ)) z‖ =
        ∑ _i : Fin (n + 1), (1 : ℝ) := by
      refine le_antisymm ?_ ?_
      · exact Finset.sum_le_sum fun i _ => norm_eval_le_one_of_mem_sphere (u i) z
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact hz.symm.le.trans (norm_sum_le _ _)
    have heach1 : ∀ i : Fin (n + 1), ‖((u i : A) : C₀(X, ℂ)) z‖ = 1 := fun i =>
      (Finset.sum_eq_sum_iff_of_le (fun j _ => norm_eval_le_one_of_mem_sphere (u j) z)).mp
        hsum_eq i (Finset.mem_univ i)
    have heach_eq : ∀ i : Fin (n + 1), ((u i : A) : C₀(X, ℂ)) z = 1 := fun i =>
      (isPeakingFunction_iff.mp (mem_peakingAt_iff.mp (hu i)).1).2.2.2 z (heach1 i)
    rw [huAvg_eval]
    simp_rw [heach_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hc_ne0
  let uAvgSph : Metric.sphere (0 : A) 1 := ⟨uAvg, huAvg_norm⟩
  have huAvg_mem : uAvgSph ∈ peakingAt A x :=
    mem_peakingAt_iff.mpr
      ⟨isPeakingFunction_iff.mpr ⟨uAvg.2, huAvg_norm, ⟨x, huAvg_x⟩, huAvg_uniq⟩, huAvg_x⟩
  let g : Metric.sphere (0 : A) 1 := circleSmulSphere lam uAvgSph
  have hg_mem : g ∈ rotPeakingAt A lam x :=
    mem_rotPeakingAt_iff.mpr ⟨uAvgSph, huAvg_mem, rfl⟩
  have hg_eq : (g : A) = c⁻¹ • ∑ i : Fin (n + 1), (f i : A) := by
    change (lam : ℂ) • uAvg = c⁻¹ • ∑ i : Fin (n + 1), (f i : A)
    simp only [uAvg, hfu, Circle.smul_def, Finset.smul_sum, smul_smul, mul_comm (lam : ℂ) c⁻¹]
  refine ⟨g, hg_eq, hg_mem, ?_⟩
  rw [peakAtSet_eq_preimage_eq hg_mem]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, peakAtSet_eq_preimage_eq (hf _)]
  refine ⟨fun ⟨hzCh, hgz⟩ i => ⟨hzCh, ?_⟩, fun hall => ?_⟩
  · have huz : ((uAvg : A) : C₀(X, ℂ)) z = 1 := by
      have hg_eval : ((g : A) : C₀(X, ℂ)) z = (lam : ℂ) * ((uAvg : A) : C₀(X, ℂ)) z :=
        circleSmulSphere_apply lam uAvgSph z
      rw [hg_eval] at hgz
      exact mul_left_cancel₀ (Circle.coe_ne_zero lam) (hgz.trans (mul_one (lam : ℂ)).symm)
    have hsum_eq : ∑ j : Fin (n + 1), ‖((u j : A) : C₀(X, ℂ)) z‖ =
        ∑ _j : Fin (n + 1), (1 : ℝ) := by
      refine le_antisymm (Finset.sum_le_sum fun j _ => norm_eval_le_one_of_mem_sphere (u j) z) ?_
      have h1 : ‖((uAvg : A) : C₀(X, ℂ)) z‖ = 1 := by rw [huz, norm_one]
      rw [huAvg_eval, norm_mul, norm_inv, hc_norm,
        inv_mul_eq_iff_eq_mul₀ hnpos.ne', mul_one] at h1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact h1.symm.le.trans (norm_sum_le _ _)
    have heach1 : ‖((u i : A) : C₀(X, ℂ)) z‖ = 1 :=
      (Finset.sum_eq_sum_iff_of_le (fun j _ => norm_eval_le_one_of_mem_sphere (u j) z)).mp
        hsum_eq i (Finset.mem_univ i)
    have hui1 : ((u i : A) : C₀(X, ℂ)) z = 1 :=
      (isPeakingFunction_iff.mp (mem_peakingAt_iff.mp (hu i)).1).2.2.2 z heach1
    rw [hfu i]
    change ((lam : ℂ) • ((u i : A) : C₀(X, ℂ))) z = _
    rw [smul_apply, smul_eq_mul, hui1, mul_one]
  · have hzCh : z ∈ choquetBoundary A := (hall 0).1
    refine ⟨hzCh, ?_⟩
    rw [hg_eq]
    simp only [NonUnitalSubalgebra.coe_smul, hcoe_sum, smul_apply,
      ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]
    simp_rw [fun i => (hall i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hc_ne0, one_mul]

/-- **Lemma 2.5** (`\ref{lem4}`): The intersection `⋂_{u ∈ Δ(λ P_x)} |u|⁻¹(1)` is nonempty for all
`λ ∈ 𝕋` and `x ∈ Ch(A)`. -/
theorem lem4_iInter_norm_eq_one_nonempty [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) {x : X} (hx : x ∈ choquetBoundary A) :
    (⋂ u ∈ del '' rotPeakingAt A lam x,
      {y : Y | ‖((u : B) : C₀(Y, ℂ)) y‖ = 1}).Nonempty := by
  classical
  rcases peakingAt_nonempty hx with ⟨f₀, hf₀⟩
  let g₀ : Metric.sphere (0 : A) 1 := circleSmulSphere lam f₀
  have hg₀ : g₀ ∈ rotPeakingAt A lam x := mem_rotPeakingAt_iff.mpr ⟨f₀, hf₀, rfl⟩
  let S : Set (Metric.sphere (0 : B) 1) := del '' rotPeakingAt A lam x
  let u₀ : Metric.sphere (0 : B) 1 := del g₀
  have hu₀ : u₀ ∈ S := ⟨g₀, hg₀, rfl⟩
  let K : S → Set Y := fun u => {y : Y | ‖((u.1 : B) : C₀(Y, ℂ)) y‖ = 1}
  have hKclosed : ∀ u : S, IsClosed (K u) := fun u =>
    isClosed_eq (continuous_norm.comp ((u.1 : B) : C₀(Y, ℂ)).continuous) continuous_const
  have hKcomp₀ : IsCompact (K ⟨u₀, hu₀⟩) := by
    rcases Filter.mem_cocompact.mp
      (ZeroAtInftyContinuousMapClass.zero_at_infty ((u₀ : B) : C₀(Y, ℂ))
        (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)) with ⟨C₀, hC₀comp, hC₀sub⟩
    refine hC₀comp.of_isClosed_subset (hKclosed ⟨u₀, hu₀⟩) fun y hy => ?_
    by_contra hynC₀
    have hball : ((u₀ : B) : C₀(Y, ℂ)) y ∈ Metric.ball (0 : ℂ) 1 := hC₀sub hynC₀
    rw [Metric.mem_ball, dist_zero_right] at hball
    have hy' : ‖((u₀ : B) : C₀(Y, ℂ)) y‖ = 1 := hy
    linarith
  have heq : (⋂ u ∈ S, {y : Y | ‖((u : B) : C₀(Y, ℂ)) y‖ = 1}) =
      K ⟨u₀, hu₀⟩ ∩ ⋂ u : S, K u := by
    ext y
    refine ⟨fun h => ⟨Set.mem_iInter₂.mp h u₀ hu₀, Set.mem_iInter.mpr fun u =>
      Set.mem_iInter₂.mp h u.1 u.2⟩, fun h => Set.mem_iInter₂.mpr fun u hu =>
      Set.mem_iInter.mp h.2 ⟨u, hu⟩⟩
  rw [heq]
  refine hKcomp₀.inter_iInter_nonempty K hKclosed fun F => ?_
  let G : Finset S := insert ⟨u₀, hu₀⟩ F
  have hGne : G.Nonempty := Finset.insert_nonempty _ _
  let n : ℕ := G.card - 1
  have hcard : Fintype.card G = n + 1 := by
    rw [Fintype.card_coe]; exact (Nat.sub_add_cancel hGne.card_pos).symm
  let e : Fin (n + 1) ≃ G := (Fintype.equivFinOfCardEq hcard).symm
  choose f_pre hf_pre hdel_f using fun u : G => u.1.2
  rcases lem3_avg_mem_rotPeakingAt (fun i : Fin (n + 1) => hf_pre (e i)) with
    ⟨g, -, hg_mem, hg_peak⟩
  have : Nonempty Y := nonempty_of_mem_sphere (del g)
  have hdel_g_norm : ‖(del g : B)‖ = 1 := norm_eq_of_mem_sphere (del g)
  rcases exists_mem_choquetBoundary_norm_eq hB (del g).1.2 with ⟨ζ, hζCh, hζnorm⟩
  have hζ_peak : ζ ∈ peakAtSet B (del g) :=
    mem_peakAtSet_iff.mpr ⟨hζCh, by rw [hζnorm]; exact hdel_g_norm⟩
  refine ⟨ζ, ?_, Set.mem_iInter₂.mpr fun u huF => ?_⟩
  · have h0G : (⟨u₀, hu₀⟩ : S) ∈ G := Finset.mem_insert_self _ _
    let i₀ : Fin (n + 1) := e.symm ⟨⟨u₀, hu₀⟩, h0G⟩
    have heq_on : ∀ z ∈ peakAtSet A g,
        ((g : A) : C₀(X, ℂ)) z = ((f_pre (e i₀) : A) : C₀(X, ℂ)) z := by
      intro z hz
      have hzi : z ∈ peakAtSet A (f_pre (e i₀)) := Set.mem_iInter.mp (hg_peak ▸ hz) i₀
      have hgz := ((Set.ext_iff.mp (peakAtSet_eq_preimage_eq hg_mem) z).mp hz).2
      have hfz := ((Set.ext_iff.mp (peakAtSet_eq_preimage_eq (hf_pre (e i₀))) z).mp hzi).2
      exact hgz.trans hfz.symm
    have hdel_eq := lem2_eqOn_peakAtSet_image hA del heq_on ζ hζ_peak
    have he_i₀ : (e i₀).1 = ⟨u₀, hu₀⟩ := congrArg Subtype.val (e.apply_symm_apply _)
    have hu₀_eq : del (f_pre (e i₀)) = u₀ := (hdel_f (e i₀)).trans (congrArg Subtype.val he_i₀)
    rw [hu₀_eq] at hdel_eq
    change ‖((u₀ : B) : C₀(Y, ℂ)) ζ‖ = 1
    rw [← hdel_eq, hζnorm]; exact hdel_g_norm
  · have huG : u ∈ G := Finset.mem_insert_of_mem huF
    let iu : Fin (n + 1) := e.symm ⟨u, huG⟩
    have heq_on : ∀ z ∈ peakAtSet A g,
        ((g : A) : C₀(X, ℂ)) z = ((f_pre (e iu) : A) : C₀(X, ℂ)) z := by
      intro z hz
      have hzi : z ∈ peakAtSet A (f_pre (e iu)) := Set.mem_iInter.mp (hg_peak ▸ hz) iu
      have hgz := ((Set.ext_iff.mp (peakAtSet_eq_preimage_eq hg_mem) z).mp hz).2
      have hfz := ((Set.ext_iff.mp (peakAtSet_eq_preimage_eq (hf_pre (e iu))) z).mp hzi).2
      exact hgz.trans hfz.symm
    have hdel_eq := lem2_eqOn_peakAtSet_image hA del heq_on ζ hζ_peak
    have he_iu : (e iu).1 = u := congrArg Subtype.val (e.apply_symm_apply _)
    have hu_eq : del (f_pre (e iu)) = u.1 := (hdel_f (e iu)).trans (congrArg Subtype.val he_iu)
    rw [hu_eq] at hdel_eq
    change ‖((u.1 : B) : C₀(Y, ℂ)) ζ‖ = 1
    rw [← hdel_eq, hζnorm]; exact hdel_g_norm

/-- **Lemma 2.6** (`\ref{lem5}`): The intersection `Ch(B) ∩ ⋂_{u ∈ Δ(λ P_x)} |u|⁻¹(1)` is nonempty
for each `λ ∈ 𝕋` and each `x ∈ Ch(A)`. -/
theorem lem5_choquetBoundary_inter_norm_eq_one_nonempty [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) {x : X} (hx : x ∈ choquetBoundary A) :
    (choquetBoundary B ∩
      ⋂ u ∈ del '' rotPeakingAt A lam x, {y : Y | ‖((u : B) : C₀(Y, ℂ)) y‖ = 1}).Nonempty := by
  rcases lem4_iInter_norm_eq_one_nonempty hA hB del lam hx with ⟨y₀, hy₀⟩
  have hy₀_each : ∀ u ∈ del '' rotPeakingAt A lam x, ‖((u : B) : C₀(Y, ℂ)) y₀‖ = 1 := fun u hu =>
    Set.mem_iInter₂.mp hy₀ u hu
  let mu_u : del '' rotPeakingAt A lam x → Circle := fun u =>
    ⟨((u.1 : B) : C₀(Y, ℂ)) y₀, mem_sphere_zero_iff_norm.mpr (hy₀_each u.1 u.2)⟩
  choose g_u hg_u using fun u : del '' rotPeakingAt A lam x =>
    exists_rotPeakingAt_agree_on_peakAtSet (mem_valAtSet_iff.mpr (rfl : _ = (mu_u u : ℂ)))
  let ℱ : Set (Set Y) := Set.range fun u : del '' rotPeakingAt A lam x =>
    {y : Y | ((g_u u : B) : C₀(Y, ℂ)) y = (mu_u u : ℂ)}
  rcases peakingAt_nonempty hx with ⟨f₀, hf₀⟩
  let u₀ : del '' rotPeakingAt A lam x := ⟨del (circleSmulSphere lam f₀),
    ⟨circleSmulSphere lam f₀, mem_rotPeakingAt_iff.mpr ⟨f₀, hf₀, rfl⟩, rfl⟩⟩
  have hℱne : ℱ.Nonempty := ⟨_, ⟨u₀, rfl⟩⟩
  have hℱpeak : ∀ P ∈ ℱ, IsPeakSet B P := by
    rintro P ⟨u, rfl⟩
    rcases mem_rotPeakingAt_iff.mp (hg_u u).1 with ⟨q, hq, hguq⟩
    have hq_closed : IsClosed {y : Y | ((q : B) : C₀(Y, ℂ)) y = 1} :=
      isClosed_eq ((q : B) : C₀(Y, ℂ)).continuous continuous_const
    have hq_comp : IsCompact {y : Y | ((q : B) : C₀(Y, ℂ)) y = 1} := by
      rcases Filter.mem_cocompact.mp
        (ZeroAtInftyContinuousMapClass.zero_at_infty ((q : B) : C₀(Y, ℂ))
          (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)) with ⟨C₀, hC₀comp, hC₀sub⟩
      refine hC₀comp.of_isClosed_subset hq_closed fun y (hy : _ = 1) => ?_
      by_contra hynC₀
      have hball : ((q : B) : C₀(Y, ℂ)) y ∈ Metric.ball (0 : ℂ) 1 := hC₀sub hynC₀
      rw [Metric.mem_ball, dist_zero_right, hy, norm_one] at hball
      exact lt_irrefl 1 hball
    have hset_eq : {y : Y | ((g_u u : B) : C₀(Y, ℂ)) y = (mu_u u : ℂ)} =
        {y : Y | ((q : B) : C₀(Y, ℂ)) y = 1} := by
      ext y
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hguq]
      change ((mu_u u : ℂ) • ((q : B) : C₀(Y, ℂ))) y = (mu_u u : ℂ) ↔ _
      rw [smul_apply, smul_eq_mul]
      exact ⟨fun h => mul_left_cancel₀ (Circle.coe_ne_zero _) (h.trans (mul_one _).symm),
        fun h => by rw [h, mul_one]⟩
    have hP_comp : IsCompact {y : Y | ((g_u u : B) : C₀(Y, ℂ)) y = (mu_u u : ℂ)} := by
      rw [hset_eq]; exact hq_comp
    refine (isPeakSet_def B _).mpr ⟨hP_comp, (q : B), (mem_peakingAt_iff.mp hq).1, hset_eq⟩
  let W : Set Y := ⋂ P ∈ ℱ, P
  have hW : IsWeakPeakSet B W := (isWeakPeakSet_def B W).mpr ⟨ℱ, hℱne, hℱpeak, rfl⟩
  have hy₀W : y₀ ∈ W := by
    refine Set.mem_iInter₂.mpr ?_
    rintro P ⟨u, rfl⟩
    exact mem_valAtSet_iff.mp ((rotPeakingAt_subset_valAtSet (mu_u u) y₀) (hg_u u).1)
  rcases exists_isWeakPeakPoint_of_isWeakPeakSet hB hW ⟨y₀, hy₀W⟩ with ⟨y, hyW, hyCh⟩
  refine ⟨y, hyCh, Set.mem_iInter₂.mpr fun u hu => ?_⟩
  have hyP : y ∈ {z : Y | ((g_u ⟨u, hu⟩ : B) : C₀(Y, ℂ)) z = (mu_u ⟨u, hu⟩ : ℂ)} :=
    Set.mem_iInter₂.mp hyW _ ⟨⟨u, hu⟩, rfl⟩
  have hy_peak : y ∈ peakAtSet B (g_u ⟨u, hu⟩) := by
    rw [peakAtSet_eq_preimage_eq (hg_u ⟨u, hu⟩).1]
    exact ⟨hyCh, hyP⟩
  have hug_eq : ((u : B) : C₀(Y, ℂ)) y = ((g_u ⟨u, hu⟩ : B) : C₀(Y, ℂ)) y :=
    (hg_u ⟨u, hu⟩).2 y hy_peak
  change ‖((u : B) : C₀(Y, ℂ)) y‖ = 1
  rw [hug_eq, hyP, Circle.norm_coe]

/-- **Lemma 2.7** (`\ref{lem6}`): The intersection `Ch(B) ∩ ⋂_{v ∈ Δ(λ V_x)} |v|⁻¹(1)` is nonempty
for each `λ ∈ 𝕋` and each `x ∈ Ch(A)`. -/
theorem lem6_choquetBoundary_inter_valAtSet_norm_eq_one_nonempty [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) {x : X} (hx : x ∈ choquetBoundary A) :
    (choquetBoundary B ∩
      ⋂ v ∈ del '' valAtSet A lam x, {y : Y | ‖((v : B) : C₀(Y, ℂ)) y‖ = 1}).Nonempty := by
  rcases lem5_choquetBoundary_inter_norm_eq_one_nonempty hA hB del lam hx with ⟨y, hyCh, hy_rot⟩
  refine ⟨y, hyCh, Set.mem_iInter₂.mpr ?_⟩
  rintro v ⟨f, hf, rfl⟩
  rcases exists_rotPeakingAt_agree_on_peakAtSet hf with ⟨g, hg_rot, hfg_eq⟩
  have hdelg_norm : ‖((del g : B) : C₀(Y, ℂ)) y‖ = 1 :=
    Set.mem_iInter₂.mp hy_rot (del g) ⟨g, hg_rot, rfl⟩
  have hy_peak : y ∈ peakAtSet B (del g) := mem_peakAtSet_iff.mpr ⟨hyCh, hdelg_norm⟩
  have hdel_eq : ((del g : B) : C₀(Y, ℂ)) y = ((del f : B) : C₀(Y, ℂ)) y :=
    lem2_eqOn_peakAtSet_image hA del (fun z hz => (hfg_eq z hz).symm) y hy_peak
  change ‖((del f : B) : C₀(Y, ℂ)) y‖ = 1
  rw [← hdel_eq]; exact hdelg_norm

/-- **Lemma 2.8** (`\ref{lem7}`): For each `(λ, x) ∈ 𝕋 × Ch(A)`, there exist `μ ∈ 𝕋` and
`y ∈ Ch(B)` such that `Δ(λ P_x) ⊆ μ W_y`. -/
theorem lem7_image_rotPeakingAt_subset_valAtSet [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) {x : X} (hx : x ∈ choquetBoundary A) :
    ∃ (mu : Circle) (y : Y), y ∈ choquetBoundary B ∧
      del '' rotPeakingAt A lam x ⊆ valAtSet B mu y := by
  rcases lem6_choquetBoundary_inter_valAtSet_norm_eq_one_nonempty hA hB del lam hx with
    ⟨y, hyCh, hy_val⟩
  rcases peakingAt_nonempty hx with ⟨u₀, hu₀⟩
  let f₀ : Metric.sphere (0 : A) 1 := circleSmulSphere lam u₀
  have hf₀ : f₀ ∈ rotPeakingAt A lam x := mem_rotPeakingAt_iff.mpr ⟨u₀, hu₀, rfl⟩
  have hdel_f₀_norm : ‖((del f₀ : B) : C₀(Y, ℂ)) y‖ = 1 :=
    Set.mem_iInter₂.mp hy_val (del f₀) ⟨f₀, rotPeakingAt_subset_valAtSet lam x hf₀, rfl⟩
  let mu : Circle := ⟨((del f₀ : B) : C₀(Y, ℂ)) y, mem_sphere_zero_iff_norm.mpr hdel_f₀_norm⟩
  refine ⟨mu, y, hyCh, ?_⟩
  rintro v ⟨f, hf, rfl⟩
  let pair : Fin 2 → Metric.sphere (0 : A) 1 := ![f, f₀]
  have hpair : ∀ i : Fin 2, pair i ∈ rotPeakingAt A lam x := by
    intro i; fin_cases i <;> assumption
  rcases lem3_avg_mem_rotPeakingAt hpair with ⟨h, -, hh_rot, hh_peak⟩
  have hdel_h_norm : ‖((del h : B) : C₀(Y, ℂ)) y‖ = 1 :=
    Set.mem_iInter₂.mp hy_val (del h) ⟨h, rotPeakingAt_subset_valAtSet lam x hh_rot, rfl⟩
  have hy_peak : y ∈ peakAtSet B (del h) := mem_peakAtSet_iff.mpr ⟨hyCh, hdel_h_norm⟩
  have heq_hf : ∀ z ∈ peakAtSet A h, ((h : A) : C₀(X, ℂ)) z = ((f : A) : C₀(X, ℂ)) z := by
    intro z hz
    have hzf : z ∈ peakAtSet A f := Set.mem_iInter.mp (hh_peak ▸ hz) 0
    exact ((Set.ext_iff.mp (peakAtSet_eq_preimage_eq hh_rot) z).mp hz).2.trans
      ((Set.ext_iff.mp (peakAtSet_eq_preimage_eq hf) z).mp hzf).2.symm
  have heq_hf₀ : ∀ z ∈ peakAtSet A h, ((h : A) : C₀(X, ℂ)) z = ((f₀ : A) : C₀(X, ℂ)) z := by
    intro z hz
    have hzf₀ : z ∈ peakAtSet A f₀ := Set.mem_iInter.mp (hh_peak ▸ hz) 1
    exact ((Set.ext_iff.mp (peakAtSet_eq_preimage_eq hh_rot) z).mp hz).2.trans
      ((Set.ext_iff.mp (peakAtSet_eq_preimage_eq hf₀) z).mp hzf₀).2.symm
  rw [mem_valAtSet_iff]
  calc ((del f : B) : C₀(Y, ℂ)) y
    _ = ((del h : B) : C₀(Y, ℂ)) y := (lem2_eqOn_peakAtSet_image hA del heq_hf y hy_peak).symm
    _ = ((del f₀ : B) : C₀(Y, ℂ)) y := lem2_eqOn_peakAtSet_image hA del heq_hf₀ y hy_peak
    _ = (mu : ℂ) := rfl

/-- **Lemma 2.9** (`\ref{lem8}`): For each `(λ, x) ∈ 𝕋 × Ch(A)`, there exist `μ ∈ 𝕋` and
`y ∈ Ch(B)` such that `Δ(λ V_x) ⊆ μ W_y`. -/
theorem lem8_image_valAtSet_subset_valAtSet [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) {x : X} (hx : x ∈ choquetBoundary A) :
    ∃ (mu : Circle) (y : Y), y ∈ choquetBoundary B ∧
      del '' valAtSet A lam x ⊆ valAtSet B mu y := by
  rcases lem7_image_rotPeakingAt_subset_valAtSet hA hB del lam hx with ⟨mu, y, hyCh, hsub⟩
  refine ⟨mu, y, hyCh, ?_⟩
  rintro v ⟨f, hf, rfl⟩
  rcases exists_rotPeakingAt_agree_on_peakAtSet hf with ⟨g, hg_rot, hfg_eq⟩
  have hdelg_mem : del g ∈ valAtSet B mu y := hsub ⟨g, hg_rot, rfl⟩
  have hdelg_y : ((del g : B) : C₀(Y, ℂ)) y = (mu : ℂ) := mem_valAtSet_iff.mp hdelg_mem
  have hy_peak : y ∈ peakAtSet B (del g) :=
    mem_peakAtSet_iff.mpr ⟨hyCh, by rw [hdelg_y, Circle.norm_coe]⟩
  rw [mem_valAtSet_iff]
  calc ((del f : B) : C₀(Y, ℂ)) y
    _ = ((del g : B) : C₀(Y, ℂ)) y :=
        (lem2_eqOn_peakAtSet_image hA del (fun z hz => (hfg_eq z hz).symm) y hy_peak).symm
    _ = (mu : ℂ) := hdelg_y

/-- **Lemma 2.10** (`\ref{lem9}`): If `λ V_x ⊆ λ' V_{x'}` holds for some `λ, λ' ∈ 𝕋` and
`x, x' ∈ Ch(A)`, then `λ = λ'` and `x = x'`. -/
theorem lem9_eq_of_valAtSet_subset_valAtSet [T2Space X]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {lam lam' : Circle} {x x' : X}
    (hx : x ∈ choquetBoundary A)
    (hsub : valAtSet A lam x ⊆ valAtSet A lam' x') :
    lam = lam' ∧ x = x' := by
  have hxx' : x = x' := by
    by_contra hne
    rcases exists_peakingFunction_lt_of_isOpen zero_lt_one hx
      (isOpen_compl_singleton (x := x')) hne with ⟨u, hupeak, hux, huout⟩
    rcases isPeakingFunction_iff.mp hupeak with ⟨huA, hunorm, -, -⟩
    let uSph : Metric.sphere (0 : A) 1 := ⟨⟨u, huA⟩, hunorm⟩
    let f : Metric.sphere (0 : A) 1 := circleSmulSphere lam uSph
    have hf_mem : f ∈ valAtSet A lam x :=
      rotPeakingAt_subset_valAtSet lam x
        (mem_rotPeakingAt_iff.mpr ⟨uSph, mem_peakingAt_iff.mpr ⟨hupeak, hux⟩, rfl⟩)
    have hf_mem' : ((f : A) : C₀(X, ℂ)) x' = (lam' : ℂ) := mem_valAtSet_iff.mp (hsub hf_mem)
    have h1 : ‖((f : A) : C₀(X, ℂ)) x'‖ = 1 := by rw [hf_mem', Circle.norm_coe]
    have hlt1 : ‖((f : A) : C₀(X, ℂ)) x'‖ < 1 := by
      rw [circleSmulSphere_apply, norm_mul, Circle.norm_coe, one_mul]
      exact huout x' (by simp)
    linarith
  subst hxx'
  rcases peakingAt_nonempty hx with ⟨u, hu⟩
  let f : Metric.sphere (0 : A) 1 := circleSmulSphere lam u
  have hf_mem : f ∈ valAtSet A lam x :=
    rotPeakingAt_subset_valAtSet lam x (mem_rotPeakingAt_iff.mpr ⟨u, hu, rfl⟩)
  have hf_mem' : ((f : A) : C₀(X, ℂ)) x = (lam' : ℂ) := mem_valAtSet_iff.mp (hsub hf_mem)
  rw [circleSmulSphere_apply, (mem_peakingAt_iff.mp hu).2, mul_one] at hf_mem'
  exact ⟨Subtype.ext hf_mem', rfl⟩

/-- **Lemma 2.11** (`\ref{lem10}`): For each `(λ, x) ∈ 𝕋 × Ch(A)`, there exists a unique couple
`(μ, y) ∈ 𝕋 × Ch(B)` such that `Δ(λ V_x) = μ W_y`. -/
theorem lem10_existsUnique_image_valAtSet_eq [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) (x : choquetBoundary A) :
    ∃! p : Circle × choquetBoundary B,
      del '' valAtSet A lam x.1 = valAtSet B p.1 p.2.1 := by
  rcases lem8_image_valAtSet_subset_valAtSet hA hB del lam x.2 with ⟨mu, y, hyCh, hsub1⟩
  rcases lem8_image_valAtSet_subset_valAtSet hB hA del.symm mu hyCh with ⟨lam', x', hx'Ch, hsub2⟩
  have hsub_A : valAtSet A lam x.1 ⊆ valAtSet A lam' x' := by
    intro f hf
    have h1 : del f ∈ valAtSet B mu y := hsub1 ⟨f, hf, rfl⟩
    have h2 : del.symm (del f) ∈ valAtSet A lam' x' := hsub2 ⟨del f, h1, rfl⟩
    simpa using h2
  rcases lem9_eq_of_valAtSet_subset_valAtSet x.2 hsub_A with ⟨hlam_eq, hx_eq⟩
  subst hlam_eq
  have hsub_B : valAtSet B mu y ⊆ del '' valAtSet A lam x.1 := by
    intro v hv
    refine ⟨del.symm v, ?_, del.apply_symm_apply v⟩
    rw [hx_eq]
    exact hsub2 ⟨v, hv, rfl⟩
  refine ⟨⟨mu, ⟨y, hyCh⟩⟩, Set.Subset.antisymm hsub1 hsub_B, ?_⟩
  rintro ⟨mu', ⟨y', hy'Ch⟩⟩ heq'
  have hsub_mu : valAtSet B mu' y' ⊆ valAtSet B mu y := by
    rw [← heq']; exact hsub1
  rcases lem9_eq_of_valAtSet_subset_valAtSet hy'Ch hsub_mu with ⟨hmu_eq, hy_eq⟩
  subst hmu_eq hy_eq
  rfl

/-- The induced circle parameter `α(λ, x) ∈ 𝕋` from Lemma 2.11 (`\ref{lem10}`). -/
noncomputable def valCircleParam [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) (x : choquetBoundary A) : Circle :=
  (lem10_existsUnique_image_valAtSet_eq hA hB del lam x).choose.1

/-- The induced Choquet boundary parameter `φ(λ, x) ∈ Ch(B)` from Lemma 2.11 (`\ref{lem10}`). -/
noncomputable def valPointParam [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) (x : choquetBoundary A) : choquetBoundary B :=
  (lem10_existsUnique_image_valAtSet_eq hA hB del lam x).choose.2

/-- Defining identity `Δ(λ V_x) = α(λ, x) W_{φ(λ, x)}` of the induced maps from Lemma 2.11. -/
theorem image_valAtSet_eq_valAtSet [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) (x : choquetBoundary A) :
    del '' valAtSet A lam x.1 =
      valAtSet B (valCircleParam hA hB del lam x) (valPointParam hA hB del lam x).1 :=
  (lem10_existsUnique_image_valAtSet_eq hA hB del lam x).choose_spec.1

/-- Uniqueness characterization of `valCircleParam` and `valPointParam`. -/
theorem valAtSet_eq_iff [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) (x : choquetBoundary A) (mu : Circle) (y : choquetBoundary B) :
    del '' valAtSet A lam x.1 = valAtSet B mu y.1 ↔
      mu = valCircleParam hA hB del lam x ∧ y = valPointParam hA hB del lam x := by
  constructor
  · intro heq
    have huniq := (lem10_existsUnique_image_valAtSet_eq hA hB del lam x).choose_spec.2 ⟨mu, y⟩ heq
    exact ⟨congrArg Prod.fst huniq, congrArg Prod.snd huniq⟩
  · rintro ⟨rfl, rfl⟩
    exact image_valAtSet_eq_valAtSet hA hB del lam x

end FunctionAlgebrasPart1

end Papers.arxiv_2110_11120

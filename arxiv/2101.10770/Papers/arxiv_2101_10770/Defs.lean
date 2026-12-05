module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabil Mlaiki, Nihal Özgür, and Nihal Taş,
   "New fixed-circle results related to $F_{c}$-contractive and $F_{c}$-expanding mappings on
   metric spaces", arXiv:2101.10770 (v1), https://arxiv.org/abs/2101.10770. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.FixedCircle
public import Mathlib.Analysis.Complex.Basic

/-!
# Shared Carriers and Definitions (`arXiv:2101.10770v1`)

Shared domain carriers, auxiliary radius functions, $F_c$-expanding predicates, and
$M_s$-metric definitions for Mlaiki–Özgür–Taş (`arXiv:2101.10770v1`) inside
`namespace Papers.arxiv_2101_10770`.
-/

namespace Papers.arxiv_2101_10770

public section

/-- Complex numbers equipped with the norm $\|x + iy\| = |x| + |y| + |x + y|$. -/
@[ext]
structure AbsAddComplex where
  /-- The underlying complex number. -/
  toComplex : ℂ

instance instAddCommGroupAbsAddComplex : AddCommGroup AbsAddComplex where
  add z₁ z₂ := ⟨z₁.toComplex + z₂.toComplex⟩
  add_assoc z₁ z₂ z₃ := AbsAddComplex.ext (add_assoc z₁.toComplex z₂.toComplex z₃.toComplex)
  zero := ⟨0⟩
  zero_add z := AbsAddComplex.ext (zero_add z.toComplex)
  add_zero z := AbsAddComplex.ext (add_zero z.toComplex)
  nsmul n z := ⟨n • z.toComplex⟩
  nsmul_zero z := AbsAddComplex.ext (zero_nsmul z.toComplex)
  nsmul_succ n z := AbsAddComplex.ext (succ_nsmul z.toComplex n)
  neg z := ⟨-z.toComplex⟩
  zsmul k z := ⟨k • z.toComplex⟩
  zsmul_zero' z := AbsAddComplex.ext (zero_zsmul z.toComplex)
  zsmul_succ' n z := AbsAddComplex.ext (by
    change (n.succ : ℤ) • z.toComplex = (n : ℤ) • z.toComplex + z.toComplex
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n z := AbsAddComplex.ext (by
    change Int.negSucc n • z.toComplex = -((n.succ : ℤ) • z.toComplex)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel z := AbsAddComplex.ext (neg_add_cancel z.toComplex)
  add_comm z₁ z₂ := AbsAddComplex.ext (add_comm z₁.toComplex z₂.toComplex)
  sub z₁ z₂ := ⟨z₁.toComplex - z₂.toComplex⟩
  sub_eq_add_neg z₁ z₂ := AbsAddComplex.ext (sub_eq_add_neg z₁.toComplex z₂.toComplex)

noncomputable instance instModuleRealAbsAddComplex : Module ℝ AbsAddComplex where
  smul r z := ⟨r • z.toComplex⟩
  one_smul z := AbsAddComplex.ext (one_smul ℝ z.toComplex)
  mul_smul r s z := AbsAddComplex.ext (mul_smul r s z.toComplex)
  smul_zero r := AbsAddComplex.ext (smul_zero r)
  smul_add r z₁ z₂ := AbsAddComplex.ext (smul_add r z₁.toComplex z₂.toComplex)
  add_smul r s z := AbsAddComplex.ext (add_smul r s z.toComplex)
  zero_smul z := AbsAddComplex.ext (zero_smul ℝ z.toComplex)

@[simp] lemma toComplex_mk (z : ℂ) : (AbsAddComplex.mk z).toComplex = z := rfl
@[simp] lemma mk_toComplex (z : AbsAddComplex) : AbsAddComplex.mk z.toComplex = z := rfl
@[simp] lemma toComplex_zero : (0 : AbsAddComplex).toComplex = 0 := rfl
@[simp] lemma toComplex_add (a b : AbsAddComplex) :
    (a + b).toComplex = a.toComplex + b.toComplex := rfl
@[simp] lemma toComplex_neg (z : AbsAddComplex) : (-z).toComplex = -z.toComplex := rfl
@[simp] lemma toComplex_sub (a b : AbsAddComplex) :
    (a - b).toComplex = a.toComplex - b.toComplex := rfl
@[simp] lemma toComplex_smul (r : ℝ) (z : AbsAddComplex) :
    (r • z).toComplex = r • z.toComplex := rfl

instance instNormAbsAddComplex : Norm AbsAddComplex where
  norm z := |z.toComplex.re| + |z.toComplex.im| + |z.toComplex.re + z.toComplex.im|

lemma absAddComplex_norm_eq (z : AbsAddComplex) :
    ‖z‖ = |z.toComplex.re| + |z.toComplex.im| + |z.toComplex.re + z.toComplex.im| := rfl

noncomputable instance instNormedAddCommGroupAbsAddComplex : NormedAddCommGroup AbsAddComplex :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun z ↦ by rw [absAddComplex_norm_eq]; positivity
      norm_smul := fun r z ↦ by
        rw [absAddComplex_norm_eq, absAddComplex_norm_eq, toComplex_smul]
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.mul_im, add_zero, Real.norm_eq_abs]
        rw [← mul_add r z.toComplex.re z.toComplex.im, abs_mul, abs_mul, abs_mul]; ring
      norm_triangle := fun z₁ z₂ ↦ by
        rw [absAddComplex_norm_eq, absAddComplex_norm_eq, absAddComplex_norm_eq, toComplex_add]
        simp only [Complex.add_re, Complex.add_im]
        have h3 : |(z₁.toComplex.re + z₂.toComplex.re) + (z₁.toComplex.im + z₂.toComplex.im)| ≤
            |z₁.toComplex.re + z₁.toComplex.im| + |z₂.toComplex.re + z₂.toComplex.im| := by
          rw [show (z₁.toComplex.re + z₂.toComplex.re) + (z₁.toComplex.im + z₂.toComplex.im) =
            (z₁.toComplex.re + z₁.toComplex.im) + (z₂.toComplex.re + z₂.toComplex.im) by ring]
          exact abs_add_le _ _
        linarith [abs_add_le z₁.toComplex.re z₂.toComplex.re,
          abs_add_le z₁.toComplex.im z₂.toComplex.im]
      norm_eq_zero_iff := fun z ↦ by
        rw [absAddComplex_norm_eq]
        refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
        have hre : |z.toComplex.re| = 0 := by
          linarith [abs_nonneg z.toComplex.re, abs_nonneg z.toComplex.im,
            abs_nonneg (z.toComplex.re + z.toComplex.im)]
        have him : |z.toComplex.im| = 0 := by
          linarith [abs_nonneg z.toComplex.re, abs_nonneg z.toComplex.im,
            abs_nonneg (z.toComplex.re + z.toComplex.im)]
        exact AbsAddComplex.ext (Complex.ext (abs_eq_zero.mp hre) (abs_eq_zero.mp him)) }

noncomputable instance instNormedSpaceRealAbsAddComplex : NormedSpace ℝ AbsAddComplex where
  norm_smul_le r z := by
    rw [absAddComplex_norm_eq, absAddComplex_norm_eq, toComplex_smul]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_im, add_zero, Real.norm_eq_abs]
    rw [← mul_add r z.toComplex.re z.toComplex.im, abs_mul, abs_mul, abs_mul]; linarith

lemma absAddComplex_dist_eq (z₁ z₂ : AbsAddComplex) :
    dist z₁ z₂ = |z₁.toComplex.re - z₂.toComplex.re| + |z₁.toComplex.im - z₂.toComplex.im| +
      |z₁.toComplex.re - z₂.toComplex.re + z₁.toComplex.im - z₂.toComplex.im| := by
  rw [dist_eq_norm, absAddComplex_norm_eq, toComplex_sub]
  simp only [Complex.sub_re, Complex.sub_im, add_sub_assoc]

/-- Auxiliary piecewise radius-offset function $\varphi_\rho(x) = x - \rho$ for $x > 0$ and
$\varphi_\rho(x) = 0$ for $x \le 0$. -/
@[expose] noncomputable def phiRadius (ρ x : ℝ) : ℝ := if 0 < x then x - ρ else 0

lemma phiRadius_def (ρ x : ℝ) : phiRadius ρ x = if 0 < x then x - ρ else 0 := rfl
@[simp, grind =] lemma phiRadius_pos {ρ x : ℝ} (hx : 0 < x) : phiRadius ρ x = x - ρ := by
  simp [phiRadius_def, hx]
@[grind =] lemma phiRadius_zero (ρ : ℝ) : phiRadius ρ 0 = 0 := by simp [phiRadius_def]
@[simp, grind =] lemma phiRadius_of_nonpos {ρ x : ℝ} (hx : x ≤ 0) : phiRadius ρ x = 0 := by
  simp [phiRadius_def, not_lt.mpr hx]

/-- Auxiliary radius function $\theta_\rho : \mathbb{R} \to \mathbb{R}$, equal to $\rho$ at
$x = \rho$ and $x + \rho$ otherwise. -/
@[expose] noncomputable def thetaRadius (ρ x : ℝ) : ℝ := if x = ρ then ρ else x + ρ

lemma thetaRadius_def (ρ x : ℝ) : thetaRadius ρ x = if x = ρ then ρ else x + ρ := rfl
@[simp, grind =] lemma thetaRadius_self (ρ : ℝ) : thetaRadius ρ ρ = ρ := by simp [thetaRadius_def]
@[simp, grind =] lemma thetaRadius_of_ne {ρ x : ℝ} (hx : x ≠ ρ) : thetaRadius ρ x = x + ρ := by
  simp [thetaRadius_def, hx]

/-- Three-point subset `{-1, 0, 1}` of $\mathbb{R}$ equipped with `d(u, v) = |u| + |v|`
for `u ≠ v`. -/
@[expose] def Example27Space : Type := { x : ℝ // x = -1 ∨ x = 0 ∨ x = 1 }

/-- A self-mapping $f : X \to X$ on a pseudometric space is an *$(F, t)$-circle expanding map
centered at $u_0$* if $F \in \mathcal{F}$, $t < 0$, and whenever $d(u, fu) > 0$ one has
$d(u_0, fu) > 0$ and $F(d(u, fu)) \le F(d(u_0, fu)) + t$. -/
@[expose] def IsFCircleExpandingAt {X : Type*} [PseudoMetricSpace X] (F : ℝ → ℝ) (t : ℝ) (u₀ : X)
    (f : X → X) : Prop :=
  IsWardowskiFunction F ∧ t < 0 ∧
    ∀ u : X, 0 < dist u (f u) → 0 < dist u₀ (f u) ∧ F (dist u (f u)) ≤ F (dist u₀ (f u)) + t

@[grind =]
lemma isFCircleExpandingAt_iff {X : Type*} [PseudoMetricSpace X] {F : ℝ → ℝ} {t : ℝ} {u₀ : X}
    {f : X → X} :
    IsFCircleExpandingAt F t u₀ f ↔ IsWardowskiFunction F ∧ t < 0 ∧
      ∀ u : X, 0 < dist u (f u) →
        0 < dist u₀ (f u) ∧ F (dist u (f u)) ≤ F (dist u₀ (f u)) + t := Iff.rfl

/-- A self-mapping $f : X \to X$ on a pseudometric space is an *$F_c$-expanding map centered at
$u_0$* if there exist $F \in \mathcal{F}$ and $t < 0$ witnessing `IsFCircleExpandingAt F t u₀ f`.
-/
@[expose] def IsFCircleExpanding {X : Type*} [PseudoMetricSpace X] (u₀ : X) (f : X → X) : Prop :=
  ∃ F t, IsFCircleExpandingAt F t u₀ f

@[grind =]
lemma isFCircleExpanding_iff {X : Type*} [PseudoMetricSpace X] {u₀ : X} {f : X → X} :
    IsFCircleExpanding u₀ f ↔ ∃ F t, IsFCircleExpandingAt F t u₀ f := Iff.rfl

/-- Auxiliary minimum $m_{s_{u, v, z}} := \min \{m(u, u, u), m(v, v, v), m(z, z, z)\}$. -/
@[expose] def msMin {Y : Type*} (m : Y → Y → Y → ℝ) (u v z : Y) : ℝ :=
  min (m u u u) (min (m v v v) (m z z z))

@[simp, grind =] lemma msMin_apply {Y : Type*} (m : Y → Y → Y → ℝ) (u v z : Y) :
    msMin m u v z = min (m u u u) (min (m v v v) (m z z z)) := rfl

/-- Auxiliary maximum $M_{s_{u, v, z}} := \max \{m(u, u, u), m(v, v, v), m(z, z, z)\}$. -/
@[expose] def msMax {Y : Type*} (m : Y → Y → Y → ℝ) (u v z : Y) : ℝ :=
  max (m u u u) (max (m v v v) (m z z z))

@[simp, grind =] lemma msMax_apply {Y : Type*} (m : Y → Y → Y → ℝ) (u v z : Y) :
    msMax m u v z = max (m u u u) (max (m v v v) (m z z z)) := rfl

/-- Predicate characterizing an $M_s$-metric $m : Y^3 \to \mathbb{R}_{\ge 0}$. -/
@[expose] def IsMsMetric {Y : Type*} (m : Y → Y → Y → ℝ) : Prop :=
  (∀ u v z, 0 ≤ m u v z) ∧
  (∀ u v z, (m u u u = m v v v ∧ m v v v = m z z z ∧ m z z z = m u v z) ↔ (u = v ∧ v = z)) ∧
  (∀ u v z, msMin m u v z ≤ m u v z) ∧
  (∀ u v, m u u v = m v v u) ∧
  (∀ u v z t, m u v z - msMin m u v z ≤
    (m u u t - msMin m u u t) + (m v v t - msMin m v v t) + (m z z t - msMin m z z t))

@[grind =]
lemma isMsMetric_iff {Y : Type*} {m : Y → Y → Y → ℝ} :
    IsMsMetric m ↔ (∀ u v z, 0 ≤ m u v z) ∧
      (∀ u v z, (m u u u = m v v v ∧ m v v v = m z z z ∧ m z z z = m u v z) ↔ (u = v ∧ v = z)) ∧
      (∀ u v z, msMin m u v z ≤ m u v z) ∧ (∀ u v, m u u v = m v v u) ∧
      (∀ u v z t, m u v z - msMin m u v z ≤
        (m u u t - msMin m u u t) + (m v v t - msMin m v v t) +
          (m z z t - msMin m z z t)) :=
  Iff.rfl

/-- Circle $C_{u_0, \rho} = \{u \in Y \mid m(u_0, u, u) - m_{s_{u_0, u, u}} = \rho\}$ in an
$M_s$-metric space. -/
@[expose] def msSphere {Y : Type*} (m : Y → Y → Y → ℝ) (u₀ : Y) (ρ : ℝ) : Set Y :=
  {u | m u₀ u u - msMin m u₀ u u = ρ}

@[simp, grind =] lemma mem_msSphere {Y : Type*} {m : Y → Y → Y → ℝ} {u₀ u : Y} {ρ : ℝ} :
    u ∈ msSphere m u₀ ρ ↔ m u₀ u u - msMin m u₀ u u = ρ := Iff.rfl

/-- A circle `msSphere m u₀ ρ` is a *fixed circle* of `f : Y → Y` if `f u = u` on it. -/
@[expose] def IsMsFixedCircle {Y : Type*} (m : Y → Y → Y → ℝ) (f : Y → Y) (u₀ : Y) (ρ : ℝ) :
    Prop :=
  ∀ u ∈ msSphere m u₀ ρ, f u = u

@[simp, grind =] lemma isMsFixedCircle_iff {Y : Type*} {m : Y → Y → Y → ℝ} {f : Y → Y} {u₀ : Y}
    {ρ : ℝ} :
    IsMsFixedCircle m f u₀ ρ ↔ ∀ u ∈ msSphere m u₀ ρ, f u = u := Iff.rfl

/-- Open question on $M_s$-metric fixed circles under linear contractions (`k > 1`). -/
@[expose] def MsLinearContractiveQuestion : Prop :=
  ∀ (Y : Type) (m : Y → Y → Y → ℝ), IsMsMetric m →
    ∀ (k : ℝ), 1 < k → ∀ (f : Y → Y), f.Surjective →
      (∃ u₀ : Y, ∀ u : Y, m u (f u) (f (f u)) ≤ k * m u₀ u (f u)) →
      ∃ c : Y, ∃ ρ ≥ 0, (msSphere m c ρ).Nonempty ∧ IsMsFixedCircle m f c ρ

/-- Open question on $M_s$-metric fixed circles under $F$-expanding mappings. -/
@[expose] def MsFExpandingQuestion : Prop :=
  ∀ (Y : Type) (m : Y → Y → Y → ℝ), IsMsMetric m →
    ∀ (t : ℝ) (F : ℝ → ℝ), 0 < t → IsWardowskiFunction F →
      ∀ (f : Y → Y), f.Surjective →
        (∃ u₀ : Y, ∀ u : Y, 0 < m u (f u) (f (f u)) →
          0 < m u₀ u (f u) ∧ F (m u₀ u (f u)) + t ≤ F (m u (f u) (f (f u)))) →
        ∃ c : Y, ∃ ρ ≥ 0, (msSphere m c ρ).Nonempty ∧ IsMsFixedCircle m f c ρ

end

end Papers.arxiv_2101_10770

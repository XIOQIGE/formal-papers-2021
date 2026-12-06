module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Soon-Mo Jung, "Hyers-Ulam stability of isometries on bounded domains",
arXiv:2105.00179 (v1), https://arxiv.org/abs/2105.00179.
Original paper copyright (c) 2021 Soon-Mo Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Topology.MetricSpace.QuasiIsometry
import Papers.arxiv_2105_00179.Defs
import Papers.arxiv_2105_00179.FickettProjection
import Papers.arxiv_2105_00179.FickettCounterexamples
import PaperLib.Geometry.Euclidean.IsometricApproximation

/-!
# Fickett's Stability Theorem on Bounded Euclidean Domains

This module assembles the main positive stability theorems for rough isometric embeddings on
bounded subsets of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) from Soon-Mo Jung,
*Hyers-Ulam stability of isometries on bounded domains*, `arXiv:2105.00179v1`, inside
`namespace Papers.arxiv_2105_00179`:

* `fickett_isometry_approx_of_diam_le_one`: unit-diameter form ($\mathrm{diam}(D) \le 1$,
  $0 \le \varepsilon \le 1$) with quantitative bound $27 \varepsilon^{1/2^n}$.
* `fickett_isometry_approx_of_diam_le_one_of_two_le`: specialization for $n \ge 2$ and
  $0 < \varepsilon \le 1$.
* `fickett_isometry_approx_of_isBounded`: scale-covariant form for domains of pairwise distance
  at most $R > 0$ and $0 \le \varepsilon \le R$ with bound $27 R (\varepsilon / R)^{1/2^n}$.
* `fickett_global_isometryEquiv_approx_of_diam_le_one`: global surjective Euclidean isometry
  extension $U : \mathbb{R}^n \simeq_{\mathrm{i}} \mathbb{R}^n$ on unit-diameter domains.
* `fickett_diam_le_one_witness`: non-degenerate non-isometric joint witness on the closed ball of
  radius $1/2$.
-/

public section

namespace Papers.arxiv_2105_00179

/-- **Fickett's stability theorem** (unit-diameter form): for any bounded subset
$D \subseteq \mathbb{R}^n$ with $\mathrm{diam}(D) \le 1$, any $0 \le \varepsilon \le 1$, and any
$\varepsilon$-rough isometric embedding $f : D \to \mathbb{R}^n$, there exists an isometry
$U : D \to \mathbb{R}^n$ such that $\|f(x) - U(x)\| \le 27 \varepsilon^{1/2^n}$ for all
$x \in D$. -/
theorem fickett_isometry_approx_of_diam_le_one {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded D) (hD_diam : Metric.diam D ≤ 1)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {f : D → EuclideanSpace ℝ (Fin n)} (hf : Metric.IsRoughIsometricEmbedding ε f) :
    ∃ U : D → EuclideanSpace ℝ (Fin n), Isometry U ∧
      ∀ x : D, ‖f x - U x‖ ≤ 27 * ε ^ ((1 : ℝ) / (2 ^ n : ℝ)) := by
  rcases eq_or_lt_of_le hε₀ with rfl | hε_pos
  · have hf_dist := (isRoughIsometricEmbedding_subtype_iff.mp hf).2
    refine ⟨f, Isometry.of_dist_eq fun x y ↦ ?_, fun x ↦ ?_⟩
    · have hd := hf_dist x y
      rw [abs_nonpos_iff, sub_eq_zero] at hd
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, hd]
    · rw [sub_self, norm_zero]
      positivity
  · have hD_dist : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ 1 := fun x hx y hy ↦ by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hD_bdd hx hy).trans hD_diam
    obtain ⟨U₀, hU₀_iso, hU₀_bound⟩ := fickett_aux n n le_rfl D hD_dist hε_pos hε₁ f hf
    refine ⟨fun x ↦ U₀ x.1, hU₀_iso.comp isometry_subtype_coe, fun x ↦ ?_⟩
    exact (hU₀_bound x).trans
      (mul_le_mul_of_nonneg_right (fickettConst_le_twentySeven n) (by positivity))

/-- **Fickett's stability theorem** for dimension $n \ge 2$ and strictly positive distortion
$0 < \varepsilon \le 1$ under the unit-diameter normalization $\mathrm{diam}(D) \le 1$. -/
theorem fickett_isometry_approx_of_diam_le_one_of_two_le {n : ℕ} (_hn : 2 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded D) (hD_diam : Metric.diam D ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε₁ : ε ≤ 1)
    {f : D → EuclideanSpace ℝ (Fin n)} (hf : Metric.IsRoughIsometricEmbedding ε f) :
    ∃ U : D → EuclideanSpace ℝ (Fin n), Isometry U ∧
      ∀ x : D, ‖f x - U x‖ ≤ 27 * ε ^ ((1 : ℝ) / (2 ^ n : ℝ)) :=
  fickett_isometry_approx_of_diam_le_one hD_bdd hD_diam hε_pos.le hε₁ hf

/-- **Fickett's stability theorem** (scale-covariant bounded-domain form): for any subset
$D \subseteq \mathbb{R}^n$ of pairwise distance at most $R > 0$, any $0 \le \varepsilon \le R$,
and any $\varepsilon$-rough isometric embedding $f : D \to \mathbb{R}^n$, there exists an isometry
$U : D \to \mathbb{R}^n$ such that $\|f(x) - U(x)\| \le 27 R (\varepsilon / R)^{1/2^n}$ for all
$x \in D$. -/
theorem fickett_isometry_approx_of_isBounded {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {R : ℝ} (hR : 0 < R) (hD : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ R)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hεR : ε ≤ R)
    {f : D → EuclideanSpace ℝ (Fin n)} (hf : Metric.IsRoughIsometricEmbedding ε f) :
    ∃ U : D → EuclideanSpace ℝ (Fin n), Isometry U ∧
      ∀ x : D, ‖f x - U x‖ ≤ 27 * R * (ε / R) ^ ((1 : ℝ) / (2 ^ n : ℝ)) := by
  let D' : Set (EuclideanSpace ℝ (Fin n)) := {z | R • z ∈ D}
  have hD'_dist : ∀ z₁ ∈ D', ∀ z₂ ∈ D', dist z₁ z₂ ≤ 1 := by
    intro z₁ hz₁ z₂ hz₂
    have hRz : dist (R • z₁) (R • z₂) ≤ R := hD (R • z₁) hz₁ (R • z₂) hz₂
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      ← dist_eq_norm] at hRz
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hRz) hR
  have hD'_bdd : Bornology.IsBounded D' := by
    by_cases hne : D'.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      exact Metric.isBounded_closedBall.subset fun z hz ↦
        Metric.mem_closedBall.mpr (hD'_dist z hz z₀ hz₀)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact Bornology.isBounded_empty
  have hD'_diam : Metric.diam D' ≤ 1 :=
    Metric.diam_le_of_forall_dist_le zero_le_one hD'_dist
  let f' : D' → EuclideanSpace ℝ (Fin n) := fun z ↦ R⁻¹ • f ⟨R • z.1, z.2⟩
  have hf'_eps : Metric.IsRoughIsometricEmbedding (ε / R) f' := by
    rw [isRoughIsometricEmbedding_subtype_iff]
    refine ⟨div_nonneg hε₀ hR.le, fun z₁ z₂ ↦ ?_⟩
    have hcod : ‖f' z₁ - f' z₂‖ = R⁻¹ * ‖f ⟨R • z₁.1, z₁.2⟩ - f ⟨R • z₂.1, z₂.2⟩‖ := by
      simp only [f', ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hdom : ‖(z₁ : EuclideanSpace ℝ (Fin n)) - z₂‖ = R⁻¹ * ‖R • z₁.1 - R • z₂.1‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, inv_mul_cancel_left₀ hR.ne']
    rw [hcod, hdom, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    have horig :=
      (isRoughIsometricEmbedding_subtype_iff.mp hf).2 ⟨R • z₁.1, z₁.2⟩ ⟨R • z₂.1, z₂.2⟩
    calc R⁻¹ * |‖f ⟨R • z₁.1, z₁.2⟩ - f ⟨R • z₂.1, z₂.2⟩‖ - ‖R • z₁.1 - R • z₂.1‖|
        ≤ R⁻¹ * ε := mul_le_mul_of_nonneg_left horig (inv_nonneg.mpr hR.le)
      _ = ε / R := by rw [div_eq_inv_mul]
  have hεR₀ : 0 ≤ ε / R := div_nonneg hε₀ hR.le
  have hεR₁ : ε / R ≤ 1 := (div_le_one hR).mpr hεR
  obtain ⟨U', hU'_iso, hU'_bound⟩ :=
    fickett_isometry_approx_of_diam_le_one hD'_bdd hD'_diam hεR₀ hεR₁ hf'_eps
  let ι : D → D' := fun x ↦ ⟨R⁻¹ • x.1, by simp [D', smul_smul, mul_inv_cancel₀ hR.ne', x.2]⟩
  refine ⟨fun x ↦ R • U' (ι x), ?_, fun x ↦ ?_⟩
  · refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, ← dist_eq_norm,
      hU'_iso.dist_eq, Subtype.dist_eq, dist_eq_norm]
    simp only [ι, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [mul_inv_cancel_left₀ hR.ne', Subtype.dist_eq, dist_eq_norm]
  · have hx_ext : (⟨R • (ι x).1, (ι x).2⟩ : D) = x := by
      ext
      simp [ι, smul_smul, mul_inv_cancel₀ hR.ne']
    have herr : f x - R • U' (ι x) = R • (f' (ι x) - U' (ι x)) := by
      simp only [f', hx_ext, smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    rw [herr, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have hb := mul_le_mul_of_nonneg_left (hU'_bound (ι x)) hR.le
    linarith

/-- **Global Euclidean isometry approximation**: under the unit-diameter hypotheses of Fickett's
theorem, the approximating isometry on $D \subseteq \mathbb{R}^n$ extends to a global surjective
isometry $U : \mathbb{R}^n \simeq_{\mathrm{i}} \mathbb{R}^n$ satisfying
$\|f(x) - U(x)\| \le 27 \varepsilon^{1/2^n}$ for all $x \in D$. -/
theorem fickett_global_isometryEquiv_approx_of_diam_le_one {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded D) (hD_diam : Metric.diam D ≤ 1)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {f : D → EuclideanSpace ℝ (Fin n)} (hf : Metric.IsRoughIsometricEmbedding ε f) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
      ∀ x : D, ‖f x - U x‖ ≤ 27 * ε ^ ((1 : ℝ) / (2 ^ n : ℝ)) := by
  obtain ⟨U₀, hU₀_iso, hU₀_bound⟩ :=
    fickett_isometry_approx_of_diam_le_one hD_bdd hD_diam hε₀ hε₁ hf
  obtain ⟨U, hU_ext⟩ := EuclideanGeometry.exists_isometryEquiv_extend_of_isometry hU₀_iso
  refine ⟨U, fun x ↦ ?_⟩
  rw [hU_ext x]
  exact hU₀_bound x

/-- **Non-degenerate joint witness** for Fickett's unit-diameter stability theorem: for every
$n \ge 1$ and $0 < \varepsilon \le 1$, the closed ball $D = \overline{B}(0, 1/2)$ in $\mathbb{R}^n$
satisfies $\mathrm{diam}(D) \le 1$ and carries a non-isometric $\varepsilon$-rough isometric
embedding $f(x) = (1 + \varepsilon) x$ approximated within $27 \varepsilon^{1/2^n}$ by an isometry
$U : D \to \mathbb{R}^n$. -/
theorem fickett_diam_le_one_witness {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ (D : Set (EuclideanSpace ℝ (Fin n))) (f : D → EuclideanSpace ℝ (Fin n)),
      Bornology.IsBounded D ∧ Metric.diam D ≤ 1 ∧
      Metric.IsRoughIsometricEmbedding ε f ∧ ¬ Isometry f ∧
      ∃ U : D → EuclideanSpace ℝ (Fin n), Isometry U ∧
        ∀ x : D, ‖f x - U x‖ ≤ 27 * ε ^ ((1 : ℝ) / (2 ^ n : ℝ)) := by
  let D : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (1 / 2)
  have hD_bdd : Bornology.IsBounded D := Metric.isBounded_closedBall
  have hD_dist : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ 1 := by
    intro x hx y hy
    have hx₀ : dist x 0 ≤ 1 / 2 := Metric.mem_closedBall.mp hx
    have hy₀ : dist y 0 ≤ 1 / 2 := Metric.mem_closedBall.mp hy
    linarith [dist_triangle_right x y 0]
  have hD_diam : Metric.diam D ≤ 1 := Metric.diam_le_of_forall_dist_le zero_le_one hD_dist
  let f : D → EuclideanSpace ℝ (Fin n) := fun x ↦ (1 + ε) • x.1
  have hf_eps : Metric.IsRoughIsometricEmbedding ε f := by
    rw [isRoughIsometricEmbedding_subtype_iff]
    refine ⟨hε₀.le, fun x y ↦ ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
    have hdiff :
        (1 + ε) * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ -
          ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ =
          ε * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ := by ring
    rw [hdiff, abs_of_nonneg (by positivity)]
    have hxy : ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ≤ 1 := by
      simpa only [dist_eq_norm] using hD_dist x.1 x.2 y.1 y.2
    calc ε * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ≤ ε * 1 :=
          mul_le_mul_of_nonneg_left hxy hε₀.le
      _ = ε := mul_one ε
  have hf_not_iso : ¬ Isometry f := by
    intro hf_iso
    let i₀ : Fin n := ⟨0, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 / 2)
    have he₀_norm : ‖e₀‖ = 1 / 2 := by simp [e₀]
    have he₀_mem : e₀ ∈ D := by
      simp [D, Metric.mem_closedBall, dist_zero_right, he₀_norm]
    let p : D := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    let q : D := ⟨e₀, he₀_mem⟩
    have hdist_dom : dist q p = 1 / 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      simp [q, p, he₀_norm]
    have hdist_cod : dist (f q) (f p) = (1 + ε) * (1 / 2) := by
      rw [dist_eq_norm]
      simp only [f, q, p, smul_zero, sub_zero, norm_smul, Real.norm_eq_abs, he₀_norm]
      rw [abs_of_pos (by linarith)]
    have heq := hf_iso.dist_eq q p
    linarith
  exact ⟨D, f, hD_bdd, hD_diam, hf_eps, hf_not_iso,
    fickett_isometry_approx_of_diam_le_one hD_bdd hD_diam hε₀.le hε₁ hf_eps⟩

end Papers.arxiv_2105_00179

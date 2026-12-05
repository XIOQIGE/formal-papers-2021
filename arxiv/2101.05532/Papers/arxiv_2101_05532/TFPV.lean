module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Dynamics.Flow.SlowManifold
public import Papers.arxiv_2101_05532.Basic

import Mathlib.Data.Matrix.Mul

/-!
# Tikhonov--Fenichel Parameter Values, Stoleriu Ray Analysis, and Slow Manifold Projection

Formalization of Sections 3.2--3.3 and Appendix A of Eilertsen, Roussel, Schnell, and Walcher
(`arXiv:2101.05532` v1, `openMM1.tex`):

1. **General slow-manifold projection operator** $\Pi^M = I - P (Df \cdot P)^{-1} Df$ for a
   factorization $h(x) = P(x) f(x)$ in $\mathbb{R}^2$ with scalar constraint $f$: idempotence,
   kernel $\mathrm{im}(P)$, image $\ker(Df)$, and direct-sum splitting
   $\mathbb{R}^2 = \ker(Df) \oplus \mathrm{im}(P)$.
2. **Parameter-space geometry and Stoleriu ray analysis** (``, ``,
   ``, ``): enzyme-capacity inequality along $e_T = e(0) +
   k_0 / k_2$, failure of the origin scaling limit $z(e_T)/e_T$ as $e_T \to 0^+$, equivalence of
   the Stoleriu validity inequalities, absence of a critical manifold at $k_1 = 0$ when
   $k_0 \neq 0$, and incompatibility with $(s, c, e, p)(0) = (0, 0, e_T, 0)$.
3. **TFPV 1**: $(k_0, e_T) \mapsto \varepsilon (k_0^*, e_T^*)$, critical manifold
   $M = \{(s, c) \mid c = 0\}$, attracting normal hyperbolicity, `Dynamics.IsAmplitudeSplitting`
   and `Dynamics.HasFastSpectralGap` on $\mathbb{R} \times \mathbb{R}$, oblique projection $\Pi^M$,
   and open sQSSA reduction \eqref{QSSe}.
4. **TFPV 2**: $(k_0, k_1) \mapsto \varepsilon (k_0^*, k_1^*)$, critical manifold
   $M = \{(s, c) \mid c = 0\}$, `Dynamics.HasFastSpectralGap` with rate $k_{-1} + k_2$, linear
   reduced equation \eqref{linlimit1}/\eqref{eq:sprimek0k1}, and fast first integral
   $(k_{-1} + k_2) s + k_{-1} c$.
5. **TFPV 3**: $(k_0, k_2) \mapsto \varepsilon (k_0^*, k_2^*)$, QEA critical manifold
   $M = \{(s, c) \mid k_1 (e_T - c) s - k_{-1} c = 0\}$, `Dynamics.HasFastSpectralGap` along the
   QEA curve, projected reduced ODE \eqref{nonqss} vs classical QSS \eqref{falseQSS}, and fast
   first integral $s + c$.

## Main declarations

* `Papers.arxiv_2101_05532.slowManifoldProj`: $2 \times 2$ oblique projection matrix.
* `Papers.arxiv_2101_05532.ReactionRates.stoleriuE0`,
  `Papers.arxiv_2101_05532.ReactionRates.stoleriu_curve_fails_origin_limit`,
  `Papers.arxiv_2101_05532.ReactionRates.stoleriu_cond_eq_ray_cond`,
  `Papers.arxiv_2101_05532.ReactionRates.k1_zero_no_equilibrium_of_k0_ne`,
  `Papers.arxiv_2101_05532.ReactionRates.physiological_init_ne_stoleriu`: Section 3.2.
* `Papers.arxiv_2101_05532.ReactionRates.pertK0ET`,
  `Papers.arxiv_2101_05532.ReactionRates.projK0ET`,
  `Papers.arxiv_2101_05532.ReactionRates.hasFastSpectralGap_pertK0ET`,
  `Papers.arxiv_2101_05532.ReactionRates.reduced_pertK0ET_eq_sQSSA`: TFPV $(k_0, e_T)$.
* `Papers.arxiv_2101_05532.ReactionRates.pertK0K1`,
  `Papers.arxiv_2101_05532.ReactionRates.projK0K1`,
  `Papers.arxiv_2101_05532.ReactionRates.hasFastSpectralGap_pertK0K1`,
  `Papers.arxiv_2101_05532.ReactionRates.reduced_pertK0K1_eq`,
  `Papers.arxiv_2101_05532.ReactionRates.fastIntegral_pertK0K1`: TFPV $(k_0, k_1)$.
* `Papers.arxiv_2101_05532.ReactionRates.pertK0K2`,
  `Papers.arxiv_2101_05532.ReactionRates.qeaCurve`,
  `Papers.arxiv_2101_05532.ReactionRates.critPolyK0K2`,
  `Papers.arxiv_2101_05532.ReactionRates.projK0K2`,
  `Papers.arxiv_2101_05532.ReactionRates.inclK0K2`,
  `Papers.arxiv_2101_05532.ReactionRates.hasFastSpectralGap_pertK0K2_qeaCurve`,
  `Papers.arxiv_2101_05532.ReactionRates.reduced_pertK0K2_vec`,
  `Papers.arxiv_2101_05532.ReactionRates.reduced_pertK0K2_scalar`,
  `Papers.arxiv_2101_05532.ReactionRates.fastIntegral_pertK0K2`: TFPV $(k_0, k_2)$.

## Source correspondence

* `openMM1.tex` §3.2--3.3, ``--`` (lines 307--372).
* `openMM1.tex` Appendix A, `` (lines 758--907): eqs. \eqref{QSS}, \eqref{p2}--
  \eqref{nonqss}.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Matrix Set Topology

/-! ### 1. Planar Slow-Manifold Oblique Projection Operator -/

/-- The $2 \times 2$ oblique slow-manifold projection matrix
$\Pi^M = I_2 - (Df \cdot P)^{-1} P \cdot Df$ for a column vector
$P : \mathrm{Fin}\;2 \to \mathbb{R}$ and row vector $Df : \mathrm{Fin}\;2 \to \mathbb{R}$
(Appendix A, item 3). -/
noncomputable def slowManifoldProj (P Df : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then (1 : ℝ) else 0) - (P i * Df j) / (Df 0 * P 0 + Df 1 * P 1)

theorem slowManifoldProj_def (P Df : Fin 2 → ℝ) :
    slowManifoldProj P Df =
      Matrix.of fun i j ↦
        (if i = j then (1 : ℝ) else 0) - (P i * Df j) / (Df 0 * P 0 + Df 1 * P 1) := by rfl

@[simp, grind =]
theorem slowManifoldProj_apply (P Df : Fin 2 → ℝ) (i j : Fin 2) :
    slowManifoldProj P Df i j =
      (if i = j then (1 : ℝ) else 0) - (P i * Df j) / (Df 0 * P 0 + Df 1 * P 1) := by rfl

/-- Action of `slowManifoldProj P Df` on a vector `v : Fin 2 → ℝ`. -/
theorem slowManifoldProj_mulVec (P Df v : Fin 2 → ℝ) :
    (slowManifoldProj P Df).mulVec v =
      fun i ↦ v i - (Df 0 * v 0 + Df 1 * v 1) / (Df 0 * P 0 + Df 1 * P 1) * P i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, slowManifoldProj_apply]
  fin_cases i <;> simp <;> ring

/-- Idempotence $(\Pi^M)^2 = \Pi^M$ whenever $Df \cdot P \neq 0$. -/
theorem slowManifoldProj_mul_self {P Df : Fin 2 → ℝ} (h : Df 0 * P 0 + Df 1 * P 1 ≠ 0) :
    slowManifoldProj P Df * slowManifoldProj P Df = slowManifoldProj P Df := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, slowManifoldProj_apply]
  set D : ℝ := Df 0 * P 0 + Df 1 * P 1
  have hD : D ≠ 0 := h
  fin_cases i <;> fin_cases j <;>
    simp <;>
    field_simp [hD] <;>
    dsimp only [D] <;>
    ring

/-- Image of $\Pi^M$ lies in $\ker(Df)$ when $Df \cdot P \neq 0$. -/
theorem dotProduct_slowManifoldProj_mulVec {P Df : Fin 2 → ℝ} (h : Df 0 * P 0 + Df 1 * P 1 ≠ 0)
    (v : Fin 2 → ℝ) :
    Df 0 * (slowManifoldProj P Df).mulVec v 0 +
      Df 1 * (slowManifoldProj P Df).mulVec v 1 = 0 := by
  rw [slowManifoldProj_mulVec]
  field_simp [h]
  ring

/-- $\Pi^M$ fixes a vector $v$ if and only if $v \in \ker(Df)$ (assuming $Df \cdot P \neq 0$). -/
theorem slowManifoldProj_mulVec_eq_self_iff {P Df : Fin 2 → ℝ} (h : Df 0 * P 0 + Df 1 * P 1 ≠ 0)
    (v : Fin 2 → ℝ) :
    (slowManifoldProj P Df).mulVec v = v ↔ Df 0 * v 0 + Df 1 * v 1 = 0 := by
  constructor
  · intro hv
    have := dotProduct_slowManifoldProj_mulVec h v
    rwa [hv] at this
  · intro hker
    rw [slowManifoldProj_mulVec]
    funext i
    rw [hker, zero_div, zero_mul, sub_zero]

/-- $\Pi^M P = 0$ whenever $Df \cdot P \neq 0$. -/
theorem slowManifoldProj_mulVec_self_eq_zero {P Df : Fin 2 → ℝ}
    (h : Df 0 * P 0 + Df 1 * P 1 ≠ 0) :
    (slowManifoldProj P Df).mulVec P = 0 := by
  rw [slowManifoldProj_mulVec]
  funext i
  rw [div_self h, one_mul, sub_self, Pi.zero_apply]

/-- Unique direct-sum decomposition $v = u + w$ with $u \in \ker(Df)$ and $w \in \mathbb{R} P$. -/
theorem directSum_decomposition_slowManifoldProj {P Df : Fin 2 → ℝ}
    (h : Df 0 * P 0 + Df 1 * P 1 ≠ 0) (v : Fin 2 → ℝ) :
    let u := (slowManifoldProj P Df).mulVec v
    let c := (Df 0 * v 0 + Df 1 * v 1) / (Df 0 * P 0 + Df 1 * P 1)
    (∀ i, v i = u i + c * P i) ∧ (Df 0 * u 0 + Df 1 * u 1 = 0) := by
  refine ⟨fun i ↦ ?_, dotProduct_slowManifoldProj_mulVec h v⟩
  rw [slowManifoldProj_mulVec]
  ring

private lemma hasFastSpectralGap_of_eig_neg {π : (ℝ × ℝ) →L[ℝ] ℝ} {ι : ℝ →L[ℝ] (ℝ × ℝ)}
    {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hι : ∀ u : ℝ, L (ι u) = 0)
    (heig : ∀ w : ℝ × ℝ, π w = 0 → L w = (-ν) • w) :
    Dynamics.HasFastSpectralGap π ι L ν := by
  refine ⟨hι, fun w hw ↦ ?_, hν, fun lam w hlam hw ↦ ?_⟩
  · have hπ : π w = 0 := hw
    change π (L w) = 0
    rw [heig w hπ, map_smul, hπ, smul_zero]
  · have hπ : π w = 0 := hw
    rw [heig w hπ, neg_smul, sub_neg_eq_add, ← add_smul, norm_smul,
      Real.norm_of_nonneg (by linarith)]

namespace ReactionRates

/-! ### 2. Section 3.2: Parameter-Space Geometry and Stoleriu Ray Analysis -/

/-- Initial free enzyme concentration $e(0) = e_T - k_0 / k_2$ along the Stoleriu constraint
\eqref{StolRay} ($e_T = e(0) + k_0 / k_2$). -/
noncomputable def stoleriuE0 (r : ReactionRates) : ℝ := r.eT - r.k0 / r.k2

theorem stoleriuE0_def (r : ReactionRates) : r.stoleriuE0 = r.eT - r.k0 / r.k2 := by rfl

@[simp, grind =]
theorem stoleriuE0_apply (r : ReactionRates) : r.stoleriuE0 = r.eT - r.k0 / r.k2 := by rfl

/-- The Stoleriu ray relation $e_T = e_0 + k_0 / k_2$ holds iff `r.stoleriuE0 = e₀`. -/
theorem stoleriu_ray_iff (r : ReactionRates) (e₀ : ℝ) :
    r.eT = e₀ + r.k0 / r.k2 ↔ r.stoleriuE0 = e₀ := by
  rw [stoleriuE0_apply]
  constructor <;> intro h <;> linarith

/-- Along the Stoleriu constraint \eqref{StolRay}, $k_2 e_T - k_0 = k_2 e(0)$, so the enzyme
capacity condition $k_2 e_T - k_0 > 0$ follows automatically from $e(0) > 0$ and $k_2 > 0$. -/
theorem enzcap_of_stoleriuE0_pos (r : ReactionRates) (hk2 : 0 < r.k2)
    (he0 : 0 < r.stoleriuE0) :
    0 < r.k2 * r.eT - r.k0 := by
  rw [stoleriuE0_apply] at he0
  have h1 : r.k2 * (r.eT - r.k0 / r.k2) = r.k2 * r.eT - r.k0 := by
    field_simp [hk2.ne']
  rw [← h1]
  exact mul_pos hk2 he0

/-- **Section 3.2, eq. \eqref{z_over_eT} vs \eqref{StolRay}**: For fixed $e_0 > 0$ and $k_2 > 0$,
the Stoleriu curve $z(e_T) = k_2 (e_T - e_0)$ has $z(0) \neq 0$, restricts nonnegative influx
$k_0 \ge 0$ to $e_T \ge e_0 > 0$, and satisfies $z(e_T) / e_T \to -\infty$ as $e_T \to 0^+$, so no
finite limit $\lim_{e_T \to 0^+} z(e_T) / e_T$ exists (unlike a ray $z(e_T) = \gamma e_T$). -/
theorem stoleriu_curve_fails_origin_limit {k2 e0 : ℝ} (hk2 : 0 < k2) (he0 : 0 < e0) :
    let z : ℝ → ℝ := fun eT ↦ k2 * (eT - e0)
    z 0 ≠ 0 ∧ (∀ eT, 0 ≤ z eT → e0 ≤ eT) ∧
      Tendsto (fun eT ↦ z eT / eT) (𝓝[>] 0) atBot ∧
      Tendsto (fun eT ↦ |z eT / eT|) (𝓝[>] 0) atTop ∧
      ¬ ∃ L : ℝ, Tendsto (fun eT ↦ z eT / eT) (𝓝[>] 0) (𝓝 L) := by
  intro z
  have h0 : z 0 ≠ 0 := by dsimp only [z]; nlinarith
  have hbound : ∀ eT, 0 ≤ z eT → e0 ≤ eT := fun eT hz ↦ by
    dsimp only [z] at hz
    nlinarith
  have heq : ∀ eT : ℝ, eT ≠ 0 → z eT / eT = k2 - (k2 * e0) * eT⁻¹ := fun eT heT ↦ by
    dsimp only [z]; field_simp [heT]
  have hlim_bot : Tendsto (fun eT ↦ z eT / eT) (𝓝[>] 0) atBot := by
    rw [tendsto_atBot]
    intro b
    have hc : 0 < max (k2 - b) 1 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos (mul_pos hk2 he0) hc)] with eT heT
    rw [heq eT heT.1.ne']
    have h1 : eT * max (k2 - b) 1 < k2 * e0 := (lt_div_iff₀ hc).mp heT.2
    have h2 : max (k2 - b) 1 < k2 * e0 * eT⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ heT.1]
      linarith
    linarith [le_max_left (k2 - b) 1]
  have hlim_abs : Tendsto (fun eT ↦ |z eT / eT|) (𝓝[>] 0) atTop :=
    tendsto_abs_atBot_atTop.comp hlim_bot
  refine ⟨h0, hbound, hlim_bot, hlim_abs, fun ⟨L, hL⟩ ↦ ?_⟩
  have hbot' := tendsto_atBot.mp hlim_bot (L - 2)
  have hnhd := hL.eventually (Ioi_mem_nhds (by linarith : L - 1 < L))
  obtain ⟨e, heA, heB⟩ := (hbot'.and hnhd).exists
  linarith

/-- Contrast for \eqref{z_over_eT}: a true ray $z(e_T) = \gamma e_T$ satisfies $z(0) = 0$ and
$\lim_{e_T \to 0^+} z(e_T)/e_T = \gamma$. -/
theorem ray_curve_origin_limit (γ : ℝ) :
    let z : ℝ → ℝ := fun eT ↦ γ * eT
    z 0 = 0 ∧ Tendsto (fun eT ↦ z eT / eT) (𝓝[>] 0) (𝓝 γ) := by
  intro z
  refine ⟨by simp [z], ?_⟩
  refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun eT (heT : 0 < eT) ↦ ?_)
  dsimp only [z]
  exact (mul_div_cancel_right₀ γ heT.ne').symm

/-- **Section 3.2, eqs. \eqref{STOLcon} & \eqref{STOLconRay}**: Along $e_T = e_0 + k_0 / k_2$,
for $k_1, k_2, e_T \neq 0$ and $k_2 e_T - k_0 \neq 0$, the Stoleriu condition \eqref{STOLcon}
algebraically reduces to \eqref{STOLconRay}. -/
theorem stoleriu_cond_eq_ray_cond (r : ReactionRates) (hk1 : r.k1 ≠ 0) (hk2 : r.k2 ≠ 0)
    (heT : r.eT ≠ 0) (hcap : r.k2 * r.eT - r.k0 ≠ 0) (s₀ : ℝ) :
    let α : ℝ := r.k0 / (r.k2 * r.eT)
    r.k1 * ((s₀ + r.km * (1 / (1 - α)) + r.k0 / r.k2) - r.eT) =
      (r.k1 * s₀ + (r.km1 + r.k2) * (1 / (1 - α))) - r.k1 * r.stoleriuE0 := by
  intro α
  have hk2eT : r.k2 * r.eT ≠ 0 := mul_ne_zero hk2 heT
  have h1m : 1 - α ≠ 0 := by
    dsimp only [α]
    rw [one_sub_div hk2eT]
    exact div_ne_zero hcap hk2eT
  rw [km_def, stoleriuE0_apply]
  field_simp [hk1, hk2, h1m]
  ring

/-- Inequality equivalence between \eqref{STOLcon} and \eqref{STOLconRay} for
$k_1, k_2, e_T > 0$ and $k_0 < k_2 e_T$. -/
theorem stoleriu_cond_lt_iff (r : ReactionRates) (hk1 : 0 < r.k1) (hk2 : 0 < r.k2)
    (heT : 0 < r.eT) (hcap : r.k0 < r.k2 * r.eT) (s₀ : ℝ) :
    let α : ℝ := r.k0 / (r.k2 * r.eT)
    r.eT < s₀ + r.km * (1 / (1 - α)) + r.k0 / r.k2 ↔
      r.k1 * r.stoleriuE0 < r.k1 * s₀ + (r.km1 + r.k2) * (1 / (1 - α)) := by
  intro α
  have h := r.stoleriu_cond_eq_ray_cond hk1.ne' hk2.ne' heT.ne' (sub_pos.mpr hcap).ne' s₀
  dsimp only at h
  constructor <;> intro hlt
  · have hpos : 0 < r.k1 * ((s₀ + r.km * (1 / (1 - α)) + r.k0 / r.k2) - r.eT) :=
      mul_pos hk1 (sub_pos.mpr hlt)
    linarith [h]
  · have hpos : 0 < r.k1 * ((s₀ + r.km * (1 / (1 - α)) + r.k0 / r.k2) - r.eT) := by linarith
    have hsub : 0 < (s₀ + r.km * (1 / (1 - α)) + r.k0 / r.k2) - r.eT :=
      pos_of_mul_pos_right hpos hk1.le
    linarith

/-- **Section 3.2, line 329**: Taking $k_1 = 0$ alone while $k_0 \neq 0$ (for nonnegative
$k_{-1}, k_2$, or whenever $k_{-1} + k_2 \neq 0$) leaves no equilibria in $\mathbb{R}^2$, hence
does not yield a critical manifold. -/
theorem k1_zero_no_equilibrium_of_k0_ne (r : ReactionRates) (hk0 : r.k0 ≠ 0)
    (hnonneg : (0 ≤ r.km1 ∧ 0 ≤ r.k2) ∨ r.km1 + r.k2 ≠ 0) (x : ℝ × ℝ) :
    ({ r with k1 := 0 } : ReactionRates).field x ≠ (0, 0) := by
  intro hzero
  have hs : ({ r with k1 := 0 } : ReactionRates).sDot x.1 x.2 = 0 := by
    have h := congrArg Prod.fst hzero
    simpa [field_apply] using h
  have hc : ({ r with k1 := 0 } : ReactionRates).cDot x.1 x.2 = 0 := by
    have h := congrArg Prod.snd hzero
    simpa [field_apply] using h
  rw [sDot_apply] at hs
  rw [cDot_apply] at hc
  simp only [zero_mul, sub_zero, zero_sub] at hs hc
  rcases hnonneg with ⟨hkm1, hk2⟩ | hsum
  · by_cases h0 : r.km1 + r.k2 = 0
    · have hm0 : r.km1 = 0 := by linarith
      rw [hm0, zero_mul, add_zero] at hs
      exact hk0 hs
    · have hc0 : x.2 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc)).resolve_left h0
      rw [hc0, mul_zero, add_zero] at hs
      exact hk0 hs
  · have hc0 : x.2 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc)).resolve_left hsum
    rw [hc0, mul_zero, add_zero] at hs
    exact hk0 hs

/-- **Section 3.2, line 331**: The physiological initial state $(s, c, e, p)(0) = (0, 0, e_T, 0)$
satisfies enzyme conservation $c(0) + e(0) = e_T$ yet violates Stoleriu's initial condition
$c(0) = k_0 / k_2$ whenever $k_0 \neq 0$ and $k_2 \neq 0$. -/
theorem physiological_init_ne_stoleriu (r : ReactionRates) (hk0 : r.k0 ≠ 0) (hk2 : r.k2 ≠ 0) :
    let y : ℝ × ℝ × ℝ × ℝ := (0, 0, r.eT, 0)
    y.2.1 + y.2.2.1 = r.eT ∧ y.2.1 ≠ r.k0 / r.k2 := by
  intro y
  refine ⟨by simp [y], ?_⟩
  exact Ne.symm (div_ne_zero hk0 hk2)

/-! ### 3. TFPV 1: $(k_0, e_T) \mapsto \varepsilon (k_0^*, e_T^*)$ -/

/-- Perturbed rate parameters along $(k_0, e_T) \mapsto (\varepsilon k_0, \varepsilon e_T)$
(eqs. \eqref{ray}, \eqref{p1}). -/
def pertK0ET (r : ReactionRates) (ε : ℝ) : ReactionRates :=
  { r with k0 := ε * r.k0, eT := ε * r.eT }

theorem pertK0ET_def (r : ReactionRates) (ε : ℝ) :
    r.pertK0ET ε = { r with k0 := ε * r.k0, eT := ε * r.eT } := by rfl

@[simp, grind =] theorem pertK0ET_k0 (r : ReactionRates) (ε : ℝ) :
    (r.pertK0ET ε).k0 = ε * r.k0 := by rfl
@[simp, grind =] theorem pertK0ET_eT (r : ReactionRates) (ε : ℝ) :
    (r.pertK0ET ε).eT = ε * r.eT := by rfl
@[simp, grind =] theorem pertK0ET_k1 (r : ReactionRates) (ε : ℝ) :
    (r.pertK0ET ε).k1 = r.k1 := by rfl
@[simp, grind =] theorem pertK0ET_k2 (r : ReactionRates) (ε : ℝ) :
    (r.pertK0ET ε).k2 = r.k2 := by rfl
@[simp, grind =] theorem pertK0ET_km1 (r : ReactionRates) (ε : ℝ) :
    (r.pertK0ET ε).km1 = r.km1 := by rfl

/-- Oblique slow-manifold projection $\Pi^M(v_1, v_2) = v_1 + \frac{k_1 s + k_{-1}}{k_1 s + k_{-1}
+ k_2} v_2$ onto the $s$-axis $M = \{c = 0\}$ for TFPV $(k_0, e_T)$. -/
noncomputable def projK0ET (r : ReactionRates) (s : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((r.k1 * s + r.km1) / (r.k1 * s + r.km1 + r.k2)) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem projK0ET_def (r : ReactionRates) (s : ℝ) :
    r.projK0ET s = ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((r.k1 * s + r.km1) / (r.k1 * s + r.km1 + r.k2)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ := by rfl

@[simp, grind =]
theorem projK0ET_apply (r : ReactionRates) (s : ℝ) (v : ℝ × ℝ) :
    r.projK0ET s v = v.1 + ((r.k1 * s + r.km1) / (r.k1 * s + r.km1 + r.k2)) * v.2 := by
  simp [projK0ET_def, smul_eq_mul]

/-- The pair `(r.projK0ET s, ContinuousLinearMap.inl ℝ ℝ ℝ)` is a canonical
`Dynamics.IsAmplitudeSplitting` on $\mathbb{R} \times \mathbb{R}$. -/
theorem isAmplitudeSplitting_projK0ET (r : ReactionRates) (s : ℝ) :
    Dynamics.IsAmplitudeSplitting (r.projK0ET s) (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
  intro u; simp

/-- At $\varepsilon = 0$, the critical manifold $M = \{(s, c) \mid c = 0\}$ consists entirely of
equilibria of `r.pertK0ET 0`. -/
theorem field_pertK0ET_zero_on_c_zero (r : ReactionRates) (s : ℝ) :
    (r.pertK0ET 0).field (s, 0) = (0, 0) := by
  simp [field_apply, sDot_apply, cDot_apply]

/-- Factorization $F(s, c, \varepsilon) = P(s) \cdot c + \varepsilon G(s)$ for TFPV $(k_0, e_T)$
(Section 3.3, line 350). -/
theorem field_pertK0ET_decomp (r : ReactionRates) (ε s c : ℝ) :
    (r.pertK0ET ε).sDot s c = (r.k1 * s + r.km1) * c + ε * (r.k0 - r.k1 * r.eT * s) ∧
    (r.pertK0ET ε).cDot s c = (-(r.k1 * s + r.km1 + r.k2)) * c + ε * (r.k1 * r.eT * s) := by
  constructor <;> simp [sDot_apply, cDot_apply] <;> ring

/-- Jacobian eigenvalues at $(s, 0)$ for `r.pertK0ET 0`: trace $-(k_1 s + k_{-1} + k_2) < 0$ and
determinant $0$, giving attracting normal hyperbolicity along $M = \{c = 0\}$. -/
theorem jacobian_pertK0ET_zero_on_c_zero (r : ReactionRates) (s : ℝ) :
    ((r.pertK0ET 0).jacobianAt s 0).trace = -(r.k1 * s + r.km1 + r.k2) ∧
    ((r.pertK0ET 0).jacobianAt s 0).det = 0 := by
  rw [trace_jacobianAt, det_jacobianAt]
  simp

/-- **Fast spectral gap for TFPV $(k_0, e_T)$**: whenever $k_1 s + k_{-1} + k_2 > 0$, the
linearization of `r.pertK0ET 0` at $(s, 0)$ satisfies `Dynamics.HasFastSpectralGap` with rate
$\nu = k_1 s + k_{-1} + k_2$. -/
theorem hasFastSpectralGap_pertK0ET (r : ReactionRates) (s : ℝ)
    (hden : 0 < r.k1 * s + r.km1 + r.k2) :
    Dynamics.HasFastSpectralGap (r.projK0ET s) (ContinuousLinearMap.inl ℝ ℝ ℝ)
      (ODE.prodMatrixCLM ((r.pertK0ET 0).jacobianAt s 0)) (r.k1 * s + r.km1 + r.k2) := by
  refine hasFastSpectralGap_of_eig_neg hden (fun u ↦ ?_) (fun w hw ↦ ?_)
  · ext <;> simp [ODE.prodMatrixCLM_apply]
  · rw [projK0ET_apply] at hw
    have hw1 : w.1 = -((r.k1 * s + r.km1) / (r.k1 * s + r.km1 + r.k2)) * w.2 := by linarith
    ext
    · simp only [ODE.prodMatrixCLM_apply, jacobianAt_00, jacobianAt_01, pertK0ET_eT, pertK0ET_k1,
        pertK0ET_km1, zero_mul, sub_self, Prod.smul_fst, smul_eq_mul, hw1]
      field_simp [hden.ne']
      ring
    · simp only [ODE.prodMatrixCLM_apply, jacobianAt_10, jacobianAt_11, pertK0ET_eT, pertK0ET_k1,
        pertK0ET_km1, pertK0ET_k2, zero_mul, sub_self, Prod.smul_snd, smul_eq_mul]
      ring

/-- Explicit oblique projection $\Pi^M$ for TFPV $(k_0, e_T)$ (Section 3.3, eq. line 359):
`[[1, (k_1 s + k_{-1}) / (k_1 s + k_{-1} + k_2)], [0, 0]]`, matching
`(ContinuousLinearMap.inl ℝ ℝ ℝ) (r.projK0ET s v)`. -/
theorem slowManifoldProj_pertK0ET (r : ReactionRates) (s : ℝ)
    (hden : r.k1 * s + r.km1 + r.k2 ≠ 0) :
    let P : Fin 2 → ℝ := ![r.k1 * s + r.km1, -(r.k1 * s + r.km1 + r.k2)]
    let Df : Fin 2 → ℝ := ![0, 1]
    slowManifoldProj P Df 0 0 = 1 ∧
    slowManifoldProj P Df 0 1 = (r.k1 * s + r.km1) / (r.k1 * s + r.km1 + r.k2) ∧
    slowManifoldProj P Df 1 0 = 0 ∧
    slowManifoldProj P Df 1 1 = 0 ∧
    ∀ v : ℝ × ℝ,
      ((slowManifoldProj P Df).mulVec ![v.1, v.2] 0,
        (slowManifoldProj P Df).mulVec ![v.1, v.2] 1) =
      ContinuousLinearMap.inl ℝ ℝ ℝ (r.projK0ET s v) := by
  intro P Df
  have hdp : Df 0 * P 0 + Df 1 * P 1 = -(r.k1 * s + r.km1 + r.k2) := by simp [P, Df]
  refine ⟨?_, ?_, ?_, ?_, fun v ↦ ?_⟩
  · rw [slowManifoldProj_apply, hdp]; simp [P, Df]
  · rw [slowManifoldProj_apply, hdp]
    simp only [Fin.reduceEq, ↓reduceIte, P, Df, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, zero_sub, div_neg, neg_neg]
  · rw [slowManifoldProj_apply, hdp]; simp [P, Df]
  · rw [slowManifoldProj_apply, hdp]
    simp only [↓reduceIte, P, Df, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rw [div_self (neg_ne_zero.mpr hden), sub_self]
  · rw [slowManifoldProj_mulVec, hdp]
    ext
    · simp only [P, Df, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add,
        div_neg, ContinuousLinearMap.inl_apply, projK0ET_apply]
      ring
    · simp only [P, Df, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add,
        div_neg, ContinuousLinearMap.inl_apply]
      field_simp [hden]
      ring

/-- **Section 3.3, eq. \eqref{QSSe}**: Projecting $G(s, 0, 0) = (k_0 - k_1 e_T s, k_1 e_T s)^T$
onto $T_{(s,0)} M$ via $\Pi^M$ (and `r.projK0ET s`) yields the open sQSSA
$\dot{s} = k_0 - k_2 e_T s / (K_M + s)$. -/
theorem reduced_pertK0ET_eq_sQSSA (r : ReactionRates) (hk1 : r.k1 ≠ 0) (s : ℝ)
    (hden : r.k1 * s + r.km1 + r.k2 ≠ 0) :
    let P : Fin 2 → ℝ := ![r.k1 * s + r.km1, -(r.k1 * s + r.km1 + r.k2)]
    let Df : Fin 2 → ℝ := ![0, 1]
    let G : Fin 2 → ℝ := ![r.k0 - r.k1 * r.eT * s, r.k1 * r.eT * s]
    (slowManifoldProj P Df).mulVec G 0 = r.sQSSARhs s ∧
    (slowManifoldProj P Df).mulVec G 1 = 0 ∧
    r.projK0ET s (r.k0 - r.k1 * r.eT * s, r.k1 * r.eT * s) = r.sQSSARhs s := by
  intro P Df G
  rw [slowManifoldProj_mulVec]
  have hkm : r.km + s = (r.k1 * s + r.km1 + r.k2) / r.k1 := by
    rw [km_def]; field_simp [hk1]; ring
  have hdp : Df 0 * P 0 + Df 1 * P 1 = -(r.k1 * s + r.km1 + r.k2) := by simp [P, Df]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [hdp, sQSSARhs_apply, hkm]
    simp only [P, Df, G, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add,
      div_neg, neg_mul, sub_neg_eq_add]
    field_simp [hk1, hden]
    ring
  · dsimp only
    rw [hdp]
    simp only [P, Df, G, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add,
      div_neg, mul_neg, neg_mul, neg_neg, sub_eq_zero]
    field_simp [hden]
  · rw [projK0ET_apply, sQSSARhs_apply, hkm]
    field_simp [hk1, hden]
    ring

/-! ### 4. TFPV 2: $(k_0, k_1) \mapsto \varepsilon (k_0^*, k_1^*)$ -/

/-- Perturbed rate parameters along $(k_0, k_1) \mapsto (\varepsilon k_0, \varepsilon k_1)$
(Appendix A, eq. \eqref{p2}). -/
def pertK0K1 (r : ReactionRates) (ε : ℝ) : ReactionRates :=
  { r with k0 := ε * r.k0, k1 := ε * r.k1 }

theorem pertK0K1_def (r : ReactionRates) (ε : ℝ) :
    r.pertK0K1 ε = { r with k0 := ε * r.k0, k1 := ε * r.k1 } := by rfl

@[simp, grind =] theorem pertK0K1_k0 (r : ReactionRates) (ε : ℝ) :
    (r.pertK0K1 ε).k0 = ε * r.k0 := by rfl
@[simp, grind =] theorem pertK0K1_eT (r : ReactionRates) (ε : ℝ) :
    (r.pertK0K1 ε).eT = r.eT := by rfl
@[simp, grind =] theorem pertK0K1_k1 (r : ReactionRates) (ε : ℝ) :
    (r.pertK0K1 ε).k1 = ε * r.k1 := by rfl
@[simp, grind =] theorem pertK0K1_k2 (r : ReactionRates) (ε : ℝ) :
    (r.pertK0K1 ε).k2 = r.k2 := by rfl
@[simp, grind =] theorem pertK0K1_km1 (r : ReactionRates) (ε : ℝ) :
    (r.pertK0K1 ε).km1 = r.km1 := by rfl

/-- Oblique slow-manifold projection $\Pi^M(v_1, v_2) = v_1 + \frac{k_{-1}}{k_{-1} + k_2} v_2$
for TFPV $(k_0, k_1)$. -/
noncomputable def projK0K1 (r : ReactionRates) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ +
    (r.km1 / (r.km1 + r.k2)) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem projK0K1_def (r : ReactionRates) :
    r.projK0K1 = ContinuousLinearMap.fst ℝ ℝ ℝ +
      (r.km1 / (r.km1 + r.k2)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by rfl

@[simp, grind =]
theorem projK0K1_apply (r : ReactionRates) (v : ℝ × ℝ) :
    r.projK0K1 v = v.1 + (r.km1 / (r.km1 + r.k2)) * v.2 := by
  simp [projK0K1_def, smul_eq_mul]

/-- The pair `(r.projK0K1, ContinuousLinearMap.inl ℝ ℝ ℝ)` is a canonical
`Dynamics.IsAmplitudeSplitting` on $\mathbb{R} \times \mathbb{R}$. -/
theorem isAmplitudeSplitting_projK0K1 (r : ReactionRates) :
    Dynamics.IsAmplitudeSplitting r.projK0K1 (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
  intro u; simp

/-- At $\varepsilon = 0$, the $s$-axis $M = \{c = 0\}$ is a critical manifold of `r.pertK0K1 0`. -/
theorem field_pertK0K1_zero_on_c_zero (r : ReactionRates) (s : ℝ) :
    (r.pertK0K1 0).field (s, 0) = (0, 0) := by
  simp [field_apply, sDot_apply, cDot_apply]

/-- Factorization $F(s, c, \varepsilon) = P \cdot c + \varepsilon G(s, c)$ for TFPV $(k_0, k_1)$
(Appendix A, lines 855--860). -/
theorem field_pertK0K1_decomp (r : ReactionRates) (ε s c : ℝ) :
    (r.pertK0K1 ε).sDot s c = r.km1 * c + ε * (r.k0 - r.k1 * (r.eT - c) * s) ∧
    (r.pertK0K1 ε).cDot s c = (-(r.km1 + r.k2)) * c + ε * (r.k1 * (r.eT - c) * s) := by
  constructor <;> simp [sDot_apply, cDot_apply] <;> ring

/-- Jacobian eigenvalues at $(s, 0)$ for `r.pertK0K1 0`: trace $-(k_{-1} + k_2)$ and det $0$. -/
theorem jacobian_pertK0K1_zero_on_c_zero (r : ReactionRates) (s : ℝ) :
    ((r.pertK0K1 0).jacobianAt s 0).trace = -(r.km1 + r.k2) ∧
    ((r.pertK0K1 0).jacobianAt s 0).det = 0 := by
  rw [trace_jacobianAt, det_jacobianAt]
  simp

/-- **Fast spectral gap for TFPV $(k_0, k_1)$**: whenever $k_{-1} + k_2 > 0$, the linearization of
`r.pertK0K1 0` at $(s, 0)$ satisfies `Dynamics.HasFastSpectralGap` with rate
$\nu = k_{-1} + k_2$. -/
theorem hasFastSpectralGap_pertK0K1 (r : ReactionRates) (s : ℝ) (hden : 0 < r.km1 + r.k2) :
    Dynamics.HasFastSpectralGap r.projK0K1 (ContinuousLinearMap.inl ℝ ℝ ℝ)
      (ODE.prodMatrixCLM ((r.pertK0K1 0).jacobianAt s 0)) (r.km1 + r.k2) := by
  refine hasFastSpectralGap_of_eig_neg hden (fun u ↦ ?_) (fun w hw ↦ ?_)
  · ext <;> simp [ODE.prodMatrixCLM_apply]
  · rw [projK0K1_apply] at hw
    have hw1 : w.1 = -(r.km1 / (r.km1 + r.k2)) * w.2 := by linarith
    ext
    · simp only [ODE.prodMatrixCLM_apply, jacobianAt_00, jacobianAt_01, pertK0K1_k1, pertK0K1_km1,
        zero_mul, neg_zero, zero_add, Prod.smul_fst, smul_eq_mul, hw1]
      field_simp [hden.ne']
    · simp only [ODE.prodMatrixCLM_apply, jacobianAt_10, jacobianAt_11, pertK0K1_k1, pertK0K1_km1,
        pertK0K1_k2, zero_mul, zero_add, Prod.smul_snd, smul_eq_mul]

/-- **Appendix A, eq. \eqref{eq:sprimek0k1} and Section 3.3, eq. \eqref{linlimit1}**:
Slow-manifold projection for TFPV $(k_0, k_1)$ yields the linear limiting law
$s' = k_0 - k_1 k_2 e_T s / (k_{-1} + k_2)$. -/
theorem reduced_pertK0K1_eq (r : ReactionRates) (hden : r.km1 + r.k2 ≠ 0) (s : ℝ) :
    let P : Fin 2 → ℝ := ![r.km1, -(r.km1 + r.k2)]
    let Df : Fin 2 → ℝ := ![0, 1]
    let G : Fin 2 → ℝ := ![r.k0 - r.k1 * r.eT * s, r.k1 * r.eT * s]
    (slowManifoldProj P Df).mulVec G 0 = r.k0 - r.k1 * r.k2 * r.eT / (r.km1 + r.k2) * s ∧
    (slowManifoldProj P Df).mulVec G 1 = 0 ∧
    r.projK0K1 (r.k0 - r.k1 * r.eT * s, r.k1 * r.eT * s) =
      r.k0 - r.k1 * r.k2 * r.eT / (r.km1 + r.k2) * s := by
  intro P Df G
  rw [slowManifoldProj_mulVec]
  have hdp : Df 0 * P 0 + Df 1 * P 1 = -(r.km1 + r.k2) := by simp [P, Df]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [hdp]
    simp only [P, Df, G, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add,
      div_neg, neg_mul, sub_neg_eq_add]
    field_simp [hden]; ring
  · dsimp only
    rw [hdp]
    simp only [P, Df, G, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add,
      div_neg, mul_neg, neg_mul, neg_neg, sub_eq_zero]
    field_simp [hden]
  · rw [projK0K1_apply]
    field_simp [hden]; ring

/-- **Appendix A, lines 874--877**: $(k_{-1} + k_2) s + k_{-1} c$ is a first integral of the fast
system `r.pertK0K1 0`, so its level set through $(s_0, c_0)$ intersects $M = \{c = 0\}$ at
$\widetilde{s}_0 = s_0 + \frac{k_{-1}}{k_{-1} + k_2} c_0$. -/
theorem fastIntegral_pertK0K1 (r : ReactionRates) (s c : ℝ) :
    (r.km1 + r.k2) * (r.pertK0K1 0).sDot s c + r.km1 * (r.pertK0K1 0).cDot s c = 0 := by
  simp [sDot_apply, cDot_apply]; ring

/-- Intersection of the fast first-integral level set through $(s_0, c_0)$ with $c = 0$. -/
theorem fastIntegral_pertK0K1_initVal (r : ReactionRates) (hden : r.km1 + r.k2 ≠ 0) (s₀ c₀ : ℝ) :
    let sTilde := s₀ + r.km1 / (r.km1 + r.k2) * c₀
    (r.km1 + r.k2) * sTilde + r.km1 * 0 = (r.km1 + r.k2) * s₀ + r.km1 * c₀ := by
  intro sTilde
  dsimp only [sTilde]
  field_simp [hden]; ring

/-! ### 5. TFPV 3: $(k_0, k_2) \mapsto \varepsilon (k_0^*, k_2^*)$ -/

/-- Perturbed rate parameters along $(k_0, k_2) \mapsto (\varepsilon k_0, \varepsilon k_2)$
(Appendix A, eq. \eqref{p3}). -/
def pertK0K2 (r : ReactionRates) (ε : ℝ) : ReactionRates :=
  { r with k0 := ε * r.k0, k2 := ε * r.k2 }

theorem pertK0K2_def (r : ReactionRates) (ε : ℝ) :
    r.pertK0K2 ε = { r with k0 := ε * r.k0, k2 := ε * r.k2 } := by rfl

@[simp, grind =] theorem pertK0K2_k0 (r : ReactionRates) (ε : ℝ) :
    (r.pertK0K2 ε).k0 = ε * r.k0 := by rfl
@[simp, grind =] theorem pertK0K2_eT (r : ReactionRates) (ε : ℝ) :
    (r.pertK0K2 ε).eT = r.eT := by rfl
@[simp, grind =] theorem pertK0K2_k1 (r : ReactionRates) (ε : ℝ) :
    (r.pertK0K2 ε).k1 = r.k1 := by rfl
@[simp, grind =] theorem pertK0K2_k2 (r : ReactionRates) (ε : ℝ) :
    (r.pertK0K2 ε).k2 = ε * r.k2 := by rfl
@[simp, grind =] theorem pertK0K2_km1 (r : ReactionRates) (ε : ℝ) :
    (r.pertK0K2 ε).km1 = r.km1 := by rfl

/-- Equilibrium curve $c = k_1 e_T s / (k_1 s + k_{-1})$ (critical manifold \eqref{Cmank0k2}
and quasi-equilibrium approximation QEA). -/
noncomputable def qeaCurve (r : ReactionRates) (s : ℝ) : ℝ :=
  r.k1 * r.eT * s / (r.k1 * s + r.km1)

theorem qeaCurve_def (r : ReactionRates) :
    r.qeaCurve = fun s ↦ r.k1 * r.eT * s / (r.k1 * s + r.km1) := by rfl

@[simp, grind =]
theorem qeaCurve_apply (r : ReactionRates) (s : ℝ) :
    r.qeaCurve s = r.k1 * r.eT * s / (r.k1 * s + r.km1) := by rfl

/-- Defining polynomial $f(s, c) = k_1 (e_T - c) s - k_{-1} c$ of the critical manifold
\eqref{Cmank0k2} for TFPV $(k_0, k_2)$. -/
def critPolyK0K2 (r : ReactionRates) (s c : ℝ) : ℝ :=
  r.k1 * (r.eT - c) * s - r.km1 * c

theorem critPolyK0K2_def (r : ReactionRates) :
    r.critPolyK0K2 = fun s c ↦ r.k1 * (r.eT - c) * s - r.km1 * c := by rfl

@[simp, grind =]
theorem critPolyK0K2_apply (r : ReactionRates) (s c : ℝ) :
    r.critPolyK0K2 s c = r.k1 * (r.eT - c) * s - r.km1 * c := by rfl

/-- Projection $\Pi(v_1, v_2) = v_1 + v_2$ along the fast fiber direction $(-1, 1)$ for
TFPV $(k_0, k_2)$. -/
def projK0K2 : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

theorem projK0K2_def :
    projK0K2 = ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ := by rfl

@[simp, grind =]
theorem projK0K2_apply (v : ℝ × ℝ) : projK0K2 v = v.1 + v.2 := by rfl

/-- Tangent inclusion $u \mapsto \frac{u}{k_1(e_T - c) + k_1 s + k_{-1}} (k_1 s + k_{-1},
k_1(e_T - c))$ into $T_{(s, c)} M$ for TFPV $(k_0, k_2)$. -/
noncomputable def inclK0K2 (r : ReactionRates) (s c : ℝ) : ℝ →L[ℝ] (ℝ × ℝ) :=
  let d : ℝ := r.k1 * (r.eT - c) + r.k1 * s + r.km1
  ((r.k1 * s + r.km1) / d) • ContinuousLinearMap.inl ℝ ℝ ℝ +
    (r.k1 * (r.eT - c) / d) • ContinuousLinearMap.inr ℝ ℝ ℝ

theorem inclK0K2_def (r : ReactionRates) (s c : ℝ) :
    r.inclK0K2 s c =
      let d : ℝ := r.k1 * (r.eT - c) + r.k1 * s + r.km1
      ((r.k1 * s + r.km1) / d) • ContinuousLinearMap.inl ℝ ℝ ℝ +
        (r.k1 * (r.eT - c) / d) • ContinuousLinearMap.inr ℝ ℝ ℝ := by rfl

@[simp, grind =]
theorem inclK0K2_apply (r : ReactionRates) (s c u : ℝ) :
    r.inclK0K2 s c u =
      (u * ((r.k1 * s + r.km1) / (r.k1 * (r.eT - c) + r.k1 * s + r.km1)),
       u * (r.k1 * (r.eT - c) / (r.k1 * (r.eT - c) + r.k1 * s + r.km1))) := by
  simp only [inclK0K2_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, smul_eq_mul, Prod.smul_mk,
    mul_zero, Prod.mk_add_mk, add_zero, zero_add]
  ext <;> ring

/-- Whenever $k_1(e_T - c) + k_1 s + k_{-1} \neq 0$, `(projK0K2, r.inclK0K2 s c)` is a
`Dynamics.IsAmplitudeSplitting` whose composition `incl ∘ proj` equals $\Pi^M$. -/
theorem isAmplitudeSplitting_projK0K2 (r : ReactionRates) (s c : ℝ)
    (hden : r.k1 * (r.eT - c) + r.k1 * s + r.km1 ≠ 0) :
    Dynamics.IsAmplitudeSplitting projK0K2 (r.inclK0K2 s c) ∧
    ∀ v : ℝ × ℝ,
      let P : Fin 2 → ℝ := ![-1, 1]
      let Df : Fin 2 → ℝ := ![r.k1 * (r.eT - c), -(r.k1 * s + r.km1)]
      ((slowManifoldProj P Df).mulVec ![v.1, v.2] 0,
        (slowManifoldProj P Df).mulVec ![v.1, v.2] 1) =
      r.inclK0K2 s c (projK0K2 v) := by
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [projK0K2_apply, inclK0K2_apply]
    set D : ℝ := r.k1 * (r.eT - c) + r.k1 * s + r.km1
    have hD : D ≠ 0 := hden
    field_simp [hD]
    dsimp only [D]
    ring
  · dsimp only
    rw [slowManifoldProj_mulVec, inclK0K2_apply, projK0K2_apply]
    set P : Fin 2 → ℝ := ![-1, 1]
    set Df : Fin 2 → ℝ := ![r.k1 * (r.eT - c), -(r.k1 * s + r.km1)]
    have hdp : Df 0 * P 0 + Df 1 * P 1 = -(r.k1 * (r.eT - c) + r.k1 * s + r.km1) := by
      simp [P, Df]; ring
    rw [hdp]
    set D : ℝ := r.k1 * (r.eT - c) + r.k1 * s + r.km1
    have hD : D ≠ 0 := hden
    ext
    · simp only [P, Df, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD]; dsimp only [D]; ring
    · simp only [P, Df, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD]; dsimp only [D]; ring

/-- On $f(s, c) = 0$, `(r.pertK0K2 0).field (s, c) = (0, 0)`. -/
theorem field_pertK0K2_zero_eq_zero_iff (r : ReactionRates) (s c : ℝ) :
    (r.pertK0K2 0).field (s, c) = (0, 0) ↔ r.critPolyK0K2 s c = 0 := by
  simp only [field_apply, sDot_apply, cDot_apply, pertK0K2_k0, pertK0K2_k1, pertK0K2_eT,
    pertK0K2_km1, pertK0K2_k2, critPolyK0K2_apply, zero_mul, zero_sub, add_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hc⟩; linarith
  · intro hf; constructor <;> linarith

/-- The QEA curve `c = qeaCurve s` lies on the critical manifold `critPolyK0K2 s c = 0`. -/
theorem critPolyK0K2_qeaCurve (r : ReactionRates) {s : ℝ} (hden : r.k1 * s + r.km1 ≠ 0) :
    r.critPolyK0K2 s (r.qeaCurve s) = 0 := by
  simp only [critPolyK0K2_apply, qeaCurve_apply]
  field_simp [hden]; ring

/-- Factorization $F(s, c, \varepsilon) = (-1, 1)^T f(s, c) + \varepsilon (k_0, -k_2 c)^T$
for TFPV $(k_0, k_2)$ (Appendix A, lines 891--897). -/
theorem field_pertK0K2_decomp (r : ReactionRates) (ε s c : ℝ) :
    (r.pertK0K2 ε).sDot s c = (-1) * r.critPolyK0K2 s c + ε * r.k0 ∧
    (r.pertK0K2 ε).cDot s c = 1 * r.critPolyK0K2 s c + ε * (-r.k2 * c) := by
  constructor <;> simp [sDot_apply, cDot_apply, critPolyK0K2_apply] <;> ring

/-- Jacobian eigenvalues on $M$ for `r.pertK0K2 0`: trace $-(k_1 (e_T - c) + k_1 s + k_{-1})$
and determinant $0$, giving attracting normal hyperbolicity for $0 \le c \le e_T$, $s \ge 0$. -/
theorem jacobian_pertK0K2_zero (r : ReactionRates) (s c : ℝ) :
    ((r.pertK0K2 0).jacobianAt s c).trace = -(r.k1 * (r.eT - c) + r.k1 * s + r.km1) ∧
    ((r.pertK0K2 0).jacobianAt s c).det = 0 := by
  rw [trace_jacobianAt, det_jacobianAt]
  simp

/-- **Fast spectral gap for TFPV $(k_0, k_2)$**: whenever $\nu = k_1 (e_T - c) + k_1 s + k_{-1}
> 0$, the linearization of `r.pertK0K2 0` at $(s, c)$ satisfies `Dynamics.HasFastSpectralGap`
with rate $\nu$. -/
theorem hasFastSpectralGap_pertK0K2 (r : ReactionRates) (s c : ℝ)
    (hden : 0 < r.k1 * (r.eT - c) + r.k1 * s + r.km1) :
    Dynamics.HasFastSpectralGap projK0K2 (r.inclK0K2 s c)
      (ODE.prodMatrixCLM ((r.pertK0K2 0).jacobianAt s c))
      (r.k1 * (r.eT - c) + r.k1 * s + r.km1) := by
  refine hasFastSpectralGap_of_eig_neg hden (fun u ↦ ?_) (fun w hw ↦ ?_)
  · rw [inclK0K2_apply]
    set D : ℝ := r.k1 * (r.eT - c) + r.k1 * s + r.km1
    have hD : D ≠ 0 := hden.ne'
    ext
    · simp only [ODE.prodMatrixCLM_apply, jacobianAt_00, jacobianAt_01, pertK0K2_k1, pertK0K2_eT,
        pertK0K2_km1, Prod.fst_zero]
      field_simp [hD]; dsimp only [D]; ring
    · simp only [ODE.prodMatrixCLM_apply, jacobianAt_10, jacobianAt_11, pertK0K2_k1, pertK0K2_eT,
        pertK0K2_km1, pertK0K2_k2, zero_mul, add_zero, Prod.snd_zero]
      field_simp [hD]; dsimp only [D]; ring
  · rw [projK0K2_apply] at hw
    have hw2 : w.2 = -w.1 := by linarith
    ext <;> simp only [ODE.prodMatrixCLM_apply, jacobianAt_00, jacobianAt_01, jacobianAt_10,
      jacobianAt_11, pertK0K2_k1, pertK0K2_eT, pertK0K2_km1, pertK0K2_k2, zero_mul, add_zero,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hw2] <;> ring

/-- Specialization of `hasFastSpectralGap_pertK0K2` along the QEA curve $c = \mathrm{qeaCurve}(s)$
for positive parameters and $s \ge 0$. -/
theorem hasFastSpectralGap_pertK0K2_qeaCurve {r : ReactionRates} (hr : r.IsPos) {s : ℝ}
    (hs : 0 ≤ s) :
    let c := r.qeaCurve s
    let ν := r.k1 * (r.eT - c) + r.k1 * s + r.km1
    0 < ν ∧
    Dynamics.IsAmplitudeSplitting projK0K2 (r.inclK0K2 s c) ∧
    Dynamics.HasFastSpectralGap projK0K2 (r.inclK0K2 s c)
      (ODE.prodMatrixCLM ((r.pertK0K2 0).jacobianAt s c)) ν := by
  rw [isPos_iff] at hr
  rcases hr with ⟨_, heT, hk1, _, hkm1⟩
  intro c ν
  have hden1 : 0 < r.k1 * s + r.km1 := by nlinarith
  have heTc : 0 < r.eT - c := by
    dsimp only [c]; rw [qeaCurve_apply]
    have heq : r.eT - r.k1 * r.eT * s / (r.k1 * s + r.km1) =
        r.eT * r.km1 / (r.k1 * s + r.km1) := by field_simp [hden1.ne']; ring
    rw [heq]
    exact div_pos (mul_pos heT hkm1) hden1
  have hν : 0 < ν := by dsimp only [ν]; nlinarith
  exact ⟨hν, (r.isAmplitudeSplitting_projK0K2 s c hν.ne').1, r.hasFastSpectralGap_pertK0K2 s c hν⟩

/-- **Appendix A, eq. line 900--902**: Slow-manifold projection for TFPV $(k_0, k_2)$ yields the
reduced vector field on $M$:
$(s', c') = \frac{k_0 - k_2 c}{k_1 (e_T - c) + k_1 s + k_{-1}} (k_1 s + k_{-1}, k_1 (e_T - c))$. -/
theorem reduced_pertK0K2_vec (r : ReactionRates) (s c : ℝ)
    (hden : r.k1 * (r.eT - c) + r.k1 * s + r.km1 ≠ 0) :
    let P : Fin 2 → ℝ := ![-1, 1]
    let Df : Fin 2 → ℝ := ![r.k1 * (r.eT - c), -(r.k1 * s + r.km1)]
    let G : Fin 2 → ℝ := ![r.k0, -r.k2 * c]
    (slowManifoldProj P Df).mulVec G 0 =
      (r.k0 - r.k2 * c) / (r.k1 * (r.eT - c) + r.k1 * s + r.km1) * (r.k1 * s + r.km1) ∧
    (slowManifoldProj P Df).mulVec G 1 =
      (r.k0 - r.k2 * c) / (r.k1 * (r.eT - c) + r.k1 * s + r.km1) * (r.k1 * (r.eT - c)) := by
  intro P Df G
  rw [slowManifoldProj_mulVec]
  have hdp : Df 0 * P 0 + Df 1 * P 1 = -(r.k1 * (r.eT - c) + r.k1 * s + r.km1) := by
    simp [P, Df]; ring
  constructor
  · dsimp only
    rw [hdp]
    simp only [P, Df, G, Matrix.cons_val_zero, Matrix.cons_val_one, div_neg, mul_neg, mul_one,
      neg_neg]
    set D : ℝ := r.k1 * (r.eT - c) + r.k1 * s + r.km1
    have hD : D ≠ 0 := hden
    field_simp [hD]; dsimp only [D]; ring
  · dsimp only
    rw [hdp]
    simp only [P, Df, G, Matrix.cons_val_zero, Matrix.cons_val_one, div_neg, mul_one,
      sub_neg_eq_add]
    set D : ℝ := r.k1 * (r.eT - c) + r.k1 * s + r.km1
    have hD : D ≠ 0 := hden
    field_simp [hD]; dsimp only [D]; ring

/-- **Appendix A, eq. \eqref{nonqss}**: Substituting the critical-manifold parameterization
$c = k_1 e_T s / (k_1 s + k_{-1})$ into the reduced $s'$-equation yields
$$
  s' = (k_1 s + k_{-1}) \cdot \frac{k_0 (k_1 s + k_{-1}) - k_2 k_1 e_T s}
    {k_1 k_{-1} e_T + (k_1 s + k_{-1})^2}.
$$ -/
theorem reduced_pertK0K2_scalar (r : ReactionRates) (s : ℝ)
    (h1 : r.k1 * s + r.km1 ≠ 0)
    (h2 : r.k1 * r.km1 * r.eT + (r.k1 * s + r.km1) ^ 2 ≠ 0) :
    let c := r.qeaCurve s
    (r.k0 - r.k2 * c) / (r.k1 * (r.eT - c) + r.k1 * s + r.km1) * (r.k1 * s + r.km1) =
      (r.k1 * s + r.km1) *
        ((r.k0 * (r.k1 * s + r.km1) - r.k2 * r.k1 * r.eT * s) /
          (r.k1 * r.km1 * r.eT + (r.k1 * s + r.km1) ^ 2)) := by
  intro c
  have hden_eq : r.k1 * (r.eT - c) + r.k1 * s + r.km1 =
      (r.k1 * r.km1 * r.eT + (r.k1 * s + r.km1) ^ 2) / (r.k1 * s + r.km1) := by
    dsimp only [c]; rw [qeaCurve_apply]; field_simp [h1]; ring
  rw [hden_eq]
  dsimp only [c]; rw [qeaCurve_apply]
  set D1 : ℝ := r.k1 * s + r.km1
  set Q : ℝ := r.k1 * r.km1 * r.eT + D1 ^ 2
  have h3 : Q / D1 ≠ 0 := div_ne_zero h2 h1
  field_simp [h1, h2, h3]

/-- **Appendix A, line 907**: $s + c$ is a first integral of the fast system `r.pertK0K2 0`. -/
theorem fastIntegral_pertK0K2 (r : ReactionRates) (s c : ℝ) :
    (r.pertK0K2 0).sDot s c + (r.pertK0K2 0).cDot s c = 0 := by
  rw [sDot_add_cDot]; simp

/-- **Remark 4.1(b) (``)**: For positive parameters, the singular perturbation
reduction \eqref{nonqss} for TFPV $(k_0, k_2)$ differs from the classical QSS reduction
$k_0 - k_2 k_1 e_T s / (k_1 s + k_{-1})$ at $s = 0$. -/
theorem reduced_pertK0K2_ne_classicalQSS {r : ReactionRates} (hr : r.IsPos) :
    let s : ℝ := 0
    (r.k1 * s + r.km1) *
      ((r.k0 * (r.k1 * s + r.km1) - r.k2 * r.k1 * r.eT * s) /
        (r.k1 * r.km1 * r.eT + (r.k1 * s + r.km1) ^ 2)) ≠
    r.k0 - r.k2 * r.k1 * r.eT * s / (r.k1 * s + r.km1) := by
  rw [isPos_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  intro s heq
  dsimp only [s] at heq
  have hden : 0 < r.k1 * r.km1 * r.eT + r.km1 ^ 2 := by positivity
  simp only [mul_zero, zero_add, sub_zero, zero_div] at heq
  rw [mul_div_assoc', div_eq_iff hden.ne'] at heq
  nlinarith [mul_pos (mul_pos hk0 hk1) (mul_pos hkm1 heT)]

end ReactionRates

end Papers.arxiv_2101_05532

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otmane Benchiheb, Fatimaezzahra Sadek,
   Mohamed Amouch, "On super-rigid and uniformly super-rigid operators", arXiv:2108.01424,
   https://arxiv.org/abs/2108.01424. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import Papers.arxiv_2108_01424.SuperRigid
public import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Point Spectrum of Super-Rigid Operators (`arXiv:2108.01424v1`, Section 2b)

Formalization of the spectral second half of Section 2 of *On super-rigid and uniformly super-rigid
operators* by Otmane Benchiheb, Fatimaezzahra Sadek, and Mohamed Amouch (`arXiv:2108.01424v1`,
submitted 2021-08-03; `main.tex` lines 407–495), built on
`Papers.arxiv_2108_01424.SuperRigid`, `TauCeti.Analysis.Normed.Module.Dual.Functoriality`, and
`PaperLib.Analysis.Normed.ComplexificationSpectrum`.

## Main declarations

- **Point-spectrum modulus equality & circle containment (`main.tex:409–432, 454–482`)**:
  `Papers.arxiv_2108_01424.eq_of_tendsto_mul_pow_one`,
  `Papers.arxiv_2108_01424.exists_pos_radius_of_const_norm`,
  `Papers.arxiv_2108_01424.IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue_precomp`,
  `Papers.arxiv_2108_01424.IsSuperRigid.not_hasEigenvalue_precomp_zero`,
  `Papers.arxiv_2108_01424.IsSuperRigid.norm_eq_of_hasEigenvalue_or_precomp`,
  `Papers.arxiv_2108_01424.IsSuperRigid.norm_eq_of_hasEigenvalue`,
  `Papers.arxiv_2108_01424.IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue_adjoint`,
  `Papers.arxiv_2108_01424.IsSuperRigid.not_hasEigenvalue_adjoint_zero`,
  `Papers.arxiv_2108_01424.IsSuperRigid.norm_eq_of_hasEigenvalue_or_adjoint`,
  `Papers.arxiv_2108_01424.pointSpectrum_subset_circle_of_isSuperRigid`,
  `Papers.arxiv_2108_01424.pointSpectrum_complexify_subset_circle_of_isSuperRigid`,
  `Papers.arxiv_2108_01424.pointSpectrum_union_precomp_subset_circle_of_isSuperRigid`,
  `Papers.arxiv_2108_01424.pointSpectrum_union_adjoint_subset_circle_of_isSuperRigid`,
  `Papers.arxiv_2108_01424.pointSpectrum_union_precomp_complexify_subset_circle_of_isSuperRigid`.
- **Unweighted backward shift counterexample (`main.tex:434–440`)**:
  `Papers.arxiv_2108_01424.unweightedBackwardShift`,
  `Papers.arxiv_2108_01424.isSuperRecurrent_unweightedBackwardShift`,
  `Papers.arxiv_2108_01424.not_isSuperRigid_unweightedBackwardShift`,
  `Papers.arxiv_2108_01424.hasEigenvalue_unweightedBackwardShift_iff`,
  `Papers.arxiv_2108_01424.pointSpectrum_unweightedBackwardShift`,
  `Papers.arxiv_2108_01424.exists_distinct_norm_eigenvalues_unweightedBackwardShift`.
- **Hilbert & Banach adjoint point spectrum of `lpDiagOp` (`main.tex:484–494`)**:
  `Papers.arxiv_2108_01424.lpDiagOp_two_adjoint_apply`,
  `Papers.arxiv_2108_01424.pointSpectrum_lpDiagOp_two`,
  `Papers.arxiv_2108_01424.pointSpectrum_adjoint_lpDiagOp_two`,
  `Papers.arxiv_2108_01424.pointSpectrum_precomp_lpDiagOp_two`,
  `Papers.arxiv_2108_01424.pointSpectrum_union_adjoint_lpDiagOp_two_subset_circle`,
  `Papers.arxiv_2108_01424.pointSpectrum_union_precomp_lpDiagOp_two_subset_circle`.

## Source correspondence

Corresponds to the second half of Section 2 of `main.tex`
(`arXiv:2108.01424v1`, lines 407–495):

- Proposition `` (`main.tex:409–414`):
  `Papers.arxiv_2108_01424.pointSpectrum_subset_circle_of_isSuperRigid`,
  `Papers.arxiv_2108_01424.pointSpectrum_complexify_subset_circle_of_isSuperRigid`.
- Remark (`main.tex:434–440`): `Papers.arxiv_2108_01424.unweightedBackwardShift`,
  `Papers.arxiv_2108_01424.isSuperRecurrent_unweightedBackwardShift`,
  `Papers.arxiv_2108_01424.not_isSuperRigid_unweightedBackwardShift`,
  `Papers.arxiv_2108_01424.hasEigenvalue_unweightedBackwardShift_iff`,
  `Papers.arxiv_2108_01424.pointSpectrum_unweightedBackwardShift`,
  `Papers.arxiv_2108_01424.exists_distinct_norm_eigenvalues_unweightedBackwardShift`.
- Proposition `` (`main.tex:454–459`):
  `Papers.arxiv_2108_01424.pointSpectrum_union_precomp_subset_circle_of_isSuperRigid`,
  `Papers.arxiv_2108_01424.pointSpectrum_union_adjoint_subset_circle_of_isSuperRigid`,
  `Papers.arxiv_2108_01424.pointSpectrum_union_precomp_complexify_subset_circle_of_isSuperRigid`.
- Example (`main.tex:484–494`): `Papers.arxiv_2108_01424.lpDiagOp_two_adjoint_apply`,
  `Papers.arxiv_2108_01424.pointSpectrum_lpDiagOp_two`,
  `Papers.arxiv_2108_01424.pointSpectrum_adjoint_lpDiagOp_two`,
  `Papers.arxiv_2108_01424.pointSpectrum_precomp_lpDiagOp_two`,
  `Papers.arxiv_2108_01424.pointSpectrum_union_adjoint_lpDiagOp_two_subset_circle`,
  `Papers.arxiv_2108_01424.pointSpectrum_union_precomp_lpDiagOp_two_subset_circle`.

## Formalization notes

1. Terminology slip at `main.tex:407, 456` (`arXiv:2108.01424v1`): prose before Propositions
   `` and `` refers to eigenvalues "of the same argument", whereas the
   displayed inclusions `{z ∈ ℂ : |z| = R}` (`R > 0`) and their proofs characterize circles of
   equal positive modulus (`pointSpectrum_subset_circle_of_isSuperRigid`,
   `pointSpectrum_union_precomp_subset_circle_of_isSuperRigid`).
-/

@[expose] public section

open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2108_01424

open Dynamics

section PointSpectrumTheory

private lemma pos_of_tendsto_mul_pow_one_sr {n : ℕ → ℕ} (hpos : ∀ k : ℕ, 1 ≤ n k)
    {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hlim : Filter.Tendsto (fun k ↦ a k * r ^ n k) Filter.atTop (nhds 1)) : 0 < r := by
  by_contra hle
  have hr0 : r = 0 := le_antisymm (not_lt.mp hle) hr
  have hzero : Filter.Tendsto (fun k ↦ a k * r ^ n k) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr fun k ↦ by
      have hnk : n k ≠ 0 := (Nat.zero_lt_one.trans_le (hpos k)).ne'
      simp [hr0, zero_pow hnk]
  exact zero_ne_one (tendsto_nhds_unique hzero hlim)

/-- Real sequence ratio lemma used in Propositions `` and `` and Theorem
``: if $a_k r_1^{n_k} \to 1$ and $a_k r_2^{n_k} \to 1$ along a strictly increasing
positive sequence $n_k \ge 1$ with $r_1, r_2 \ge 0$, then $r_1 = r_2$. -/
lemma eq_of_tendsto_mul_pow_one {n : ℕ → ℕ} (hn : StrictMono n)
    (hpos : ∀ k : ℕ, 1 ≤ n k) {a : ℕ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h₁ : Filter.Tendsto (fun k ↦ a k * r₁ ^ n k) Filter.atTop (nhds 1))
    (h₂ : Filter.Tendsto (fun k ↦ a k * r₂ ^ n k) Filter.atTop (nhds 1)) :
    r₁ = r₂ := by
  have hr₁_pos : 0 < r₁ := pos_of_tendsto_mul_pow_one_sr hpos hr₁ h₁
  have hr₂_pos : 0 < r₂ := pos_of_tendsto_mul_pow_one_sr hpos hr₂ h₂
  have hev : ∀ᶠ k in Filter.atTop, a k * r₂ ^ n k ≠ 0 :=
    h₂.eventually_ne one_ne_zero
  have hdiv : Filter.Tendsto (fun k ↦ (r₁ / r₂) ^ n k) Filter.atTop (nhds 1) := by
    have hq := h₁.div h₂ one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hev] with k hk
    have ha : a k ≠ 0 := fun ha0 ↦ hk (by rw [ha0, zero_mul])
    rw [Pi.div_apply, div_pow, mul_div_mul_left _ _ ha]
  let q : ℝ := r₁ / r₂
  have hq_pos : 0 < q := div_pos hr₁_pos hr₂_pos
  rcases lt_trichotomy q 1 with hlt | heq | hgt
  · have hzero : Filter.Tendsto (fun k ↦ q ^ n k) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hlt).comp hn.tendsto_atTop
    exact False.elim (zero_ne_one (tendsto_nhds_unique hzero hdiv))
  · exact (div_eq_one_iff_eq hr₂_pos.ne').mp heq
  · have hinv_one : Filter.Tendsto (fun k ↦ (q⁻¹) ^ n k) Filter.atTop (nhds 1) := by
      simpa only [inv_one] using (hdiv.inv₀ one_ne_zero).congr fun k ↦ (inv_pow q (n k)).symm
    have hzero : Filter.Tendsto (fun k ↦ (q⁻¹) ^ n k) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le)
        (inv_lt_one_of_one_lt₀ hgt)).comp hn.tendsto_atTop
    exact False.elim (zero_ne_one (tendsto_nhds_unique hzero hinv_one))

/-- Helper extracting a strictly positive common radius $R > 0$ from pairwise norm equality on any
(possibly empty) spectral predicate $P$. -/
lemma exists_pos_radius_of_const_norm {ι : Type*} (P : ι → Prop) (f : ι → ℝ)
    (hf_pos : ∀ i, P i → 0 < f i) (hf_eq : ∀ i j, P i → P j → f i = f j) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, P i → f i = R := by
  by_cases hex : ∃ i, P i
  · obtain ⟨i₀, hi₀⟩ := hex
    exact ⟨f i₀, hf_pos i₀ hi₀, fun i hi ↦ hf_eq i i₀ hi hi₀⟩
  · push Not at hex
    exact ⟨1, zero_lt_one, fun i hi ↦ False.elim (hex i hi)⟩

private lemma smul_pow_tendsto_norm_mul_pow_one {𝕜 Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {n : ℕ → ℕ} {a : ℕ → 𝕜} {μ : 𝕜} {y : Y} (hy : y ≠ 0)
    (hlim : Filter.Tendsto (fun k ↦ (a k * μ ^ n k) • y) Filter.atTop (nhds y)) :
    Filter.Tendsto (fun k ↦ ‖a k‖ * ‖μ‖ ^ n k) Filter.atTop (nhds 1) := by
  have hnorm : Filter.Tendsto (fun k ↦ (‖a k‖ * ‖μ‖ ^ n k) * ‖y‖) Filter.atTop (nhds ‖y‖) :=
    hlim.norm.congr fun k ↦ by rw [norm_smul, norm_mul, norm_pow]
  have hdiv := hnorm.div_const ‖y‖
  simpa only [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hy),
    div_self (norm_ne_zero_iff.mpr hy)] using hdiv

private lemma precomp_pow_apply_of_hasEigenvector {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} {μ : 𝕜} {f : StrongDual 𝕜 X}
    (hf : Module.End.HasEigenvector
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).toLinearMap μ f)
    (m : ℕ) (x : X) :
    f ((T ^ m) x) = μ ^ m * f x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (T x)]
    have hstep : f (T x) = μ * f x := by
      have heig : (ContinuousLinearMap.precomp 𝕜 T :
          StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) f = μ • f := hf.apply_eq_smul
      simpa only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
        smul_apply, smul_eq_mul] using DFunLike.congr_fun heig x
    rw [hstep, ← mul_assoc, ← pow_succ]

/-- If $(n_k, c_k)$ witnesses super-rigidity of $T$ and $\mu$ is an eigenvalue of the Banach dual
adjoint `ContinuousLinearMap.precomp 𝕜 T`, then $\|c_k\| \cdot \|\mu\|^{n_k} \to 1$
(`main.tex:460–482`). -/
theorem IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue_precomp {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    {n : ℕ → ℕ} {c : ℕ → 𝕜}
    (hlim : ∀ x : X, Filter.Tendsto (fun k ↦ c k • (T ^ n k) x) Filter.atTop (nhds x))
    {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).toLinearMap μ) :
    Filter.Tendsto (fun k ↦ ‖c k‖ * ‖μ‖ ^ n k) Filter.atTop (nhds 1) := by
  obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
  have hx₀ : ∃ x₀ : X, f x₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hf.2 (ContinuousLinearMap.ext hzero)
  obtain ⟨x₀, hx₀_ne⟩ := hx₀
  have hf_lim : Filter.Tendsto (fun k ↦ f (c k • (T ^ n k) x₀)) Filter.atTop (nhds (f x₀)) :=
    f.continuous.continuousAt.tendsto.comp (hlim x₀)
  refine smul_pow_tendsto_norm_mul_pow_one hx₀_ne (hf_lim.congr fun k ↦ ?_)
  rw [map_smul, precomp_pow_apply_of_hasEigenvector hf (n k) x₀, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-- The Banach dual adjoint `ContinuousLinearMap.precomp 𝕜 T` of a super-rigid operator $T$
cannot have $0$ as an eigenvalue. -/
theorem IsSuperRigid.not_hasEigenvalue_precomp_zero {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} (hT : IsSuperRigid T) :
    ¬ Module.End.HasEigenvalue
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).toLinearMap 0 := by
  intro h0
  obtain ⟨n, c, _, hpos, hlim⟩ := hT.exists_strictMono_pos
  have h1 := IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue_precomp hlim h0
  rw [norm_zero] at h1
  exact lt_irrefl 0 (pos_of_tendsto_mul_pow_one_sr hpos le_rfl h1)

/-- All eigenvalues of a super-rigid operator $T$ and of its Banach dual adjoint `precomp 𝕜 T`
have equal norm (`main.tex:460–482`). -/
theorem IsSuperRigid.norm_eq_of_hasEigenvalue_or_precomp {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    (hT : IsSuperRigid T) {μ₁ μ₂ : 𝕜}
    (h₁ : Module.End.HasEigenvalue T.toLinearMap μ₁ ∨
      Module.End.HasEigenvalue
        (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).toLinearMap μ₁)
    (h₂ : Module.End.HasEigenvalue T.toLinearMap μ₂ ∨
      Module.End.HasEigenvalue
        (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).toLinearMap μ₂) :
    ‖μ₁‖ = ‖μ₂‖ := by
  obtain ⟨n, c, hn, hpos, hlim⟩ := hT.exists_strictMono_pos
  have hlim₁ : Filter.Tendsto (fun k ↦ ‖c k‖ * ‖μ₁‖ ^ n k) Filter.atTop (nhds 1) :=
    h₁.elim (IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue hlim)
      (IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue_precomp hlim)
  have hlim₂ : Filter.Tendsto (fun k ↦ ‖c k‖ * ‖μ₂‖ ^ n k) Filter.atTop (nhds 1) :=
    h₂.elim (IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue hlim)
      (IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue_precomp hlim)
  exact eq_of_tendsto_mul_pow_one hn hpos (norm_nonneg _) (norm_nonneg _) hlim₁ hlim₂

/-- Any two eigenvalues of a super-rigid operator $T$ have equal norm (`main.tex:415–432`). -/
theorem IsSuperRigid.norm_eq_of_hasEigenvalue {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} (hT : IsSuperRigid T)
    {μ₁ μ₂ : 𝕜} (h₁ : Module.End.HasEigenvalue T.toLinearMap μ₁)
    (h₂ : Module.End.HasEigenvalue T.toLinearMap μ₂) :
    ‖μ₁‖ = ‖μ₂‖ :=
  hT.norm_eq_of_hasEigenvalue_or_precomp (Or.inl h₁) (Or.inl h₂)

private lemma inner_pow_of_adjoint_hasEigenvector {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X} {μ : 𝕜}
    {y : X} (hy : Module.End.HasEigenvector T.adjoint.toLinearMap μ y) (m : ℕ) (x : X) :
    inner 𝕜 y ((T ^ m) x) = (starRingEnd 𝕜 μ) ^ m * inner 𝕜 y x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (T x)]
    have hstep : inner 𝕜 y (T x) = starRingEnd 𝕜 μ * inner 𝕜 y x := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      have heig : T.adjoint y = μ • y := hy.apply_eq_smul
      rw [heig, inner_smul_left]
    rw [hstep, ← mul_assoc, ← pow_succ]

/-- If $(n_k, c_k)$ witnesses super-rigidity of $T$ on a Hilbert space $X$ and $\mu$ is an
eigenvalue of the Hilbert adjoint `T.adjoint`, then $\|c_k\| \cdot \|\mu\|^{n_k} \to 1$. -/
theorem IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue_adjoint {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    {n : ℕ → ℕ} {c : ℕ → 𝕜}
    (hlim : ∀ x : X, Filter.Tendsto (fun k ↦ c k • (T ^ n k) x) Filter.atTop (nhds x))
    {μ : 𝕜} (hμ : Module.End.HasEigenvalue T.adjoint.toLinearMap μ) :
    Filter.Tendsto (fun k ↦ ‖c k‖ * ‖μ‖ ^ n k) Filter.atTop (nhds 1) := by
  obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
  have hyy_ne : inner 𝕜 y y ≠ 0 := inner_self_ne_zero.mpr hy.2
  have hinner_lim :
      Filter.Tendsto (fun k ↦ inner 𝕜 y (c k • (T ^ n k) y)) Filter.atTop (nhds (inner 𝕜 y y)) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp (hlim y)
  have hstar_lim := smul_pow_tendsto_norm_mul_pow_one hyy_ne (hinner_lim.congr fun k ↦ by
    rw [inner_smul_right, inner_pow_of_adjoint_hasEigenvector hy (n k) y, smul_eq_mul,
      mul_assoc])
  simpa only [RCLike.norm_conj] using hstar_lim

/-- On a Hilbert space $X$, the Hilbert adjoint `T.adjoint` of a super-rigid operator $T$ cannot
have $0$ as an eigenvalue. -/
theorem IsSuperRigid.not_hasEigenvalue_adjoint_zero {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : IsSuperRigid T) :
    ¬ Module.End.HasEigenvalue T.adjoint.toLinearMap 0 := by
  intro h0
  obtain ⟨n, c, _, hpos, hlim⟩ := hT.exists_strictMono_pos
  have h1 := IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue_adjoint hlim h0
  rw [norm_zero] at h1
  exact lt_irrefl 0 (pos_of_tendsto_mul_pow_one_sr hpos le_rfl h1)

/-- On a Hilbert space $X$, any two eigenvalues of a super-rigid operator $T$ or its Hilbert
adjoint `T.adjoint` have equal norm. -/
theorem IsSuperRigid.norm_eq_of_hasEigenvalue_or_adjoint {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : IsSuperRigid T) {μ₁ μ₂ : 𝕜}
    (h₁ : Module.End.HasEigenvalue T.toLinearMap μ₁ ∨
      Module.End.HasEigenvalue T.adjoint.toLinearMap μ₁)
    (h₂ : Module.End.HasEigenvalue T.toLinearMap μ₂ ∨
      Module.End.HasEigenvalue T.adjoint.toLinearMap μ₂) :
    ‖μ₁‖ = ‖μ₂‖ := by
  obtain ⟨n, c, hn, hpos, hlim⟩ := hT.exists_strictMono_pos
  have hlim₁ : Filter.Tendsto (fun k ↦ ‖c k‖ * ‖μ₁‖ ^ n k) Filter.atTop (nhds 1) :=
    h₁.elim (IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue hlim)
      (IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue_adjoint hlim)
  have hlim₂ : Filter.Tendsto (fun k ↦ ‖c k‖ * ‖μ₂‖ ^ n k) Filter.atTop (nhds 1) :=
    h₂.elim (IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue hlim)
      (IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue_adjoint hlim)
  exact eq_of_tendsto_mul_pow_one hn hpos (norm_nonneg _) (norm_nonneg _) hlim₁ hlim₂

/-- Proposition `` (`main.tex:409–414`): if $T$ is super-rigid on a normed space over
$\mathbb{K}$, then its point spectrum is contained in a circle
$\{\mu \in \mathbb{K} \mid \|\mu\| = R\}$ of radius $R > 0$. -/
theorem pointSpectrum_subset_circle_of_isSuperRigid {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} (hT : IsSuperRigid T) :
    ∃ R : ℝ, 0 < R ∧
      {μ : 𝕜 | Module.End.HasEigenvalue T.toLinearMap μ} ⊆ {z : 𝕜 | ‖z‖ = R} :=
  exists_pos_radius_of_const_norm (fun μ : 𝕜 ↦ Module.End.HasEigenvalue T.toLinearMap μ)
    (fun μ ↦ ‖μ‖)
    (fun _ hμ ↦ norm_pos_iff.mpr fun h0 ↦ hT.not_hasEigenvalue_zero (h0 ▸ hμ))
    (fun _ _ h₁ h₂ ↦ hT.norm_eq_of_hasEigenvalue h₁ h₂)

/-- If $T$ is super-rigid on a real normed space, then the complex point spectrum of its
complexification `T.complexify` is contained in a circle $\{z \in \mathbb{C} \mid \|z\| = R\}$
of radius $R > 0$. -/
theorem pointSpectrum_complexify_subset_circle_of_isSuperRigid {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {T : X →L[ℝ] X} (hT : IsSuperRigid T) :
    ∃ R : ℝ, 0 < R ∧
      {μ : ℂ | Module.End.HasEigenvalue T.complexify.toLinearMap μ} ⊆ {z : ℂ | ‖z‖ = R} :=
  pointSpectrum_subset_circle_of_isSuperRigid hT.complexify

/-- Proposition `` (`main.tex:454–459`): if $T$ is super-rigid on a normed space over
$\mathbb{K}$, then all eigenvalues of $T$ and of its Banach dual adjoint
`ContinuousLinearMap.precomp 𝕜 T` lie on a single circle of radius $R > 0$. -/
theorem pointSpectrum_union_precomp_subset_circle_of_isSuperRigid {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    (hT : IsSuperRigid T) :
    ∃ R : ℝ, 0 < R ∧
      {μ : 𝕜 | Module.End.HasEigenvalue T.toLinearMap μ} ∪
        {μ : 𝕜 | Module.End.HasEigenvalue
          (ContinuousLinearMap.precomp 𝕜 T :
            StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).toLinearMap μ} ⊆
        {z : 𝕜 | ‖z‖ = R} := by
  obtain ⟨R, hR, hsub⟩ := exists_pos_radius_of_const_norm
    (fun μ : 𝕜 ↦ Module.End.HasEigenvalue T.toLinearMap μ ∨
      Module.End.HasEigenvalue
        (ContinuousLinearMap.precomp 𝕜 T :
          StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).toLinearMap μ)
    (fun μ ↦ ‖μ‖)
    (fun _ hμ ↦ norm_pos_iff.mpr fun h0 ↦
      (h0 ▸ hμ).elim hT.not_hasEigenvalue_zero hT.not_hasEigenvalue_precomp_zero)
    (fun _ _ h₁ h₂ ↦ hT.norm_eq_of_hasEigenvalue_or_precomp h₁ h₂)
  exact ⟨R, hR, fun μ hμ ↦ hsub μ hμ⟩

/-- Hilbert-space version of Proposition `` (`main.tex:454–459`): if $T$ is super-rigid
on a Hilbert space over `[RCLike 𝕜]`, then all eigenvalues of $T$ and of its Hilbert adjoint
`T.adjoint` lie on a single circle of radius $R > 0$. -/
theorem pointSpectrum_union_adjoint_subset_circle_of_isSuperRigid {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : IsSuperRigid T) :
    ∃ R : ℝ, 0 < R ∧
      {μ : 𝕜 | Module.End.HasEigenvalue T.toLinearMap μ} ∪
        {μ : 𝕜 | Module.End.HasEigenvalue T.adjoint.toLinearMap μ} ⊆
        {z : 𝕜 | ‖z‖ = R} := by
  obtain ⟨R, hR, hsub⟩ := exists_pos_radius_of_const_norm
    (fun μ : 𝕜 ↦ Module.End.HasEigenvalue T.toLinearMap μ ∨
      Module.End.HasEigenvalue T.adjoint.toLinearMap μ)
    (fun μ ↦ ‖μ‖)
    (fun _ hμ ↦ norm_pos_iff.mpr fun h0 ↦
      (h0 ▸ hμ).elim hT.not_hasEigenvalue_zero hT.not_hasEigenvalue_adjoint_zero)
    (fun _ _ h₁ h₂ ↦ hT.norm_eq_of_hasEigenvalue_or_adjoint h₁ h₂)
  exact ⟨R, hR, fun μ hμ ↦ hsub μ hμ⟩

/-- If $T$ is super-rigid on a real normed space, then all complex eigenvalues of its
complexification `T.complexify` and of `ContinuousLinearMap.precomp ℂ T.complexify` lie on a single
circle $\{z \in \mathbb{C} \mid \|z\| = R\}$ with $R > 0$. -/
theorem pointSpectrum_union_precomp_complexify_subset_circle_of_isSuperRigid {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {T : X →L[ℝ] X} (hT : IsSuperRigid T) :
    ∃ R : ℝ, 0 < R ∧
      {μ : ℂ | Module.End.HasEigenvalue T.complexify.toLinearMap μ} ∪
        {μ : ℂ | Module.End.HasEigenvalue
          (ContinuousLinearMap.precomp ℂ T.complexify :
            StrongDual ℂ (TauCeti.Complexification X) →L[ℂ]
              StrongDual ℂ (TauCeti.Complexification X)).toLinearMap μ} ⊆
        {z : ℂ | ‖z‖ = R} :=
  pointSpectrum_union_precomp_subset_circle_of_isSuperRigid hT.complexify

end PointSpectrumTheory

section UnweightedShiftRemark

/-- The unweighted unilateral backward shift $B$ on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable def unweightedBackwardShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  InnerProductSpace.lpLeftShift ℂ ℂ

private lemma unweightedBackwardShift_eq_weightedBackwardShift_one :
    unweightedBackwardShift =
      weightedBackwardShift (𝕜 := ℂ) (fun _ ↦ 1) ⟨1, fun _ ↦ by norm_num⟩ := by
  ext x k
  simp [unweightedBackwardShift]

/-- The unweighted backward shift on $\ell^2(\mathbb{N}, \mathbb{C})$ is super-recurrent. -/
theorem isSuperRecurrent_unweightedBackwardShift :
    IsSuperRecurrent unweightedBackwardShift := by
  rw [unweightedBackwardShift_eq_weightedBackwardShift_one]
  exact isSuperRecurrent_weightedBackwardShift _ _ fun _ ↦ one_ne_zero

/-- The unweighted backward shift on $\ell^2(\mathbb{N}, \mathbb{C})$ is not super-rigid. -/
theorem not_isSuperRigid_unweightedBackwardShift :
    ¬ IsSuperRigid unweightedBackwardShift := by
  rw [unweightedBackwardShift_eq_weightedBackwardShift_one]
  exact not_isSuperRigid_weightedBackwardShift _ _

/-- The point spectrum of the unweighted backward shift on $\ell^2(\mathbb{N}, \mathbb{C})$ is
the open unit ball $B(0, 1) \subseteq \mathbb{C}$ (`main.tex:434–440`). -/
theorem hasEigenvalue_unweightedBackwardShift_iff (μ : ℂ) :
    Module.End.HasEigenvalue unweightedBackwardShift.toLinearMap μ ↔
      μ ∈ Metric.ball (0 : ℂ) 1 := by
  constructor
  · intro hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hx_pow : ∀ n : ℕ, x n = μ ^ n * x 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have happ := congrArg (fun y : lp (fun _ : ℕ ↦ ℂ) 2 ↦ y n)
          (show unweightedBackwardShift x = μ • x from hx.apply_eq_smul)
        simp only [unweightedBackwardShift, InnerProductSpace.lpLeftShift_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul] at happ
        rw [happ, ih]
        ring
    have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hx.2 <| lp.ext <| funext fun n ↦ by simp [hx_pow n, h0]
    have hsum : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp x).summable (by norm_num)
    have hsum' : Summable (fun n : ℕ ↦ ‖x 0‖ ^ 2 * (‖μ‖ ^ 2) ^ n) := by
      refine hsum.congr fun n ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, hx_pow n, norm_mul, norm_pow]
      ring
    have hgeom : Summable (fun n : ℕ ↦ (‖μ‖ ^ 2) ^ n) :=
      (hsum'.mul_left (‖x 0‖ ^ 2)⁻¹).congr fun n ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0_ne)), one_mul]
    have hlt1 : ‖μ‖ ^ 2 < 1 := by
      simpa [Real.norm_of_nonneg (sq_nonneg ‖μ‖)] using
        (summable_geometric_iff_norm_lt_one.mp hgeom)
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg μ]
  · intro hμ
    rw [Metric.mem_ball, dist_zero_right] at hμ
    let v : lp (fun _ : ℕ ↦ ℂ) 2 :=
      ⟨fun n ↦ μ ^ n,
        Memℓp.of_norm_le_geometric (C := 1) (norm_nonneg μ) hμ (fun n ↦ by simp) (by norm_num)⟩
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hv0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h0
      simp [v] at hv0
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    ext n
    simp [unweightedBackwardShift, v, pow_succ']

/-- The point spectrum of the unweighted backward shift on $\ell^2(\mathbb{N}, \mathbb{C})$ equals
the open unit disk $B(0, 1)$. -/
theorem pointSpectrum_unweightedBackwardShift :
    {μ : ℂ | Module.End.HasEigenvalue unweightedBackwardShift.toLinearMap μ} =
      Metric.ball (0 : ℂ) 1 := by
  ext μ
  exact hasEigenvalue_unweightedBackwardShift_iff μ

/-- The unweighted backward shift admits eigenvalues in $B(0, 1)$ of distinct moduli, showing that
super-recurrence does not force eigenvalues onto a single circle (`main.tex:434–440`). -/
theorem exists_distinct_norm_eigenvalues_unweightedBackwardShift :
    ∃ μ₁ μ₂ : ℂ,
      Module.End.HasEigenvalue unweightedBackwardShift.toLinearMap μ₁ ∧
      Module.End.HasEigenvalue unweightedBackwardShift.toLinearMap μ₂ ∧
      ‖μ₁‖ ≠ ‖μ₂‖ := by
  refine ⟨(1 / 3 : ℂ), (1 / 2 : ℂ), ?_, ?_, by norm_num⟩
  · exact (hasEigenvalue_unweightedBackwardShift_iff _).mpr (by simp [Metric.mem_ball]; norm_num)
  · exact (hasEigenvalue_unweightedBackwardShift_iff _).mpr (by simp [Metric.mem_ball]; norm_num)

end UnweightedShiftRemark

section DiagonalPointSpectrumExample

/-- For $p = 2$, the point spectrum of `lpDiagOp` equals `Set.range lam` (`main.tex:484–494`). -/
theorem pointSpectrum_lpDiagOp_two {R : ℝ} (lam : ℕ → ℂ) (hlam : ∀ k, ‖lam k‖ = R) :
    {μ : ℂ | Module.End.HasEigenvalue
      (lpDiagOp (p := (2 : ℝ≥0∞)) lam hlam).toLinearMap μ} = Set.range lam := by
  ext μ
  rw [Set.mem_ofPred_eq, lpDiagOp_def, lp.hasEigenvalue_diagonalCLM_iff]

private lemma diagonalCLM_adjoint {ι 𝕜 : Type*} [RCLike 𝕜] (d : ℓ^∞(ι, 𝕜)) :
    (lp.diagonalCLM (p := 2) d).adjoint = lp.diagonalCLM (p := 2) (star d) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [lp.diagonalCLM_apply, lp.diagonalCLM_apply, lp.star_apply, ← smul_eq_mul, ← smul_eq_mul,
    inner_smul_left, inner_smul_right, RCLike.star_def, RCLike.conj_conj]

/-- For $p = 2$, the Hilbert adjoint of `lpDiagOp` acts coordinatewise by multiplication with the
conjugated sequence $\overline{\lambda_k}$ (`main.tex:489`). -/
@[simp, grind =]
theorem lpDiagOp_two_adjoint_apply {R : ℝ} (lam : ℕ → ℂ) (hlam : ∀ k, ‖lam k‖ = R)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    (lpDiagOp (p := (2 : ℝ≥0∞)) lam hlam).adjoint x k = star (lam k) * x k := by
  rw [lpDiagOp_def, diagonalCLM_adjoint, lp.diagonalCLM_apply, lp.star_apply]

/-- For $p = 2$, the point spectrum of the Hilbert adjoint of `lpDiagOp` equals
`Set.range (star ∘ lam)` (`main.tex:489–491`). -/
theorem pointSpectrum_adjoint_lpDiagOp_two {R : ℝ} (lam : ℕ → ℂ) (hlam : ∀ k, ‖lam k‖ = R) :
    {μ : ℂ | Module.End.HasEigenvalue
      (lpDiagOp (p := (2 : ℝ≥0∞)) lam hlam).adjoint.toLinearMap μ} = Set.range (star ∘ lam) := by
  ext μ
  rw [Set.mem_ofPred_eq, lpDiagOp_def, diagonalCLM_adjoint, lp.hasEigenvalue_diagonalCLM_iff]
  rfl

/-- For $p = 2$, the point spectrum of the Banach dual adjoint `ContinuousLinearMap.precomp ℂ` of
`lpDiagOp` equals `Set.range lam`. -/
theorem pointSpectrum_precomp_lpDiagOp_two {R : ℝ} (lam : ℕ → ℂ) (hlam : ∀ k, ‖lam k‖ = R) :
    {μ : ℂ | Module.End.HasEigenvalue
      (ContinuousLinearMap.precomp ℂ (lpDiagOp (p := (2 : ℝ≥0∞)) lam hlam) :
        StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
          StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).toLinearMap μ} =
      Set.range lam := by
  let T := lpDiagOp (p := (2 : ℝ≥0∞)) lam hlam
  ext μ
  rw [Set.mem_ofPred_eq]
  constructor
  · intro hμ
    obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
    have hk : ∃ k : ℕ, f (lp.single 2 k 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hf.2
      ext x
      have hlim : Filter.Tendsto (fun s : Finset ℕ ↦ f (∑ k ∈ s, lp.single 2 k (x k)))
          Filter.atTop (nhds (f x)) :=
        f.continuous.continuousAt.tendsto.comp (lp.hasSum_single ENNReal.ofNat_ne_top x)
      have hzero : Filter.Tendsto (fun s : Finset ℕ ↦ f (∑ k ∈ s, lp.single 2 k (x k)))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.congr fun s ↦ Eq.symm <| by
          rw [map_sum]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hs : lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (x k) =
              x k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) := by
            rw [← lp.single_smul, smul_eq_mul, mul_one]
          rw [hs, map_smul, hall k, smul_zero]
      exact tendsto_nhds_unique hlim hzero
    obtain ⟨k, hfk⟩ := hk
    have happ := DFunLike.congr_fun
      (show (ContinuousLinearMap.precomp ℂ T) f = μ • f from hf.apply_eq_smul)
      (lp.single 2 k 1)
    have hT_single : T (lp.single 2 k 1) = lam k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1 := by
      change lpDiagOp (p := (2 : ℝ≥0∞)) lam hlam (lp.single 2 k 1) =
        lam k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1
      rw [lpDiagOp_def, lp.diagonalCLM_single, ← lp.single_smul, smul_eq_mul, mul_one]
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, hT_single,
      map_smul, smul_apply, smul_eq_mul] at happ
    exact ⟨k, mul_right_cancel₀ hfk happ⟩
  · rintro ⟨k, rfl⟩
    let f : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 k
    have hf_ne : f ≠ 0 := fun h0 ↦ by
      have h1 := DFunLike.congr_fun h0 (lp.single 2 k 1)
      simp [f] at h1
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hf_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    ext x
    change f (T x) = (lam k • f) x
    simp [f, T]

/-- For $p = 2$, the point spectra of `lpDiagOp` and its Hilbert adjoint are both contained in the
circle `{z : ℂ | ‖z‖ = R}` (`main.tex:484–494`). -/
theorem pointSpectrum_union_adjoint_lpDiagOp_two_subset_circle {R : ℝ} (lam : ℕ → ℂ)
    (hlam : ∀ k, ‖lam k‖ = R) :
    {μ : ℂ | Module.End.HasEigenvalue (lpDiagOp (p := (2 : ℝ≥0∞)) lam hlam).toLinearMap μ} ∪
      {μ : ℂ | Module.End.HasEigenvalue
        (lpDiagOp (p := (2 : ℝ≥0∞)) lam hlam).adjoint.toLinearMap μ} ⊆
      {z : ℂ | ‖z‖ = R} := by
  rw [pointSpectrum_lpDiagOp_two lam hlam, pointSpectrum_adjoint_lpDiagOp_two lam hlam]
  rintro μ (⟨k, rfl⟩ | ⟨k, rfl⟩)
  · exact hlam k
  · simp only [Function.comp_apply, Set.mem_ofPred_eq, norm_star]
    exact hlam k

/-- For $p = 2$, the point spectra of `lpDiagOp` and its Banach dual adjoint
`ContinuousLinearMap.precomp ℂ` are both contained in `{z : ℂ | ‖z‖ = R}`. -/
theorem pointSpectrum_union_precomp_lpDiagOp_two_subset_circle {R : ℝ} (lam : ℕ → ℂ)
    (hlam : ∀ k, ‖lam k‖ = R) :
    {μ : ℂ | Module.End.HasEigenvalue (lpDiagOp (p := (2 : ℝ≥0∞)) lam hlam).toLinearMap μ} ∪
      {μ : ℂ | Module.End.HasEigenvalue
        (ContinuousLinearMap.precomp ℂ (lpDiagOp (p := (2 : ℝ≥0∞)) lam hlam) :
          StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
            StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).toLinearMap μ} ⊆
      {z : ℂ | ‖z‖ = R} := by
  rw [pointSpectrum_lpDiagOp_two lam hlam, pointSpectrum_precomp_lpDiagOp_two lam hlam]
  rintro μ (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> exact hlam k

end DiagonalPointSpectrumExample

end Papers.arxiv_2108_01424

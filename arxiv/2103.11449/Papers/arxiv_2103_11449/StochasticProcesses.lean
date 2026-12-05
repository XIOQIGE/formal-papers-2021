module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Alpay, Paula Cerejeiras, Uwe Kähler,
   "Generalized Grassmann algebras and applications to stochastic processes", arXiv:2103.11449,
   https://arxiv.org/abs/2103.11449, DOI: https://doi.org/10.1002/mma.7781. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.SchwartzGaussian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2103_11449.FunctionalCalculus
public import Papers.arxiv_2103_11449.SpectralMultiplier

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Stochastic Processes and Their Derivatives in Ternary Grassmann Spaces

Formalization of Section 4 (*Stochastic Processes and Their Derivatives*) of Daniel Alpay,
Paula Cerejeiras, and Uwe Kähler, *Generalized Grassmann algebras and applications to stochastic
processes*, `arXiv:2103.11449`.

Building on the Kondratiev–Silva spaces and Våge inequality in
`Papers.arxiv_2103_11449.FunctionalCalculus`, the spectral multiplier analysis in
`Papers.arxiv_2103_11449.SpectralMultiplier`, and the Schwartz–Bochner–Minlos Gaussian
construction in `PaperLib.Probability.Distributions.SchwartzGaussian`, this module establishes:

- The isometric embedding $X : L^2(\mathbb{R}, dx) \to \overline{\mathcal{G}}_3^{(2)}$
  (`fockEmbedding`), the embedding of the ternary Fock space into $\mathfrak{S}_{-1}$
  (`embedFockToDual`), the stochastic process multiplication operators $M_{Xf_s}$
  (`stochasticProcessOp`), their Hermite series expansion (`hasSum_stochasticProcessOp_apply`),
  and the covariance identity `` (`inner_stochasticProcessOp_one_eq`,
  `paperInner_stochasticProcessOp_one_eq`).
- The spectral process $t \mapsto X S_m \mathbf{1}_{[0,t]}$ (`spectralProcess`,
  `spectralProcessDual`), its Hermite coordinate formula (`spectralProcess_apply_gen`), its
  spectral covariance identity (`inner_spectralProcessOp_one_eq_covarianceKernel`), and Theorem
  `` on differentiability in $\mathfrak{S}_{-1}$ with continuous derivative
  (`exists_hasDerivAt_spectralProcess_step`, `spectralProcessDual_hasTVSDerivAt`,
  `spectralProcess_expBase3_hasDerivAt`, `spectralProcess_brownian_hasDerivAt`).
- The Hilbert-space stochastic integral in $\mathfrak{S}_{-1}$ (Theorem 4.4,
  `exists_hilbert_integral_in_kondratievDual`, `kondratievDual_hilbert_integral_unique`,
  `stochasticIntegral_spectralProcess`).
- The Schwartz-indexed Gaussian process $Q_s(\omega) = \langle \omega, s \rangle$, the
  $A = T^* T$ factorization matching the ternary Grassmann process
  (`schwartzGaussian_process_and_factorization`, `schwartzGaussian_unscaled_charFun_covariance`),
  and the concrete counterexample resolving the factor-of-2 normalization discrepancy
  (`counterexample_gaussian_factor_of_two`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2103_11449

open MeasureTheory Complex Real Set Filter Topology
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate SchwartzMap
open scoped ProbabilityTheory.SchwartzGaussian

/-! ## Part 1: Isometric Embedding $X$ and Stochastic Processes (``, ``) -/

private lemma gen_injective : Function.Injective (TernaryIndex.gen : ℕ → TernaryIndex ℕ) :=
  fun _ _ h ↦ TernaryIndex.gen_inj.mp h

private noncomputable def pushGenFun (x : lp (fun _ : ℕ ↦ ℂ) 2) (ν : TernaryIndex ℕ) : ℂ := by
  classical
  exact if h : ∃ n : ℕ, ν = TernaryIndex.gen n then x h.choose else 0

private lemma pushGenFun_gen (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    pushGenFun x (TernaryIndex.gen n) = x n := by
  classical
  have hex : ∃ m : ℕ, TernaryIndex.gen n = TernaryIndex.gen m := ⟨n, rfl⟩
  simp only [pushGenFun, hex, ↓reduceDIte]
  have hch : hex.choose = n := TernaryIndex.gen_inj.mp hex.choose_spec.symm
  rw [hch]

private lemma pushGenFun_of_not_gen (x : lp (fun _ : ℕ ↦ ℂ) 2) {ν : TernaryIndex ℕ}
    (h : ∀ n : ℕ, ν ≠ TernaryIndex.gen n) : pushGenFun x ν = 0 := by
  classical
  have hnot : ¬ ∃ n : ℕ, ν = TernaryIndex.gen n := fun ⟨n, hn⟩ ↦ h n hn
  simp only [pushGenFun, hnot, ↓reduceDIte]

private lemma pushGenFun_memℓp (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (pushGenFun x) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hx := lp.memℓp x
  rw [memℓp_gen_iff h2] at hx
  have hsub : Summable (fun y : Set.range (TernaryIndex.gen : ℕ → TernaryIndex ℕ) ↦
      ‖pushGenFun x y.1‖ ^ (2 : ℝ≥0∞).toReal) := by
    let e := Equiv.ofInjective (TernaryIndex.gen : ℕ → TernaryIndex ℕ) gen_injective
    rw [← e.summable_iff]
    exact hx.congr fun n ↦ by
      simp only [Function.comp_apply, e, Equiv.ofInjective_apply, pushGenFun_gen]
  refine (Function.Injective.summable_iff Subtype.val_injective ?_).mp hsub
  intro ν hν
  have hnot : ∀ n : ℕ, ν ≠ TernaryIndex.gen n := fun n hn ↦ hν ⟨⟨ν, ⟨n, hn.symm⟩⟩, rfl⟩
  rw [pushGenFun_of_not_gen x hnot, norm_zero, Real.zero_rpow h2.ne']

private noncomputable def pushGen : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] TernaryFockSpace where
  toFun x := ⟨pushGenFun x, pushGenFun_memℓp x⟩
  map_add' x y := by
    ext ν
    by_cases h : ∃ n : ℕ, ν = TernaryIndex.gen n
    · obtain ⟨n, rfl⟩ := h
      change pushGenFun (x + y) (TernaryIndex.gen n) =
        pushGenFun x (TernaryIndex.gen n) + pushGenFun y (TernaryIndex.gen n)
      simp [pushGenFun_gen]
    · have hnot : ∀ n : ℕ, ν ≠ TernaryIndex.gen n := fun n hn ↦ h ⟨n, hn⟩
      change pushGenFun (x + y) ν = pushGenFun x ν + pushGenFun y ν
      simp [pushGenFun_of_not_gen _ hnot]
  map_smul' c x := by
    ext ν
    by_cases h : ∃ n : ℕ, ν = TernaryIndex.gen n
    · obtain ⟨n, rfl⟩ := h
      change pushGenFun (c • x) (TernaryIndex.gen n) = c * pushGenFun x (TernaryIndex.gen n)
      simp [pushGenFun_gen]
    · have hnot : ∀ n : ℕ, ν ≠ TernaryIndex.gen n := fun n hn ↦ h ⟨n, hn⟩
      change pushGenFun (c • x) ν = c * pushGenFun x ν
      simp [pushGenFun_of_not_gen _ hnot]
  norm_map' x := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have htoReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    have h1 := lp.norm_rpow_eq_tsum h2 (⟨pushGenFun x, pushGenFun_memℓp x⟩ : TernaryFockSpace)
    have h2' := lp.norm_rpow_eq_tsum h2 x
    simp only [htoReal, Real.rpow_two] at h1 h2'
    have hsq : ‖(⟨pushGenFun x, pushGenFun_memℓp x⟩ : TernaryFockSpace)‖ ^ 2 = ‖x‖ ^ 2 := by
      have hsupp : Function.support (fun ν : TernaryIndex ℕ ↦ ‖pushGenFun x ν‖ ^ 2) ⊆
          Set.range (TernaryIndex.gen : ℕ → TernaryIndex ℕ) := by
        intro ν hν
        simp only [Function.mem_support, ne_eq] at hν
        by_contra hnot
        have hne : ∀ n : ℕ, ν ≠ TernaryIndex.gen n := fun n hn ↦ hnot ⟨n, hn.symm⟩
        exact hν (by rw [pushGenFun_of_not_gen x hne, norm_zero, sq, mul_zero])
      have htsum : (∑' ν : TernaryIndex ℕ, ‖pushGenFun x ν‖ ^ 2) = ∑' n : ℕ, ‖x n‖ ^ 2 := by
        rw [← tsum_subtype_eq_of_support_subset hsupp]
        let e := Equiv.ofInjective (TernaryIndex.gen : ℕ → TernaryIndex ℕ) gen_injective
        rw [← e.tsum_eq]
        exact tsum_congr fun n ↦ by simp only [e, Equiv.ofInjective_apply, pushGenFun_gen]
      exact h1.trans (htsum.trans h2'.symm)
    change ‖(⟨pushGenFun x, pushGenFun_memℓp x⟩ : TernaryFockSpace)‖ = ‖x‖
    nlinarith [norm_nonneg (⟨pushGenFun x, pushGenFun_memℓp x⟩ : TernaryFockSpace),
      norm_nonneg x]

/-- The isometric embedding $X : L^2(\mathbb{R}, dx) \to \overline{\mathcal{G}}_3^{(2)}$ mapping
$f = \sum_n \langle \xi_n, f \rangle \xi_n$ to $\sum_n \langle \xi_n, f \rangle \mathbf{e}_n$. -/
noncomputable def fockEmbedding :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] TernaryFockSpace :=
  pushGen.comp (TauCeti.hermiteHilbertBasis ℂ).repr.toLinearIsometry

/-- Generator coordinate formula: $(Xf)_{\mathbf{e}_n} = \langle \xi_n, f \rangle_{L^2}$. -/
@[simp]
theorem fockEmbedding_apply_gen (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    fockEmbedding f (TernaryIndex.gen n) = ⟪xiLp n, f⟫_ℂ := by
  change pushGenFun ((TauCeti.hermiteHilbertBasis ℂ).repr f) (TernaryIndex.gen n) = _
  rw [pushGenFun_gen, HilbertBasis.repr_apply_apply, xiLp_def]

/-- Coordinates of `fockEmbedding f` vanish off the single-generator multi-indices. -/
@[simp]
theorem fockEmbedding_apply_of_not_gen (f : Lp ℂ 2 (volume : Measure ℝ)) {ν : TernaryIndex ℕ}
    (h : ∀ n : ℕ, ν ≠ TernaryIndex.gen n) : fockEmbedding f ν = 0 := by
  change pushGenFun ((TauCeti.hermiteHilbertBasis ℂ).repr f) ν = 0
  exact pushGenFun_of_not_gen _ h

/-- Image of the `n`-th Hermite basis vector under `fockEmbedding`:
$X \xi_n = \mathbf{e}_n$. -/
theorem fockEmbedding_xiLp (n : ℕ) :
    fockEmbedding (xiLp n) = lp.single 2 (TernaryIndex.gen n) (1 : ℂ) := by
  ext ν
  by_cases h : ∃ m : ℕ, ν = TernaryIndex.gen m
  · obtain ⟨m, rfl⟩ := h
    rw [fockEmbedding_apply_gen, lp.single_apply, Pi.single_apply, xiLp_def]
    simp only [TernaryIndex.gen_inj]
    have horth := (TauCeti.hermiteHilbertBasis ℂ).orthonormal
    rw [orthonormal_iff_ite] at horth
    rw [horth m n, eq_comm]
  · have hnot : ∀ m : ℕ, ν ≠ TernaryIndex.gen m := fun m hm ↦ h ⟨m, hm⟩
    rw [fockEmbedding_apply_of_not_gen _ hnot, lp.single_apply]
    simp [hnot n]

/-- Isometry of `fockEmbedding` in Mathlib's inner product convention:
$\langle Xf, Xg \rangle = \langle f, g \rangle_{L^2}$. -/
theorem inner_fockEmbedding (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪fockEmbedding f, fockEmbedding g⟫_ℂ = ⟪f, g⟫_ℂ :=
  fockEmbedding.inner_map_map f g

/-- Isometry of `fockEmbedding` in the paper's conjugate-second inner product convention:
$\sum_\nu (Xf)_\nu \overline{(Xg)_\nu} = \langle g, f \rangle_{L^2}$. -/
theorem paperInner_fockEmbedding (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∑' ν : TernaryIndex ℕ, fockEmbedding f ν * star (fockEmbedding g ν) = ⟪g, f⟫_ℂ := by
  rw [paperInner_eq_inner_swap, inner_fockEmbedding]

/-- Convergent Hermite series expansion of `fockEmbedding f` in $\overline{\mathcal{G}}_3^{(2)}$:
$Xf = \sum_{n=0}^\infty \langle \xi_n, f \rangle \mathbf{e}_n$. -/
theorem hasSum_fockEmbedding (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n : ℕ ↦ ⟪xiLp n, f⟫_ℂ • fockEmbedding (xiLp n)) (fockEmbedding f) := by
  have h := (TauCeti.hermiteHilbertBasis ℂ).hasSum_repr f
  have hmap := h.map fockEmbedding.toLinearMap.toAddMonoidHom fockEmbedding.continuous
  refine hmap.congr_fun fun n ↦ ?_
  symm
  change fockEmbedding (((TauCeti.hermiteHilbertBasis ℂ).repr f n) •
      TauCeti.hermiteHilbertBasis ℂ n) = ⟪xiLp n, f⟫_ℂ • fockEmbedding (xiLp n)
  rw [map_smul, HilbertBasis.repr_apply_apply, xiLp_def]

/-- Continuous linear embedding of the ternary Fock space $\overline{\mathcal{G}}_3^{(2)}$ into
the Kondratiev–Silva distribution space $\mathfrak{S}_{-1}$ via step $0$. -/
noncomputable def embedFockToDual (w : KondratievWeight) :
    TernaryFockSpace →L[ℂ] KondratievDual w :=
  (KondratievDual.embedStepCLM (w := w) 0).comp
    (weightedHilbertZeroEquivFock w).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Unapplied definitional equation for `embedFockToDual`. -/
theorem embedFockToDual_def (w : KondratievWeight) :
    embedFockToDual w =
      (KondratievDual.embedStepCLM (w := w) 0).comp
        (weightedHilbertZeroEquivFock w).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

/-- Coordinate preservation for `embedFockToDual`. -/
@[simp]
theorem coeff_embedFockToDual (w : KondratievWeight) (x : TernaryFockSpace)
    (ν : TernaryIndex ℕ) : (embedFockToDual w x).coeff ν = x ν := by
  rw [embedFockToDual_def, ContinuousLinearMap.comp_apply,
    KondratievDual.coeff_embedStepCLM]
  have h := weightedHilbertZeroEquivFock_apply w ((weightedHilbertZeroEquivFock w).symm x) ν
  simpa using h.symm

/-- Stochastic process multiplication operator $M_{Xf_s} : \mathfrak{S}_{-1} \to \mathfrak{S}_{-1}$
indexed by a set $S$ (Definition ``). -/
noncomputable def stochasticProcessOp (w : KondratievWeight) {S : Type*}
    (f : S → Lp ℂ 2 (volume : Measure ℝ)) (s : S) :
    KondratievDual w →L[ℂ] KondratievDual w :=
  leftMulOp (embedFockToDual w (fockEmbedding (f s)))

/-- Unapplied definitional equation for `stochasticProcessOp`. -/
theorem stochasticProcessOp_def (w : KondratievWeight) {S : Type*}
    (f : S → Lp ℂ 2 (volume : Measure ℝ)) :
    stochasticProcessOp w f = fun s ↦ leftMulOp (embedFockToDual w (fockEmbedding (f s))) := by
  rfl

/-- Action of `stochasticProcessOp w f s` on `g : KondratievDual w`. -/
@[simp]
theorem stochasticProcessOp_apply (w : KondratievWeight) {S : Type*}
    (f : S → Lp ℂ 2 (volume : Measure ℝ)) (s : S) (g : KondratievDual w) :
    stochasticProcessOp w f s g = embedFockToDual w (fockEmbedding (f s)) * g := by
  rw [stochasticProcessOp_def, leftMulOp_apply]

/-- Action of `stochasticProcessOp w f s` on the multiplicative identity `1`. -/
theorem stochasticProcessOp_one (w : KondratievWeight) {S : Type*}
    (f : S → Lp ℂ 2 (volume : Measure ℝ)) (s : S) :
    stochasticProcessOp w f s 1 = embedFockToDual w (fockEmbedding (f s)) :=
  leftMulOp_one _

/-- Strong operator Hermite series expansion (Eq. (4.3)): for every $f \in L^2(\mathbb{R}, dx)$
and $g \in \mathfrak{S}_{-1}$,
$M_{Xf} g = \sum_{n=0}^\infty \langle \xi_n, f \rangle M_{\mathbf{e}_n} g$ in $\mathfrak{S}_{-1}$.
-/
theorem hasSum_stochasticProcessOp_apply (w : KondratievWeight)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (g : KondratievDual w) :
    HasSum
      (fun n : ℕ ↦
        ⟪xiLp n, f⟫_ℂ • leftMulOp (embedFockToDual w (fockEmbedding (xiLp n))) g)
      (leftMulOp (embedFockToDual w (fockEmbedding f)) g) := by
  let L : TernaryFockSpace →L[ℂ] KondratievDual w :=
    (KondratievDual.rightMulCLM g).comp (embedFockToDual w)
  have h := (hasSum_fockEmbedding f).map L.toLinearMap.toAddMonoidHom L.continuous
  have htarget : L.toLinearMap.toAddMonoidHom (fockEmbedding f) =
      leftMulOp (embedFockToDual w (fockEmbedding f)) g := by
    change (KondratievDual.rightMulCLM g) (embedFockToDual w (fockEmbedding f)) = _
    rw [KondratievDual.rightMulCLM_apply, leftMulOp_apply]
  rw [htarget] at h
  refine h.congr_fun fun n ↦ ?_
  symm
  change L (⟪xiLp n, f⟫_ℂ • fockEmbedding (xiLp n)) =
    ⟪xiLp n, f⟫_ℂ • leftMulOp (embedFockToDual w (fockEmbedding (xiLp n))) g
  rw [map_smul]
  congr 1
  change (KondratievDual.rightMulCLM g) (embedFockToDual w (fockEmbedding (xiLp n))) = _
  rw [KondratievDual.rightMulCLM_apply, leftMulOp_apply]

/-- Covariance identity `` in Mathlib's inner product convention:
$\langle M_{Xf_s} 1, M_{Xf_t} 1 \rangle_2 = \langle f_s, f_t \rangle_{L^2}$. -/
theorem inner_stochasticProcessOp_one_eq (w : KondratievWeight) {S : Type*}
    (f : S → Lp ℂ 2 (volume : Measure ℝ)) (s t : S) :
    ∑' ν : TernaryIndex ℕ,
        star ((stochasticProcessOp w f s 1).coeff ν) *
          (stochasticProcessOp w f t 1).coeff ν =
      ⟪f s, f t⟫_ℂ := by
  have h := (inner_leftMulOp_one_eq (w := w)
    ((weightedHilbertZeroEquivFock w).symm (fockEmbedding (f s)))
    ((weightedHilbertZeroEquivFock w).symm (fockEmbedding (f t)))).2
  have hinner :
      ⟪(weightedHilbertZeroEquivFock w).symm (fockEmbedding (f s)),
        (weightedHilbertZeroEquivFock w).symm (fockEmbedding (f t))⟫_ℂ = ⟪f s, f t⟫_ℂ := by
    rw [LinearIsometryEquiv.inner_map_map, inner_fockEmbedding]
  simpa [stochasticProcessOp_def, embedFockToDual_def, hinner] using h

/-- Covariance identity `` in the paper's conjugate-second inner product convention:
$\sum_\nu (M_{Xf_s} 1)_\nu \overline{(M_{Xf_t} 1)_\nu} = \langle f_t, f_s \rangle_{L^2}$. -/
theorem paperInner_stochasticProcessOp_one_eq (w : KondratievWeight) {S : Type*}
    (f : S → Lp ℂ 2 (volume : Measure ℝ)) (s t : S) :
    ∑' ν : TernaryIndex ℕ,
        (stochasticProcessOp w f s 1).coeff ν *
          star ((stochasticProcessOp w f t 1).coeff ν) =
      ⟪f t, f s⟫_ℂ := by
  have h := paperInner_leftMulOp_one_eq (w := w)
    ((weightedHilbertZeroEquivFock w).symm (fockEmbedding (f s)))
    ((weightedHilbertZeroEquivFock w).symm (fockEmbedding (f t)))
  have hinner :
      ⟪(weightedHilbertZeroEquivFock w).symm (fockEmbedding (f t)),
        (weightedHilbertZeroEquivFock w).symm (fockEmbedding (f s))⟫_ℂ = ⟪f t, f s⟫_ℂ := by
    rw [LinearIsometryEquiv.inner_map_map, inner_fockEmbedding]
  simpa [stochasticProcessOp_def, embedFockToDual_def, hinner] using h.1.trans h.2

/-! ## Part 2: Spectral Process $X S_m \mathbf{1}_{[0,t]}$ and Theorem `` -/

/-- The $\overline{\mathcal{G}}_3^{(2)}$-valued spectral process
$t \mapsto X S_m \mathbf{1}_{[0,t]}$. -/
noncomputable def spectralProcess (m : ℝ → ℝ) (hm_meas : Measurable m)
    (hm_nonneg : ∀ u, 0 ≤ m u)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) (t : ℝ) :
    TernaryFockSpace :=
  fockEmbedding (fm m hm_meas hm_nonneg hm_int t)

/-- Unapplied definitional equation for `spectralProcess`. -/
theorem spectralProcess_def (m : ℝ → ℝ) (hm_meas : Measurable m)
    (hm_nonneg : ∀ u, 0 ≤ m u)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) :
    spectralProcess m hm_meas hm_nonneg hm_int =
      fun t ↦ fockEmbedding (fm m hm_meas hm_nonneg hm_int t) := by rfl

/-- The spectral process $t \mapsto X S_m \mathbf{1}_{[0,t]}$ viewed in the Kondratiev–Silva
distribution space $\mathfrak{S}_{-1}$. -/
noncomputable def spectralProcessDual (w : KondratievWeight) (m : ℝ → ℝ)
    (hm_meas : Measurable m) (hm_nonneg : ∀ u, 0 ≤ m u)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) (t : ℝ) :
    KondratievDual w :=
  embedFockToDual w (spectralProcess m hm_meas hm_nonneg hm_int t)

/-- Unapplied definitional equation for `spectralProcessDual`. -/
theorem spectralProcessDual_def (w : KondratievWeight) (m : ℝ → ℝ)
    (hm_meas : Measurable m) (hm_nonneg : ∀ u, 0 ≤ m u)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) :
    spectralProcessDual w m hm_meas hm_nonneg hm_int =
      fun t ↦ embedFockToDual w (spectralProcess m hm_meas hm_nonneg hm_int t) := by rfl

/-- Hermite coordinate formula for the spectral process under `` and
``:
$(X S_m \mathbf{1}_{[0,t]})_{\mathbf{e}_n} = \int_0^t \overline{(S_m \xi_n)(u)}\,du$. -/
theorem spectralProcess_apply_gen {m : ℝ → ℝ} (hm : SpectralDensityBound m)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) (t : ℝ) (n : ℕ) :
    spectralProcess m hm.measurable hm.nonneg hm_int t (TernaryIndex.gen n) =
      ∫ x in (0 : ℝ)..t, conj (smHermiteFun m n x) := by
  rw [spectralProcess_def, fockEmbedding_apply_gen, inner_xiLp_fm_eq_intervalIntegral hm hm_int]

/-- Off-generator coordinates of `spectralProcess` vanish identically. -/
@[simp]
theorem spectralProcess_apply_of_not_gen (m : ℝ → ℝ) (hm_meas : Measurable m)
    (hm_nonneg : ∀ u, 0 ≤ m u)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume)
    (t : ℝ) {ν : TernaryIndex ℕ} (h : ∀ n : ℕ, ν ≠ TernaryIndex.gen n) :
    spectralProcess m hm_meas hm_nonneg hm_int t ν = 0 := by
  rw [spectralProcess_def, fockEmbedding_apply_of_not_gen _ h]

/-- Spectral covariance identity in Mathlib's inner product convention:
$\langle M_{X S_m \mathbf{1}_{[0,t]}} 1, M_{X S_m \mathbf{1}_{[0,s]}} 1 \rangle_2
= \frac{1}{2\pi} K_{m\,du}(t, s)$. -/
theorem inner_spectralProcessOp_one_eq_covarianceKernel (w : KondratievWeight) {m : ℝ → ℝ}
    (hm_meas : Measurable m) (hm_nonneg : ∀ u, 0 ≤ m u)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) (t s : ℝ) :
    ∑' ν : TernaryIndex ℕ,
        star ((stochasticProcessOp w (fm m hm_meas hm_nonneg hm_int) t 1).coeff ν) *
          (stochasticProcessOp w (fm m hm_meas hm_nonneg hm_int) s 1).coeff ν =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        covarianceKernel (volume.withDensity fun u ↦ ENNReal.ofReal (m u)) t s := by
  rw [inner_stochasticProcessOp_one_eq,
    inner_fm_eq_inv_two_pi_mul_covarianceKernel hm_meas hm_nonneg hm_int]

/-- Spectral covariance identity in the paper's conjugate-second inner product convention:
$\sum_\nu (M_{X S_m \mathbf{1}_{[0,t]}} 1)_\nu \overline{(M_{X S_m \mathbf{1}_{[0,s]}} 1)_\nu}
= \frac{1}{2\pi} K_{m\,du}(s, t)$. -/
theorem paperInner_spectralProcessOp_one_eq_covarianceKernel (w : KondratievWeight) {m : ℝ → ℝ}
    (hm_meas : Measurable m) (hm_nonneg : ∀ u, 0 ≤ m u)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) (t s : ℝ) :
    ∑' ν : TernaryIndex ℕ,
        (stochasticProcessOp w (fm m hm_meas hm_nonneg hm_int) t 1).coeff ν *
          star ((stochasticProcessOp w (fm m hm_meas hm_nonneg hm_int) s 1).coeff ν) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        covarianceKernel (volume.withDensity fun u ↦ ENNReal.ofReal (m u)) s t := by
  rw [paperInner_stochasticProcessOp_one_eq,
    inner_fm_eq_inv_two_pi_mul_covarianceKernel hm_meas hm_nonneg hm_int]

/-- Coefficient sequence of the derivative of $t \mapsto X S_m \mathbf{1}_{[0,t]}$:
$\overline{(S_m \xi_n)(t)}$ at $\mathbf{e}_n$ and $0$ off the single generators. -/
noncomputable def spectralProcessDerivCoeff (m : ℝ → ℝ) (t : ℝ) (ν : TernaryIndex ℕ) : ℂ := by
  classical
  exact if h : ∃ n : ℕ, ν = TernaryIndex.gen n then conj (smHermiteFun m h.choose t) else 0

/-- Evaluation of `spectralProcessDerivCoeff` at a single generator $\mathbf{e}_n$. -/
@[simp]
theorem spectralProcessDerivCoeff_gen (m : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    spectralProcessDerivCoeff m t (TernaryIndex.gen n) = conj (smHermiteFun m n t) := by
  classical
  have hex : ∃ k : ℕ, TernaryIndex.gen n = TernaryIndex.gen k := ⟨n, rfl⟩
  simp only [spectralProcessDerivCoeff, hex, ↓reduceDIte]
  have hch : hex.choose = n := TernaryIndex.gen_inj.mp hex.choose_spec.symm
  rw [hch]

/-- Off-generator coordinates of `spectralProcessDerivCoeff` vanish identically. -/
@[simp]
theorem spectralProcessDerivCoeff_of_not_gen (m : ℝ → ℝ) (t : ℝ) {ν : TernaryIndex ℕ}
    (h : ∀ n : ℕ, ν ≠ TernaryIndex.gen n) :
    spectralProcessDerivCoeff m t ν = 0 := by
  classical
  have hnot : ¬ ∃ n : ℕ, ν = TernaryIndex.gen n := fun ⟨n, hn⟩ ↦ h n hn
  simp only [spectralProcessDerivCoeff, hnot, ↓reduceDIte]

private lemma one_add_le_three_pow (n : ℕ) : (1 : ℝ) + (n : ℝ) ≤ (3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

/-- Super-polynomial decay of `expBase3Weight` on single generators: for every $k \in \mathbb{N}$,
$\sum_{n=0}^\infty (1 + n)^{2k} c_{\mathbf{e}_n}^{-2} < \infty$. -/
theorem expBase3Weight_poly_gen_summable (k : ℕ) :
    Summable (fun n : ℕ ↦
      (1 + (n : ℝ)) ^ (2 * k) * expBase3Weight.val (TernaryIndex.gen n) ^ (-2 : ℤ)) := by
  have hgeom : Summable (fun n : ℕ ↦ ((2 * k).factorial : ℝ) * (Real.exp (-1 : ℝ)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
  rw [expBase3Weight_val, TernaryIndex.ternaryIndexNatEquiv_gen]
  have hzpow : Real.exp ((3 ^ n : ℕ) : ℝ) ^ (-2 : ℤ) =
      Real.exp (-((3 : ℝ) ^ n)) * Real.exp (-((3 : ℝ) ^ n)) := by
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq, mul_inv,
      ← Real.exp_neg, Nat.cast_pow, Nat.cast_ofNat]
  rw [hzpow]
  have hbase : (1 + (n : ℝ)) ^ (2 * k) ≤ ((3 : ℝ) ^ n) ^ (2 * k) :=
    pow_le_pow_left₀ (by positivity) (one_add_le_three_pow n) (2 * k)
  have hfact : ((3 : ℝ) ^ n) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.exp ((3 : ℝ) ^ n) :=
    Real.pow_div_factorial_le_exp ((3 : ℝ) ^ n) (by positivity) (2 * k)
  have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have hmul1 : ((3 : ℝ) ^ n) ^ (2 * k) * Real.exp (-((3 : ℝ) ^ n)) ≤
      ((2 * k).factorial : ℝ) := by
    rw [Real.exp_neg]
    have h1 : ((3 : ℝ) ^ n) ^ (2 * k) ≤ ((2 * k).factorial : ℝ) * Real.exp ((3 : ℝ) ^ n) :=
      ((div_le_iff₀ hfac_pos).mp hfact).trans_eq (mul_comm _ _)
    calc ((3 : ℝ) ^ n) ^ (2 * k) * (Real.exp ((3 : ℝ) ^ n))⁻¹
        ≤ (((2 * k).factorial : ℝ) * Real.exp ((3 : ℝ) ^ n)) * (Real.exp ((3 : ℝ) ^ n))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((2 * k).factorial : ℝ) := by
          rw [mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
  have hle_n : (n : ℝ) ≤ (3 : ℝ) ^ n := by linarith [one_add_le_three_pow n]
  have hexp_le : Real.exp (-((3 : ℝ) ^ n)) ≤ (Real.exp (-1 : ℝ)) ^ n := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (1 + (n : ℝ)) ^ (2 * k) * (Real.exp (-((3 : ℝ) ^ n)) * Real.exp (-((3 : ℝ) ^ n)))
      = ((1 + (n : ℝ)) ^ (2 * k) * Real.exp (-((3 : ℝ) ^ n))) * Real.exp (-((3 : ℝ) ^ n)) := by
        ring
    _ ≤ (((3 : ℝ) ^ n) ^ (2 * k) * Real.exp (-((3 : ℝ) ^ n))) * Real.exp (-((3 : ℝ) ^ n)) := by
        gcongr
    _ ≤ ((2 * k).factorial : ℝ) * (Real.exp (-1 : ℝ)) ^ n := by
        gcongr

private lemma summable_gen_supported {w : KondratievWeight} {p : ℕ}
    {c : TernaryIndex ℕ → ℂ} (hsupp : ∀ ν, (∀ n, ν ≠ TernaryIndex.gen n) → c ν = 0)
    (hsum : Summable (fun n : ℕ ↦
      ‖c (TernaryIndex.gen n)‖ ^ 2 * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ))))) :
    Summable (fun ν : TernaryIndex ℕ ↦ ‖c ν‖ ^ 2 * w.val ν ^ (2 * (-↑p : ℤ))) := by
  have hsub : Summable (fun y : Set.range (TernaryIndex.gen : ℕ → TernaryIndex ℕ) ↦
      ‖c y.1‖ ^ 2 * w.val y.1 ^ (2 * (-↑p : ℤ))) := by
    let e := Equiv.ofInjective (TernaryIndex.gen : ℕ → TernaryIndex ℕ) gen_injective
    rw [← e.summable_iff]
    exact hsum.congr fun n ↦ by
      simp only [Function.comp_apply, e, Equiv.ofInjective_apply, mul_neg]
  refine (Function.Injective.summable_iff Subtype.val_injective ?_).mp hsub
  intro ν hν
  have hnot : ∀ n : ℕ, ν ≠ TernaryIndex.gen n := fun n hn ↦ hν ⟨⟨ν, ⟨n, hn.symm⟩⟩, rfl⟩
  rw [hsupp ν hnot, norm_zero, sq, mul_zero, zero_mul]

private lemma norm_sq_weightedHilbert_le_of_gen_bound {w : KondratievWeight} {p : ℕ}
    {x : WeightedHilbert w (-↑p)} {A : ℝ} {k : ℕ}
    (hsum : Summable (fun n : ℕ ↦
      (1 + (n : ℝ)) ^ (2 * k) * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ)))))
    (hsupp : ∀ ν, (∀ n, ν ≠ TernaryIndex.gen n) → x.coeff ν = 0)
    (hbound : ∀ n : ℕ, ‖x.coeff (TernaryIndex.gen n)‖ ≤ A * (1 + (n : ℝ)) ^ k) :
    ‖x‖ ^ 2 ≤ A ^ 2 *
      ∑' n : ℕ, (1 + (n : ℝ)) ^ (2 * k) * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ))) := by
  rw [x.norm_sq_neg_eq_tsum]
  have hsupp_term : Function.support (fun ν : TernaryIndex ℕ ↦
      ‖x.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (p : ℤ)))) ⊆
      Set.range (TernaryIndex.gen : ℕ → TernaryIndex ℕ) := by
    intro ν hν
    simp only [Function.mem_support, ne_eq] at hν
    by_contra hnot
    have hne : ∀ n : ℕ, ν ≠ TernaryIndex.gen n := fun n hn ↦ hnot ⟨n, hn.symm⟩
    exact hν (by rw [hsupp ν hne, norm_zero, sq, mul_zero, zero_mul])
  rw [← tsum_subtype_eq_of_support_subset hsupp_term]
  let e := Equiv.ofInjective (TernaryIndex.gen : ℕ → TernaryIndex ℕ) gen_injective
  rw [← e.tsum_eq, ← tsum_mul_left]
  have hsum_lhs : Summable (fun n : ℕ ↦
      ‖x.coeff (TernaryIndex.gen n)‖ ^ 2 * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ)))) :=
    x.summable_coeff_sq_neg.comp_injective gen_injective
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_lhs (hsum.mul_left (A ^ 2))
  simp only [e, Equiv.ofInjective_apply]
  have hsq : ‖x.coeff (TernaryIndex.gen n)‖ ^ 2 ≤ A ^ 2 * (1 + (n : ℝ)) ^ (2 * k) := by
    calc ‖x.coeff (TernaryIndex.gen n)‖ ^ 2
        ≤ (A * (1 + (n : ℝ)) ^ k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hbound n) 2
      _ = A ^ 2 * ((1 + (n : ℝ)) ^ k) ^ 2 := mul_pow _ _ 2
      _ = A ^ 2 * (1 + (n : ℝ)) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  have hw0 : 0 ≤ w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ))) := w.zpow_nonneg _ _
  calc ‖x.coeff (TernaryIndex.gen n)‖ ^ 2 * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ)))
      ≤ (A ^ 2 * (1 + (n : ℝ)) ^ (2 * k)) * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ))) :=
        mul_le_mul_of_nonneg_right hsq hw0
    _ = A ^ 2 * ((1 + (n : ℝ)) ^ (2 * k) * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ)))) := by
        ring

private theorem spectralProcess_hasDerivAt_at_step (w : KondratievWeight) (p : ℕ)
    {m : ℝ → ℝ} (hm : SpectralDensityBound m)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume)
    {α C : ℝ} {k : ℕ} (hα0 : 0 < α) (hC : 0 < C)
    (hsup : ∀ (n : ℕ) (x : ℝ), ‖smHermiteFun m n x‖ ≤ C * (1 + (n : ℝ)) ^ k)
    (hhold : ∀ (n : ℕ) (x y : ℝ),
      ‖smHermiteFun m n x - smHermiteFun m n y‖ ≤ C * (1 + (n : ℝ)) ^ k * |x - y| ^ α)
    (hp_sum : Summable (fun n : ℕ ↦
      (1 + (n : ℝ)) ^ (2 * k) * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ))))) :
    ∃ (F D : ℝ → WeightedHilbert w (-↑p)),
      (∀ t : ℝ, KondratievDual.embedStepCLM (w := w) p (F t) =
        spectralProcessDual w m hm.measurable hm.nonneg hm_int t) ∧
      (∀ t : ℝ, HasDerivAt F (D t) t) ∧
      Continuous D ∧
      (∀ (t : ℝ) (n : ℕ), (D t).coeff (TernaryIndex.gen n) = conj (smHermiteFun m n t)) ∧
      (∀ (t : ℝ) {ν : TernaryIndex ℕ}, (∀ n : ℕ, ν ≠ TernaryIndex.gen n) → (D t).coeff ν = 0) := by
  let S : ℝ := ∑' n : ℕ, (1 + (n : ℝ)) ^ (2 * k) * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ)))
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun n ↦ mul_nonneg (by positivity) (w.zpow_nonneg _ _)
  let F : ℝ → WeightedHilbert w (-↑p) := fun t ↦
    WeightedHilbert.embedLe w (by omega : (-↑p : ℤ) ≤ 0)
      ((weightedHilbertZeroEquivFock w).symm (spectralProcess m hm.measurable hm.nonneg hm_int t))
  have hD_sum : ∀ t : ℝ, Summable (fun ν : TernaryIndex ℕ ↦
      ‖spectralProcessDerivCoeff m t ν‖ ^ 2 * w.val ν ^ (2 * (-↑p : ℤ))) := fun t ↦ by
    refine summable_gen_supported (fun ν h ↦ spectralProcessDerivCoeff_of_not_gen m t h) ?_
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (w.zpow_nonneg _ _))
      (fun n ↦ ?_) (hp_sum.mul_left (C ^ 2))
    rw [spectralProcessDerivCoeff_gen, Complex.norm_conj]
    have hsq : ‖smHermiteFun m n t‖ ^ 2 ≤ C ^ 2 * (1 + (n : ℝ)) ^ (2 * k) := by
      calc ‖smHermiteFun m n t‖ ^ 2
          ≤ (C * (1 + (n : ℝ)) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hsup n t) 2
        _ = C ^ 2 * ((1 + (n : ℝ)) ^ k) ^ 2 := mul_pow _ _ 2
        _ = C ^ 2 * (1 + (n : ℝ)) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
    have hw0 : 0 ≤ w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ))) := w.zpow_nonneg _ _
    calc ‖smHermiteFun m n t‖ ^ 2 * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ)))
        ≤ (C ^ 2 * (1 + (n : ℝ)) ^ (2 * k)) * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ))) :=
          mul_le_mul_of_nonneg_right hsq hw0
      _ = C ^ 2 * ((1 + (n : ℝ)) ^ (2 * k) * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ)))) := by
          ring
  let D : ℝ → WeightedHilbert w (-↑p) := fun t ↦
    WeightedHilbert.ofCoeff (spectralProcessDerivCoeff m t) (hD_sum t)
  have hF_coeff : ∀ (t : ℝ) (ν : TernaryIndex ℕ),
      (F t).coeff ν = spectralProcess m hm.measurable hm.nonneg hm_int t ν := fun t ν ↦ by
    simp only [F, WeightedHilbert.coeff_embedLe]
    have h := weightedHilbertZeroEquivFock_apply w
      ((weightedHilbertZeroEquivFock w).symm (spectralProcess m hm.measurable hm.nonneg hm_int t)) ν
    simpa using h.symm
  have hD_coeff : ∀ (t : ℝ) (ν : TernaryIndex ℕ),
      (D t).coeff ν = spectralProcessDerivCoeff m t ν := fun t ν ↦
    WeightedHilbert.coeff_ofCoeff _ _ ν
  have hF_embed : ∀ t : ℝ, KondratievDual.embedStepCLM (w := w) p (F t) =
      spectralProcessDual w m hm.measurable hm.nonneg hm_int t := fun t ↦
    KondratievDual.ext fun ν ↦ by
      rw [KondratievDual.coeff_embedStepCLM, hF_coeff, spectralProcessDual_def,
        coeff_embedFockToDual]
  have hD_holder : ∀ x y : ℝ, ‖D x - D y‖ ≤ C * Real.sqrt S * |x - y| ^ α := fun x y ↦ by
    have hsq := norm_sq_weightedHilbert_le_of_gen_bound (x := D x - D y)
      (A := C * |x - y| ^ α) hp_sum
      (fun ν h ↦ by
        rw [WeightedHilbert.coeff_sub, hD_coeff, hD_coeff,
          spectralProcessDerivCoeff_of_not_gen m x h,
          spectralProcessDerivCoeff_of_not_gen m y h, sub_zero])
      (fun n ↦ by
        rw [WeightedHilbert.coeff_sub, hD_coeff, hD_coeff,
          spectralProcessDerivCoeff_gen, spectralProcessDerivCoeff_gen,
          ← map_sub, Complex.norm_conj]
        calc ‖smHermiteFun m n x - smHermiteFun m n y‖
            ≤ C * (1 + (n : ℝ)) ^ k * |x - y| ^ α := hhold n x y
          _ = C * |x - y| ^ α * (1 + (n : ℝ)) ^ k := by ring)
    have hrhs : (C * |x - y| ^ α) ^ 2 * S = (C * Real.sqrt S * |x - y| ^ α) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hS_nonneg]; ring
    rw [hrhs] at hsq
    nlinarith [norm_nonneg (D x - D y),
      show 0 ≤ C * Real.sqrt S * |x - y| ^ α by positivity]
  have hD_cont : Continuous D := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hlim : Tendsto (fun y : ℝ ↦ C * Real.sqrt S * |y - x| ^ α) (𝓝 x) (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ |y - x| ^ α) (𝓝 x) (𝓝 (|x - x| ^ α)) :=
        ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
          (fun _ ↦ Or.inr hα0.le)).continuousAt
      rw [sub_self, abs_zero, Real.zero_rpow hα0.ne'] at h1
      simpa using h1.const_mul (C * Real.sqrt S)
    have hev := hlim.eventually (gt_mem_nhds hε)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hD_holder y x) (hball hy)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (D t) t := fun t ↦ by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope_bound : ∀ {h : ℝ}, h ≠ 0 →
        ‖h⁻¹ • (F (t + h) - F t) - D t‖ ≤ C * Real.sqrt S * |h| ^ α := fun {h} hh ↦ by
      have hsq := norm_sq_weightedHilbert_le_of_gen_bound
        (x := h⁻¹ • (F (t + h) - F t) - D t) (A := C * |h| ^ α) hp_sum
        (fun ν hν ↦ by
          rw [WeightedHilbert.coeff_sub, WeightedHilbert.coeff_smul_real,
            WeightedHilbert.coeff_sub, hF_coeff, hF_coeff, hD_coeff,
            spectralProcess_apply_of_not_gen _ _ _ _ _ hν,
            spectralProcess_apply_of_not_gen _ _ _ _ _ hν,
            spectralProcessDerivCoeff_of_not_gen _ _ hν]
          simp)
        (fun n ↦ by
          rw [WeightedHilbert.coeff_sub, WeightedHilbert.coeff_smul_real,
            WeightedHilbert.coeff_sub, hF_coeff, hF_coeff, hD_coeff,
            spectralProcess_apply_gen hm hm_int (t + h) n,
            spectralProcess_apply_gen hm hm_int t n,
            spectralProcessDerivCoeff_gen]
          let g : ℝ → ℂ := fun x ↦ conj (smHermiteFun m n x)
          have hg_cont : Continuous g := continuous_conj.comp (continuous_smHermiteFun hm n)
          have hsub_int : (∫ x in (0 : ℝ)..(t + h), g x) - (∫ x in (0 : ℝ)..t, g x) =
              ∫ x in t..(t + h), g x := by
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              (hg_cont.intervalIntegrable (μ := volume) 0 t)
              (hg_cont.intervalIntegrable (μ := volume) t (t + h))
            exact sub_eq_of_eq_add' hadj.symm
          have hconst : ∫ _x in t..(t + h), g t = (h : ℂ) * g t := by
            rw [intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul]
          have hdiff_eq : ((h⁻¹ : ℝ) : ℂ) * ((∫ x in (0 : ℝ)..(t + h), g x) -
                (∫ x in (0 : ℝ)..t, g x)) - g t =
              ((h⁻¹ : ℝ) : ℂ) * ∫ x in t..(t + h), (g x - g t) := by
            rw [hsub_int,
              intervalIntegral.integral_sub (hg_cont.intervalIntegrable (μ := volume) t (t + h))
                (continuous_const.intervalIntegrable (μ := volume) t (t + h)), hconst]
            have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
            rw [Complex.ofReal_inv]
            field_simp [hhC]
          change ‖((h⁻¹ : ℝ) : ℂ) * ((∫ x in (0 : ℝ)..(t + h), g x) -
              (∫ x in (0 : ℝ)..t, g x)) - g t‖ ≤ _
          rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
          have hint_le : ‖∫ x in t..(t + h), (g x - g t)‖ ≤
              (C * (1 + (n : ℝ)) ^ k * |h| ^ α) * |(t + h) - t| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
            have hxt : |x - t| ≤ |h| := by
              rcases Set.mem_uIoc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
            have hnorm_diff : ‖g x - g t‖ = ‖smHermiteFun m n x - smHermiteFun m n t‖ := by
              simp only [g, ← map_sub, Complex.norm_conj]
            rw [hnorm_diff]
            calc ‖smHermiteFun m n x - smHermiteFun m n t‖
                ≤ C * (1 + (n : ℝ)) ^ k * |x - t| ^ α := hhold n x t
              _ ≤ C * (1 + (n : ℝ)) ^ k * |h| ^ α := by gcongr
          rw [add_sub_cancel_left] at hint_le
          have habs_ne : |h| ≠ 0 := abs_ne_zero.mpr hh
          calc |h|⁻¹ * ‖∫ x in t..(t + h), (g x - g t)‖
              ≤ |h|⁻¹ * ((C * (1 + (n : ℝ)) ^ k * |h| ^ α) * |h|) :=
                mul_le_mul_of_nonneg_left hint_le (by positivity)
            _ = C * |h| ^ α * (1 + (n : ℝ)) ^ k := by field_simp [habs_ne])
      have hrhs : (C * |h| ^ α) ^ 2 * S = (C * Real.sqrt S * |h| ^ α) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hS_nonneg]; ring
      rw [hrhs] at hsq
      nlinarith [norm_nonneg (h⁻¹ • (F (t + h) - F t) - D t),
        show 0 ≤ C * Real.sqrt S * |h| ^ α by positivity]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlim : Tendsto (fun h : ℝ ↦ C * Real.sqrt S * |h| ^ α) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : ℝ ↦ |h| ^ α) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ α)) :=
        (continuous_abs.rpow_const (fun _ ↦ Or.inr hα0.le)).continuousAt
      rw [abs_zero, Real.zero_rpow hα0.ne'] at h1
      exact ((h1.const_mul (C * Real.sqrt S)).mono_left nhdsWithin_le_nhds).trans
        (by simp [mul_zero])
    have hev := (hlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin
    refine hev.mono fun h ⟨hlt, hne⟩ ↦ ?_
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hslope_bound hne) hlt
  exact ⟨F, D, hF_embed, hF_deriv, hD_cont,
    fun t n ↦ by rw [hD_coeff, spectralProcessDerivCoeff_gen],
    fun t ν hν ↦ by rw [hD_coeff, spectralProcessDerivCoeff_of_not_gen m t hν]⟩

/-- **Theorem `` (Hilbert-step form)**: for any Kondratiev weight $w$ dominating
polynomial growth on single generators and any spectral density $m$ satisfying ``
(`SpectralDensityBound m`) and ``, the spectral process
$t \mapsto X S_m \mathbf{1}_{[0,t]}$ lifts into a single negative Hilbert step
$\mathcal{H}_{-p}(w)$ where it is everywhere Fréchet differentiable with continuous derivative
$D(t) = \sum_n \overline{(S_m \xi_n)(t)} \mathbf{e}_n$. -/
theorem exists_hasDerivAt_spectralProcess_step (w : KondratievWeight)
    (hw : ∀ k : ℕ, ∃ p : ℕ, Summable (fun n : ℕ ↦
      (1 + (n : ℝ)) ^ (2 * k) * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ)))))
    {m : ℝ → ℝ} (hm : SpectralDensityBound m)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) :
    ∃ (p : ℕ) (F D : ℝ → WeightedHilbert w (-↑p)),
      (∀ t : ℝ, KondratievDual.embedStepCLM (w := w) p (F t) =
        spectralProcessDual w m hm.measurable hm.nonneg hm_int t) ∧
      (∀ t : ℝ, HasDerivAt F (D t) t) ∧
      Continuous D ∧
      (∀ (t : ℝ) (n : ℕ), (D t).coeff (TernaryIndex.gen n) = conj (smHermiteFun m n t)) ∧
      (∀ (t : ℝ) {ν : TernaryIndex ℕ}, (∀ n : ℕ, ν ≠ TernaryIndex.gen n) → (D t).coeff ν = 0) := by
  obtain ⟨α, C, k, hα0, _hα1, hC, hsup, hhold⟩ := exists_smHermiteFun_holder_bounds hm
  obtain ⟨p, hp_sum⟩ := hw k
  obtain ⟨F, D, h⟩ :=
    spectralProcess_hasDerivAt_at_step w p hm hm_int hα0 hC hsup hhold hp_sum
  exact ⟨p, F, D, h⟩

/-- **Theorem `` ($\mathfrak{S}_{-1}$-topology form)**: under `SpectralDensityBound m`
and ``, the spectral process $t \mapsto X S_m \mathbf{1}_{[0,t]}$ has a continuous
derivative $t \mapsto D'(t)$ in the inductive-limit topology of $\mathfrak{S}_{-1}$ whose
$\mathbf{e}_n$-coordinate is $\overline{(S_m \xi_n)(t)}$. -/
theorem spectralProcessDual_hasTVSDerivAt (w : KondratievWeight)
    (hw : ∀ k : ℕ, ∃ p : ℕ, Summable (fun n : ℕ ↦
      (1 + (n : ℝ)) ^ (2 * k) * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ)))))
    {m : ℝ → ℝ} (hm : SpectralDensityBound m)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) :
    ∃ D' : ℝ → KondratievDual w,
      Continuous D' ∧
      (∀ t : ℝ, Tendsto
        (fun h : ℝ ↦ h⁻¹ • (spectralProcessDual w m hm.measurable hm.nonneg hm_int (t + h) -
          spectralProcessDual w m hm.measurable hm.nonneg hm_int t))
        (𝓝[≠] 0) (𝓝 (D' t))) ∧
      (∀ (t : ℝ) (n : ℕ), (D' t).coeff (TernaryIndex.gen n) = conj (smHermiteFun m n t)) := by
  obtain ⟨p, F, D, hF_embed, hF_deriv, hD_cont, hD_gen, _⟩ :=
    exists_hasDerivAt_spectralProcess_step w hw hm hm_int
  let emb := KondratievDual.embedStepCLM (w := w) p
  refine ⟨fun t ↦ emb (D t), emb.continuous.comp hD_cont, fun t ↦ ?_, fun t n ↦ ?_⟩
  · have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (F (t + h) - F t)) (𝓝[≠] 0) (𝓝 (D t)) :=
      hasDerivAt_iff_tendsto_slope_zero.mp (hF_deriv t)
    have hcomp := (emb.continuous.tendsto (D t)).comp hslope
    refine hcomp.congr fun h ↦ ?_
    simp only [Function.comp_apply]
    rw [← hF_embed (t + h), ← hF_embed t, ← map_sub]
    change emb (((h⁻¹ : ℝ) : ℂ) • (F (t + h) - F t)) =
      ((h⁻¹ : ℝ) : ℂ) • emb (F (t + h) - F t)
    exact map_smul emb ((h⁻¹ : ℝ) : ℂ) (F (t + h) - F t)
  · rw [KondratievDual.coeff_embedStepCLM, hD_gen]

/-- **Theorem `` specialized to the canonical base-3 weight `expBase3Weight`**:
requires no auxiliary weight hypothesis and differentiates explicitly in step $p = 1$. -/
theorem spectralProcess_expBase3_hasDerivAt {m : ℝ → ℝ} (hm : SpectralDensityBound m)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) :
    ∃ (F D : ℝ → WeightedHilbert expBase3Weight (-1)),
      (∀ t : ℝ, KondratievDual.embedStepCLM (w := expBase3Weight) 1 (F t) =
        spectralProcessDual expBase3Weight m hm.measurable hm.nonneg hm_int t) ∧
      (∀ t : ℝ, HasDerivAt F (D t) t) ∧
      Continuous D ∧
      (∀ (t : ℝ) (n : ℕ), (D t).coeff (TernaryIndex.gen n) = conj (smHermiteFun m n t)) := by
  obtain ⟨α, C, k, hα0, _hα1, hC, hsup, hhold⟩ := exists_smHermiteFun_holder_bounds hm
  have hp_sum : Summable (fun n : ℕ ↦
      (1 + (n : ℝ)) ^ (2 * k) *
        expBase3Weight.val (TernaryIndex.gen n) ^ (-(2 * ((1 : ℕ) : ℤ)))) := by
    simpa using expBase3Weight_poly_gen_summable k
  obtain ⟨F, D, hF_embed, hF_deriv, hD_cont, hD_gen, _⟩ :=
    spectralProcess_hasDerivAt_at_step expBase3Weight 1 hm hm_int hα0 hC hsup hhold hp_sum
  exact ⟨F, D, hF_embed, hF_deriv, hD_cont, hD_gen⟩

/-- Non-vacuity specialization of Theorem `` to Brownian motion ($m \equiv 1$) in the
canonical base-3 Kondratiev–Silva space $\mathfrak{S}_{-1}$ at step $p = 1$. -/
theorem spectralProcess_brownian_hasDerivAt :
    ∃ (F D : ℝ → WeightedHilbert expBase3Weight (-1)),
      (∀ t : ℝ, KondratievDual.embedStepCLM (w := expBase3Weight) 1 (F t) =
        spectralProcessDual expBase3Weight (fun _ ↦ 1) spectralDensityBound_const_one.measurable
          spectralDensityBound_const_one.nonneg integrable_const_one_div_sq_add_one t) ∧
      (∀ t : ℝ, HasDerivAt F (D t) t) ∧
      Continuous D ∧
      (∀ (t : ℝ) (n : ℕ), (D t).coeff (TernaryIndex.gen n) =
        conj (smHermiteFun (fun _ ↦ 1) n t)) :=
  spectralProcess_expBase3_hasDerivAt spectralDensityBound_const_one
    integrable_const_one_div_sq_add_one

/-! ## Part 3: Theorem 4.4 (Hilbert-Space Stochastic Integral in $\mathfrak{S}_{-1}$) -/

private lemma isBoundedBilinearMap_weightedMul {w : KondratievWeight} {p q : ℕ} (hqp : q < p) :
    IsBoundedBilinearMap ℂ
      (fun xy : WeightedHilbert w (-↑q) × WeightedHilbert w (-↑p) ↦ weightedMul hqp xy.1 xy.2) where
  add_left x₁ x₂ y := by
    ext ν
    rw [WeightedHilbert.coeff_add, coeff_weightedMul, coeff_weightedMul, coeff_weightedMul,
      ternaryConv_def, ternaryConv_def, ternaryConv_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    split_ifs
    · rw [WeightedHilbert.coeff_add]; ring
    · simp
  smul_left c x y := by
    ext ν
    rw [WeightedHilbert.coeff_smul, coeff_weightedMul, coeff_weightedMul, ternaryConv_def,
      ternaryConv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    split_ifs
    · rw [WeightedHilbert.coeff_smul]; ring
    · simp
  add_right x y₁ y₂ := by
    ext ν
    rw [WeightedHilbert.coeff_add, coeff_weightedMul, coeff_weightedMul, coeff_weightedMul,
      ternaryConv_def, ternaryConv_def, ternaryConv_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    split_ifs
    · rw [WeightedHilbert.coeff_add]; ring
    · simp
  smul_right c x y := by
    ext ν
    rw [WeightedHilbert.coeff_smul, coeff_weightedMul, coeff_weightedMul, ternaryConv_def,
      ternaryConv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    split_ifs
    · rw [WeightedHilbert.coeff_smul]; ring
    · simp
  bound := ⟨vageConst w (p - q), vageConst_pos w (by omega), norm_weightedMul_le hqp⟩

private lemma continuousOn_weightedMul {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    {X : Type*} [TopologicalSpace X] {s : Set X}
    {u : X → WeightedHilbert w (-↑q)} {v : X → WeightedHilbert w (-↑p)}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ weightedMul hqp (u t) (v t)) s :=
  (isBoundedBilinearMap_weightedMul hqp).continuous.comp_continuousOn (hu.prodMk hv)

/-- Existence of the Hilbert-space integral in $\mathfrak{S}_{-1}$: for any continuous
$Y, f' : [0, 1] \to \mathfrak{S}_{-1}$, there exists $p \in \mathbb{N}$ and a continuous
lift $H : [0, 1] \to \mathcal{H}_{-p}(w)$ of $t \mapsto Y(t) f'(t)$ that is Bochner integrable on
$[0, 1]$, and whose integral $\int_0^1 H(t)\,dt \in \mathcal{H}_{-p}(w) \hookrightarrow
\mathfrak{S}_{-1}$ satisfies the weak duality identity
$\langle \varphi, \int_0^1 Y(t) f'(t)\,dt \rangle =
\int_0^1 \langle \varphi, Y(t) f'(t) \rangle\,dt$
for every test functional $\varphi \in \mathfrak{S}_1$. -/
theorem exists_hilbert_integral_in_kondratievDual (w : KondratievWeight)
    {Y f' : ℝ → KondratievDual w}
    (hY : ContinuousOn Y (Set.Icc (0 : ℝ) 1))
    (hf' : ContinuousOn f' (Set.Icc (0 : ℝ) 1)) :
    ∃ (p : ℕ) (H : ℝ → WeightedHilbert w (-↑p)),
      ContinuousOn H (Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, KondratievDual.embedStepCLM (w := w) p (H t) = Y t * f' t) ∧
      IntervalIntegrable H volume (0 : ℝ) 1 ∧
      ∀ φ : KondratievTest w,
        dualityPairing φ (KondratievDual.embedStepCLM (w := w) p (∫ t in (0 : ℝ)..1, H t)) =
          ∫ t in (0 : ℝ)..1, dualityPairing φ (Y t * f' t) := by
  obtain ⟨q₁, Y₁, hY₁_cont, hY₁_eq⟩ :=
    kondratievDual_continuousOn_of_isCompact_factors isCompact_Icc hY
  obtain ⟨q₂, f₂, hf₂_cont, hf₂_eq⟩ :=
    kondratievDual_continuousOn_of_isCompact_factors isCompact_Icc hf'
  let q : ℕ := max q₁ q₂
  let p : ℕ := q + 1
  have hq₁q : q₁ ≤ q := le_max_left q₁ q₂
  have hq₂p : q₂ ≤ p := le_trans (le_max_right q₁ q₂) (Nat.le_succ q)
  have hqp : q < p := Nat.lt_succ_self q
  let Y_q : ℝ → WeightedHilbert w (-↑q) := fun t ↦
    WeightedHilbert.embedLe w (by omega : (-↑q : ℤ) ≤ -↑q₁) (Y₁ t)
  let f'_p : ℝ → WeightedHilbert w (-↑p) := fun t ↦
    WeightedHilbert.embedLe w (by omega : (-↑p : ℤ) ≤ -↑q₂) (f₂ t)
  let H : ℝ → WeightedHilbert w (-↑p) := fun t ↦ weightedMul hqp (Y_q t) (f'_p t)
  have hY_q_cont : ContinuousOn Y_q (Set.Icc (0 : ℝ) 1) :=
    (WeightedHilbert.embedLe w (by omega : (-↑q : ℤ) ≤ -↑q₁)).continuous.comp_continuousOn hY₁_cont
  have hf'_p_cont : ContinuousOn f'_p (Set.Icc (0 : ℝ) 1) :=
    (WeightedHilbert.embedLe w (by omega : (-↑p : ℤ) ≤ -↑q₂)).continuous.comp_continuousOn hf₂_cont
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1) :=
    continuousOn_weightedMul hqp hY_q_cont hf'_p_cont
  have hH_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      KondratievDual.embedStepCLM (w := w) p (H t) = Y t * f' t := fun t ht ↦ by
    simp only [H, Y_q, f'_p]
    rw [KondratievDual.embedStepCLM_weightedMul,
      KondratievDual.embedStepCLM_embedLe hq₁q,
      KondratievDual.embedStepCLM_embedLe hq₂p, hY₁_eq t ht, hf₂_eq t ht]
  have hH_int : IntervalIntegrable H volume (0 : ℝ) 1 :=
    hH_cont.intervalIntegrable_of_Icc (by norm_num)
  refine ⟨p, H, hH_cont, hH_eq, hH_int, fun φ ↦ ?_⟩
  let L : WeightedHilbert w (-↑p) →L[ℝ] ℂ :=
    ((KondratievTest.strongDualEquiv w φ).comp
      (KondratievDual.embedStepCLM (w := w) p)).restrictScalars ℝ
  have hcomm := L.intervalIntegral_comp_comm hH_int
  have hlhs : L (∫ t in (0 : ℝ)..1, H t) =
      dualityPairing φ (KondratievDual.embedStepCLM (w := w) p (∫ t in (0 : ℝ)..1, H t)) := by
    change (KondratievTest.strongDualEquiv w φ)
      (KondratievDual.embedStepCLM (w := w) p (∫ t in (0 : ℝ)..1, H t)) = _
    rw [KondratievTest.strongDualEquiv_apply]
  rw [← hlhs, ← hcomm]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  change (KondratievTest.strongDualEquiv w φ)
    (KondratievDual.embedStepCLM (w := w) p (H t)) = _
  rw [KondratievTest.strongDualEquiv_apply, hH_eq t ht]

/-- Step-independence (uniqueness) of the Hilbert-space integral in $\mathfrak{S}_{-1}$: any two
continuous step-level lifts of $t \mapsto Y(t) f'(t)$ over $[0, 1]$ yield the exact same element of
$\mathfrak{S}_{-1}$ after Bochner integration. -/
theorem kondratievDual_hilbert_integral_unique (w : KondratievWeight)
    {Y f' : ℝ → KondratievDual w} {p₁ p₂ : ℕ}
    {H₁ : ℝ → WeightedHilbert w (-↑p₁)} {H₂ : ℝ → WeightedHilbert w (-↑p₂)}
    (h₁_cont : ContinuousOn H₁ (Set.Icc (0 : ℝ) 1))
    (h₂_cont : ContinuousOn H₂ (Set.Icc (0 : ℝ) 1))
    (h₁_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      KondratievDual.embedStepCLM (w := w) p₁ (H₁ t) = Y t * f' t)
    (h₂_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      KondratievDual.embedStepCLM (w := w) p₂ (H₂ t) = Y t * f' t) :
    KondratievDual.embedStepCLM (w := w) p₁ (∫ t in (0 : ℝ)..1, H₁ t) =
      KondratievDual.embedStepCLM (w := w) p₂ (∫ t in (0 : ℝ)..1, H₂ t) := by
  refine KondratievDual.ext fun ν ↦ ?_
  let L₁ : WeightedHilbert w (-↑p₁) →L[ℝ] ℂ :=
    ((KondratievDual.coeffCLM (w := w) ν).comp
      (KondratievDual.embedStepCLM (w := w) p₁)).restrictScalars ℝ
  let L₂ : WeightedHilbert w (-↑p₂) →L[ℝ] ℂ :=
    ((KondratievDual.coeffCLM (w := w) ν).comp
      (KondratievDual.embedStepCLM (w := w) p₂)).restrictScalars ℝ
  have h₁_int : IntervalIntegrable H₁ volume (0 : ℝ) 1 :=
    h₁_cont.intervalIntegrable_of_Icc (by norm_num)
  have h₂_int : IntervalIntegrable H₂ volume (0 : ℝ) 1 :=
    h₂_cont.intervalIntegrable_of_Icc (by norm_num)
  have h1 := L₁.intervalIntegral_comp_comm h₁_int
  have h2 := L₂.intervalIntegral_comp_comm h₂_int
  have hL₁ : ∀ x : WeightedHilbert w (-↑p₁),
      L₁ x = (KondratievDual.embedStepCLM (w := w) p₁ x).coeff ν := fun x ↦ by
    change KondratievDual.coeffCLM (w := w) ν (KondratievDual.embedStepCLM (w := w) p₁ x) = _
    simp
  have hL₂ : ∀ x : WeightedHilbert w (-↑p₂),
      L₂ x = (KondratievDual.embedStepCLM (w := w) p₂ x).coeff ν := fun x ↦ by
    change KondratievDual.coeffCLM (w := w) ν (KondratievDual.embedStepCLM (w := w) p₂ x) = _
    simp
  rw [← hL₁, ← hL₂, ← h1, ← h2]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  rw [hL₁, hL₂, h₁_eq t ht, h₂_eq t ht]

/-- Stochastic integral against the derivative of the spectral process: for any continuous
$Y : [0, 1] \to \mathfrak{S}_{-1}$, the integral $\int_0^1 Y(t) (X S_m \mathbf{1}_{[0,t]})'\,dt$
converges in some Hilbert step $\mathcal{H}_{-p}(w) \hookrightarrow \mathfrak{S}_{-1}$. -/
theorem stochasticIntegral_spectralProcess (w : KondratievWeight)
    (hw : ∀ k : ℕ, ∃ p : ℕ, Summable (fun n : ℕ ↦
      (1 + (n : ℝ)) ^ (2 * k) * w.val (TernaryIndex.gen n) ^ (-(2 * (p : ℤ)))))
    {m : ℝ → ℝ} (hm : SpectralDensityBound m)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume)
    {Y : ℝ → KondratievDual w} (hY : ContinuousOn Y (Set.Icc (0 : ℝ) 1)) :
    ∃ (D' : ℝ → KondratievDual w) (p : ℕ) (H : ℝ → WeightedHilbert w (-↑p)),
      Continuous D' ∧
      (∀ t : ℝ, Tendsto
        (fun h : ℝ ↦ h⁻¹ • (spectralProcessDual w m hm.measurable hm.nonneg hm_int (t + h) -
          spectralProcessDual w m hm.measurable hm.nonneg hm_int t))
        (𝓝[≠] 0) (𝓝 (D' t))) ∧
      ContinuousOn H (Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, KondratievDual.embedStepCLM (w := w) p (H t) = Y t * D' t) ∧
      IntervalIntegrable H volume (0 : ℝ) 1 ∧
      ∀ φ : KondratievTest w,
        dualityPairing φ (KondratievDual.embedStepCLM (w := w) p (∫ t in (0 : ℝ)..1, H t)) =
          ∫ t in (0 : ℝ)..1, dualityPairing φ (Y t * D' t) := by
  obtain ⟨D', hD'_cont, hD'_deriv, _⟩ := spectralProcessDual_hasTVSDerivAt w hw hm hm_int
  obtain ⟨p, H, hH_cont, hH_eq, hH_int, hH_pair⟩ :=
    exists_hilbert_integral_in_kondratievDual w hY hD'_cont.continuousOn
  exact ⟨D', p, H, hD'_cont, hD'_deriv, hH_cont, hH_eq, hH_int, hH_pair⟩

/-! ## Part 4: Case $S = \mathcal{S}(\mathbb{R})$ Gaussian Process & Factor-of-2 Erratum -/

/-- The canonical real-linear isometric embedding $L^2(\mathbb{R}, \mathbb{R}) \to
L^2(\mathbb{R}, \mathbb{C})$ induced by `Complex.ofReal`. -/
noncomputable def realLpToComplexLp :
    Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure ℝ) where
  toLinearMap := (Complex.ofRealCLM.compLpL (2 : ℝ≥0∞) (volume : Measure ℝ)).toLinearMap
  norm_map' f := by
    change ‖Complex.ofRealCLM.compLpL (2 : ℝ≥0∞) (volume : Measure ℝ) f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    have hae : ∀ᵐ x ∂(volume : Measure ℝ),
        ‖(Complex.ofRealCLM.compLpL (2 : ℝ≥0∞) (volume : Measure ℝ) f : ℝ → ℂ) x‖ =
          ‖(f : ℝ → ℝ) x‖ := by
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL f] with x hx
      rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hae

/-- Almost-everywhere pointwise action of `realLpToComplexLp`. -/
theorem coeFn_realLpToComplexLp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (realLpToComplexLp f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (f x : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL f] with x hx
  exact hx

/-- Inner product compatibility between `realLpToComplexLp` and real $L^2(\mathbb{R})$:
$\langle \iota f, \iota g \rangle_{L^2(\mathbb{C})} = \langle f, g \rangle_{L^2(\mathbb{R})}$. -/
@[simp]
theorem inner_realLpToComplexLp (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪realLpToComplexLp f, realLpToComplexLp g⟫_ℂ = ((inner ℝ f g : ℝ) : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← Complex.ofRealCLM_apply,
    ← Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner f g)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_realLpToComplexLp f, coeFn_realLpToComplexLp g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, Complex.conj_ofReal, RCLike.inner_apply, conj_trivial,
    Complex.ofRealCLM_apply]
  push_cast
  ring

/-- Repaired Schwartz-indexed Gaussian process and $A = T^* T$ factorization theorem: for any
continuous symmetric nonnegative operator $A : \mathcal{S}(\mathbb{R}) \to
\mathcal{S}'(\mathbb{R})$, the Bochner–Minlos Gaussian measure $P_A$ with characteristic
functional $\exp(-\frac{1}{2}\langle As, s \rangle)$ defines a centered Gaussian process
$Q_s(\omega) = \langle \omega, s \rangle$ with covariance
$\mathbb{E}_{P_A}[Q_{s_1} Q_{s_2}] = \langle As_1, s_2 \rangle = \langle Ts_1, Ts_2 \rangle_2$,
matching the covariance of the ternary Grassmann process $s \mapsto M_{X(T_{\mathbb{C}} s)}$. -/
theorem schwartzGaussian_process_and_factorization
    (A : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ))
    (hsymm : ∀ s₁ s₂, A s₁ s₂ = A s₂ s₁)
    (hpos : ∀ s, 0 ≤ A s s) :
    let P_A := ProbabilityTheory.schwartzGaussian A hsymm hpos
    ∃ T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
      IsProbabilityMeasure P_A ∧
      (∀ s : 𝓢(ℝ, ℝ),
        ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), Complex.exp (-Complex.I * (ω s : ℂ)) ∂P_A =
          Complex.exp (-(1 / 2 : ℂ) * (A s s : ℂ))) ∧
      (∀ s : 𝓢(ℝ, ℝ),
        P_A.map (fun ω ↦ ω s) = ProbabilityTheory.gaussianReal 0 (Real.toNNReal (A s s))) ∧
      (∀ s : 𝓢(ℝ, ℝ), ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), ω s ∂P_A = 0) ∧
      (∀ s₁ s₂ : 𝓢(ℝ, ℝ), ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), ω s₁ * ω s₂ ∂P_A = A s₁ s₂) ∧
      (∀ s₁ s₂ : 𝓢(ℝ, ℝ), A s₁ s₂ = inner ℝ (T s₁) (T s₂)) ∧
      (∀ s₁ s₂ : 𝓢(ℝ, ℝ),
        ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), ω s₁ * ω s₂ ∂P_A = inner ℝ (T s₁) (T s₂)) ∧
      (∀ (w : KondratievWeight) (s₁ s₂ : 𝓢(ℝ, ℝ)),
        ∑' ν : TernaryIndex ℕ,
            star ((stochasticProcessOp w (fun s ↦ realLpToComplexLp (T s)) s₁ 1).coeff ν) *
              (stochasticProcessOp w (fun s ↦ realLpToComplexLp (T s)) s₂ 1).coeff ν =
          ((∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), ω s₁ * ω s₂ ∂P_A : ℝ) : ℂ)) := by
  obtain ⟨T, hT⟩ := SchwartzMap.exists_factorization_L2_of_symm_nonneg A hsymm hpos
  refine ⟨T, ProbabilityTheory.instIsProbabilityMeasureSchwartzGaussian A hsymm hpos,
    ProbabilityTheory.schwartzGaussian_charFun A hsymm hpos,
    ProbabilityTheory.schwartzGaussian_map_eval A hsymm hpos,
    ProbabilityTheory.schwartzGaussian_mean A hsymm hpos,
    ProbabilityTheory.schwartzGaussian_covariance A hsymm hpos,
    hT, fun s₁ s₂ ↦ (ProbabilityTheory.schwartzGaussian_covariance A hsymm hpos s₁ s₂).trans
      (hT s₁ s₂),
    fun w s₁ s₂ ↦ ?_⟩
  rw [inner_stochasticProcessOp_one_eq, inner_realLpToComplexLp,
    ProbabilityTheory.schwartzGaussian_covariance A hsymm hpos s₁ s₂, hT s₁ s₂]

/-- Scaling variant corresponding to the unscaled characteristic functional
$\mathbb{E}_P[e^{-i\langle \cdot, s \rangle}] = e^{-\langle As, s \rangle}$: using $2A$ yields
variance/covariance $2 \langle A s_1, s_2 \rangle$. -/
theorem schwartzGaussian_unscaled_charFun_covariance
    (A : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ))
    (hsymm : ∀ s₁ s₂, A s₁ s₂ = A s₂ s₁)
    (hpos : ∀ s, 0 ≤ A s s) :
    ∃ P : Measure (StrongDual ℝ 𝓢(ℝ, ℝ)),
      IsProbabilityMeasure P ∧
      (∀ s : 𝓢(ℝ, ℝ),
        ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), Complex.exp (-Complex.I * (ω s : ℂ)) ∂P =
          Complex.exp (-(A s s : ℂ))) ∧
      (∀ s₁ s₂ : 𝓢(ℝ, ℝ),
        ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), ω s₁ * ω s₂ ∂P = 2 * A s₁ s₂) := by
  have hsymm2 : ∀ s₁ s₂, ((2 : ℝ) • A) s₁ s₂ = ((2 : ℝ) • A) s₂ s₁ := fun s₁ s₂ ↦ by
    simp [hsymm s₁ s₂]
  have hpos2 : ∀ s, 0 ≤ ((2 : ℝ) • A) s s := fun s ↦ by
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hpos s)
  refine ⟨ProbabilityTheory.schwartzGaussian ((2 : ℝ) • A) hsymm2 hpos2,
    ProbabilityTheory.instIsProbabilityMeasureSchwartzGaussian _ _ _, fun s ↦ ?_, fun s₁ s₂ ↦ ?_⟩
  · rw [ProbabilityTheory.schwartzGaussian_charFun]
    congr 1
    simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  · rw [ProbabilityTheory.schwartzGaussian_covariance]
    simp

/-- Counterexample to simultaneous unscaled Gaussian characteristic functional and unit-scaled
covariance: for the canonical continuous symmetric positive covariance operator
`A = SchwartzMap.l2CovarianceOp` and zeroth Hermite test function
`ξ₀ = TauCeti.hermiteSchwartzMap 0`, no Borel probability measure `P` on `StrongDual ℝ 𝓢(ℝ, ℝ)`
can satisfy both $\mathbb{E}_P[e^{-i\langle \cdot, s \rangle}] = e^{-\langle As, s \rangle}$ for
all $s$ and $\mathbb{E}_P[Q_{\xi_0}^2] = \langle A \xi_0, \xi_0 \rangle$. -/
theorem counterexample_gaussian_factor_of_two :
    let A := SchwartzMap.l2CovarianceOp
    let ξ₀ := TauCeti.hermiteSchwartzMap 0
    (∀ s₁ s₂, A s₁ s₂ = A s₂ s₁) ∧ (∀ s, 0 ≤ A s s) ∧ A ξ₀ ξ₀ = 1 ∧
    ¬ ∃ (P : Measure (StrongDual ℝ 𝓢(ℝ, ℝ))),
      IsProbabilityMeasure P ∧
      (∀ s : 𝓢(ℝ, ℝ),
        ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), Complex.exp (-Complex.I * (ω s : ℂ)) ∂P =
          Complex.exp (-(A s s : ℂ))) ∧
      (∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), ω ξ₀ * ω ξ₀ ∂P = A ξ₀ ξ₀) := by
  dsimp only
  set A := SchwartzMap.l2CovarianceOp
  set ξ₀ := TauCeti.hermiteSchwartzMap 0
  have hA1 : A ξ₀ ξ₀ = 1 := by
    rw [SchwartzMap.l2CovarianceOp_apply]
    simpa [ξ₀, SchwartzMap.realHermiteCoeffCLM_apply] using
      SchwartzMap.realHermiteCoeffCLM_hermiteSchwartzMap 0 0
  refine ⟨SchwartzMap.l2CovarianceOp_symm,
    SchwartzMap.l2CovarianceOp_nonneg, hA1, ?_⟩
  rintro ⟨P, hP, hchar, hcov⟩
  have heval_meas : Measurable (fun ω : StrongDual ℝ 𝓢(ℝ, ℝ) ↦ ω ξ₀) :=
    (continuous_eval_const ξ₀).measurable
  let μ : Measure ℝ := P.map (fun ω ↦ ω ξ₀)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply heval_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμ_eq : μ = ProbabilityTheory.gaussianReal 0 2 := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
    have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
      fun_prop
    have hmap : ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂μ =
        ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), Complex.exp (-Complex.I * (ω ((-t) • ξ₀) : ℂ)) ∂P := by
      rw [integral_map heval_meas.aemeasurable hcont.aestronglyMeasurable]
      congr 1 with ω
      simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg]
      congr 1; ring
    rw [hmap, hchar ((-t) • ξ₀)]
    have hAt : A ((-t) • ξ₀) ((-t) • ξ₀) = t ^ 2 := by
      simp only [map_smul, smul_apply, smul_eq_mul, hA1]
      ring
    rw [hAt]
    congr 1
    push_cast
    ring
  have hsq_gauss : ∫ x : ℝ, x * x ∂(ProbabilityTheory.gaussianReal 0 2) = 2 := by
    have hsymm2 : ∀ s₁ s₂, ((2 : ℝ) • A) s₁ s₂ = ((2 : ℝ) • A) s₂ s₁ := fun s₁ s₂ ↦ by
      change 2 * A s₁ s₂ = 2 * A s₂ s₁
      rw [SchwartzMap.l2CovarianceOp_symm s₁ s₂]
    have hpos2 : ∀ s, 0 ≤ ((2 : ℝ) • A) s s := fun s ↦ by
      change 0 ≤ 2 * A s s
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (SchwartzMap.l2CovarianceOp_nonneg s)
    let P₂ := ProbabilityTheory.schwartzGaussian ((2 : ℝ) • A) hsymm2 hpos2
    have hmap2 : P₂.map (fun ω ↦ ω ξ₀) = ProbabilityTheory.gaussianReal 0 2 := by
      have hm := ProbabilityTheory.schwartzGaussian_map_eval ((2 : ℝ) • A) hsymm2 hpos2 ξ₀
      have h2A : ((2 : ℝ) • A) ξ₀ ξ₀ = 2 := by
        change 2 * A ξ₀ ξ₀ = 2
        rw [hA1, mul_one]
      rw [h2A] at hm
      simpa using hm
    have hcont_sq : Continuous (fun x : ℝ ↦ x * x) := continuous_id.mul continuous_id
    have h2 : ∫ x : ℝ, x * x ∂(P₂.map (fun ω ↦ ω ξ₀)) =
        ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), ω ξ₀ * ω ξ₀ ∂P₂ :=
      integral_map heval_meas.aemeasurable hcont_sq.aestronglyMeasurable
    rw [hmap2] at h2
    rw [h2, ProbabilityTheory.schwartzGaussian_covariance]
    change 2 * A ξ₀ ξ₀ = 2
    rw [hA1, mul_one]
  have hcont_sq : Continuous (fun x : ℝ ↦ x * x) := continuous_id.mul continuous_id
  have h1 : ∫ x : ℝ, x * x ∂μ = ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), ω ξ₀ * ω ξ₀ ∂P :=
    integral_map heval_meas.aemeasurable hcont_sq.aestronglyMeasurable
  rw [hμ_eq, hsq_gauss, hcov, hA1] at h1
  norm_num at h1

end Papers.arxiv_2103_11449

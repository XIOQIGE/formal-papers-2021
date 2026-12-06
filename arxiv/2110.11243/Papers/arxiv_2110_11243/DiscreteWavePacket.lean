module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Younus Bhat, "Characterization of
   Nonhomogeneous Wavelet Bi-frames for Reducing Subspaces of Sobolev Spaces over Local Fields
   of Prime Characteristics", arXiv:2110.11243, https://arxiv.org/abs/2110.11243. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11243.IntegerHilbertBasis

/-!
# Discrete Fourier Transform on $\ell^2(\mathcal{Z})$, Countable Frames, and Wave Packet Systems

This module formalizes Definitions 2.1–2.4 of M. Y. Bhat, *Characterization of Nonhomogeneous
Wavelet Bi-frames for Reducing Subspaces of Sobolev Spaces over Local Fields of Prime
Characteristics* (`arXiv:2110.11243`).

## Main declarations

* `Papers.«arxiv-2110.11243».l2CosetRep`,
  `Papers.«arxiv-2110.11243».discreteFT`,
  `Papers.«arxiv-2110.11243».inverseDiscreteFT`,
  `Papers.«arxiv-2110.11243».inverseDiscreteFT_discreteFT`,
  `Papers.«arxiv-2110.11243».discreteFT_inverseDiscreteFT`,
  `Papers.«arxiv-2110.11243».inner_discreteFT`,
 * `Papers.«arxiv-2110.11243».norm_discreteFT`: Definition 2.1
  ($\widehat{\cdot} : \ell^2(\mathcal{Z}) \to L^2(\mathcal{O}_K)$ and
  $\cdot^\vee : L^2(\mathcal{O}_K) \to \ell^2(\mathcal{Z})$),
  two-sided inversion, Parseval's relation, and Plancherel's formula.
* `Papers.«arxiv-2110.11243».IsCountableFrame`,
  `Papers.«arxiv-2110.11243».IsCountableTightFrame`,
  `Papers.«arxiv-2110.11243».IsCountableParsevalFrame`: Definition 2.2 (`jjd2.1`), bridged to
  `InnerProductSpace.IsHilbertFrame`, `IsTightFrame`, and `IsParsevalFrame`.
* `Papers.«arxiv-2110.11243».cosetSubEquiv`,
  `Papers.«arxiv-2110.11243».cosetTranslation`,
  `Papers.«arxiv-2110.11243».cosetModulation`: Definition 2.3 (`jjd2.2`), translation $T_{u(m)}$
  and modulation $M_{u(k)}$ on $\ell^2(\mathcal{Z})$.
* `Papers.«arxiv-2110.11243».wavePacketAtom`,
  `Papers.«arxiv-2110.11243».wavePacketSystem`,
  `Papers.«arxiv-2110.11243».wavePacketSystem_zero_stage_eq_gabor`,
  `Papers.«arxiv-2110.11243».wavePacketSystem_zero_mod_eq_wavelet`: Definition 2.4 (`jjd2.4`),
  $J$-th stage wave packet systems and their Gabor ($J = 0$) and wavelet ($k = 0$) cases.

## Source correspondence

* `main.tex` (Section 2.2, lines 135–212):
  - Definition 2.1, inversion, periodicity, Parseval, Plancherel (lines 146–173):
    `discreteFT`, `inverseDiscreteFT`, `inverseDiscreteFT_discreteFT`,
    `discreteFT_inverseDiscreteFT`, `discreteFT_term_add_cosetRep`, `inner_discreteFT`,
    `norm_discreteFT`.
  - Definition 2.2 (`jjd2.1`, lines 174–182): `IsCountableFrame`, `IsCountableTightFrame`,
    `IsCountableParsevalFrame`.
  - Definition 2.3 (`jjd2.2`, lines 183–188): `cosetTranslation`, `cosetModulation`.
  - Definition 2.4 (`jjd2.4`, lines 197–212): `wavePacketAtom`, `wavePacketSystem`,
    `wavePacketSystem_zero_stage_eq_gabor`, `wavePacketSystem_zero_mod_eq_wavelet`.

## Formalization notes

* Line 187 of `main.tex` writes $M_{u(k)} z(u(n)) = z(u(n))\overline{\chi_{u(k)}}$, omitting the
  evaluation argument $(u(n))$ on $\overline{\chi_{u(k)}}$. In prime characteristic $p > 0$ with
  the explicit character $\chi$ of Section 2.1, $\chi_{u(k)}(u(n)) = 1$ identically
  (`charPairing_cosetRep_cosetRep`), so `cosetModulation` evaluates to the identity on
  $\ell^2(\mathcal{Z})$.
* Line 207 of `main.tex` writes the $J = 0$ Gabor specialization with $\overline{\chi_{u(k)}(u(m))}
  v_\ell(\cdot - u(m))$ and omits $m \in \mathbb{N}_0$ in the index set; expanding
  $T_{u(m)} M_{u(k)} v_\ell$ yields $\overline{\chi_{u(k)}(\cdot - u(m))} v_\ell(\cdot - u(m))$
  over $k, m \in \mathbb{N}_0$, $0 \le \ell \le L$.
-/

public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section DiscreteWavePacket

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-! ### Definition 2.1: Discrete Fourier Transform on $\ell^2(\mathcal{Z})$ -/

/-- The sequence Hilbert space $\ell^2(\mathcal{Z}) \cong \ell^2(\mathbb{N}; \mathbb{C})$ indexed
by the coset enumeration $n \mapsto u(n)$ (Section 2.2, line 139). -/
abbrev l2CosetRep : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- Definition 2.1 (forward transform): the unitary Fourier synthesis map
$\widehat{\cdot} : \ell^2(\mathcal{Z}) \to L^2(\mathcal{O}_K)$,
$\widehat{z}(\omega) = \sum_{n \in \mathbb{N}_0} z(u(n))\chi_{u(n)}(\omega)$ (line 146). -/
def discreteFT {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    l2CosetRep ≃ₗᵢ[ℂ] Lp ℂ 2 (integerAddHaar K) :=
  (integerCharHilbertBasis hζ hπ).repr.symm

/-- Definition 2.1 (inverse transform): the unitary Fourier coefficient map
$\cdot^\vee : L^2(\mathcal{O}_K) \to \ell^2(\mathcal{Z})$,
$f^\vee(u(n)) = \langle f, \chi_{u(n)}\rangle =
\int_{\mathcal{O}_K} f(x)\overline{\chi_{u(n)}(x)}\,dx$ (line 149). -/
def inverseDiscreteFT {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    Lp ℂ 2 (integerAddHaar K) ≃ₗᵢ[ℂ] l2CosetRep :=
  (integerCharHilbertBasis hζ hπ).repr

theorem discreteFT_eq_tsum {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (z : l2CosetRep) :
    discreteFT hζ hπ z = ∑' n : ℕ, z n • integerCharL2 hζ hπ n := by
  have hsum := ((integerCharHilbertBasis hζ hπ).hasSum_repr (discreteFT hζ hπ z)).tsum_eq
  simpa [discreteFT, integerCharHilbertBasis_apply] using hsum.symm

theorem inverseDiscreteFT_apply {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (f : Lp ℂ 2 (integerAddHaar K)) (n : ℕ) :
    inverseDiscreteFT hζ hπ f n = ⟪integerCharL2 hζ hπ n, f⟫_ℂ := by
  rw [inverseDiscreteFT, HilbertBasis.repr_apply_apply, integerCharHilbertBasis_apply]

theorem inverseDiscreteFT_apply_eq_integral {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (f : Lp ℂ 2 (integerAddHaar K)) (n : ℕ) :
    inverseDiscreteFT hζ hπ f n =
      ∫ x, f x * star (charPairing hζ hπ (cosetRep p c ζ π n) x) ∂(integerAddHaar K) := by
  rw [inverseDiscreteFT_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (integerCharMemLp hζ hπ n)] with x hx
  rw [integerCharL2_def, hx, RCLike.inner_apply', mul_comm]
  rfl

@[simp]
theorem inverseDiscreteFT_discreteFT {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (z : l2CosetRep) :
    inverseDiscreteFT hζ hπ (discreteFT hζ hπ z) = z :=
  (integerCharHilbertBasis hζ hπ).repr.apply_symm_apply z

@[simp]
theorem discreteFT_inverseDiscreteFT {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (f : Lp ℂ 2 (integerAddHaar K)) :
    discreteFT hζ hπ (inverseDiscreteFT hζ hπ f) = f :=
  (integerCharHilbertBasis hζ hπ).repr.symm_apply_apply f

/-- Parseval's relation $\langle z, w\rangle = \langle \widehat{z}, \widehat{w}\rangle$
(line 171). -/
theorem inner_discreteFT {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (z w : l2CosetRep) :
    ⟪discreteFT hζ hπ z, discreteFT hζ hπ w⟫_ℂ = ⟪z, w⟫_ℂ :=
  (discreteFT hζ hπ).inner_map_map z w

/-- Plancherel's formula $\|\widehat{z}\| = \|z\|$ on $\ell^2(\mathcal{Z})$ (line 173). -/
theorem norm_discreteFT {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (z : l2CosetRep) :
    ‖discreteFT hζ hπ z‖ = ‖z‖ :=
  (discreteFT hζ hπ).norm_map z

omit [MeasurableSpace K] [BorelSpace K] in
/-- Termwise integral periodicity $\chi_{u(n)}(\omega + u(m)) = \chi_{u(n)}(\omega)$ of the Fourier
series $\widehat{z}$ (lines 162–167). -/
theorem discreteFT_term_add_cosetRep {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (z : l2CosetRep) (n m : ℕ) (ω : K) :
    z n * charPairing hζ hπ (cosetRep p c ζ π n) (ω + cosetRep p c ζ π m) =
      z n * charPairing hζ hπ (cosetRep p c ζ π n) ω := by
  rw [charPairing_cosetRep_add_cosetRep]

/-! ### Definition 2.2: Countable Frames, Tight Frames, and Parseval Frames -/

/-- Definition 2.2 (`jjd2.1`, lines 174–182): a countable family $\{\varphi_p : p \in \mathcal{P}\}$
in a Hilbert space $\mathcal{H}$ is a frame with frame bounds $0 < C \le D < \infty$ when
$C \|f\|^2 \le \sum_{p \in \mathcal{P}} |\langle f, \varphi_p\rangle|^2 \le D \|f\|^2$ for all
$f \in \mathcal{H}$. -/
@[expose] def IsCountableFrame {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : ι → H) (C D : ℝ) : Prop :=
  Countable ι ∧ 0 < C ∧ C ≤ D ∧ InnerProductSpace.IsHilbertFrame ℂ φ C D

/-- Definition 2.2 (`jjd2.1`, line 180): tight frame with frame bound $C > 0$. -/
@[expose] def IsCountableTightFrame {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : ι → H) (C : ℝ) : Prop :=
  Countable ι ∧ 0 < C ∧ InnerProductSpace.IsTightFrame ℂ φ C

/-- Definition 2.2 (`jjd2.1`, line 180): normalized tight (Parseval) frame ($C = D = 1$). -/
@[expose] def IsCountableParsevalFrame {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : ι → H) : Prop :=
  Countable ι ∧ InnerProductSpace.IsParsevalFrame ℂ φ

theorem isCountableFrame_iff_tsum {ι : Type*} [Countable ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : ι → H) (C D : ℝ) :
    IsCountableFrame φ C D ↔
      0 < C ∧ C ≤ D ∧
        ∀ f : H, Summable (fun i ↦ ‖⟪f, φ i⟫_ℂ‖ ^ 2) ∧
          C * ‖f‖ ^ 2 ≤ (∑' i, ‖⟪f, φ i⟫_ℂ‖ ^ 2) ∧
          (∑' i, ‖⟪f, φ i⟫_ℂ‖ ^ 2) ≤ D * ‖f‖ ^ 2 := by
  simp only [IsCountableFrame, InnerProductSpace.isHilbertFrame_iff, norm_inner_symm]
  exact ⟨fun ⟨_, hC, hCD, _, _, hF⟩ ↦ ⟨hC, hCD, hF⟩,
    fun ⟨hC, hCD, hF⟩ ↦ ⟨‹Countable ι›, hC, hCD, hC, hCD, hF⟩⟩

theorem isCountableTightFrame_iff_isCountableFrame {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : ι → H) (C : ℝ) :
    IsCountableTightFrame φ C ↔ IsCountableFrame φ C C := by
  simp only [IsCountableTightFrame, IsCountableFrame, InnerProductSpace.isTightFrame_iff]
  exact ⟨fun ⟨hcnt, hC, hF⟩ ↦ ⟨hcnt, hC, le_rfl, hF⟩, fun ⟨hcnt, hC, _, hF⟩ ↦ ⟨hcnt, hC, hF⟩⟩

theorem isCountableParsevalFrame_iff_isCountableTightFrame {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : ι → H) :
    IsCountableParsevalFrame φ ↔ IsCountableTightFrame φ 1 := by
  simp only [IsCountableParsevalFrame, IsCountableTightFrame,
    InnerProductSpace.isParsevalFrame_iff, InnerProductSpace.isTightFrame_iff]
  exact ⟨fun ⟨hcnt, hF⟩ ↦ ⟨hcnt, zero_lt_one, hF⟩, fun ⟨hcnt, _, hF⟩ ↦ ⟨hcnt, hF⟩⟩

/-! ### Definitions 2.3 and 2.4: Translation, Modulation, and Wave Packet Systems -/

/-- The coset-index shift bijection $n \mapsto \mathrm{cosetIndex}(u(n) - u(m))$ on $\mathbb{N}$
corresponding to coset subtraction $u(n) - u(m) \pmod{\mathcal{O}_K}$. -/
def cosetSubEquiv {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (m : ℕ) :
    ℕ ≃ ℕ where
  toFun n := cosetIndex hζ hπ (cosetRep p c ζ π n - cosetRep p c ζ π m)
  invFun n := cosetIndex hζ hπ (cosetRep p c ζ π n + cosetRep p c ζ π m)
  left_inv n := by
    dsimp only
    set l := cosetIndex hζ hπ (cosetRep p c ζ π n - cosetRep p c ζ π m)
    have hl : (cosetRep p c ζ π n - cosetRep p c ζ π m) - cosetRep p c ζ π l ∈ (𝒪[K] : Set K) :=
      sub_cosetRep_cosetIndex_mem_integer hζ hπ _
    have heq : (cosetRep p c ζ π l + cosetRep p c ζ π m) - cosetRep p c ζ π n =
        -((cosetRep p c ζ π n - cosetRep p c ζ π m) - cosetRep p c ζ π l) := by ring
    exact cosetIndex_eq_of_sub_mem_integer hζ hπ
      (x := cosetRep p c ζ π l + cosetRep p c ζ π m) (n := n) (heq.symm ▸ neg_mem hl)
  right_inv n := by
    dsimp only
    set l := cosetIndex hζ hπ (cosetRep p c ζ π n + cosetRep p c ζ π m)
    have hl : (cosetRep p c ζ π n + cosetRep p c ζ π m) - cosetRep p c ζ π l ∈ (𝒪[K] : Set K) :=
      sub_cosetRep_cosetIndex_mem_integer hζ hπ _
    have heq : (cosetRep p c ζ π l - cosetRep p c ζ π m) - cosetRep p c ζ π n =
        -((cosetRep p c ζ π n + cosetRep p c ζ π m) - cosetRep p c ζ π l) := by ring
    exact cosetIndex_eq_of_sub_mem_integer hζ hπ
      (x := cosetRep p c ζ π l - cosetRep p c ζ π m) (n := n) (heq.symm ▸ neg_mem hl)

omit [MeasurableSpace K] [BorelSpace K] in
theorem cosetSubEquiv_apply {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (m n : ℕ) :
    cosetSubEquiv hζ hπ m n =
      cosetIndex hζ hπ (cosetRep p c ζ π n - cosetRep p c ζ π m) := by rfl

/-- Definition 2.3 (`jjd2.2`, line 184): the translation operator
$T_{u(m)} : \ell^2(\mathcal{Z}) \to \ell^2(\mathcal{Z})$,
$T_{u(m)} z(u(n)) = z(u(n) - u(m))$. -/
def cosetTranslation {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (m : ℕ) :
    l2CosetRep ≃ₗᵢ[ℂ] l2CosetRep where
  toFun z := ⟨fun n ↦ z (cosetSubEquiv hζ hπ m n), by
    change Memℓp (fun n ↦ z (cosetSubEquiv hζ hπ m n)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact (cosetSubEquiv hζ hπ m).summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp z))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨fun n ↦ z ((cosetSubEquiv hζ hπ m).symm n), by
    change Memℓp (fun n ↦ z ((cosetSubEquiv hζ hπ m).symm n)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact (cosetSubEquiv hζ hπ m).symm.summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp z))⟩
  left_inv z := by ext n; simp
  right_inv z := by ext n; simp
  norm_map' z := by
    change ‖(⟨fun n ↦ z (cosetSubEquiv hζ hπ m n), _⟩ : l2CosetRep)‖ = ‖z‖
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1; exact (cosetSubEquiv hζ hπ m).tsum_eq fun n ↦ ‖z n‖ ^ (2 : ℝ≥0∞).toReal

omit [MeasurableSpace K] [BorelSpace K] in
@[simp]
theorem cosetTranslation_apply {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (m : ℕ) (z : l2CosetRep) (n : ℕ) :
    cosetTranslation hζ hπ m z n =
      z (cosetIndex hζ hπ (cosetRep p c ζ π n - cosetRep p c ζ π m)) := by
  rfl

/-- Definition 2.3 (`jjd2.2`, line 186): the modulation operator
$M_{u(k)} : \ell^2(\mathcal{Z}) \to \ell^2(\mathcal{Z})$,
$M_{u(k)} z(u(n)) = z(u(n))\overline{\chi_{u(k)}(u(n))}$. -/
def cosetModulation {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (k : ℕ) :
    l2CosetRep ≃ₗᵢ[ℂ] l2CosetRep where
  toFun z := ⟨fun n ↦ star (charPairing hζ hπ (cosetRep p c ζ π k) (cosetRep p c ζ π n)) * z n, by
    have hnorm (n : ℕ) :
        ‖star (charPairing hζ hπ (cosetRep p c ζ π k) (cosetRep p c ζ π n)) * z n‖ = ‖z n‖ := by
      rw [norm_mul, norm_star, charPairing_apply,
        (isSmoothUnitaryAddChar_explicitChar hζ hπ).2.1, one_mul]
    change Memℓp
      (fun n ↦ star (charPairing hζ hπ (cosetRep p c ζ π k) (cosetRep p c ζ π n)) * z n) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp_rw [hnorm]
    exact (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp z)⟩
  map_add' z w := by
    ext n; dsimp only; rw [lp.coeFn_add, lp.coeFn_add]; dsimp only [Pi.add_apply]; ring
  map_smul' a z := by
    ext n; dsimp only; rw [lp.coeFn_smul, lp.coeFn_smul]
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  invFun z := ⟨fun n ↦ charPairing hζ hπ (cosetRep p c ζ π k) (cosetRep p c ζ π n) * z n, by
    have hnorm (n : ℕ) :
        ‖charPairing hζ hπ (cosetRep p c ζ π k) (cosetRep p c ζ π n) * z n‖ = ‖z n‖ := by
      rw [norm_mul, charPairing_apply, (isSmoothUnitaryAddChar_explicitChar hζ hπ).2.1, one_mul]
    change Memℓp (fun n ↦ charPairing hζ hπ (cosetRep p c ζ π k) (cosetRep p c ζ π n) * z n) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp_rw [hnorm]
    exact (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp z)⟩
  left_inv z := by
    ext n
    have hchar := isSmoothUnitaryAddChar_explicitChar hζ hπ
    have hunit : charPairing hζ hπ (cosetRep p c ζ π k) (cosetRep p c ζ π n) *
        star (charPairing hζ hπ (cosetRep p c ζ π k) (cosetRep p c ζ π n)) = 1 := by
      rw [charPairing_apply, ← hchar.apply_neg, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one]
    dsimp only
    rw [← mul_assoc, hunit, one_mul]
  right_inv z := by
    ext n
    have hchar := isSmoothUnitaryAddChar_explicitChar hζ hπ
    have hunit : star (charPairing hζ hπ (cosetRep p c ζ π k) (cosetRep p c ζ π n)) *
        charPairing hζ hπ (cosetRep p c ζ π k) (cosetRep p c ζ π n) = 1 := by
      rw [charPairing_apply, ← hchar.apply_neg, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one]
    dsimp only
    rw [← mul_assoc, hunit, one_mul]
  norm_map' z := by
    change ‖(⟨fun n ↦ star (charPairing hζ hπ (cosetRep p c ζ π k) (cosetRep p c ζ π n)) * z n,
      _⟩ : l2CosetRep)‖ = ‖z‖
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1; refine tsum_congr fun n ↦ ?_
    simp_rw [norm_mul, norm_star, charPairing_apply,
      (isSmoothUnitaryAddChar_explicitChar hζ hπ).2.1, one_mul]

omit [MeasurableSpace K] [BorelSpace K] in
@[simp]
theorem cosetModulation_apply {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (k : ℕ) (z : l2CosetRep) (n : ℕ) :
    cosetModulation hζ hπ k z n =
      star (charPairing hζ hπ (cosetRep p c ζ π k) (cosetRep p c ζ π n)) * z n := by
  rfl

/-- Definition 2.4 (`jjd2.4`, eq. `jjd2.5`, line 200): the wave packet atom
$\mathcal{W}_{k,m}^j v = T_{\mathfrak{p}^j u(m)} M_{u(k)} v$ in $\ell^2(\mathcal{Z})$,
where $\mathfrak{p}^j u(m)$ acts on cosets via $\mathrm{cosetIndex}(\mathfrak{p}^j u(m))$. -/
def wavePacketAtom {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (j k m : ℕ) (v : l2CosetRep) : l2CosetRep :=
  cosetTranslation hζ hπ (cosetIndex hζ hπ (((π ^ (j : ℤ) : Kˣ) : K) * cosetRep p c ζ π m))
    (cosetModulation hζ hπ k v)

/-- Definition 2.4 (`jjd2.4`, eq. `jjd2.5`, lines 197–203): the $J^{\text{th}}$-stage wave packet
system $\mathcal{W}(V) = \{\mathcal{W}_{k,m}^j v_\ell^j : k \in \mathbb{N}_0, m \in \mathbb{N}_0,
0 \le \ell \le L, 0 \le j \le J\}$ associated with
$V = \{v_\ell^j : 0 \le \ell \le L, 0 \le j \le J\}$. -/
def wavePacketSystem {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {J L : ℕ} (V : Fin (J + 1) → Fin (L + 1) → l2CosetRep) :
    (ℕ × ℕ × Fin (L + 1) × Fin (J + 1)) → l2CosetRep :=
  fun ⟨k, m, l, j⟩ ↦ wavePacketAtom hζ hπ j.1 k m (V j l)

omit [MeasurableSpace K] [BorelSpace K] in
/-- Specialization of the $J^{\text{th}}$-stage wave packet system at $J = 0$ to the Gabor system
$\{T_{u(m)} M_{u(k)} v_\ell^0 : k, m \in \mathbb{N}_0, 0 \le \ell \le L\}$ (line 206). -/
theorem wavePacketSystem_zero_stage_eq_gabor {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {L : ℕ} (V : Fin 1 → Fin (L + 1) → l2CosetRep)
    (k m : ℕ) (l : Fin (L + 1)) :
    wavePacketSystem hζ hπ V ⟨k, m, l, 0⟩ =
      cosetTranslation hζ hπ m (cosetModulation hζ hπ k (V 0 l)) := by
  simp [wavePacketSystem, wavePacketAtom, cosetIndex_cosetRep]

omit [MeasurableSpace K] [BorelSpace K] in
/-- Specialization of the $J^{\text{th}}$-stage wave packet system at $k = 0$ to the wavelet system
$\{T_{\mathfrak{p}^j u(m)} v_\ell^j : m \in \mathbb{N}_0, 0 \le \ell \le L, 0 \le j \le J\}$
(line 210). -/
theorem wavePacketSystem_zero_mod_eq_wavelet {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {J L : ℕ} (V : Fin (J + 1) → Fin (L + 1) → l2CosetRep)
    (m : ℕ) (l : Fin (L + 1)) (j : Fin (J + 1)) :
    wavePacketSystem hζ hπ V ⟨0, m, l, j⟩ =
      cosetTranslation hζ hπ
        (cosetIndex hζ hπ (((π ^ (j.1 : ℤ) : Kˣ) : K) * cosetRep p c ζ π m)) (V j l) := by
  have hmod0 : cosetModulation hζ hπ 0 (V j l) = V j l := by
    ext n
    simp [cosetModulation_apply, cosetRep_zero, charPairing_apply]
  simp [wavePacketSystem, wavePacketAtom, hmod0]

end DiscreteWavePacket

end Papers.arxiv_2110_11243

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Hieu Thao, Oleg Soloviev, Russell
   Luke, Michel Verhaegen, "Projection methods for high numerical aperture phase retrieval",
   arXiv:2107.10062, https://arxiv.org/abs/2107.10062, DOI:
   https://doi.org/10.1088/1361-6420/ac3322. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.LocalReach
public import Papers.arxiv_2107_10062.Defs

/-!
# High-NA Phase Retrieval: Single-Space and Product-Space Feasibility Models

Formalizes Section 2 (``) and the Fourier-domain sphere set $S_d$ of
Section 3 (``) of `arXiv:2107.10062` on canonical `Metric.diagVec`, `Metric.diagSet`,
and `Metric.piLpSet` carriers: unknown-amplitude and known-amplitude pupil sets $\Omega_0$ and
$\chi$, phase-diversity intensity sets $\Omega_d$ and $S_d$, product-space feasibility models
$(A, B)$, $(D, B^+)$, $(A_\chi, B)$, and $(D, B_\chi)$, convexity/closedness/compactness
properties, consistent-feasibility equivalences, and a non-degenerate $(n = 2, m = 2)$ high-NA
witness.

## Main declarations

* `Papers.arxiv_2107_10062.omegaZeroSubmodule`, `Papers.arxiv_2107_10062.omegaZero`,
  `Papers.arxiv_2107_10062.omegaDiv`, `Papers.arxiv_2107_10062.sphereSet`,
  `Papers.arxiv_2107_10062.chiSet`: single-space constraint sets $\Omega_0$, $\Omega_d$, $S_d$,
  and $\chi$ together with $M_\varphi(\Omega_d) = S_d$, closedness, convexity of $\Omega_0$, and
  compactness of $S_d$, $\Omega_d$, and $\chi$.
* `Papers.arxiv_2107_10062.dupField`, `Papers.arxiv_2107_10062.prodSetA`,
  `Papers.arxiv_2107_10062.prodSetB`, `Papers.arxiv_2107_10062.diagSetD`,
  `Papers.arxiv_2107_10062.prodSetBPlus`, `Papers.arxiv_2107_10062.prodSetAChi`,
  `Papers.arxiv_2107_10062.prodSetBChi`: product-space feasibility sets built on canonical
  `Metric.diagSet` and `Metric.piLpSet`, with closedness, convexity of $A$ and $D$, and
  compactness of $B$ and $A_\chi$.
* `Papers.arxiv_2107_10062.mem_inter_prodSetA_prodSetB_iff`,
  `Papers.arxiv_2107_10062.mem_inter_diagSetD_prodSetBPlus_iff`,
  `Papers.arxiv_2107_10062.mem_inter_prodSetAChi_prodSetB_iff`,
  `Papers.arxiv_2107_10062.mem_inter_diagSetD_prodSetBChi_iff`,
  `Papers.arxiv_2107_10062.exists_nontrivial_highNA_feasible`: equivalences between $(m+1)$-set
  and two-set product feasibility models and a concrete non-degenerate $(n = 2, m = 2)$ high-NA
  feasible configuration.

## Source correspondence

`manuscript.tex` (`arXiv:2107.10062`):
* Section 1.1 (``): `dupField`.
* Section 2 (``, ``, ``,
  ``, ``, ``, ``, ``,
  ``, ``, ``, ``, ``, ``,
  ``): `polModulateFieldLM`, `omegaZeroSubmodule`,
  `six_mul_finrank_omegaZeroSubmodule`, `omegaZero`, `omegaDiv`,
  `chiSet`, `prodSetA`, `prodSetB`, `diagSetD`, `prodSetBPlus`, `prodSetAChi`, `prodSetBChi`,
  `mem_inter_prodSetA_prodSetB_iff`, `mem_inter_diagSetD_prodSetBPlus_iff`,
  `mem_inter_prodSetAChi_prodSetB_iff`, `mem_inter_diagSetD_prodSetBChi_iff`,
  `polModulateField_mem_omegaDiv_vectorialPSF`, `exists_nontrivial_highNA_feasible`.
* Section 3 (``): `sphereSet`, `image_propOpLIE_omegaDiv`,
  `image_propOpLIE_symm_sphereSet`.

## Formalization Notes

* `` (`manuscript.tex` line 362): the displayed formula writes
  $\sum_{c \in \mathcal{I}} |\mathcal{F}(E_c \cdot x_c \cdot e^{j \phi_d})|^2 = r_d$, duplicating
  the polarization modulation factor $E_c$ already absorbed into elements
  $(E_c \cdot z)_{c \in \mathcal{I}}$ of $\Omega_0$ (``) and $\chi$ (``).
  Matching ``, ``, and Lemma `` ($S_d = M_d(\Omega_d)$),
  `omegaDiv` omits the duplicate $E_c$ factor; see `Papers/arxiv_2107_10062/Errata.lean` and
  `README.md#formalization-notes` for the counterexample to the literal formula.
-/

public section

open scoped BigOperators InnerProductSpace Matrix Real

namespace Papers.arxiv_2107_10062

private lemma continuous_sum_univ_feas {X ι M : Type*} [TopologicalSpace X] [Fintype ι]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] {f : ι → X → M}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  exact Finset.induction_on Finset.univ continuous_const fun i s hi ih ↦ by
    simp_rw [Finset.sum_insert hi]
    exact (hf i).add ih

/-! ### 1. Single-Space Constraint Sets $\Omega_0$, $\Omega_d$, $S_d$, and $\chi$ -/

/-- Real linear map $z \mapsto (E_c \cdot z)_{c \in \mathcal{I}}$ from $\mathbb{C}^{n \times n}$
into `HighNAField n`. -/
noncomputable def polModulateFieldLM (n : ℕ) (kX kY kZ : Fin n × Fin n → ℝ) :
    (Fin n × Fin n → ℂ) →ₗ[ℝ] HighNAField n where
  toFun := polModulateField kX kY kZ
  map_add' := polModulateField_add kX kY kZ
  map_smul' := polModulateField_smul_real kX kY kZ

theorem polModulateFieldLM_def (n : ℕ) (kX kY kZ : Fin n × Fin n → ℝ) :
    (polModulateFieldLM n kX kY kZ : (Fin n × Fin n → ℂ) → HighNAField n) =
      polModulateField kX kY kZ := by rfl

@[simp, grind =] theorem polModulateFieldLM_apply (n : ℕ) (kX kY kZ : Fin n × Fin n → ℝ)
    (z : Fin n × Fin n → ℂ) :
    polModulateFieldLM n kX kY kZ z = polModulateField kX kY kZ z := by rfl

/-- Unknown-amplitude pupil subspace $\Omega_0 \le \mathcal{H}$ given as the range of
`polModulateField`. -/
noncomputable def omegaZeroSubmodule (n : ℕ) (kX kY kZ : Fin n × Fin n → ℝ) :
    Submodule ℝ (HighNAField n) :=
  LinearMap.range (polModulateFieldLM n kX kY kZ)

theorem omegaZeroSubmodule_def (n : ℕ) (kX kY kZ : Fin n × Fin n → ℝ) :
    omegaZeroSubmodule n kX kY kZ = LinearMap.range (polModulateFieldLM n kX kY kZ) := by rfl

@[simp, grind =] theorem mem_omegaZeroSubmodule_iff {n : ℕ} {kX kY kZ : Fin n × Fin n → ℝ}
    {x : HighNAField n} :
    x ∈ omegaZeroSubmodule n kX kY kZ ↔
      ∃ z : Fin n × Fin n → ℂ, polModulateField kX kY kZ z = x := by
  rw [omegaZeroSubmodule_def, LinearMap.mem_range]
  rfl

/-- Unknown-amplitude constraint set
$\Omega_0 = \{(E_c \cdot z)_{c \in \mathcal{I}} \mid z \in \mathbb{C}^{n \times n}\}$. -/
noncomputable abbrev omegaZero {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) : Set (HighNAField n) :=
  (omegaZeroSubmodule n kX kY kZ : Set (HighNAField n))

theorem omegaZero_def {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) :
    omegaZero kX kY kZ = (omegaZeroSubmodule n kX kY kZ : Set (HighNAField n)) := by rfl

@[grind =] theorem mem_omegaZero_iff {n : ℕ} {kX kY kZ : Fin n × Fin n → ℝ}
    {x : HighNAField n} :
    x ∈ omegaZero kX kY kZ ↔ ∃ z : Fin n × Fin n → ℂ, polModulateField kX kY kZ z = x :=
  mem_omegaZeroSubmodule_iff

/-- Zero belongs to the linear subspace $\Omega_0$. -/
theorem zero_mem_omegaZero {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) :
    (0 : HighNAField n) ∈ omegaZero kX kY kZ :=
  (omegaZeroSubmodule n kX kY kZ).zero_mem

/-- Convexity of the linear subspace $\Omega_0 \subset \mathcal{H}$. -/
theorem convex_omegaZero {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) :
    Convex ℝ (omegaZero kX kY kZ) :=
  (omegaZeroSubmodule n kX kY kZ).convex

/-- Closedness of the finite-dimensional linear subspace $\Omega_0 \subset \mathcal{H}$. -/
theorem isClosed_omegaZero {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) :
    IsClosed (omegaZero kX kY kZ) :=
  (omegaZeroSubmodule n kX kY kZ).isClosed_of_finiteDimensional

/-- Injectivity of `polModulateField kX kY kZ` for unit wave vectors
$(k_{\mathrm{X}}, k_{\mathrm{Y}}, k_{\mathrm{Z}})$ with $1 + k_{\mathrm{Z}} \neq 0$ pointwise. -/
theorem injective_polModulateField {n : ℕ} {kX kY kZ : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) :
    Function.Injective (polModulateField kX kY kZ) := by
  intro z₁ z₂ h_eq
  have hsub : polModulateField kX kY kZ (z₁ - z₂) = 0 := by
    rw [sub_eq_add_neg, polModulateField_add, show -z₂ = (-1 : ℝ) • z₂ by ext ξ; simp,
      polModulateField_smul_real, neg_one_smul, h_eq, add_neg_cancel]
  have hnorm := norm_sq_polModulateField hk_unit hk_den (z₁ - z₂)
  rw [hsub, norm_zero, sq, zero_mul, eq_comm, mul_eq_zero] at hnorm
  have hsum : ∑ ξ : Fin n × Fin n, ‖(z₁ - z₂) ξ‖ ^ 2 = 0 :=
    hnorm.resolve_left (by norm_num)
  ext ξ
  have hξ : ‖(z₁ - z₂) ξ‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum ξ (Finset.mem_univ ξ)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hξ))

/-- Real dimension $\dim_{\mathbb{R}}(\mathcal{H}) = 12 n^2$ of the six-channel high-NA Hilbert
space. -/
theorem finrank_highNAField (n : ℕ) :
    Module.finrank ℝ (HighNAField n) = 12 * n ^ 2 := by
  rw [(WithLp.linearEquiv 2 ℝ (∀ _ : PolIndex, EuclideanSpace ℂ (Fin n × Fin n))).finrank_eq,
    Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    (WithLp.linearEquiv 2 ℝ (Fin n × Fin n → ℂ)).finrank_eq, Module.finrank_pi_fintype,
    Complex.finrank_real_complex, Fintype.card_prod]
  ring

/-- Dimension identity $\dim_{\mathbb{R}}(\mathcal{H}) = 6 \dim_{\mathbb{R}}(\Omega_0)$
(`manuscript.tex` line 359) for unit wave vectors with $1 + k_{\mathrm{Z}} \neq 0$. -/
theorem six_mul_finrank_omegaZeroSubmodule {n : ℕ} {kX kY kZ : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) :
    6 * Module.finrank ℝ (omegaZeroSubmodule n kX kY kZ) = Module.finrank ℝ (HighNAField n) := by
  rw [omegaZeroSubmodule_def,
    LinearMap.finrank_range_of_inj (injective_polModulateField hk_unit hk_den),
    finrank_highNAField]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Complex.finrank_real_complex, smul_eq_mul]
  ring

/-- Repaired phase-diversity intensity constraint set
$\Omega_d = \{x \in \mathcal{H} \mid
  \forall \xi, \sum_{c \in \mathcal{I}} |M_\varphi(x)_c[\xi]|^2 = r[\xi]\}$. -/
def omegaDiv {n : ℕ} (φ r : Fin n × Fin n → ℝ) : Set (HighNAField n) :=
  {x | ∀ ξ, ∑ c : PolIndex, ‖propOp φ x c ξ‖ ^ 2 = r ξ}

theorem omegaDiv_def {n : ℕ} (φ r : Fin n × Fin n → ℝ) :
    omegaDiv φ r = {x | ∀ ξ, ∑ c : PolIndex, ‖propOp φ x c ξ‖ ^ 2 = r ξ} := by rfl

@[simp, grind =] theorem mem_omegaDiv_iff {n : ℕ} {φ r : Fin n × Fin n → ℝ} {x : HighNAField n} :
    x ∈ omegaDiv φ r ↔ ∀ ξ, ∑ c : PolIndex, ‖propOp φ x c ξ‖ ^ 2 = r ξ := by rfl

/-- Fourier-domain pixelwise sphere constraint set
$S_d = \{x \in \mathcal{H} \mid \forall \xi, \sum_{c \in \mathcal{I}} |x_c[\xi]|^2 = r[\xi]\}$. -/
def sphereSet {n : ℕ} (r : Fin n × Fin n → ℝ) : Set (HighNAField n) :=
  {x | ∀ ξ, ∑ c : PolIndex, ‖x c ξ‖ ^ 2 = r ξ}

theorem sphereSet_def {n : ℕ} (r : Fin n × Fin n → ℝ) :
    sphereSet r = {x | ∀ ξ, ∑ c : PolIndex, ‖x c ξ‖ ^ 2 = r ξ} := by rfl

@[simp, grind =] theorem mem_sphereSet_iff {n : ℕ} {r : Fin n × Fin n → ℝ} {x : HighNAField n} :
    x ∈ sphereSet r ↔ ∀ ξ, ∑ c : PolIndex, ‖x c ξ‖ ^ 2 = r ξ := by rfl

/-- Preimage relation $M_\varphi^{-1}(S_d) = \Omega_d$ holding for all $n \in \mathbb{N}$. -/
theorem preimage_propOp_sphereSet {n : ℕ} (φ r : Fin n × Fin n → ℝ) :
    propOp φ ⁻¹' sphereSet r = omegaDiv φ r := by
  ext x; simp

/-- Image identity $M_\varphi(\Omega_d) = S_d$ under `propOpLIE` for `[NeZero n]`. -/
theorem image_propOpLIE_omegaDiv {n : ℕ} [NeZero n] (φ r : Fin n × Fin n → ℝ) :
    propOpLIE φ '' omegaDiv φ r = sphereSet r := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro hy
    refine ⟨(propOpLIE φ).symm y, ?_, (propOpLIE φ).apply_symm_apply y⟩
    rw [mem_omegaDiv_iff]
    intro ξ; simpa [propOp_propOpInv] using mem_sphereSet_iff.mp hy ξ

@[simp] theorem image_propOp_omegaDiv {n : ℕ} [NeZero n] (φ r : Fin n × Fin n → ℝ) :
    propOp φ '' omegaDiv φ r = sphereSet r := by
  simpa only [← propOpLIE_def] using image_propOpLIE_omegaDiv φ r

/-- Inverse image identity $M_\varphi^{-1}(S_d) = \Omega_d$ under `(propOpLIE φ).symm` for
`[NeZero n]`. -/
theorem image_propOpLIE_symm_sphereSet {n : ℕ} [NeZero n] (φ r : Fin n × Fin n → ℝ) :
    (propOpLIE φ).symm '' sphereSet r = omegaDiv φ r := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_omegaDiv_iff]
    intro ξ; simpa [propOp_propOpInv] using mem_sphereSet_iff.mp hy ξ
  · intro hx; exact ⟨propOpLIE φ x, by simpa using hx, (propOpLIE φ).symm_apply_apply x⟩

@[simp] theorem image_propOpInv_sphereSet {n : ℕ} [NeZero n] (φ r : Fin n × Fin n → ℝ) :
    propOpInv φ '' sphereSet r = omegaDiv φ r := by
  simpa only [show propOpInv φ = ⇑(propOpLIE φ).symm from funext fun y ↦
    (propOpLIE_symm_apply φ y).symm] using image_propOpLIE_symm_sphereSet φ r

/-- Closedness of the pixelwise sphere constraint set $S_d \subset \mathcal{H}$. -/
theorem isClosed_sphereSet {n : ℕ} (r : Fin n × Fin n → ℝ) : IsClosed (sphereSet r) := by
  have h_eq : sphereSet r =
      ⋂ ξ : Fin n × Fin n, (fun x : HighNAField n ↦ ∑ c : PolIndex, ‖x c ξ‖ ^ 2) ⁻¹' {r ξ} := by
    ext x; simp
  rw [h_eq]
  refine isClosed_iInter fun ξ ↦ isClosed_singleton.preimage ?_
  refine continuous_sum_univ_feas fun c ↦ ?_
  exact (((PiLp.continuous_apply 2 _ ξ).comp (PiLp.continuous_apply 2 _ c)).norm).pow 2

/-- Compactness of the pixelwise sphere constraint set $S_d \subset \mathcal{H}$. -/
theorem isCompact_sphereSet {n : ℕ} (r : Fin n × Fin n → ℝ) : IsCompact (sphereSet r) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_sphereSet r) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (∑ ξ : Fin n × Fin n, r ξ), fun x hx ↦ ?_⟩
  have hsq : ‖x‖ ^ 2 = ∑ ξ : Fin n × Fin n, r ξ := by
    rw [norm_sq_highNAField, Finset.sum_comm]
    exact Finset.sum_congr rfl fun ξ _ ↦ mem_sphereSet_iff.mp hx ξ
  rw [← hsq, Real.sqrt_sq (norm_nonneg x)]

/-- Closedness of the intensity constraint set $\Omega_d \subset \mathcal{H}$. -/
theorem isClosed_omegaDiv {n : ℕ} (φ r : Fin n × Fin n → ℝ) : IsClosed (omegaDiv φ r) := by
  rw [← preimage_propOp_sphereSet]
  exact (isClosed_sphereSet r).preimage (continuous_propOp φ)

/-- Compactness of the intensity constraint set $\Omega_d \subset \mathcal{H}$ for `[NeZero n]`. -/
theorem isCompact_omegaDiv {n : ℕ} [NeZero n] (φ r : Fin n × Fin n → ℝ) :
    IsCompact (omegaDiv φ r) := by
  rw [← image_propOpLIE_symm_sphereSet φ r]
  exact (isCompact_sphereSet r).image (propOpLIE φ).symm.continuous

/-- Known-amplitude pupil constraint set
$\chi = \{(E_c \cdot \mathcal{A} \cdot e^{j\Phi})_{c \in \mathcal{I}} \mid
  \Phi \in \mathbb{R}^{n \times n}\}$. -/
def chiSet {n : ℕ} (kX kY kZ amp : Fin n × Fin n → ℝ) : Set (HighNAField n) :=
  {x | ∃ Φ : Fin n × Fin n → ℝ,
    x = polModulateField kX kY kZ (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Φ ξ : ℂ)))}

theorem chiSet_def {n : ℕ} (kX kY kZ amp : Fin n × Fin n → ℝ) :
    chiSet kX kY kZ amp = {x | ∃ Φ : Fin n × Fin n → ℝ,
      x = polModulateField kX kY kZ
        (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Φ ξ : ℂ)))} := by rfl

@[simp, grind =] theorem mem_chiSet_iff {n : ℕ} {kX kY kZ amp : Fin n × Fin n → ℝ}
    {x : HighNAField n} :
    x ∈ chiSet kX kY kZ amp ↔ ∃ Φ : Fin n × Fin n → ℝ,
      x = polModulateField kX kY kZ
        (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Φ ξ : ℂ))) := by rfl

/-- Nonemptiness of $\chi$ (witnessed by zero phase $\Phi = 0$). -/
theorem nonempty_chiSet {n : ℕ} (kX kY kZ amp : Fin n × Fin n → ℝ) :
    (chiSet kX kY kZ amp).Nonempty :=
  ⟨_, mem_chiSet_iff.mpr ⟨0, rfl⟩⟩

/-- Inclusion $\chi \subseteq \Omega_0$ of the known-amplitude constraint set in $\Omega_0$. -/
theorem chiSet_subset_omegaZero {n : ℕ} (kX kY kZ amp : Fin n × Fin n → ℝ) :
    chiSet kX kY kZ amp ⊆ omegaZero kX kY kZ := by
  intro x hx
  obtain ⟨Φ, rfl⟩ := mem_chiSet_iff.mp hx
  exact mem_omegaZero_iff.mpr ⟨_, rfl⟩

/-- Compactness of $\chi \subset \mathcal{H}$ as the continuous image of
$[0, 2\pi]^{n \times n}$. -/
theorem isCompact_chiSet {n : ℕ} (kX kY kZ amp : Fin n × Fin n → ℝ) :
    IsCompact (chiSet kX kY kZ amp) := by
  let f : (Fin n × Fin n → ℝ) → HighNAField n := fun Φ ↦
    polModulateField kX kY kZ (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Φ ξ : ℂ)))
  have hf_cont : Continuous f := by
    refine (continuous_polModulateField kX kY kZ).comp (continuous_pi fun ξ ↦ ?_)
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply ξ))))
  have h_eq : chiSet kX kY kZ amp =
      f '' Set.pi Set.univ (fun _ : Fin n × Fin n ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    ext x; simp only [mem_chiSet_iff, Set.mem_image, f]
    constructor
    · rintro ⟨Φ, rfl⟩
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let Φ₀ : Fin n × Fin n → ℝ := fun ξ ↦ Int.fract (Φ ξ / (2 * Real.pi)) * (2 * Real.pi)
      refine ⟨Φ₀, fun ξ _ ↦ ⟨mul_nonneg (Int.fract_nonneg _) h2pi.le,
        mul_le_of_le_one_left h2pi.le (Int.fract_lt_one _).le⟩, ?_⟩
      apply highNAField_ext; intro c ξ
      simp only [polModulateField_apply]; congr 2
      have hdecomp : (Φ ξ : ℂ) = (Φ₀ ξ : ℂ) + (⌊Φ ξ / (2 * Real.pi)⌋ : ℂ) * (2 * ↑Real.pi) := by
        have hreal : Φ ξ = Φ₀ ξ + (⌊Φ ξ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
          simp only [Φ₀, Int.fract]; field_simp [h2pi.ne']; ring
        exact_mod_cast hreal
      rw [hdecomp, mul_add, Complex.exp_add,
        show Complex.I * ((⌊Φ ξ / (2 * Real.pi)⌋ : ℂ) * (2 * ↑Real.pi)) =
          (⌊Φ ξ / (2 * Real.pi)⌋ : ℂ) * (2 * ↑Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rintro ⟨Φ, -, hΦ⟩; exact ⟨Φ, hΦ.symm⟩
  rw [h_eq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image hf_cont

/-- Closedness of $\chi \subset \mathcal{H}$. -/
theorem isClosed_chiSet {n : ℕ} (kX kY kZ amp : Fin n × Fin n → ℝ) :
    IsClosed (chiSet kX kY kZ amp) :=
  (isCompact_chiSet kX kY kZ amp).isClosed

/-! ### 2. Product-Space Feasibility Sets on `Metric.diagSet` and `Metric.piLpSet` -/

/-- Diagonal duplication $[x]_m = (x, \dots, x) \in \mathcal{H}^m$ of $x \in \mathcal{H}$,
realized via `Metric.diagVec (Fin m)`. -/
abbrev dupField (m : ℕ) {n : ℕ} (x : HighNAField n) : HighNAFieldProd n m :=
  Metric.diagVec (Fin m) x
theorem dupField_def (m : ℕ) {n : ℕ} (x : HighNAField n) :
    dupField m x = Metric.diagVec (Fin m) x := by rfl

private lemma isClosed_metricDiagSet {n m : ℕ} {S : Set (HighNAField n)} (hS : IsClosed S) :
    IsClosed (Metric.diagSet (Fin m) S) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have huniv : Metric.diagSet (Fin 0) S = Set.univ := by
        ext w; simp only [Metric.mem_diagSet_iff, Set.mem_univ, iff_true]
        exact ⟨x, hx, highNAFieldProd_ext fun d ↦ Fin.elim0 d⟩
      rw [huniv]; exact isClosed_univ
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      have hemp : Metric.diagSet (Fin 0) (∅ : Set (HighNAField n)) = ∅ := by ext w; simp
      rw [hemp]; exact isClosed_empty
  · let d₀ : Fin m := ⟨0, hm⟩
    have h_eq : Metric.diagSet (Fin m) S =
        (fun w : HighNAFieldProd n m ↦ w d₀) ⁻¹' S ∩
          ⋂ d : Fin m, {w : HighNAFieldProd n m | w d = w d₀} := by
      ext w; simp only [Metric.mem_diagSet_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
      exact ⟨fun ⟨x, hx, hw⟩ ↦ by
          subst hw
          exact ⟨by simpa using hx, fun _ ↦ by simp⟩,
        fun ⟨hw₀, hc⟩ ↦ ⟨w d₀, hw₀,
          highNAFieldProd_ext fun d ↦ by rw [Metric.diagVec_apply]; exact (hc d).symm⟩⟩
    rw [h_eq]
    exact (hS.preimage (PiLp.continuous_apply 2 _ d₀)).inter (isClosed_iInter fun d ↦
      isClosed_eq (PiLp.continuous_apply 2 _ d) (PiLp.continuous_apply 2 _ d₀))

private lemma convex_metricDiagSet {n m : ℕ} {S : Set (HighNAField n)} (hS : Convex ℝ S) :
    Convex ℝ (Metric.diagSet (Fin m) S) := by
  rintro w₁ hw₁ w₂ hw₂ a b ha hb hab
  obtain ⟨x₁, hx₁, rfl⟩ := Metric.mem_diagSet_iff (Fin m) |>.mp hw₁
  obtain ⟨x₂, hx₂, rfl⟩ := Metric.mem_diagSet_iff (Fin m) |>.mp hw₂
  rw [Metric.mem_diagSet_iff]
  refine ⟨a • x₁ + b • x₂, hS hx₁ hx₂ ha hb hab, ?_⟩
  ext d; simp

/-- Unknown-amplitude duplicated subspace constraint $A = [\Omega_0]_m \subset \mathcal{H}^m$. -/
noncomputable def prodSetA {n : ℕ} (m : ℕ) (kX kY kZ : Fin n × Fin n → ℝ) :
    Set (HighNAFieldProd n m) :=
  Metric.diagSet (Fin m) (omegaZero kX kY kZ)

theorem prodSetA_def {n : ℕ} (m : ℕ) (kX kY kZ : Fin n × Fin n → ℝ) :
    prodSetA m kX kY kZ = Metric.diagSet (Fin m) (omegaZero kX kY kZ) := by rfl

@[simp, grind =] theorem mem_prodSetA_iff {n m : ℕ} {kX kY kZ : Fin n × Fin n → ℝ}
    {w : HighNAFieldProd n m} :
    w ∈ prodSetA m kX kY kZ ↔ w ∈ Metric.diagSet (Fin m) (omegaZero kX kY kZ) := by rfl

/-- Zero belongs to $A = [\Omega_0]_m$. -/
theorem zero_mem_prodSetA {n : ℕ} (m : ℕ) (kX kY kZ : Fin n × Fin n → ℝ) :
    (0 : HighNAFieldProd n m) ∈ prodSetA m kX kY kZ := by
  rw [mem_prodSetA_iff, Metric.mem_diagSet_iff]
  exact ⟨0, zero_mem_omegaZero kX kY kZ, highNAFieldProd_ext fun _ ↦ by simp⟩

/-- Convexity of $A = [\Omega_0]_m \subset \mathcal{H}^m$. -/
theorem convex_prodSetA {n : ℕ} (m : ℕ) (kX kY kZ : Fin n × Fin n → ℝ) :
    Convex ℝ (prodSetA m kX kY kZ) := by
  rw [prodSetA_def]; exact convex_metricDiagSet (convex_omegaZero kX kY kZ)

/-- Product intensity constraint set
$B = \Omega_1 \times \dots \times \Omega_m \subset \mathcal{H}^m$. -/
def prodSetB {n m : ℕ} (φ r : Fin m → Fin n × Fin n → ℝ) : Set (HighNAFieldProd n m) :=
  Metric.piLpSet (fun d : Fin m ↦ omegaDiv (φ d) (r d))

theorem prodSetB_def {n m : ℕ} (φ r : Fin m → Fin n × Fin n → ℝ) :
    prodSetB φ r = Metric.piLpSet (fun d : Fin m ↦ omegaDiv (φ d) (r d)) := by rfl

@[simp, grind =] theorem mem_prodSetB_iff {n m : ℕ} {φ r : Fin m → Fin n × Fin n → ℝ}
    {w : HighNAFieldProd n m} :
    w ∈ prodSetB φ r ↔ ∀ d : Fin m, w d ∈ omegaDiv (φ d) (r d) := by
  rw [prodSetB_def, Metric.mem_piLpSet_iff]

/-- Full diagonal subspace $D = [\mathcal{H}]_k \subset \mathcal{H}^k$. -/
def diagSetD (n k : ℕ) : Set (HighNAFieldProd n k) :=
  Metric.diagSet (Fin k) (Set.univ : Set (HighNAField n))

theorem diagSetD_def (n k : ℕ) :
    diagSetD n k = Metric.diagSet (Fin k) (Set.univ : Set (HighNAField n)) := by rfl

@[simp, grind =] theorem mem_diagSetD_iff {n k : ℕ} {w : HighNAFieldProd n k} :
    w ∈ diagSetD n k ↔ ∃ x : HighNAField n, Metric.diagVec (Fin k) x = w := by
  rw [diagSetD_def, Metric.mem_diagSet_iff]
  simp

/-- Convexity of $D = [\mathcal{H}]_k \subset \mathcal{H}^k$. -/
theorem convex_diagSetD (n k : ℕ) : Convex ℝ (diagSetD n k) := by
  rw [diagSetD_def]; exact convex_metricDiagSet convex_univ

/-- Extended unknown-amplitude product constraint set
$B^+ = \Omega_0 \times \Omega_1 \times \dots \times \Omega_m \subset \mathcal{H}^{m+1}$. -/
noncomputable def prodSetBPlus {n m : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (φ r : Fin m → Fin n × Fin n → ℝ) : Set (HighNAFieldProd n (m + 1)) :=
  Metric.piLpSet (Fin.cons (omegaZero kX kY kZ) (fun d : Fin m ↦ omegaDiv (φ d) (r d)))

theorem prodSetBPlus_def {n m : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (φ r : Fin m → Fin n × Fin n → ℝ) :
    prodSetBPlus kX kY kZ φ r =
      Metric.piLpSet (Fin.cons (omegaZero kX kY kZ) (fun d : Fin m ↦ omegaDiv (φ d) (r d))) := by
  rfl

@[simp, grind =] theorem mem_prodSetBPlus_iff {n m : ℕ} {kX kY kZ : Fin n × Fin n → ℝ}
    {φ r : Fin m → Fin n × Fin n → ℝ} {w : HighNAFieldProd n (m + 1)} :
    w ∈ prodSetBPlus kX kY kZ φ r ↔
      w 0 ∈ omegaZero kX kY kZ ∧ ∀ d : Fin m, w d.succ ∈ omegaDiv (φ d) (r d) := by
  rw [prodSetBPlus_def, Metric.mem_piLpSet_iff, Fin.forall_fin_succ]
  simp

/-- Known-amplitude duplicated constraint set $A_\chi = [\chi]_m \subset \mathcal{H}^m$. -/
def prodSetAChi {n : ℕ} (m : ℕ) (kX kY kZ amp : Fin n × Fin n → ℝ) :
    Set (HighNAFieldProd n m) :=
  Metric.diagSet (Fin m) (chiSet kX kY kZ amp)

theorem prodSetAChi_def {n : ℕ} (m : ℕ) (kX kY kZ amp : Fin n × Fin n → ℝ) :
    prodSetAChi m kX kY kZ amp = Metric.diagSet (Fin m) (chiSet kX kY kZ amp) := by rfl

@[simp, grind =] theorem mem_prodSetAChi_iff {n m : ℕ} {kX kY kZ amp : Fin n × Fin n → ℝ}
    {w : HighNAFieldProd n m} :
    w ∈ prodSetAChi m kX kY kZ amp ↔ w ∈ Metric.diagSet (Fin m) (chiSet kX kY kZ amp) := by rfl

/-- Extended known-amplitude product constraint set
$B_\chi = \chi \times \Omega_1 \times \dots \times \Omega_m \subset \mathcal{H}^{m+1}$. -/
def prodSetBChi {n m : ℕ} (kX kY kZ amp : Fin n × Fin n → ℝ)
    (φ r : Fin m → Fin n × Fin n → ℝ) : Set (HighNAFieldProd n (m + 1)) :=
  Metric.piLpSet (Fin.cons (chiSet kX kY kZ amp) (fun d : Fin m ↦ omegaDiv (φ d) (r d)))

theorem prodSetBChi_def {n m : ℕ} (kX kY kZ amp : Fin n × Fin n → ℝ)
    (φ r : Fin m → Fin n × Fin n → ℝ) :
    prodSetBChi kX kY kZ amp φ r =
      Metric.piLpSet (Fin.cons (chiSet kX kY kZ amp) (fun d : Fin m ↦ omegaDiv (φ d) (r d))) := by
  rfl

@[simp, grind =] theorem mem_prodSetBChi_iff {n m : ℕ} {kX kY kZ amp : Fin n × Fin n → ℝ}
    {φ r : Fin m → Fin n × Fin n → ℝ} {w : HighNAFieldProd n (m + 1)} :
    w ∈ prodSetBChi kX kY kZ amp φ r ↔
      w 0 ∈ chiSet kX kY kZ amp ∧ ∀ d : Fin m, w d.succ ∈ omegaDiv (φ d) (r d) := by
  rw [prodSetBChi_def, Metric.mem_piLpSet_iff, Fin.forall_fin_succ]
  simp

/-- Closedness of $A = [\Omega_0]_m \subset \mathcal{H}^m$. -/
theorem isClosed_prodSetA {n : ℕ} (m : ℕ) (kX kY kZ : Fin n × Fin n → ℝ) :
    IsClosed (prodSetA m kX kY kZ) := by
  rw [prodSetA_def]; exact isClosed_metricDiagSet (isClosed_omegaZero kX kY kZ)

/-- Closedness of $D = [\mathcal{H}]_k \subset \mathcal{H}^k$. -/
theorem isClosed_diagSetD (n k : ℕ) : IsClosed (diagSetD n k) := by
  rw [diagSetD_def]; exact isClosed_metricDiagSet isClosed_univ

/-- Closedness of $B = \prod_{d=1}^m \Omega_d \subset \mathcal{H}^m$. -/
theorem isClosed_prodSetB {n m : ℕ} (φ r : Fin m → Fin n × Fin n → ℝ) :
    IsClosed (prodSetB φ r) := by
  have h_eq : prodSetB φ r =
      ⋂ d : Fin m, (fun w : HighNAFieldProd n m ↦ w d) ⁻¹' omegaDiv (φ d) (r d) := by
    ext w; simp
  rw [h_eq]
  exact isClosed_iInter fun d ↦
    (isClosed_omegaDiv (φ d) (r d)).preimage (PiLp.continuous_apply 2 _ d)

/-- Compactness of $B = \prod_{d=1}^m \Omega_d \subset \mathcal{H}^m$ for `[NeZero n]`. -/
theorem isCompact_prodSetB {n m : ℕ} [NeZero n] (φ r : Fin m → Fin n × Fin n → ℝ) :
    IsCompact (prodSetB φ r) := by
  have h_eq : prodSetB φ r =
      (WithLp.toLp 2 : (Fin m → HighNAField n) → HighNAFieldProd n m) ''
        Set.pi Set.univ (fun d : Fin m ↦ omegaDiv (φ d) (r d)) := by
    ext w; simp only [mem_prodSetB_iff, Set.mem_image, Set.mem_univ_pi]
    exact ⟨fun hw ↦ ⟨fun d ↦ w d, hw, rfl⟩, fun ⟨f, hf, hfw⟩ d ↦ hfw ▸ hf d⟩
  rw [h_eq]
  exact (isCompact_univ_pi fun d ↦ isCompact_omegaDiv (φ d) (r d)).image (PiLp.continuous_toLp 2 _)

/-- Closedness of $B^+ = \Omega_0 \times \Omega_1 \times \dots \times \Omega_m$. -/
theorem isClosed_prodSetBPlus {n m : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (φ r : Fin m → Fin n × Fin n → ℝ) : IsClosed (prodSetBPlus kX kY kZ φ r) := by
  have h_eq : prodSetBPlus kX kY kZ φ r =
      (fun w : HighNAFieldProd n (m + 1) ↦ w 0) ⁻¹' omegaZero kX kY kZ ∩
        ⋂ d : Fin m,
          (fun w : HighNAFieldProd n (m + 1) ↦ w d.succ) ⁻¹' omegaDiv (φ d) (r d) := by
    ext w; simp
  rw [h_eq]
  exact ((isClosed_omegaZero kX kY kZ).preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_iInter fun d ↦
      (isClosed_omegaDiv (φ d) (r d)).preimage (PiLp.continuous_apply 2 _ d.succ))

/-- Compactness of $A_\chi = [\chi]_m \subset \mathcal{H}^m$. -/
theorem isCompact_prodSetAChi {n : ℕ} (m : ℕ) (kX kY kZ amp : Fin n × Fin n → ℝ) :
    IsCompact (prodSetAChi m kX kY kZ amp) := by
  have hcont : Continuous (Metric.diagVec (Fin m) (V := HighNAField n)) := by
    rw [show Metric.diagVec (Fin m) (V := HighNAField n) =
        fun x ↦ WithLp.toLp 2 (fun _ : Fin m ↦ x) from funext (Metric.diagVec_def (Fin m))]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  rw [prodSetAChi_def, Metric.diagSet_def]
  exact (isCompact_chiSet kX kY kZ amp).image hcont

/-- Closedness of $A_\chi = [\chi]_m \subset \mathcal{H}^m$. -/
theorem isClosed_prodSetAChi {n : ℕ} (m : ℕ) (kX kY kZ amp : Fin n × Fin n → ℝ) :
    IsClosed (prodSetAChi m kX kY kZ amp) :=
  (isCompact_prodSetAChi m kX kY kZ amp).isClosed

/-- Closedness of $B_\chi = \chi \times \Omega_1 \times \dots \times \Omega_m$. -/
theorem isClosed_prodSetBChi {n m : ℕ} (kX kY kZ amp : Fin n × Fin n → ℝ)
    (φ r : Fin m → Fin n × Fin n → ℝ) : IsClosed (prodSetBChi kX kY kZ amp φ r) := by
  have h_eq : prodSetBChi kX kY kZ amp φ r =
      (fun w : HighNAFieldProd n (m + 1) ↦ w 0) ⁻¹' chiSet kX kY kZ amp ∩
        ⋂ d : Fin m,
          (fun w : HighNAFieldProd n (m + 1) ↦ w d.succ) ⁻¹' omegaDiv (φ d) (r d) := by
    ext w; simp
  rw [h_eq]
  exact ((isClosed_chiSet kX kY kZ amp).preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_iInter fun d ↦
      (isClosed_omegaDiv (φ d) (r d)).preimage (PiLp.continuous_apply 2 _ d.succ))

/-! ### 3. Consistent-Feasibility Equivalences and Non-Degenerate High-NA Witness -/

/-- Equivalence between the two-set product feasibility model $A \cap B \subset \mathcal{H}^m$ and
the $(m+1)$-set feasibility model $\Omega_0 \cap \bigcap_{d=1}^m \Omega_d \subset \mathcal{H}$. -/
theorem mem_inter_prodSetA_prodSetB_iff {n m : ℕ} [NeZero m]
    {kX kY kZ : Fin n × Fin n → ℝ} {φ r : Fin m → Fin n × Fin n → ℝ} {x : HighNAField n} :
    dupField m x ∈ prodSetA m kX kY kZ ∩ prodSetB φ r ↔
      x ∈ omegaZero kX kY kZ ∩ ⋂ d : Fin m, omegaDiv (φ d) (r d) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  rw [Set.mem_inter_iff, mem_prodSetA_iff, Metric.diagVec_mem_diagSet_iff,
    mem_prodSetB_iff, Set.mem_inter_iff, Set.mem_iInter]
  simp

/-- Equivalence between the Pierra product-space feasibility model
$D \cap B^+ \subset \mathcal{H}^{m+1}$ and $\Omega_0 \cap \bigcap_{d=1}^m \Omega_d$. -/
theorem mem_inter_diagSetD_prodSetBPlus_iff {n m : ℕ}
    {kX kY kZ : Fin n × Fin n → ℝ} {φ r : Fin m → Fin n × Fin n → ℝ} {x : HighNAField n} :
    dupField (m + 1) x ∈ diagSetD n (m + 1) ∩ prodSetBPlus kX kY kZ φ r ↔
      x ∈ omegaZero kX kY kZ ∩ ⋂ d : Fin m, omegaDiv (φ d) (r d) := by
  rw [Set.mem_inter_iff, mem_diagSetD_iff, mem_prodSetBPlus_iff, Set.mem_inter_iff, Set.mem_iInter]
  simp

/-- Equivalence between the known-amplitude product feasibility model
$A_\chi \cap B \subset \mathcal{H}^m$ and $\chi \cap \bigcap_{d=1}^m \Omega_d$. -/
theorem mem_inter_prodSetAChi_prodSetB_iff {n m : ℕ} [NeZero m]
    {kX kY kZ amp : Fin n × Fin n → ℝ} {φ r : Fin m → Fin n × Fin n → ℝ} {x : HighNAField n} :
    dupField m x ∈ prodSetAChi m kX kY kZ amp ∩ prodSetB φ r ↔
      x ∈ chiSet kX kY kZ amp ∩ ⋂ d : Fin m, omegaDiv (φ d) (r d) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  rw [Set.mem_inter_iff, mem_prodSetAChi_iff, Metric.diagVec_mem_diagSet_iff,
    mem_prodSetB_iff, Set.mem_inter_iff, Set.mem_iInter]
  simp

/-- Equivalence between the known-amplitude Pierra feasibility model
$D \cap B_\chi \subset \mathcal{H}^{m+1}$ and $\chi \cap \bigcap_{d=1}^m \Omega_d$. -/
theorem mem_inter_diagSetD_prodSetBChi_iff {n m : ℕ}
    {kX kY kZ amp : Fin n × Fin n → ℝ} {φ r : Fin m → Fin n × Fin n → ℝ} {x : HighNAField n} :
    dupField (m + 1) x ∈ diagSetD n (m + 1) ∩ prodSetBChi kX kY kZ amp φ r ↔
      x ∈ chiSet kX kY kZ amp ∩ ⋂ d : Fin m, omegaDiv (φ d) (r d) := by
  rw [Set.mem_inter_iff, mem_diagSetD_iff, mem_prodSetBChi_iff, Set.mem_inter_iff, Set.mem_iInter]
  simp

/-- Exact consistency of noiseless vectorial PSF measurements: the true polarization-modulated
field $(E_c \cdot \mathcal{A} e^{j\Phi})_{c \in \mathcal{I}}$ belongs to
$\Omega_d(\varphi, I(\mathcal{A}, \Phi, \varphi))$. -/
theorem polModulateField_mem_omegaDiv_vectorialPSF {n : ℕ}
    (kX kY kZ amp Φ φ : Fin n × Fin n → ℝ) :
    polModulateField kX kY kZ (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Φ ξ : ℂ))) ∈
      omegaDiv φ (vectorialPSF kX kY kZ amp Φ φ) := by
  rw [mem_omegaDiv_iff]
  exact fun ξ ↦ (vectorialPSF_eq_sum_norm_sq_propOp kX kY kZ amp Φ φ ξ).symm

/-- Concrete non-degenerate $(n = 2, m = 2)$ high-NA witness with tilted unit wave vector
$(3/5, 0, 4/5)$ (anisotropic polarization weights $E_{\mathrm{XX}} \neq E_{\mathrm{YY}}$), strictly
positive non-constant pupil amplitude, non-constant phase aberration, distinct phase diversities,
and noiseless vectorial PSF intensities witnessing nonemptiness of both $A_\chi \cap B$ and
$A \cap B$ (as well as $D \cap B_\chi$ and $D \cap B^+$). -/
theorem exists_nontrivial_highNA_feasible :
    ∃ (kX kY kZ amp Φ : Fin 2 × Fin 2 → ℝ) (φ r : Fin 2 → Fin 2 × Fin 2 → ℝ),
      (∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) ∧
      (∀ ξ, 1 + kZ ξ ≠ 0) ∧
      polWeight kX kY kZ polXX (0, 0) ≠ polWeight kX kY kZ polYY (0, 0) ∧
      (∀ ξ, 0 < amp ξ) ∧
      amp (0, 0) ≠ amp (0, 1) ∧
      Φ (0, 0) ≠ Φ (0, 1) ∧
      φ 0 ≠ φ 1 ∧
      (∀ d, r d = vectorialPSF kX kY kZ amp Φ (φ d)) ∧
      (prodSetAChi 2 kX kY kZ amp ∩ prodSetB φ r).Nonempty ∧
      (prodSetA 2 kX kY kZ ∩ prodSetB φ r).Nonempty ∧
      (diagSetD 2 3 ∩ prodSetBChi kX kY kZ amp φ r).Nonempty ∧
      (diagSetD 2 3 ∩ prodSetBPlus kX kY kZ φ r).Nonempty := by
  let kX : Fin 2 × Fin 2 → ℝ := fun _ ↦ 3 / 5
  let kY : Fin 2 × Fin 2 → ℝ := fun _ ↦ 0
  let kZ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 4 / 5
  let amp : Fin 2 × Fin 2 → ℝ := fun ξ ↦ if ξ = (0, 0) then 2 else 1
  let Φ : Fin 2 × Fin 2 → ℝ := fun ξ ↦ if ξ = (0, 0) then 0 else Real.pi / 2
  let φ : Fin 2 → Fin 2 × Fin 2 → ℝ :=
    fun d ξ ↦ if d = 0 then 0 else if ξ = (0, 0) then Real.pi / 3 else 0
  let r : Fin 2 → Fin 2 × Fin 2 → ℝ := fun d ↦ vectorialPSF kX kY kZ amp Φ (φ d)
  let x₀ : HighNAField 2 :=
    polModulateField kX kY kZ (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Φ ξ : ℂ)))
  have hx_chi : x₀ ∈ chiSet kX kY kZ amp := mem_chiSet_iff.mpr ⟨Φ, rfl⟩
  have hx_om0 : x₀ ∈ omegaZero kX kY kZ := chiSet_subset_omegaZero kX kY kZ amp hx_chi
  have hx_div : ∀ d : Fin 2, x₀ ∈ omegaDiv (φ d) (r d) := fun d ↦
    polModulateField_mem_omegaDiv_vectorialPSF kX kY kZ amp Φ (φ d)
  refine ⟨kX, kY, kZ, amp, Φ, φ, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ rfl,
    ⟨dupField 2 x₀, mem_inter_prodSetAChi_prodSetB_iff.mpr ⟨hx_chi, Set.mem_iInter.mpr hx_div⟩⟩,
    ⟨dupField 2 x₀, mem_inter_prodSetA_prodSetB_iff.mpr ⟨hx_om0, Set.mem_iInter.mpr hx_div⟩⟩,
    ⟨dupField 3 x₀, mem_inter_diagSetD_prodSetBChi_iff.mpr ⟨hx_chi, Set.mem_iInter.mpr hx_div⟩⟩,
    ⟨dupField 3 x₀, mem_inter_diagSetD_prodSetBPlus_iff.mpr ⟨hx_om0, Set.mem_iInter.mpr hx_div⟩⟩⟩
  · intro _; norm_num [kX, kY, kZ]
  · intro _; norm_num [kZ]
  · norm_num [polWeight_polXX, polWeight_polYY, kX, kY, kZ]
  · intro ξ; by_cases h : ξ = (0, 0) <;> simp [amp, h]
  · simp [amp]
  · intro h
    have hpi : (0 : ℝ) < Real.pi / 2 := by positivity
    simp only [Φ, ↓reduceIte, Prod.mk.injEq, one_ne_zero, and_false] at h; linarith
  · intro h
    have hval := congrFun h (0, 0)
    have hpi : (0 : ℝ) < Real.pi / 3 := by positivity
    simp only [φ, ↓reduceIte, one_ne_zero] at hval; linarith

end Papers.arxiv_2107_10062

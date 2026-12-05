module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Yafaev, "Semiclassical analysis in
   the limit circle case", arXiv:2106.04196, https://arxiv.org/abs/2106.04196. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04196.AsymptoticBoundary
public import Papers.arxiv_2106_04196.ConnectionCoefficients
public import Papers.arxiv_2106_04196.JostSolutions
public import Papers.arxiv_2106_04196.MinimalMaximalOp
public import Papers.arxiv_2106_04196.QuasiResolvent

import PaperLib.Analysis.Fredholm.EssentialSpectrum
import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

/-!
# Semiclassical Analysis in the Limit Circle Case: Resolvents and Spectral Measure

Formalization of Sections 4.3, 4.4, and 4.5 of D. R. Yafaev, *Semiclassical analysis in the limit
circle case* (`arXiv:2106.04196`), covering:
- Theorem `ABX1` (`\label{ABX1}`, `\label{eq:ABY1}`, `\label{eq:gam}`): explicit Krein-type formula
  for the resolvent $R_\omega(z) = (H_\omega - zI)^{-1}$ on $\mathbb{C} \setminus \mathbb{R}$.
- Corollary `abx` (`\label{abx}`, `\label{eq:ABY3}`): Hilbert–Schmidt membership of $R_\omega(z)$
  for $\mathrm{Im}\, z \ne 0$, discreteness of $\sigma(H_\omega)$, and the secular equation
  $\sigma_+(z) - \omega\sigma_-(z) = 0$.
- Theorem `RESc` (`\label{RESc}`, `\label{eq:E1}`): Nevanlinna-type Cauchy–Stieltjes representation
  for the spectral measure $dE_\omega(\lambda)$ (repaired with $\langle h, \varphi_{\bar{z}}\rangle
  \langle \varphi_z, h\rangle$, together with a compiling genuine-carrier counterexample
  `counterexample_theorem_RESc_compiled_eq_E1` to the compiled $|\langle \varphi_z, h\rangle|^2$
  expression) and eigenfunction uniqueness $u = c \varphi_\lambda$.
- Section 4.5 (`\label{eq:EX}`, `\label{eq:EX1}`): exact link between the von Neumann extensions
  $H^{(t)}$ ($t \in \mathbb{R} \cup \{\infty\}$) and the asymptotic extensions $H_\omega$
  ($\omega \in \mathbb{T}$).

## Main declarations

* `Papers.«arxiv-2106.04196».connGamma`: the Weyl–Titchmarsh-type coefficient $\gamma_\omega(z)$.
* `Papers.«arxiv-2106.04196».extResolventOp`: the resolvent operator
  $R_\omega(z) = (H_\omega - zI)^{-1}$.
* `Papers.«arxiv-2106.04196».isResolventAt_neg_extResolventOp`,
  `Papers.«arxiv-2106.04196».resolvent_extOp_eq`: **Theorem `ABX1`**.
* `Papers.«arxiv-2106.04196».hilbertSchmidtEnergy_resolvent_extOp_ne_top`,
  `Papers.«arxiv-2106.04196».spectrum_extOp_eq_discreteSpectrum`,
  `Papers.«arxiv-2106.04196».mem_spectrum_extOp_iff_connSigma_eq_zero`: **Corollary `abx`** and
  `\label{eq:ABY3}`.
* `Papers.«arxiv-2106.04196».integral_resolvent_diag_realSpectralPVM_extOp`: **Theorem `RESc`**
  (repaired).
* `Papers.«arxiv-2106.04196».counterexample_theorem_RESc_compiled_eq_E1`: genuine-carrier
  counterexample to the compiled `\label{eq:E1}` formula.
* `Papers.«arxiv-2106.04196».eigenfunction_extOp_eq_smul_regPhi`: eigenfunction uniqueness.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace LinearPMap Topology ENNReal

namespace Papers.arxiv_2106_04196

/-! ### 4.3 Resolvent of $H_\omega$ and Discreteness of the Spectrum -/

/-- The boundary-condition coefficient (`\label{eq:gam}`):
$$\gamma_\omega(z) = -\frac{\tau_+(z) - \omega \tau_-(z)}{\sigma_+(z) - \omega \sigma_-(z)}.$$ -/
@[expose] def connGamma (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam)
    (x₀ : ℝ) (ω z : ℂ) : ℂ :=
  -((connTauPlus p q α x₀ z - ω * connTauMinus p q α x₀ z) /
    (connSigmaPlus p q α x₀ z - ω * connSigmaMinus p q α x₀ z))

theorem connGamma_def (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam)
    (x₀ : ℝ) (ω z : ℂ) :
    connGamma p q α x₀ ω z =
      -((connTauPlus p q α x₀ z - ω * connTauMinus p q α x₀ z) /
        (connSigmaPlus p q α x₀ z - ω * connSigmaMinus p q α x₀ z)) :=
  rfl

/-- The explicit resolvent operator (`\label{eq:ABY1}`) $R_\omega(z) = (H_\omega - zI)^{-1}$ on
$L^2(\mathbb{R}_+)$:
$$R_\omega(z) h = \gamma_\omega(z) \langle \varphi_{\bar{z}}, h \rangle_{\mathbb{C}} \varphi_z
  + \mathcal{R}(z) h.$$
Note that in `TauCeti`'s sign convention `(z • I - H_\omega)⁻¹`, `R_\omega(z)` equals
`-(extOp hcoeff α hl2 x₀ ω).resolvent z`. -/
@[expose] def extResolventOp {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (ω z : ℂ) :
    L2HalfLine →L[ℂ] L2HalfLine :=
  (innerSL ℂ (regPhiL2 hcoeff α hl2 (starRingEnd ℂ z))).smulRight
      (connGamma p q α x₀ ω z • regPhiL2 hcoeff α hl2 z) +
    quasiResolvent hcoeff α hl2 z

theorem extResolventOp_apply {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (ω z : ℂ) (h : L2HalfLine) :
    extResolventOp hcoeff α hl2 x₀ ω z h =
      (connGamma p q α x₀ ω z * ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ) •
        regPhiL2 hcoeff α hl2 z + quasiResolvent hcoeff α hl2 z h := by
  simp only [extResolventOp, add_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul, mul_comm]

private lemma regPhiL2_isMaxPair {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    IsMaxPair p q α (regPhiL2 hcoeff α hl2 z) (z • regPhiL2 hcoeff α hl2 z) := by
  refine ⟨SturmLiouville.regPhi p q α z, SturmLiouville.regPhiDeriv p q α z,
    fun y ↦ -((q y : ℂ) + z) * SturmLiouville.regPhi p q α z y,
    coeFn_regPhiL2_ae hcoeff α hl2 z,
    fun x hx ↦ (SturmLiouville.isSol_regPhi hcoeff α z x hx).1,
    (SturmLiouville.isSol_regPhi hcoeff α z).continuousOn_u'
      hcoeff.continuousOn_p hcoeff.hp_pos,
    SturmLiouville.satisfiesBCZero_regPhi hcoeff α z,
    fun b hb ↦ ?_, ?_⟩
  · have hcont : ContinuousOn
        (fun y ↦ -((q y : ℂ) + z) * SturmLiouville.regPhi p q α z y) (Set.Icc 0 b) :=
      (((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).add
        continuousOn_const).neg.mul
        (SturmLiouville.isSol_regPhi hcoeff α z).continuousOn_u).mono Icc_subset_Ici_self
    refine ⟨hcont.integrableOn_Icc, fun t ht ↦ ?_⟩
    have hcont1 : ContinuousOn
        (fun s ↦ (p s : ℂ) * SturmLiouville.regPhiDeriv p q α z s) (Set.Icc 0 t) :=
      ((Complex.continuous_ofReal.comp_continuousOn hcoeff.continuousOn_p).mul
        ((SturmLiouville.isSol_regPhi hcoeff α z).continuousOn_u'
          hcoeff.continuousOn_p hcoeff.hp_pos)).mono Icc_subset_Ici_self
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont1
      (fun s hs ↦ ((SturmLiouville.isSol_regPhi hcoeff α z s
        (Ioo_subset_Icc_self hs).1).2).mono (Set.Ioi_subset_Ici hs.1.le))
      ((hcont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)).symm
  · filter_upwards [Lp.coeFn_smul z (regPhiL2 hcoeff α hl2 z),
      coeFn_regPhiL2_ae hcoeff α hl2 z] with x hsmul hφx
    rw [hsmul, Pi.smul_apply, hφx, smul_eq_mul]; ring

/-- The regular solution $\varphi_z$ belongs to $\mathcal{D}(H_{\max})$ for every
$z \in \mathbb{C}$. -/
theorem regPhiL2_mem_maxOp_domain {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    regPhiL2 hcoeff α hl2 z ∈ (maxOp p q α).domain := by
  obtain ⟨y, hy1, _⟩ := (maxOp p q α).mem_graph_iff.mp
    ((mem_maxOp_graph_iff p q α _ _).mpr (regPhiL2_isMaxPair hcoeff α hl2 z))
  dsimp only at hy1; rw [← hy1]; exact y.property

private lemma maxOp_regPhiL2 {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    (maxOp p q α) ⟨regPhiL2 hcoeff α hl2 z, regPhiL2_mem_maxOp_domain hcoeff α hl2 z⟩ =
      z • regPhiL2 hcoeff α hl2 z := by
  obtain ⟨y, hy1, hy2⟩ := (maxOp p q α).mem_graph_iff.mp
    ((mem_maxOp_graph_iff p q α _ _).mpr (regPhiL2_isMaxPair hcoeff α hl2 z))
  have hy_eq : y = ⟨regPhiL2 hcoeff α hl2 z, regPhiL2_mem_maxOp_domain hcoeff α hl2 z⟩ :=
    Subtype.ext hy1
  dsimp only at hy2; rw [← hy_eq, hy2]

/-- Deficiency index $d = \dim \ker(H_{\max} - z I) = 1$ (`main.tex:666–673`): under
`HasL2RegularPair`, $\ker(H_{\max} - z I)$ is spanned by $\varphi_z$ and has complex dimension
$1$ for every $z \in \mathbb{C}$ (in particular $d_+ = d_- = 1$). -/
theorem finrank_ker_maxOp_sub_smul_eq_one {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    Module.finrank ℂ
      (LinearMap.ker ((maxOp p q α).toFun - z • ((maxOp p q α).domain.subtype))) = 1 := by
  let φ : (maxOp p q α).domain :=
    ⟨regPhiL2 hcoeff α hl2 z, regPhiL2_mem_maxOp_domain hcoeff α hl2 z⟩
  have hker : LinearMap.ker ((maxOp p q α).toFun - z • ((maxOp p q α).domain.subtype)) =
      Submodule.span ℂ {φ} := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
      Submodule.mem_span_singleton]
    refine ⟨fun hu ↦ ?_, ?_⟩
    · have hdecomp := eq_smul_regPhi_add_quasiResolvent_of_maxOp_sub_smul hcoeff α hl2 z
        u.property hu
      rw [map_zero, add_zero] at hdecomp
      exact ⟨quasiResolventCoord hcoeff α hl2 z u 0, Subtype.ext (by
        rw [Submodule.coe_smul]; exact hdecomp.symm)⟩
    · rintro ⟨c, rfl⟩
      rw [LinearMap.map_smul, Submodule.coe_smul]
      change c • (maxOp p q α) φ - z • (c • (φ : L2HalfLine)) = 0
      rw [maxOp_regPhiL2, smul_smul, smul_smul, mul_comm c z, sub_self]
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hval0 : regPhiL2 hcoeff α hl2 z = 0 := congrArg Subtype.val h0
    have hae : SturmLiouville.regPhi p q α z =ᵐ[halfLineMeasure] (0 : ℝ → ℂ) :=
      (coeFn_regPhiL2_ae hcoeff α hl2 z).symm.trans
        (by rw [hval0]; exact Lp.coeFn_zero ℂ 2 halfLineMeasure)
    have heq0 : Set.EqOn (SturmLiouville.regPhi p q α z) 0 (Set.Ici (0 : ℝ)) :=
      eqOn_Ici_zero_of_ae_eq_halfLine
        (SturmLiouville.isSol_regPhi hcoeff α z).continuousOn_u continuousOn_const hae
    have hv0 : SturmLiouville.regPhi p q α z 0 = 0 := heq0 self_mem_Ici
    have hd0 : SturmLiouville.regPhiDeriv p q α z 0 = 0 := by
      have hd1 := (SturmLiouville.isSol_regPhi hcoeff α z 0 self_mem_Ici).1.derivWithin
        (uniqueDiffOn_Ici 0 0 self_mem_Ici)
      rw [← hd1, derivWithin_congr heq0 hv0, derivWithin_zero, Pi.zero_apply]
    have hW := SturmLiouville.wronskian_regPhi_regTheta hcoeff α z le_rfl
    rw [SturmLiouville.wronskian_apply, hv0, hd0] at hW
    simp at hW
  rw [hker]
  exact finrank_span_singleton hφ_ne

private lemma extResolventOp_mem_and_apply {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ω z : ℂ}
    (hden : connSigmaPlus p q α x₀ z - ω * connSigmaMinus p q α x₀ z ≠ 0) (h : L2HalfLine) :
    ∃ hmem : (-extResolventOp hcoeff α hl2 x₀ ω z) h ∈ (extOp hcoeff α hl2 x₀ ω).domain,
      z • (-extResolventOp hcoeff α hl2 x₀ ω z) h -
        (extOp hcoeff α hl2 x₀ ω) ⟨(-extResolventOp hcoeff α hl2 x₀ ω z) h, hmem⟩ = h := by
  let Γ := connGamma p q α x₀ ω z * ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ
  have hφ_dom := regPhiL2_mem_maxOp_domain hcoeff α hl2 z
  have hq_dom := quasiResolvent_mem_maxOp_domain hcoeff α hl2 z h
  let u_max : (maxOp p q α).domain :=
    Γ • ⟨regPhiL2 hcoeff α hl2 z, hφ_dom⟩ + ⟨quasiResolvent hcoeff α hl2 z h, hq_dom⟩
  have hu_coe : (u_max : L2HalfLine) = extResolventOp hcoeff α hl2 x₀ ω z h := by
    dsimp only [u_max, Γ]
    rw [Submodule.coe_add, Submodule.coe_smul, extResolventOp_apply]
  have hu_apply : (maxOp p q α) u_max - z • (u_max : L2HalfLine) = h := by
    have h1 : (maxOp p q α) u_max =
        Γ • (z • regPhiL2 hcoeff α hl2 z) + (maxOp p q α) ⟨_, hq_dom⟩ := by
      dsimp only [u_max]
      rw [LinearPMap.map_add, LinearPMap.map_smul, maxOp_regPhiL2]
    have h2 := maxOp_sub_smul_quasiResolvent hcoeff α hl2 z h
    have h3 : Γ • (z • regPhiL2 hcoeff α hl2 z) - z • (Γ • regPhiL2 hcoeff α hl2 z) = 0 := by
      rw [smul_smul, smul_smul, mul_comm Γ z, sub_self]
    rw [h1, Submodule.coe_add, Submodule.coe_smul]
    calc Γ • (z • regPhiL2 hcoeff α hl2 z) + (maxOp p q α) ⟨_, hq_dom⟩ -
            z • (Γ • regPhiL2 hcoeff α hl2 z + (quasiResolvent hcoeff α hl2 z) h)
        = (Γ • (z • regPhiL2 hcoeff α hl2 z) - z • (Γ • regPhiL2 hcoeff α hl2 z)) +
            ((maxOp p q α) ⟨_, hq_dom⟩ - z • (quasiResolvent hcoeff α hl2 z) h) := by module
      _ = h := by rw [h3, zero_add, h2]
  have hΓ_eq : quasiResolventCoord hcoeff α hl2 z u_max h = Γ := by
    have hu_eq : (u_max : L2HalfLine) =
        Γ • regPhiL2 hcoeff α hl2 z + quasiResolvent hcoeff α hl2 z h :=
      hu_coe.trans (extResolventOp_apply hcoeff α hl2 x₀ ω z h)
    exact (quasiResolventCoord_unique hcoeff α hl2 z hu_eq).symm
  obtain ⟨hsP, hsM⟩ := asympCoeff_eq_of_any_z hcoeff htail hflux α hl2 z u_max
  rw [hu_apply, hΓ_eq] at hsP hsM
  have hbc : asympCoeffPlus hcoeff α hl2 x₀ u_max = ω * asympCoeffMinus hcoeff α hl2 x₀ u_max := by
    rw [hsP, hsM]
    dsimp only [Γ, connGamma]
    field_simp [hden]; ring
  have hu_in_ext : (u_max : L2HalfLine) ∈ (extOp hcoeff α hl2 x₀ ω).domain :=
    (mem_extOp_domain_iff hcoeff α hl2 x₀ ω u_max).mpr ⟨u_max.property, hbc⟩
  rw [hu_coe] at hu_in_ext
  have hmem : (-extResolventOp hcoeff α hl2 x₀ ω z) h ∈ (extOp hcoeff α hl2 x₀ ω).domain := by
    rw [neg_apply]; exact Submodule.neg_mem _ hu_in_ext
  refine ⟨hmem, ?_⟩
  have hle := extOp_le_maxOp hcoeff α hl2 x₀ ω
  have hneg_eq : (extOp hcoeff α hl2 x₀ ω)
      ⟨(-extResolventOp hcoeff α hl2 x₀ ω z) h, hmem⟩ = -(maxOp p q α) u_max :=
    (@hle.2 ⟨(-extResolventOp hcoeff α hl2 x₀ ω z) h, hmem⟩ (-u_max) (by simp [hu_coe])).trans
      (LinearPMap.map_neg _ _)
  rw [hneg_eq, neg_apply, ← hu_coe, smul_neg, sub_neg_eq_add, ← hu_apply]
  abel

/-- Whenever $\sigma_+(z) - \omega \sigma_-(z) \ne 0$, `-extResolventOp hcoeff α hl2 x₀ ω z` is
the resolvent of $H_\omega$ at $z$ in the sense of `LinearPMap.IsResolventAt`. -/
theorem isResolventAt_neg_extResolventOp_of_ne_zero {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ω z : ℂ}
    (hden : connSigmaPlus p q α x₀ z - ω * connSigmaMinus p q α x₀ z ≠ 0) :
    LinearPMap.IsResolventAt (extOp hcoeff α hl2 x₀ ω) z
      (-extResolventOp hcoeff α hl2 x₀ ω z) where
  mem_domain h := (extResolventOp_mem_and_apply hcoeff htail hflux α hl2 hden h).1
  smul_sub_apply h := (extResolventOp_mem_and_apply hcoeff htail hflux α hl2 hden h).2
  apply_smul_sub x := by
    have hle := extOp_le_maxOp hcoeff α hl2 x₀ ω
    let x' : (maxOp p q α).domain := ⟨x.1, hle.1 x.property⟩
    have hx_eq : (extOp hcoeff α hl2 x₀ ω) x = (maxOp p q α) x' := @hle.2 x x' rfl
    obtain ⟨_, hbc⟩ := (mem_extOp_domain_iff hcoeff α hl2 x₀ ω x.1).mp x.property
    let y : L2HalfLine := z • (x : L2HalfLine) - (extOp hcoeff α hl2 x₀ ω) x
    have hsub : (maxOp p q α) x' - z • (x' : L2HalfLine) = -y := by
      dsimp only [y, x']; rw [hx_eq]; module
    let Γ := quasiResolventCoord hcoeff α hl2 z x' (-y)
    have hx_decomp : (x : L2HalfLine) =
        Γ • regPhiL2 hcoeff α hl2 z + quasiResolvent hcoeff α hl2 z (-y) :=
      eq_smul_regPhi_add_quasiResolvent_of_maxOp_sub_smul hcoeff α hl2 z x'.property hsub
    obtain ⟨hsP, hsM⟩ := asympCoeff_eq_of_any_z hcoeff htail hflux α hl2 z x'
    rw [hsub] at hsP hsM
    have hbc' : asympCoeffPlus hcoeff α hl2 x₀ x' = ω * asympCoeffMinus hcoeff α hl2 x₀ x' := hbc
    rw [hsP, hsM] at hbc'
    have hΓ_solve :
        Γ = connGamma p q α x₀ ω z * ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), -y⟫_ℂ := by
      dsimp only [connGamma]
      apply mul_left_cancel₀ hden
      have hlin : (connSigmaPlus p q α x₀ z - ω * connSigmaMinus p q α x₀ z) * Γ =
          -(connTauPlus p q α x₀ z - ω * connTauMinus p q α x₀ z) *
            ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), -y⟫_ℂ := by
        linear_combination hbc'
      rw [hlin]
      field_simp [hden]
    rw [neg_apply, ← map_neg, extResolventOp_apply, ← hΓ_solve, ← hx_decomp]

/-- **Theorem `ABX1` (`\label{ABX1}`, `\label{eq:ABY1}`, `\label{eq:gam}`)**: for every
$\omega \in \mathbb{T}$ ($|\omega| = 1$) and every $z \in \mathbb{C}$ with $\mathrm{Im}\, z \ne 0$,
`-(extResolventOp hcoeff α hl2 x₀ ω z)` is the resolvent of $H_\omega$ at $z$. -/
theorem isResolventAt_neg_extResolventOp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ω z : ℂ} (hω : ‖ω‖ = 1) (hz : z.im ≠ 0) :
    LinearPMap.IsResolventAt (extOp hcoeff α hl2 x₀ ω) z
      (-extResolventOp hcoeff α hl2 x₀ ω z) :=
  isResolventAt_neg_extResolventOp_of_ne_zero hcoeff htail hflux α hl2
    (connSigmaPlus_sub_mul_connSigmaMinus_ne_zero hcoeff htail hflux α hz hω)

/-- **Theorem `ABX1` (resolvent identity, `\label{ABX1}`, `\label{eq:ABY1}`)**: for all
$\omega \in \mathbb{T}$ and $\mathrm{Im}\, z \ne 0$, $z \in \rho(H_\omega)$ and
`(extOp hcoeff α hl2 x₀ ω).resolvent z = -extResolventOp hcoeff α hl2 x₀ ω z`, i.e.,
$$(H_\omega - zI)^{-1} h = \gamma_\omega(z)\langle \varphi_{\bar{z}}, h \rangle_{\mathbb{C}}
  \varphi_z + \mathcal{R}(z) h.$$ -/
theorem resolvent_extOp_eq {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ω z : ℂ} (hω : ‖ω‖ = 1) (hz : z.im ≠ 0) :
    z ∈ (extOp hcoeff α hl2 x₀ ω).resolventSet ∧
      (extOp hcoeff α hl2 x₀ ω).resolvent z = -extResolventOp hcoeff α hl2 x₀ ω z := by
  have hres := isResolventAt_neg_extResolventOp hcoeff htail hflux α hl2 hω hz
  exact ⟨hres.mem_resolventSet, LinearPMap.resolvent_eq_of_isResolventAt hres⟩

/-- Pointwise evaluation of **Theorem `ABX1` (`\label{eq:ABY1}`)**:
$$-((H_\omega).\mathrm{resolvent}\; z\; h)
  = \gamma_\omega(z)\langle \varphi_{\bar{z}}, h \rangle_{\mathbb{C}} \varphi_z
    + \mathcal{R}(z) h.$$ -/
theorem neg_resolvent_extOp_apply {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ω z : ℂ} (hω : ‖ω‖ = 1) (hz : z.im ≠ 0)
    (h : L2HalfLine) :
    -((extOp hcoeff α hl2 x₀ ω).resolvent z h) =
      (connGamma p q α x₀ ω z * ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ) •
        regPhiL2 hcoeff α hl2 z + quasiResolvent hcoeff α hl2 z h := by
  rw [(resolvent_extOp_eq hcoeff htail hflux α hl2 hω hz).2, neg_apply,
    neg_neg, extResolventOp_apply]

private lemma hilbertSchmidtEnergy_rankOne_ne_top {ι : Type*}
    (b : HilbertBasis ι ℂ L2HalfLine) (ψ φ : L2HalfLine) :
    ((innerSL ℂ ψ).smulRight φ).hilbertSchmidtEnergy b ≠ ⊤ := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hterm : ∀ i : ι, ‖((innerSL ℂ ψ).smulRight φ) (b i)‖ₑ ^ 2 =
      ‖⟪b i, ψ⟫_ℂ‖ₑ ^ 2 * ‖φ‖ₑ ^ 2 := fun i ↦ by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, eNorm_smul,
      ← ofReal_norm, norm_inner_symm, ofReal_norm, mul_pow]
  simp_rw [hterm, ENNReal.tsum_mul_right, b.tsum_enorm_sq_inner ψ]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (ENNReal.pow_ne_top eNorm_ne_top)

/-- **Corollary `abx` (`\label{abx}`, Hilbert–Schmidt property)**: for every $\omega \in \mathbb{T}$
and $z \in \mathbb{C}$, $R_\omega(z)$ belongs to the Hilbert–Schmidt class. -/
theorem hilbertSchmidtEnergy_extResolventOp_ne_top {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (ω z : ℂ) {ι : Type*}
    (b : HilbertBasis ι ℂ L2HalfLine) :
    (extResolventOp hcoeff α hl2 x₀ ω z).hilbertSchmidtEnergy b ≠ ⊤ := by
  have h1 := hilbertSchmidtEnergy_rankOne_ne_top b
    (regPhiL2 hcoeff α hl2 (starRingEnd ℂ z)) (connGamma p q α x₀ ω z • regPhiL2 hcoeff α hl2 z)
  have h2 := hilbertSchmidtEnergy_quasiResolvent_ne_top hcoeff α hl2 z b
  have hle := ContinuousLinearMap.rpow_hilbertSchmidtEnergy_add_le
    ((innerSL ℂ (regPhiL2 hcoeff α hl2 (starRingEnd ℂ z))).smulRight
      (connGamma p q α x₀ ω z • regPhiL2 hcoeff α hl2 z))
    (quasiResolvent hcoeff α hl2 z) b
  intro htop
  change ((innerSL ℂ (regPhiL2 hcoeff α hl2 (starRingEnd ℂ z))).smulRight
      (connGamma p q α x₀ ω z • regPhiL2 hcoeff α hl2 z) +
    quasiResolvent hcoeff α hl2 z).hilbertSchmidtEnergy b = ⊤ at htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hle
  have hsum_lt : ((innerSL ℂ (regPhiL2 hcoeff α hl2 (starRingEnd ℂ z))).smulRight
      (connGamma p q α x₀ ω z • regPhiL2 hcoeff α hl2 z)).hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) +
      (quasiResolvent hcoeff α hl2 z).hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num) h1,
       ENNReal.rpow_lt_top_of_nonneg (by norm_num) h2⟩
  exact not_lt_of_ge hle hsum_lt

/-- **Corollary `abx` (`\label{abx}`, Hilbert–Schmidt resolvent)**: for every
$\omega \in \mathbb{T}$ and $\mathrm{Im}\, z \ne 0$, `(extOp hcoeff α hl2 x₀ ω).resolvent z` has
finite Hilbert–Schmidt energy in any orthonormal basis. -/
theorem hilbertSchmidtEnergy_resolvent_extOp_ne_top {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ω z : ℂ} (hω : ‖ω‖ = 1) (hz : z.im ≠ 0)
    {ι : Type*} (b : HilbertBasis ι ℂ L2HalfLine) :
    ((extOp hcoeff α hl2 x₀ ω).resolvent z).hilbertSchmidtEnergy b ≠ ⊤ := by
  rw [(resolvent_extOp_eq hcoeff htail hflux α hl2 hω hz).2,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  simp_rw [neg_apply, eNorm_neg]
  rw [← ContinuousLinearMap.hilbertSchmidtEnergy_def]
  exact hilbertSchmidtEnergy_extResolventOp_ne_top hcoeff α hl2 x₀ ω z b

private lemma isCompactOperator_rankOne (ψ φ : L2HalfLine) :
    IsCompactOperator ((innerSL ℂ ψ).smulRight φ) := by
  let V : Submodule ℂ L2HalfLine := Submodule.span ℂ {φ}
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton φ)
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  let f : L2HalfLine →L[ℂ] V :=
    ((innerSL ℂ ψ).smulRight φ).codRestrict V fun x ↦
      Submodule.mem_span_singleton.mpr ⟨⟪ψ, x⟫_ℂ, rfl⟩
  have heq : (((innerSL ℂ ψ).smulRight φ) : L2HalfLine → L2HalfLine) =
      (Subtype.val : V → L2HalfLine) ∘ f := rfl
  rw [heq]
  have hbdd : Bornology.IsBounded (f '' Metric.closedBall (0 : L2HalfLine) 1) :=
    f.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  have hcomp_v : IsCompact (closure (f '' Metric.closedBall (0 : L2HalfLine) 1)) :=
    hbdd.isCompact_closure
  refine ⟨Subtype.val '' closure (f '' Metric.closedBall (0 : L2HalfLine) 1),
    hcomp_v.image continuous_subtype_val,
    Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 zero_lt_one) fun x hx ↦ ?_⟩
  exact ⟨f x, subset_closure ⟨x, hx, rfl⟩, rfl⟩

/-- **Corollary `abx` (`\label{abx}`, compact resolvent)**: for every $\omega \in \mathbb{T}$ and
$\mathrm{Im}\, z \ne 0$, `(extOp hcoeff α hl2 x₀ ω).resolvent z` is a compact operator on
$L^2(\mathbb{R}_+)$. -/
theorem isCompactOperator_resolvent_extOp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ω z : ℂ} (hω : ‖ω‖ = 1) (hz : z.im ≠ 0) :
    IsCompactOperator ((extOp hcoeff α hl2 x₀ ω).resolvent z) := by
  rw [(resolvent_extOp_eq hcoeff htail hflux α hl2 hω hz).2, extResolventOp]
  exact ((isCompactOperator_rankOne _ _).add
    (isCompactOperator_quasiResolvent hcoeff α hl2 z)).neg

/-- Every self-adjoint extension $H_\omega$ ($\omega \in \mathbb{T}$) has compact resolvent. -/
theorem hasCompactResolvent_extOp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ω : ℂ} (hω : ‖ω‖ = 1) :
    (extOp hcoeff α hl2 x₀ ω).HasCompactResolvent :=
  LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    (resolvent_extOp_eq hcoeff htail hflux α hl2 hω (z := Complex.I) (by simp)).1
    (isCompactOperator_resolvent_extOp hcoeff htail hflux α hl2 hω (z := Complex.I) (by simp))

/-- **Corollary `abx` (`\label{abx}`, empty essential spectrum)**: the non-discrete (essential)
spectrum of every self-adjoint extension $H_\omega$ ($\omega \in \mathbb{T}$) is empty. -/
theorem nonDiscreteSpectrum_extOp_eq_empty {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ω : ℂ} (hω : ‖ω‖ = 1) :
    (extOp hcoeff α hl2 x₀ ω).nonDiscreteSpectrum = ∅ := by
  have hSA := isSelfAdjoint_extOp hcoeff htail hflux α hl2 hω
  have hi_mem := (resolvent_extOp_eq hcoeff htail hflux α hl2 hω (z := Complex.I) (by simp)).1
  have hcomp := isCompactOperator_resolvent_extOp hcoeff htail hflux α hl2 hω (z := Complex.I)
    (by simp)
  ext μ
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [hSA.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_resolvent hi_mem]
  rintro ⟨hμi, hess⟩
  have hess0 : ((Complex.I - μ)⁻¹ : ℂ) ∈
      ContinuousLinearMap.essentialSpectrum ℂ (0 : L2HalfLine →L[ℂ] L2HalfLine) := by
    have hshift := ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator
      (0 : L2HalfLine →L[ℂ] L2HalfLine) hcomp
    rw [zero_add] at hshift
    rwa [hshift] at hess
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, zero_sub] at hess0
  apply hess0
  have hinv_ne : ((Complex.I - μ)⁻¹ : ℂ) ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hμi.symm)
  have hunit : IsUnit (-(((Complex.I - μ)⁻¹ : ℂ) • (1 : L2HalfLine →L[ℂ] L2HalfLine))) := by
    rw [← neg_smul, ← Algebra.algebraMap_eq_smul_one]
    exact (IsUnit.mk0 _ hinv_ne).neg.map (algebraMap ℂ (L2HalfLine →L[ℂ] L2HalfLine))
  exact hunit.isWeyl.isFredholm

/-- **Corollary `abx` (`\label{abx}`, discrete spectrum)**: for every $\omega \in \mathbb{T}$,
the spectrum of $H_\omega$ coincides with its discrete spectrum:
$$\sigma(H_\omega) = \sigma_{\mathrm{disc}}(H_\omega).$$ -/
theorem spectrum_extOp_eq_discreteSpectrum {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ω : ℂ} (hω : ‖ω‖ = 1) :
    (extOp hcoeff α hl2 x₀ ω).spectrum = (extOp hcoeff α hl2 x₀ ω).discreteSpectrum := by
  rw [← (extOp hcoeff α hl2 x₀ ω).discreteSpectrum_union_nonDiscreteSpectrum,
    nonDiscreteSpectrum_extOp_eq_empty hcoeff htail hflux α hl2 hω, Set.union_empty]

/-- Asymptotic coefficients of the regular solution $\varphi_z$:
$s_+(\varphi_z) = \sigma_+(z)$ and $s_-(\varphi_z) = \sigma_-(z)$. -/
theorem asympCoeff_regPhiL2 {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    asympCoeffPlus hcoeff α hl2 x₀
        ⟨regPhiL2 hcoeff α hl2 z, regPhiL2_mem_maxOp_domain hcoeff α hl2 z⟩ =
      connSigmaPlus p q α x₀ z ∧
    asympCoeffMinus hcoeff α hl2 x₀
        ⟨regPhiL2 hcoeff α hl2 z, regPhiL2_mem_maxOp_domain hcoeff α hl2 z⟩ =
      connSigmaMinus p q α x₀ z := by
  let φ_dom : (maxOp p q α).domain :=
    ⟨regPhiL2 hcoeff α hl2 z, regPhiL2_mem_maxOp_domain hcoeff α hl2 z⟩
  obtain ⟨hsP, hsM⟩ := asympCoeff_eq_of_any_z hcoeff htail hflux α hl2 z φ_dom
  have h0 : (maxOp p q α) φ_dom - z • (φ_dom : L2HalfLine) = 0 := by
    rw [maxOp_regPhiL2, sub_self]
  have hΓ1 : quasiResolventCoord hcoeff α hl2 z φ_dom 0 = 1 := by
    refine (quasiResolventCoord_unique hcoeff α hl2 z ?_).symm
    rw [map_zero, add_zero, one_smul]
  rw [h0, hΓ1, inner_zero_right, zero_mul, add_zero, one_mul] at hsP hsM
  exact ⟨hsP, hsM⟩

/-- **Secular equation (`\label{eq:ABY3}`)**: for every $\omega \in \mathbb{T}$ and
$z \in \mathbb{C}$,
$$z \in \sigma(H_\omega) \iff \sigma_+(z) - \omega \sigma_-(z) = 0.$$ -/
theorem mem_spectrum_extOp_iff_connSigma_eq_zero {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (ω z : ℂ) :
    z ∈ (extOp hcoeff α hl2 x₀ ω).spectrum ↔
      connSigmaPlus p q α x₀ z - ω * connSigmaMinus p q α x₀ z = 0 := by
  rw [LinearPMap.mem_spectrum_iff]
  refine ⟨fun hnot_res ↦ ?_, fun hzero hres ↦ ?_⟩
  · by_contra hne
    exact hnot_res
      (isResolventAt_neg_extResolventOp_of_ne_zero hcoeff htail hflux α hl2 hne).mem_resolventSet
  · have hφ_max := regPhiL2_mem_maxOp_domain hcoeff α hl2 z
    obtain ⟨hsP_φ, hsM_φ⟩ := asympCoeff_regPhiL2 hcoeff htail hflux α hl2 z
    have hφ_ext : regPhiL2 hcoeff α hl2 z ∈ (extOp hcoeff α hl2 x₀ ω).domain := by
      rw [mem_extOp_domain_iff]
      refine ⟨hφ_max, ?_⟩
      rw [hsP_φ, hsM_φ]
      exact sub_eq_zero.mp hzero
    have hle := extOp_le_maxOp hcoeff α hl2 x₀ ω
    have heig : (extOp hcoeff α hl2 x₀ ω) ⟨regPhiL2 hcoeff α hl2 z, hφ_ext⟩ =
        z • regPhiL2 hcoeff α hl2 z :=
      (@hle.2 ⟨regPhiL2 hcoeff α hl2 z, hφ_ext⟩ ⟨regPhiL2 hcoeff α hl2 z, hφ_max⟩ rfl).trans
        (maxOp_regPhiL2 hcoeff α hl2 z)
    have hφ0 := LinearPMap.eq_zero_of_apply_eq_smul hres ⟨regPhiL2 hcoeff α hl2 z, hφ_ext⟩ heig
    have hval0 : regPhiL2 hcoeff α hl2 z = 0 := congrArg Subtype.val hφ0
    have hsq : ‖regPhiL2 hcoeff α hl2 z‖ ^ 2 = 0 := by rw [hval0, norm_zero, sq, zero_mul]
    rw [norm_sq_L2HalfLine_eq_integral] at hsq
    have hcongr : (∫ x in Set.Ioi (0 : ℝ), ‖(regPhiL2 hcoeff α hl2 z : ℝ → ℂ) x‖ ^ 2) =
        ∫ x in Set.Ioi (0 : ℝ), ‖SturmLiouville.regPhi p q α z x‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
        (coeFn_regPhiL2_ae hcoeff α hl2 z)] with x hx hx0
      rw [hx hx0]
    rw [hcongr] at hsq
    exact (integral_norm_sq_regPhi_pos hcoeff htail hflux α z).ne' hsq

/-- Every root $z$ of $\sigma_+(z) - \omega \sigma_-(z) = 0$ ($\omega \in \mathbb{T}$) lies on the
real axis ($\mathrm{Im}\, z = 0$). -/
theorem im_eq_zero_of_connSigma_eq_zero {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) {ω z : ℂ}
    (hω : ‖ω‖ = 1) (hzero : connSigmaPlus p q α x₀ z - ω * connSigmaMinus p q α x₀ z = 0) :
    z.im = 0 := by
  by_contra him
  exact connSigmaPlus_sub_mul_connSigmaMinus_ne_zero hcoeff htail hflux α him hω hzero

/-! ### 4.4 Spectral Measure and Eigenfunctions -/

/-- **Theorem `RESc` (`\label{RESc}`, `\label{eq:E1}`, repaired)**: for every
$\omega \in \mathbb{T}$, every $z \in \mathbb{C}$ with $\mathrm{Im}\, z \ne 0$, and every
$h \in L^2(\mathbb{R}_+)$, the Cauchy–Stieltjes transform of the spectral measure
$d\langle E_\omega(\lambda)h, h\rangle$ satisfies
$$\int_{-\infty}^\infty (\lambda - z)^{-1}\,d\langle E_\omega(\lambda)h, h\rangle
  = \gamma_\omega(z)\,\langle \varphi_{\bar{z}}, h\rangle_{\mathbb{C}}\,
    \langle h, \varphi_z\rangle_{\mathbb{C}} + \langle h, \mathcal{R}(z) h\rangle_{\mathbb{C}}.$$
(Note: in Yafaev's conjugate-right inner product $\langle u, v \rangle_{\mathrm{Yaf}} =
\langle v, u \rangle_{\mathbb{C}}$, the first term is
$\gamma_\omega(z)\langle h, \varphi_{\bar{z}}\rangle_{\mathrm{Yaf}}
\langle \varphi_z, h\rangle_{\mathrm{Yaf}}$; the compiled preprint misprints the product
$\langle h, \varphi_{\bar{z}}\rangle \langle \varphi_z, h\rangle$ as
$|\langle \varphi_z, h\rangle|^2$.
See `counterexample_theorem_RESc_compiled_eq_E1` below.) -/
theorem integral_resolvent_diag_realSpectralPVM_extOp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ω z : ℂ} (hω : ‖ω‖ = 1) (hz : z.im ≠ 0)
    (h : L2HalfLine) :
    (∫ lam : ℝ, ((lam : ℂ) - z)⁻¹
      ∂(((extOp hcoeff α hl2 x₀ ω).realSpectralPVM
        (isSelfAdjoint_extOp hcoeff htail hflux α hl2 hω)).diag h)) =
      connGamma p q α x₀ ω z * ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ *
          ⟪h, regPhiL2 hcoeff α hl2 z⟫_ℂ +
        ⟪h, quasiResolvent hcoeff α hl2 z h⟫_ℂ := by
  have hSA := isSelfAdjoint_extOp hcoeff htail hflux α hl2 hω
  let P := (extOp hcoeff α hl2 x₀ ω).realSpectralPVM hSA
  have hdiag := TauCeti.ProjValMeasure.integral_diag_eq_inner_integral P
    (TauCeti.ProjValMeasure.resolventSymbol z hz) h
  rw [← LinearPMap.resolvent_eq_integral_realSpectralPVM hSA hz] at hdiag
  have hsym_eq : (fun lam : ℝ ↦ (TauCeti.ProjValMeasure.resolventSymbol z hz) lam) =
      fun lam : ℝ ↦ -(((lam : ℂ) - z)⁻¹) := by
    ext lam
    rw [TauCeti.ProjValMeasure.resolventSymbol_apply, ← neg_sub (lam : ℂ) z, inv_neg]
  rw [hsym_eq, integral_neg] at hdiag
  have hinner : ⟪h, (extOp hcoeff α hl2 x₀ ω).resolvent z h⟫_ℂ =
      -(connGamma p q α x₀ ω z * ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ *
          ⟪h, regPhiL2 hcoeff α hl2 z⟫_ℂ +
        ⟪h, quasiResolvent hcoeff α hl2 z h⟫_ℂ) := by
    rw [(resolvent_extOp_eq hcoeff htail hflux α hl2 hω hz).2, neg_apply,
      inner_neg_right, extResolventOp_apply, inner_add_right, inner_smul_right]
  rw [hinner] at hdiag
  exact neg_inj.mp hdiag

private lemma norm_cexp_I_scPhase (p q : ℝ → ℝ) (x₀ x : ℝ) :
    ‖Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))‖ = 1 := by
  rw [show Complex.I * (scPhase p q x₀ x : ℂ) = ((scPhase p q x₀ x : ℂ) * Complex.I) by ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_I_scPhase (p q : ℝ → ℝ) (x₀ x : ℝ) :
    ‖Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))‖ = 1 := by
  rw [show -Complex.I * (scPhase p q x₀ x : ℂ) = (((-scPhase p q x₀ x : ℝ) : ℂ) * Complex.I) by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma star_cexp_I_scPhase (p q : ℝ → ℝ) (x₀ x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))) =
      Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]

private lemma norm_sq_connTauMinus_sub_connTauPlus {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ) :
    ‖connTauMinus p q α x₀ z‖ ^ 2 - ‖connTauPlus p q α x₀ z‖ ^ 2 =
      z.im * ∫ x in Set.Ioi (0 : ℝ), ‖SturmLiouville.regTheta p q α z x‖ ^ 2 := by
  have hrhs_lim : Tendsto
      (fun x ↦ z.im * ∫ y in (0 : ℝ)..x, ‖SturmLiouville.regTheta p q α z y‖ ^ 2)
      atTop (𝓝 (z.im * ∫ y in Set.Ioi (0 : ℝ), ‖SturmLiouville.regTheta p q α z y‖ ^ 2)) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      (isLimitCircleAtInf_of_semiclassical hcoeff htail hflux z _ _
        (SturmLiouville.isSol_regTheta hcoeff α z)) tendsto_id).const_mul z.im
  let tp := connTauPlus p q α x₀ z; let tm := connTauMinus p q α x₀ z
  let ep : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))
  let em : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))
  let ε₀ : ℝ → ℂ := fun x ↦
    starRingEnd ℂ (SturmLiouville.regTheta p q α z x / (scAmp p q x : ℂ) - (tp * ep x + tm * em x))
  let ε₁ : ℝ → ℂ := fun x ↦
    SturmLiouville.regThetaDeriv p q α z x / (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
      (tp * ep x - tm * em x)
  have hε₀ : Tendsto ε₀ atTop (𝓝 0) := by
    have h0 := (Complex.continuous_conj.tendsto 0).comp (regTheta_asymp hcoeff htail hflux α z)
    rwa [map_zero] at h0
  have hε₁ : Tendsto ε₁ atTop (𝓝 0) := regThetaDeriv_asymp hcoeff htail hflux α z
  let rem : ℝ → ℂ := fun x ↦ Complex.I * ((tp * ep x - tm * em x) * ε₀ x +
    ε₁ x * (starRingEnd ℂ tp * em x + starRingEnd ℂ tm * ep x) + ε₁ x * ε₀ x)
  have hrem : Tendsto rem atTop (𝓝 0) := by
    let B₀ : ℝ := ‖tp‖ + ‖tm‖
    have hmaj : Tendsto (fun x ↦ B₀ * ‖ε₀ x‖ + ‖ε₁ x‖ * B₀ + ‖ε₁ x‖ * ‖ε₀ x‖) atTop (𝓝 0) := by
      have h0 := tendsto_zero_iff_norm_tendsto_zero.mp hε₀
      have h1 := tendsto_zero_iff_norm_tendsto_zero.mp hε₁
      simpa using ((h0.const_mul B₀).add (h1.mul_const B₀)).add (h1.mul h0)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj)
    filter_upwards with x
    have hb1 : ‖tp * ep x - tm * em x‖ ≤ B₀ := (norm_sub_le _ _).trans_eq (by
      dsimp only [ep, em]
      rw [norm_mul, norm_mul, norm_cexp_I_scPhase, norm_cexp_neg_I_scPhase, mul_one, mul_one])
    have hb2 : ‖starRingEnd ℂ tp * em x + starRingEnd ℂ tm * ep x‖ ≤ B₀ :=
      (norm_add_le _ _).trans_eq (by
        dsimp only [ep, em]; rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
          norm_cexp_I_scPhase, norm_cexp_neg_I_scPhase, mul_one, mul_one])
    dsimp only [rem]; rw [norm_mul, Complex.norm_I, one_mul]
    have h1 := norm_add_le ((tp * ep x - tm * em x) * ε₀ x +
      ε₁ x * (starRingEnd ℂ tp * em x + starRingEnd ℂ tm * ep x)) (ε₁ x * ε₀ x)
    have h2 := norm_add_le ((tp * ep x - tm * em x) * ε₀ x)
      (ε₁ x * (starRingEnd ℂ tp * em x + starRingEnd ℂ tm * ep x))
    rw [norm_mul] at h1; rw [norm_mul, norm_mul] at h2
    linarith [mul_le_mul_of_nonneg_right hb1 (norm_nonneg (ε₀ x)),
      mul_le_mul_of_nonneg_left hb2 (norm_nonneg (ε₁ x))]
  have hlhs_lim : Tendsto (fun x ↦ -((p x : ℂ) * SturmLiouville.regThetaDeriv p q α z x *
      starRingEnd ℂ (SturmLiouville.regTheta p q α z x)).im) atTop (𝓝 (‖tm‖ ^ 2 - ‖tp‖ ^ 2)) := by
    have hlim' : Tendsto (fun x ↦ -(rem x).im + (‖tm‖ ^ 2 - ‖tp‖ ^ 2))
        atTop (𝓝 (‖tm‖ ^ 2 - ‖tp‖ ^ 2)) := by
      simpa using ((Complex.continuous_im.tendsto 0).comp hrem).neg.add_const (‖tm‖ ^ 2 - ‖tp‖ ^ 2)
    refine hlim'.congr' ?_
    filter_upwards [Ici_mem_atTop x₀] with x hx
    have ha_ne : (scAmp p q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scAmp_ne_zero hcoeff htail hx)
    have hIAa_ne : Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ) ≠ 0 := mul_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (scFreq_ne_zero hcoeff htail hx)))
      ha_ne
    have hrel : (p x : ℂ) * (scFreq p q x : ℂ) * (scAmp p q x : ℂ) ^ 2 = 1 := by
      exact_mod_cast scAmp_mul_scFreq_sq hcoeff htail hx
    have h_ep_em : ep x * em x = 1 := by
      dsimp only [ep, em]; rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    have hconj_ep : starRingEnd ℂ (ep x) = em x := star_cexp_I_scPhase p q x₀ x
    have hconj_em : starRingEnd ℂ (em x) = ep x := by rw [← hconj_ep, starRingEnd_self_apply]
    have hθ'_eq : SturmLiouville.regThetaDeriv p q α z x =
        (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) * (tp * ep x - tm * em x + ε₁ x) := by
      dsimp only [ε₁]; rw [add_sub_cancel, mul_div_cancel₀ _ hIAa_ne]
    have hθc_eq : starRingEnd ℂ (SturmLiouville.regTheta p q α z x) =
        (scAmp p q x : ℂ) * (starRingEnd ℂ tp * em x + starRingEnd ℂ tm * ep x + ε₀ x) := by
      dsimp only [ε₀]; rw [map_sub, map_div₀, Complex.conj_ofReal, map_add, map_mul, map_mul,
        hconj_ep, hconj_em, add_sub_cancel, ← Complex.conj_ofReal, ← map_div₀, ← map_mul,
        mul_div_cancel₀ _ ha_ne]
    let w : ℂ := tp * starRingEnd ℂ tm * (ep x * ep x)
    have hmain : (tp * ep x - tm * em x) * (starRingEnd ℂ tp * em x + starRingEnd ℂ tm * ep x) =
        ((‖tp‖ ^ 2 - ‖tm‖ ^ 2 : ℝ) : ℂ) + (w - starRingEnd ℂ w) := by
      rw [show starRingEnd ℂ w = tm * starRingEnd ℂ tp * (em x * em x) by
        dsimp only [w]; rw [map_mul, map_mul, map_mul, starRingEnd_self_apply, hconj_ep]; ring]
      dsimp only [w]
      have hnorm1 : tp * starRingEnd ℂ tp = ((‖tp‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hnorm2 : tm * starRingEnd ℂ tm = ((‖tm‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc (tp * ep x - tm * em x) * (starRingEnd ℂ tp * em x + starRingEnd ℂ tm * ep x)
          = (tp * starRingEnd ℂ tp) * (ep x * em x) - (tm * starRingEnd ℂ tm) * (ep x * em x) +
              (tp * starRingEnd ℂ tm * (ep x * ep x) - tm * starRingEnd ℂ tp * (em x * em x)) := by
              ring
        _ = _ := by rw [h_ep_em, hnorm1, hnorm2]; push_cast; ring
    have hprod : (p x : ℂ) * SturmLiouville.regThetaDeriv p q α z x *
        starRingEnd ℂ (SturmLiouville.regTheta p q α z x) =
        Complex.I * (((‖tp‖ ^ 2 - ‖tm‖ ^ 2 : ℝ) : ℂ) + (w - starRingEnd ℂ w)) + rem x := by
      rw [hθ'_eq, hθc_eq]; dsimp only [rem]
      calc (p x : ℂ) * ((Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) *
              (tp * ep x - tm * em x + ε₁ x)) *
            ((scAmp p q x : ℂ) * (starRingEnd ℂ tp * em x + starRingEnd ℂ tm * ep x + ε₀ x))
          = ((p x : ℂ) * (scFreq p q x : ℂ) * (scAmp p q x : ℂ) ^ 2) *
              (Complex.I * ((tp * ep x - tm * em x) *
                (starRingEnd ℂ tp * em x + starRingEnd ℂ tm * ep x) +
                ((tp * ep x - tm * em x) * ε₀ x +
                  ε₁ x * (starRingEnd ℂ tp * em x + starRingEnd ℂ tm * ep x) + ε₁ x * ε₀ x))) := by
              ring
        _ = _ := by rw [hrel, one_mul, hmain]; ring
    have hw_im : (Complex.I * (w - starRingEnd ℂ w)).im = 0 := by
      rw [Complex.sub_conj]; simp [Complex.mul_im]
    rw [hprod]; simp only [Complex.add_im, mul_add, hw_im, add_zero, Complex.I_mul_im,
      Complex.ofReal_re]; ring
  exact tendsto_nhds_unique (hlhs_lim.congr' (by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    exact SturmLiouville.neg_im_mul_regThetaDeriv_mul_conj_regTheta hcoeff α z hx)) hrhs_lim

private lemma integral_norm_sq_regTheta_pos {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ) :
    0 < ∫ x in Set.Ioi (0 : ℝ), ‖SturmLiouville.regTheta p q α z x‖ ^ 2 := by
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _) fun hzero ↦ ?_
  have hint := isLimitCircleAtInf_of_semiclassical hcoeff htail hflux z _ _
    (SturmLiouville.isSol_regTheta hcoeff α z)
  have hθ_zero : Set.EqOn (SturmLiouville.regTheta p q α z) 0 (Set.Ici (0 : ℝ)) :=
    eqOn_Ici_zero_of_ae_eq_halfLine
      (SturmLiouville.isSol_regTheta hcoeff α z).continuousOn_u continuousOn_const
      (((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint).mp
        hzero.symm).mono fun _ hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  have hd1 := ((SturmLiouville.isSol_regTheta hcoeff α z 0 self_mem_Ici).1).derivWithin
    (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  have hd2 : derivWithin (SturmLiouville.regTheta p q α z) (Set.Ici 0) 0 = 0 := by
    rw [derivWithin_congr (fun _ hy ↦ hθ_zero hy) (hθ_zero self_mem_Ici)]
    simp only [Pi.zero_apply]; exact congrFun (derivWithin_const (Set.Ici (0 : ℝ)) (0 : ℂ)) 0
  have h0_val : SturmLiouville.regTheta p q α z 0 = 0 := hθ_zero self_mem_Ici
  have h0_der : SturmLiouville.regThetaDeriv p q α z 0 = 0 := hd1.symm.trans hd2
  apply SturmLiouville.not_satisfiesBCZero_regTheta hcoeff α z
  rw [h0_val, h0_der]
  cases α with
  | finite a => simp
  | dirichlet => simp

/-- **Counterexample to the compiled `\label{eq:E1}` in Theorem `RESc`**
(`main.tex`, lines 1022–1029):
for the regular limit-circle Sturm–Liouville problem $p(x) = 1$, $q(x) = x^4$ on $(0, \infty)$ with
Neumann boundary condition $\alpha = \mathrm{finite}\;0$ ($\varphi_z(0) = 1, \varphi_z'(0) = 0$),
$x_0 = 1$, $\omega = 1$, spectral parameter $z = i$, and $h = \varphi_i \in L^2(\mathbb{R}_+)$,
the true spectral-measure Cauchy–Stieltjes integral
$$\int_{-\infty}^\infty (\lambda - i)^{-1}\,d\langle E_1(\lambda)\varphi_i, \varphi_i\rangle =
  \gamma_1(i)\,\langle \varphi_{-i}, \varphi_i\rangle_{\mathbb{C}}\,\|\varphi_i\|^2 +
  \langle \varphi_i, \mathcal{R}(i)\varphi_i\rangle_{\mathbb{C}}$$
is **not** equal to the compiled expression
$$\gamma_1(i)\,\|\langle \varphi_i, \varphi_i\rangle_{\mathbb{C}}\|^2 +
  \langle \varphi_i, \mathcal{R}(i)\varphi_i\rangle_{\mathbb{C}}.$$ -/
theorem counterexample_theorem_RESc_compiled_eq_E1 :
    let p : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun x ↦ x ^ 4
    let α : SturmLiouville.BoundaryParam := .finite 0
    ∃ (hcoeff : SturmLiouville.IsRegularCoeff p q)
      (htail : IsSemiclassicalTailCoeff p q 1)
      (hflux : HasVanishingAmpFlux p q 1)
      (hl2 : HasL2RegularPair p q α)
      (h : L2HalfLine),
      (∫ lam : ℝ, ((lam : ℂ) - Complex.I)⁻¹
        ∂(((extOp hcoeff α hl2 1 1).realSpectralPVM
          (isSelfAdjoint_extOp hcoeff htail hflux α hl2 norm_one)).diag h)) ≠
      connGamma p q α 1 1 Complex.I *
          ((‖⟪h, regPhiL2 hcoeff α hl2 Complex.I⟫_ℂ‖ ^ 2 : ℝ) : ℂ) +
        ⟪h, quasiResolvent hcoeff α hl2 Complex.I h⟫_ℂ := by
  intro p q α
  have hp_eq : p = fun x : ℝ ↦ x ^ (0 : ℝ) := by ext x; simp [p]
  have hq_eq : q = fun x : ℝ ↦ x ^ (4 : ℝ) := by ext x; simp [q]
  have hcoeff : SturmLiouville.IsRegularCoeff p q :=
    ⟨fun _ _ ↦ zero_lt_one, contDiffOn_const, (continuous_pow 4).continuousOn⟩
  obtain ⟨htail, hflux⟩ := powerLaw_satisfies_semiclassical (β := 0) (γ := 4) (by norm_num)
    (by norm_num)
  rw [← hp_eq, ← hq_eq] at htail hflux
  have hl2 : HasL2RegularPair p q α :=
    (isLimitCircleAtInf_of_semiclassical hcoeff htail hflux).hasL2RegularPair hcoeff α
  let φI : L2HalfLine := regPhiL2 hcoeff α hl2 Complex.I
  refine ⟨hcoeff, htail, hflux, hl2, φI, ?_⟩
  rw [integral_resolvent_diag_realSpectralPVM_extOp hcoeff htail hflux α hl2 norm_one
    (by simp) φI]
  intro heq
  have hterm : connGamma p q α 1 1 Complex.I *
      (⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ Complex.I), φI⟫_ℂ * ⟪φI, φI⟫_ℂ) =
      connGamma p q α 1 1 Complex.I * ((‖⟪φI, φI⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    linear_combination heq
  have hγ_ne : connGamma p q α 1 1 Complex.I ≠ 0 := by
    intro hγ0
    rw [connGamma_def, neg_eq_zero, div_eq_zero_iff] at hγ0
    rcases hγ0 with hnum | hden
    · have hnorm_eq : ‖connTauPlus p q α 1 Complex.I‖ = ‖connTauMinus p q α 1 Complex.I‖ := by
        rw [sub_eq_zero.mp hnum, one_mul]
      have hid := norm_sq_connTauMinus_sub_connTauPlus hcoeff htail hflux α Complex.I
      rw [hnorm_eq, sub_self, Complex.I_im, one_mul] at hid
      exact (integral_norm_sq_regTheta_pos hcoeff htail hflux α Complex.I).ne' hid.symm
    · exact connSigmaPlus_sub_mul_connSigmaMinus_ne_zero hcoeff htail hflux α
        (by simp) norm_one hden
  have hinner_eq := mul_left_cancel₀ hγ_ne hterm
  have hself_pos : 0 < ‖φI‖ ^ 2 := by
    rw [norm_sq_L2HalfLine_eq_integral]
    have hcongr : (∫ x in Set.Ioi (0 : ℝ), ‖(φI : ℝ → ℂ) x‖ ^ 2) =
        ∫ x in Set.Ioi (0 : ℝ), ‖SturmLiouville.regPhi p q α Complex.I x‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
        (coeFn_regPhiL2_ae hcoeff α hl2 Complex.I)] with x hx hx0
      rw [hx hx0]
    rw [hcongr]
    exact integral_norm_sq_regPhi_pos hcoeff htail hflux α Complex.I
  have hself_ne : ⟪φI, φI⟫_ℂ ≠ 0 := by
    intro h0
    have hsq : ‖φI‖ ^ 2 = 0 := by rw [inner_self_eq_zero.mp h0, norm_zero, sq, zero_mul]
    exact hself_pos.ne' hsq
  have hself_val : ⟪φI, φI⟫_ℂ = ((‖φI‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K φI).trans (Complex.ofReal_pow ‖φI‖ 2).symm
  have hrhs_simpl : ((‖⟪φI, φI⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ⟪φI, φI⟫_ℂ * ⟪φI, φI⟫_ℂ := by
    rw [hself_val, Complex.norm_real, Real.norm_of_nonneg hself_pos.le]
    push_cast; ring
  rw [hrhs_simpl] at hinner_eq
  have hpair_eq : ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ Complex.I), φI⟫_ℂ = ⟪φI, φI⟫_ℂ :=
    mul_right_cancel₀ hself_ne hinner_eq
  have hint_im0 :
      (∫ x in Set.Ioi (0 : ℝ), (SturmLiouville.regPhi p q α Complex.I x).im ^ 2) = 0 := by
    have hdiff : (∫ x in Set.Ioi (0 : ℝ),
        (starRingEnd ℂ ((φI : ℝ → ℂ) x) * (φI : ℝ → ℂ) x -
          starRingEnd ℂ ((regPhiL2 hcoeff α hl2 (starRingEnd ℂ Complex.I) : ℝ → ℂ) x) *
            (φI : ℝ → ℂ) x).re) = 0 := by
      have hint1 : Integrable (fun x : ℝ ↦
          starRingEnd ℂ ((regPhiL2 hcoeff α hl2 (starRingEnd ℂ Complex.I) : ℝ → ℂ) x) *
            (φI : ℝ → ℂ) x) halfLineMeasure :=
        (Complex.conjCLE.toContinuousLinearMap.comp_memLp
          (regPhiL2 hcoeff α hl2 (starRingEnd ℂ Complex.I))).integrable_mul (Lp.memLp φI)
      have hint2 : Integrable (fun x : ℝ ↦
          starRingEnd ℂ ((φI : ℝ → ℂ) x) * (φI : ℝ → ℂ) x) halfLineMeasure :=
        (Complex.conjCLE.toContinuousLinearMap.comp_memLp φI).integrable_mul (Lp.memLp φI)
      have hsub_int : (∫ x in Set.Ioi (0 : ℝ),
          (starRingEnd ℂ ((φI : ℝ → ℂ) x) * (φI : ℝ → ℂ) x -
            starRingEnd ℂ ((regPhiL2 hcoeff α hl2 (starRingEnd ℂ Complex.I) : ℝ → ℂ) x) *
              (φI : ℝ → ℂ) x)) = 0 := by
        change ∫ x, (starRingEnd ℂ ((φI : ℝ → ℂ) x) * (φI : ℝ → ℂ) x -
            starRingEnd ℂ ((regPhiL2 hcoeff α hl2 (starRingEnd ℂ Complex.I) : ℝ → ℂ) x) *
              (φI : ℝ → ℂ) x) ∂halfLineMeasure = 0
        rw [integral_sub hint2 hint1, ← inner_L2HalfLine_eq_integral,
          ← inner_L2HalfLine_eq_integral, hpair_eq, sub_self]
      have hcomm := Complex.reCLM.integral_comp_comm (hint2.sub hint1)
      have hcomm' : (∫ x in Set.Ioi (0 : ℝ),
          (starRingEnd ℂ ((φI : ℝ → ℂ) x) * (φI : ℝ → ℂ) x -
            starRingEnd ℂ ((regPhiL2 hcoeff α hl2 (starRingEnd ℂ Complex.I) : ℝ → ℂ) x) *
              (φI : ℝ → ℂ) x).re) = (∫ x in Set.Ioi (0 : ℝ),
          (starRingEnd ℂ ((φI : ℝ → ℂ) x) * (φI : ℝ → ℂ) x -
            starRingEnd ℂ ((regPhiL2 hcoeff α hl2 (starRingEnd ℂ Complex.I) : ℝ → ℂ) x) *
              (φI : ℝ → ℂ) x)).re := hcomm
      rw [hcomm', hsub_int, Complex.zero_re]
    have hcongr : (∫ x in Set.Ioi (0 : ℝ),
        (starRingEnd ℂ ((φI : ℝ → ℂ) x) * (φI : ℝ → ℂ) x -
          starRingEnd ℂ ((regPhiL2 hcoeff α hl2 (starRingEnd ℂ Complex.I) : ℝ → ℂ) x) *
            (φI : ℝ → ℂ) x).re) =
        ∫ x in Set.Ioi (0 : ℝ), 2 * (SturmLiouville.regPhi p q α Complex.I x).im ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
          (coeFn_regPhiL2_ae hcoeff α hl2 Complex.I),
        (ae_restrict_iff' measurableSet_Ioi).mp
          (coeFn_regPhiL2_ae hcoeff α hl2 (starRingEnd ℂ Complex.I))] with x hx1 hx2 hx0
      rw [hx1 hx0, hx2 hx0,
        ← SturmLiouville.regPhi_conj hcoeff α Complex.I (Ioi_subset_Ici_self hx0),
        starRingEnd_self_apply]
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hcongr, integral_const_mul] at hdiff
    exact (mul_eq_zero.mp hdiff).resolve_left two_ne_zero
  have hint_im_mem : IntegrableOn
      (fun x ↦ (SturmLiouville.regPhi p q α Complex.I x).im ^ 2) (Set.Ioi (0 : ℝ)) := by
    have hmem := isLimitCircleAtInf_of_semiclassical hcoeff htail hflux Complex.I _ _
      (SturmLiouville.isSol_regPhi hcoeff α Complex.I)
    refine hmem.mono' (((Complex.continuous_im.comp_continuousOn
      (SturmLiouville.isSol_regPhi hcoeff α Complex.I).continuousOn_u |>.pow 2).aestronglyMeasurable
      measurableSet_Ici).mono_set Ioi_subset_Ici_self) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_im_le_norm _)
  have him_ae : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)),
      (SturmLiouville.regPhi p q α Complex.I x).im = 0 := by
    have hsq_ae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hint_im_mem).mp hint_im0
    filter_upwards [hsq_ae] with x hx
    exact sq_eq_zero_iff.mp hx
  have hofReal_ae : (fun x ↦ ((SturmLiouville.regPhi p q α Complex.I x).im : ℂ)) =ᵐ[halfLineMeasure]
      0 := by
    filter_upwards [him_ae] with x hx
    simp [hx]
  have him_eq0 : Set.EqOn (fun x ↦ (SturmLiouville.regPhi p q α Complex.I x).im) 0
      (Set.Ici (0 : ℝ)) := fun x hx ↦ by
    have hcomplex := eqOn_Ici_zero_of_ae_eq_halfLine
      (Complex.continuous_ofReal.comp_continuousOn
        (Complex.continuous_im.comp_continuousOn
          (SturmLiouville.isSol_regPhi hcoeff α Complex.I).continuousOn_u))
      continuousOn_const hofReal_ae hx
    exact Complex.ofReal_eq_zero.mp hcomplex
  have hφ_real : ∀ x ∈ Set.Ici (0 : ℝ),
      SturmLiouville.regPhi p q α Complex.I x =
        ((SturmLiouville.regPhi p q α Complex.I x).re : ℂ) := fun x hx ↦
    Complex.ext rfl (him_eq0 hx)
  have hφ'_real : ∀ x ∈ Set.Ici (0 : ℝ),
      SturmLiouville.regPhiDeriv p q α Complex.I x =
        ((SturmLiouville.regPhiDeriv p q α Complex.I x).re : ℂ) := fun x hx ↦ by
    have hd_im : HasDerivWithinAt (fun t ↦ (SturmLiouville.regPhi p q α Complex.I t).im)
        (SturmLiouville.regPhiDeriv p q α Complex.I x).im (Set.Ici (0 : ℝ)) x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x
        (SturmLiouville.isSol_regPhi hcoeff α Complex.I x hx).1
    have him'_0 : (SturmLiouville.regPhiDeriv p q α Complex.I x).im = 0 := by
      rw [← hd_im.derivWithin (uniqueDiffOn_Ici 0 x hx),
        derivWithin_congr him_eq0 (him_eq0 hx), derivWithin_zero, Pi.zero_apply]
    exact Complex.ext rfl him'_0
  have hF_zero : Set.EqOn
      (fun t ↦ ((p t : ℂ) * SturmLiouville.regPhiDeriv p q α Complex.I t).im) 0
      (Set.Ioi (0 : ℝ)) := fun t ht ↦ by
    dsimp only
    rw [hφ'_real t (Ioi_subset_Ici_self ht), ← Complex.ofReal_mul, Complex.ofReal_im]; rfl
  have hφ_re0 : ∀ x ∈ Set.Ioi (0 : ℝ), (SturmLiouville.regPhi p q α Complex.I x).re = 0 := by
    intro x hx
    have hode_x :=
      (SturmLiouville.isSol_regPhi hcoeff α Complex.I x (Ioi_subset_Ici_self hx)).2.mono
        Ioi_subset_Ici_self
    have hF_im_x : HasDerivWithinAt
        (fun t ↦ ((p t : ℂ) * SturmLiouville.regPhiDeriv p q α Complex.I t).im)
        (-((q x : ℂ) + Complex.I) * SturmLiouville.regPhi p q α Complex.I x).im
        (Set.Ioi (0 : ℝ)) x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x hode_x
    have hd_x := hF_im_x.derivWithin (uniqueDiffOn_Ioi 0 x hx)
    rw [derivWithin_congr hF_zero (hF_zero hx), derivWithin_zero, Pi.zero_apply,
      hφ_real x (Ioi_subset_Ici_self hx)] at hd_x
    simp only [Complex.mul_im, Complex.neg_im, Complex.add_im, Complex.ofReal_im, Complex.I_im,
      Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      add_zero, zero_add] at hd_x
    linarith
  have hφ0_eq : SturmLiouville.regPhi p q α Complex.I 0 = 0 := by
    have hlim_zero : Tendsto (SturmLiouville.regPhi p q α Complex.I) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[>] (0 : ℝ))).congr'
        (eventually_nhdsWithin_of_forall fun x hx ↦ by
          rw [hφ_real x (Ioi_subset_Ici_self hx), hφ_re0 x hx, Complex.ofReal_zero])
    have hcont0 := ((SturmLiouville.isSol_regPhi hcoeff α Complex.I).continuousOn_u 0
      self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact tendsto_nhds_unique hcont0 hlim_zero
  have h1 : SturmLiouville.regPhi p q (.finite 0) Complex.I 0 = 1 :=
    SturmLiouville.regPhi_finite_zero hcoeff 0 Complex.I
  change SturmLiouville.regPhi p q (.finite 0) Complex.I 0 = 0 at hφ0_eq
  rw [h1] at hφ0_eq
  exact one_ne_zero hφ0_eq

/-- **Eigenfunction uniqueness (Section 4.4 remark, line 1034)**: if $\lambda \in \mathbb{R}$ is an
eigenvalue of $H_\omega$ with eigenfunction $u \in \mathcal{D}(H_\omega)$
($H_\omega u = \lambda u$), then $u$ is a scalar multiple $c \bullet \varphi_\lambda$ of the
regular solution $\varphi_\lambda$. -/
theorem eigenfunction_extOp_eq_smul_regPhi {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (ω : ℂ) (lam : ℝ)
    (u : (extOp hcoeff α hl2 x₀ ω).domain)
    (heig : (extOp hcoeff α hl2 x₀ ω) u = (lam : ℂ) • (u : L2HalfLine)) :
    ∃ c : ℂ, (u : L2HalfLine) = c • regPhiL2 hcoeff α hl2 (lam : ℂ) := by
  have hle := extOp_le_maxOp hcoeff α hl2 x₀ ω
  let u' : (maxOp p q α).domain := ⟨u.1, hle.1 u.property⟩
  have hu_max : (maxOp p q α) u' - (lam : ℂ) • (u' : L2HalfLine) = 0 := by
    have h1 : (extOp hcoeff α hl2 x₀ ω) u = (maxOp p q α) u' := @hle.2 u u' rfl
    dsimp only [u']; rw [← h1, heig, sub_self]
  refine ⟨quasiResolventCoord hcoeff α hl2 (lam : ℂ) u' 0, ?_⟩
  have hdecomp := eq_smul_regPhi_add_quasiResolvent_of_maxOp_sub_smul hcoeff α hl2 (lam : ℂ)
    u'.property hu_max
  rwa [map_zero, add_zero] at hdecomp


end Papers.arxiv_2106_04196

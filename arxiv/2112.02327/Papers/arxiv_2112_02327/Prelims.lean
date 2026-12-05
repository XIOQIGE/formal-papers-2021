module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Zhao, "Cocompact imbedding theorem for
   functions of bounded variation into Lorentz spaces", arXiv:2112.02327,
   https://arxiv.org/abs/2112.02327. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Homogeneous.Sobolev
public import PaperLib.Analysis.BoundedVariation.Homogeneous.Weak
public import PaperLib.MeasureTheory.Function.LorentzEmbedding

import TauCeti.Analysis.BoundedVariation.Composition

/-!
# Preliminaries for Cocompact Embeddings of $\dot{BV}(\mathbb{R}^N)$ into Lorentz Spaces

This module formalizes the Section 1 definitions and preliminary results of Lin Zhao,
*Cocompact imbedding theorem for functions of bounded variation into Lorentz spaces*
(`arXiv:2112.02327v1`), stated directly on canonical `EuclideanSpace ℝ (Fin N)`, `TauCeti.BV`,
`BoundedVariation.DotBV`, and `MeasureTheory.eLorentzNorm` / `MeasureTheory.MemLorentz` carriers.

## Main declarations

* `Papers.arxiv_2112_02327.IsScaleShiftVanishing`: $\mathcal{D}$-vanishing of a sequence
  `u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))` under the dyadic
  scaling-translation group `DotBV.scaleShift j y` (`BV.tex`, Definition 1.8).
* `Papers.arxiv_2112_02327.IsScaleShiftCocompact`: cocompactness of the embedding
  $\dot{BV}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, q}(\mathbb{R}^N)$ with respect to
  $\mathcal{D}$ (`BV.tex`, Definition 1.8).
* `Papers.arxiv_2112_02327.lorentz_inclusion_of_finite_measure`: Garling's finite-measure Lorentz
  inclusion $L^{p_2, q_2}(\mu) \hookrightarrow L^{p_1, q_1}(\mu)$ (`BV.tex`, Lemma 1.1).
* `Papers.arxiv_2112_02327.bv_boundedLipschitz_lorentz_embedding`: continuous embedding
  $BV(\Omega) \hookrightarrow L^{1^\ast, 1}(\Omega) \subseteq L^{1^\ast, q}(\Omega)$ on bounded
  Lipschitz domains (`BV.tex`, Lemma 1.4).
* `Papers.arxiv_2112_02327.dotBV_lorentz_embedding` and
  `Papers.arxiv_2112_02327.dotBV_lInf_embedding_dim_one`: continuous embeddings of
  $\dot{BV}(\mathbb{R}^N)$ into $L^{1^\ast, 1}(\mathbb{R}^N)$ for $N \ge 2$ and into
  $L^\infty(\mathbb{R})$ for $N = 1$ (`BV.tex`, Lemma 1.7).
* `Papers.arxiv_2112_02327.scaleShift_isometry_dotBV_and_lorentz` and
  `Papers.arxiv_2112_02327.lipschitz_comp_memDotBV`: isometric invariance under $\mathcal{D}$ and
  chain-rule bound in $\dot{BV}(\mathbb{R}^N)$ (`BV.tex`, Section 1 Properties 1 and 2).

## Source correspondence

* `BV.tex`, Lemma 1.1 ↔ `lorentz_inclusion_of_finite_measure`
* `BV.tex`, Definition 1.2 & 1.3 ↔ `TauCeti.BV`, `TauCeti.totalVariationOn`,
  `TauCeti.BV.TendstoWeak`
* `BV.tex`, Lemma 1.4 ↔ `bv_boundedLipschitz_lorentz_embedding`
* `BV.tex`, Definition 1.5 & 1.6 ↔ `BoundedVariation.MemDotBV`, `BoundedVariation.DotBV`,
  `BoundedVariation.DotBV.TendstoWeak`
* `BV.tex`, Lemma 1.7 ↔ `dotBV_lorentz_embedding`, `dotBV_lInf_embedding_dim_one`
* `BV.tex`, Property 1 (`\label{1.16}`) & Property 2 (`\label{1.17}`) ↔
  `scaleShift_isometry_dotBV_and_lorentz`, `lipschitz_comp_memDotBV`
* `BV.tex`, Definition 1.8 ↔ `IsScaleShiftVanishing`, `IsScaleShiftCocompact`
-/

public section

namespace Papers.arxiv_2112_02327

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti BoundedVariation
open scoped ENNReal NNReal Topology

/-! ### Definition 1.8: $\mathcal{D}$-Vanishing and Cocompact Embeddings -/

section CocompactDefs

/-- A sequence `(u_k)` in `DotBV(ℝ^N)` is **$\mathcal{D}$-vanishing** (`u_k ⇀ 0` along every
sequence `(j_k, y_k)` in `ℤ × ℝ^N`) if `DotBV.scaleShift (j k) (y k) (u k)` converges weakly to
`0` in `DotBV(ℝ^N)` for every choice of scales `j : ℕ → ℤ` and centers `y : ℕ → ℝ^N`. -/
def IsScaleShiftVanishing (N : ℕ) [NeZero N]
    (u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) : Prop :=
  ∀ (j : ℕ → ℤ) (y : ℕ → EuclideanSpace ℝ (Fin N)),
    DotBV.TendstoWeak atTop (fun k ↦ DotBV.scaleShift (j k) (y k) (u k)) 0

/-- Definitional unfolding of `IsScaleShiftVanishing`. -/
theorem isScaleShiftVanishing_def (N : ℕ) [NeZero N]
    (u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    IsScaleShiftVanishing N u ↔
      ∀ (j : ℕ → ℤ) (y : ℕ → EuclideanSpace ℝ (Fin N)),
        DotBV.TendstoWeak atTop (fun k ↦ DotBV.scaleShift (j k) (y k) (u k)) 0 :=
  Iff.rfl

/-- Simp and grind characterization of `IsScaleShiftVanishing`. -/
@[simp, grind =]
theorem isScaleShiftVanishing_iff (N : ℕ) [NeZero N]
    (u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    IsScaleShiftVanishing N u ↔
      ∀ (j : ℕ → ℤ) (y : ℕ → EuclideanSpace ℝ (Fin N)),
        DotBV.TendstoWeak atTop (fun k ↦ DotBV.scaleShift (j k) (y k) (u k)) 0 :=
  Iff.rfl

/-- If `u` is $\mathcal{D}$-vanishing, then `u` is norm-bounded in `DotBV(ℝ^N)`. -/
theorem IsScaleShiftVanishing.bddAbove_norm {N : ℕ} [NeZero N]
    {u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    (hu : IsScaleShiftVanishing N u) :
    BddAbove (range fun k ↦ ‖u k‖) := by
  have hw := hu (fun _ ↦ 0) (fun _ ↦ 0)
  have hbdd := DotBV.bddAbove_norm_of_tendstoWeak hw
  refine hbdd.imp fun C hC y hy ↦ ?_
  rcases hy with ⟨k, rfl⟩
  have hnorm : ‖DotBV.scaleShift (0 : ℤ) (0 : EuclideanSpace ℝ (Fin N)) (u k)‖ = ‖u k‖ :=
    (DotBV.scaleShift 0 0).norm_map (u k)
  dsimp only
  rw [← hnorm]
  exact hC k

/-- The embedding $\dot{BV}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, q}(\mathbb{R}^N)$ is
**cocompact** with respect to the scaling-translation group $\mathcal{D}$ if every
$\mathcal{D}$-vanishing sequence `(u_k)` in $\dot{BV}(\mathbb{R}^N)$ converges to `0` in
$L^{1^\ast, q}(\mathbb{R}^N)$. -/
def IsScaleShiftCocompact (N : ℕ) [NeZero N] (q : ℝ≥0∞) : Prop :=
  ∀ u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))),
    IsScaleShiftVanishing N u →
      Tendsto
        (fun k ↦ eLorentzNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume)
        atTop (𝓝 0)

/-- Definitional unfolding of `IsScaleShiftCocompact`. -/
theorem isScaleShiftCocompact_def (N : ℕ) [NeZero N] (q : ℝ≥0∞) :
    IsScaleShiftCocompact N q ↔
      ∀ u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))),
        IsScaleShiftVanishing N u →
          Tendsto
            (fun k ↦ eLorentzNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume)
            atTop (𝓝 0) :=
  Iff.rfl

/-- Simp and grind characterization of `IsScaleShiftCocompact`. -/
@[simp, grind =]
theorem isScaleShiftCocompact_iff (N : ℕ) [NeZero N] (q : ℝ≥0∞) :
    IsScaleShiftCocompact N q ↔
      ∀ u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))),
        IsScaleShiftVanishing N u →
          Tendsto
            (fun k ↦ eLorentzNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume)
            atTop (𝓝 0) :=
  Iff.rfl

end CocompactDefs

/-! ### Section 1 Preliminary Lemmas and Properties -/

section Prelims

/-- **Lemma 1.1 (`BV.tex`).** On a finite measure space `(Ω, μ)`, `L^{p₂, q₂}(μ) ⊆ L^{p₁, q₁}(μ)`
continuously whenever `0 < p₁ < p₂ ≤ ∞` and `0 < q₁, q₂ ≤ ∞`. -/
theorem lorentz_inclusion_of_finite_measure {α E : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [ENorm E] {μ : Measure α} (hμ : μ univ ≠ ∞) {f : α → E} {p₁ p₂ q₁ q₂ : ℝ≥0∞}
    (hp₁0 : p₁ ≠ 0) (hp₁₂ : p₁ < p₂) (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) :
    eLorentzNorm f p₁ q₁ μ ≤
      garlingEmbeddingConst p₁ p₂ q₁ q₂ (μ univ) * eLorentzNorm f p₂ q₂ μ ∧
      (MemLorentz f p₂ q₂ μ → MemLorentz f p₁ q₁ μ) :=
  ⟨eLorentzNorm_le_of_primary_lt f hp₁0 hp₁₂ hq₁0 hq₂0 hμ,
    fun hf ↦ hf.mono_primary hμ hp₁0 hp₁₂ hq₁0 hq₂0⟩

/-- **Lemma 1.4 (`BV.tex`).** On a bounded Lipschitz domain `Ω ⊂ ℝ^N` (`N ≥ 2`), the embedding
`BV(Ω) ↪ L^{1*, 1}(Ω) ⊆ L^{1*, q}(Ω)` (`1 ≤ q ≤ ∞`) is continuous. -/
theorem bv_boundedLipschitz_lorentz_embedding {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {q : ℝ≥0∞}, 1 ≤ q → ∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IntegrableOn u Ω volume →
      eLorentzNorm u (dotBVSobolevExp N) q (volume.restrict (Ω : Set _)) ≤
        C * (eLpNorm u 1 (volume.restrict (Ω : Set _)) + totalVariationOn volume Ω u) := by
  obtain ⟨C, hCtop, hC⟩ := exists_eLorentzNorm_oneStar_q_le_bv_of_isBoundedLipschitzDomain hN hΩ
  exact ⟨C, hCtop, fun hq u hu ↦ hC _ hq u hu⟩

/-- **Lemma 1.7 (`BV.tex`, `N ≥ 2`).** $\dot{BV}(\mathbb{R}^N)$ embeds continuously into
$L^{1^\ast, 1}(\mathbb{R}^N)$ (and hence into $L^{1^\ast, q}(\mathbb{R}^N)$ for
$1 \le q \le \infty$). -/
theorem dotBV_lorentz_embedding {N : ℕ} [NeZero N] (hN : 2 ≤ N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (u : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    eLorentzNorm (u : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume ≤
      dotBVSobolevSharpConst (volume : Measure (EuclideanSpace ℝ (Fin N))) * ‖u‖ₑ ∧
      MemLorentz (u : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    simpa [finrank_euclideanSpace_fin] using hN
  have hnorm := DotBV.eLorentzNorm_oneStar_le hd hq u
  have hmem := DotBV.memLorentz_oneStar hd hq u
  simpa [finrank_euclideanSpace_fin] using And.intro hnorm hmem

/-- **Lemma 1.7 (`BV.tex`, `N = 1`).** On $\mathbb{R}$, every locally integrable function vanishing
at infinity satisfies $\|u\|_{L^\infty(\mathbb{R})} \le \frac{1}{2}|Du|(\mathbb{R})$. -/
theorem dotBV_lInf_embedding_dim_one {u : ℝ → ℝ} (hu_loc : LocallyIntegrable u volume)
    (hu_van : VanishesAtInfinity u volume) :
    eLpNorm u ∞ volume ≤ ENNReal.ofReal (1 / 2) * totalVariationOn volume ⊤ u :=
  Real.eLpNorm_top_le_half_totalVariationOn hu_loc hu_van

/-- **Property 1 (`BV.tex`, eq. `(1.16)`).** Each scaling-translation operator `g[j, y]` is a
linear isometry on $\dot{BV}(\mathbb{R}^N)$ and preserves the $L^{1^\ast, q}(\mathbb{R}^N)$
functional for all $N \ge 2$ and $q \in [0, \infty]$. -/
theorem scaleShift_isometry_dotBV_and_lorentz {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j : ℤ)
    (y : EuclideanSpace ℝ (Fin N)) (q : ℝ≥0∞)
    (u : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    ‖DotBV.scaleShift j y u‖ = ‖u‖ ∧
      eLorentzNorm (DotBV.scaleShift j y u : EuclideanSpace ℝ (Fin N) → ℝ)
        (dotBVSobolevExp N) q volume =
      eLorentzNorm (u : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume := by
  refine ⟨(DotBV.scaleShift j y).norm_map u, ?_⟩
  have hae := DotBV.scaleShift_apply_ae (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) j y u
  rw [eLorentzNorm_congr_ae hae]
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  have h1star : (N : ℝ) / (dotBVSobolevExp N).toReal = (N : ℝ) - 1 := by
    rw [toReal_dotBVSobolevExp]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    field_simp [hN0, hN1]
  have hpow : ((2 : ℝ) ^ j) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) /
      (dotBVSobolevExp N).toReal) = (2 : ℝ) ^ (((N : ℤ) - 1) * j) := by
    rw [hd, h1star, ← Real.rpow_intCast (2 : ℝ) j, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_intCast (2 : ℝ)]
    congr 1
    push_cast
    ring
  have hscale := eLorentzNorm_mul_comp_sub_smul (V := EuclideanSpace ℝ (Fin N))
    (volume : Measure (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℝ) h2pos y
    (dotBVSobolevExp_ne_zero hN) (dotBVSobolevExp_ne_top N) q
  rw [hpow] at hscale
  rw [hd, dotBVScaleShiftFun_def]
  exact hscale

/-- **Property 2 (`BV.tex`, eq. `(1.17)`).** Postcomposition with a globally $L$-Lipschitz
function `g : ℝ → ℝ` satisfying `g 0 = 0` preserves `MemDotBV` and satisfies
`|D(g ∘ u)|(ℝ^N) ≤ L * |Du|(ℝ^N)`. -/
theorem lipschitz_comp_memDotBV {N : ℕ} {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hg0 : g 0 = 0) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemDotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) u) :
    MemDotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) (g ∘ u) ∧
      totalVariationOn volume ⊤ (g ∘ u) ≤ L * totalVariationOn volume ⊤ u :=
  ⟨hu.comp_lipschitz hg hg0,
    totalVariationOn_comp_lipschitz_le (hu.locallyIntegrable.locallyIntegrableOn _) hg⟩

end Prelims

end Papers.arxiv_2112_02327

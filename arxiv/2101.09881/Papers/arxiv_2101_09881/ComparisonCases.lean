module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09881.ATAStableFiniteness
public import Papers.arxiv_2101_09881.NestedCornerCuntz

/-!
# Stage-1 Pullback and Purely Positive Target Case (Case I)

Reusable cut-down scaling, Stage-1 $\mathrm{ATA}\mathcal{P}$ pushforward-comparison-pullback,
orthogonal cut-down recombination, and the purely positive target subcase (Case I) of Theorems 3.1
and 3.2 of `arXiv:2101.09881v1`, formalized in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».eventually_stageOne_cutDown_le_sum`: unified Stage-1 comparison
  pushforward and asymptotic-morphism pullback along $\alpha : A \to_{\mathrm{CP}} B$ and
  $\beta_n : B \to_{\mathrm{CP}} A$.
- `Papers.«arxiv-2101.09881».ofLevelOne_cutDown_orthog_recombine`: recombination of orthogonal
  $\gamma_n$ and $\beta_n \circ \alpha$ cut-downs in $\mathrm{W}(A)$.
- `Papers.«arxiv-2101.09881».levelOne_cutDown_le_sum_caseI`: Case I of the unified
  $(r, k, l)$-comparison pullback for simple unital $A \in \mathrm{ATA}\mathcal{P}$.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`
(`main.tex`).
- Section 3, Theorem 3.1 (`\label{thm:3.1}`, Case I lines 206--254) and Theorem 3.2
  (`\label{thm:3.2}`, Case I lines 611--682).
-/

public section
noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder Matrix Topology

universe u

namespace Papers.arxiv_2101_09881

section ComparisonHelpers

/-- Monotonicity of level-$1$ Cuntz classes with respect to decreasing the cut-down threshold:
$\varepsilon_1 \le \varepsilon_2 \implies \langle (a - \varepsilon_2)_+ \rangle \le
\langle (a - \varepsilon_1)_+ \rangle$. -/
theorem ofLevelOne_cutDown_mono {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε₂ a)
        (CStarAlgebra.cutDown_nonneg ε₂ a) ≤
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε₁ a)
        (CStarAlgebra.cutDown_nonneg ε₁ a) := by
  rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff]
  have hcut : CStarAlgebra.cutDown ε₂ a =
      CStarAlgebra.cutDown (ε₂ - ε₁) (CStarAlgebra.cutDown ε₁ a) := by
    rw [CStarAlgebra.cutDown_cutDown a hε₁ (sub_nonneg.mpr hε)]; congr 1; ring
  rw [hcut]
  exact CStarAlgebra.cuntzSubequiv_cutDown (CStarAlgebra.cutDown_nonneg ε₁ a) (sub_nonneg.mpr hε)

/-- Positive real scalar multiplication preserves level-$1$ Cuntz classes in $\mathrm{W}(A)$. -/
theorem ofLevelOne_smul_eq {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {c : ℝ} (hc : 0 < c) {a : A} (ha : 0 ≤ a) :
    CuntzSemigroup.ofLevelOne (c • a) (smul_nonneg hc.le ha) =
      CuntzSemigroup.ofLevelOne a ha := by
  rw [CuntzSemigroup.ofLevelOne_eq_ofLevelOne_iff]
  let z : ℂ := (Real.sqrt c : ℂ)
  have hz0 : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  have hz_sq : ‖z‖ ^ 2 = c := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c), Real.sq_sqrt hc.le]
  simpa only [hz_sq] using (CStarAlgebra.cuntzEquiv_norm_sq_smul ha hz0).symm

/-- Functional cut-down of a $*$-projection $p$ at threshold $0 \le \mu < 1$ equals
$(1 - \mu) \cdot p$. -/
theorem cutDown_proj_eq_smul {A : Type*} [NonUnitalCStarAlgebra A]
    {p : A} (hp : IsStarProjection p) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    CStarAlgebra.cutDown μ p = (1 - μ) • p := by
  have hp_sa : IsSelfAdjoint p := hp.isSelfAdjoint
  have hspec : ∀ t ∈ quasispectrum ℝ p, t = 0 ∨ t = 1 := fun t ht ↦ by
    have hidem : cfcₙ (fun t : ℝ ↦ t * t - t) p = 0 := by
      rw [cfcₙ_sub (fun t : ℝ ↦ t * t) (fun t : ℝ ↦ t) p (by fun_prop) (by simp)
        continuousOn_id rfl,
        cfcₙ_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) p continuousOn_id rfl continuousOn_id rfl,
        cfcₙ_id' ℝ p hp_sa, hp.isIdempotentElem.eq, sub_self]
    have hle := (norm_cfcₙ_le_iff (fun t : ℝ ↦ t * t - t) p 0 (by fun_prop) (by simp) hp_sa).mp
      (by rw [hidem, norm_zero]) t ht
    rw [Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hle
    have hmul : t * (t - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hp_id := cfcₙ_id' ℝ p hp_sa
  nth_rw 2 [← hp_id]
  rw [CStarAlgebra.cutDown_def,
    ← cfcₙ_smul (1 - μ) (fun t : ℝ ↦ t) p continuousOn_id rfl]
  refine cfcₙ_congr fun t ht ↦ ?_
  rcases hspec t ht with rfl | rfl
  · simp [CStarAlgebra.cutFun_zero_of_nonneg hμ0]
  · change max (1 - μ) 0 = (1 - μ) * 1
    rw [max_eq_left (by linarith), mul_one]

/-- Unpacks $k \langle a \rangle \le l \langle b \rangle$ ($l \le k$) in $\mathrm{W}(A)$ into a
square matrix witness $V \in \mathrm{M}_k(A)$ with
$\|V \mathrm{diag}(b \otimes 1_l, 0 \otimes 1_{k-l}) V^* -
\mathrm{diag}(a \otimes 1_k)\| < \delta_0$. -/
theorem exists_diag_compression_of_nsmul_ofLevelOne_le
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {k l : ℕ} (hlk : l ≤ k) {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : k • CuntzSemigroup.ofLevelOne a ha ≤ l • CuntzSemigroup.ofLevelOne b hb)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ V : CStarMatrix (Fin k) (Fin k) A,
      ‖V * CStarMatrix.ofMatrix (Matrix.diagonal fun j : Fin k ↦
          if j.val < l then b else 0) * V.conjTranspose -
        CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ a)‖ < δ₀ := by
  classical
  let u : Fin k → A := fun _ ↦ a
  let v : Fin k → A := fun j ↦ if j.val < l then b else 0
  have hv : ∀ j : Fin k, 0 ≤ v j := fun j ↦ by
    dsimp [v]; split_ifs
    · exact hb
    · exact le_rfl
  have hsum_u : (∑ i : Fin k, CuntzSemigroup.ofLevelOne (u i) ha) =
      k • CuntzSemigroup.ofLevelOne a ha := by
    simp [u, Finset.sum_const, Finset.card_univ]
  have hsum_v : (∑ j : Fin k, CuntzSemigroup.ofLevelOne (v j) (hv j)) =
      l • CuntzSemigroup.ofLevelOne b hb := by
    have hsplit : (∑ j : Fin k, CuntzSemigroup.ofLevelOne (v j) (hv j)) =
        ∑ j : Fin k, if j.val < l then CuntzSemigroup.ofLevelOne b hb else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [v]; split_ifs <;> simp
    rw [hsplit, ← Finset.sum_filter, Finset.sum_const]
    have hcard : (Finset.univ.filter fun j : Fin k ↦ j.val < l).card = l :=
      (Finset.card_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_range.mp hx) hlk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)).trans
        (Finset.card_range l)
    rw [hcard]
  exact exists_cstarMatrix_compression_of_sum_ofLevelOne_le (fun _ ↦ ha) hv
    (hsum_u.trans_le (hle.trans_eq hsum_v.symm)) hδ₀

private lemma cutDown_le_self_of_nonneg {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {z : A} (hz : 0 ≤ z) {μ : ℝ} (hμ : 0 ≤ μ) :
    CStarAlgebra.cutDown μ z ≤ z := by
  rw [CStarAlgebra.cutDown_def]
  conv_rhs => rw [← cfcₙ_id' ℝ z hz.isSelfAdjoint]
  refine cfcₙ_mono (fun t ht ↦ ?_) (CStarAlgebra.continuous_cutFun μ).continuousOn
    continuousOn_id (CStarAlgebra.cutFun_zero_of_nonneg hμ) rfl
  exact max_le (sub_le_self t hμ) (quasispectrum_nonneg_of_nonneg z hz t ht)

/-- Recombines orthogonal cut-downs $\langle (\gamma(x) - 2\tau)_+ \rangle +
\langle (\beta(\alpha(x)) - 2\tau)_+ \rangle \le \langle x \rangle$ for any contractive positive
$x \in A_+$ with $\|x - \gamma(x) - \beta(\alpha(x))\| \le \tau$. -/
theorem ofLevelOne_cutDown_orthog_recombine
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (α : A →CP B) (β_map : B →CP A) (γ_map : A →CP A)
    (hαc : IsContractiveCP α)
    (he_proj : IsStarProjection (γ_map 1)) (hf_proj : IsStarProjection (β_map 1))
    (hef0 : γ_map 1 * β_map 1 = 0)
    {x : A} (hx : 0 ≤ x) (hx1 : ‖x‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (hrem : ‖x - γ_map x - β_map (α x)‖ ≤ τ) :
    CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (γ_map x))
        (CStarAlgebra.cutDown_nonneg (2 * τ) (γ_map x)) +
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (β_map (α x)))
        (CStarAlgebra.cutDown_nonneg (2 * τ) (β_map (α x))) ≤
      CuntzSemigroup.ofLevelOne x hx := by
  have hx_le1 : x ≤ (1 : A) := by
    have h1 := hx.isSelfAdjoint.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at h1
    exact h1.trans (smul_le_of_le_one_left zero_le_one hx1)
  have hαx_le1 : α x ≤ (1 : B) := by
    have h1 := (map_nonneg α hx).isSelfAdjoint.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at h1
    exact h1.trans (smul_le_of_le_one_left zero_le_one ((hαc x).trans hx1))
  have hγx_le : γ_map x ≤ (1 : ℝ) • γ_map 1 := by
    rw [one_smul]; exact OrderHomClass.mono γ_map hx_le1
  have hβx_le : β_map (α x) ≤ (1 : ℝ) • β_map 1 := by
    rw [one_smul]; exact OrderHomClass.mono β_map hαx_le1
  let u₁ := CStarAlgebra.cutDown (2 * τ) (γ_map x)
  let u₂ := CStarAlgebra.cutDown (2 * τ) (β_map (α x))
  have hu₁_mem : u₁ ∈ he_proj.corner :=
    mem_corner_of_nonneg_le_smul he_proj (CStarAlgebra.cutDown_nonneg _ _) zero_le_one
      ((cutDown_le_self_of_nonneg (map_nonneg γ_map hx) (by positivity)).trans hγx_le)
  have hu₂_mem : u₂ ∈ hf_proj.corner :=
    mem_corner_of_nonneg_le_smul hf_proj (CStarAlgebra.cutDown_nonneg _ _) zero_le_one
      ((cutDown_le_self_of_nonneg (map_nonneg β_map (map_nonneg α hx)) (by positivity)).trans
        hβx_le)
  have hγx_mem : γ_map x ∈ he_proj.corner :=
    mem_corner_of_nonneg_le_smul he_proj (map_nonneg γ_map hx) zero_le_one hγx_le
  have hβx_mem : β_map (α x) ∈ hf_proj.corner :=
    mem_corner_of_nonneg_le_smul hf_proj (map_nonneg β_map (map_nonneg α hx)) zero_le_one hβx_le
  have hright_e {z : A} (hz : z ∈ he_proj.corner) : z * γ_map 1 = z := by
    have h := he_proj.mem_corner_iff.mp hz
    calc z * γ_map 1 = (γ_map 1 * z * γ_map 1) * γ_map 1 := by nth_rw 1 [← h]
      _ = γ_map 1 * z * (γ_map 1 * γ_map 1) := by noncomm_ring
      _ = z := by rw [he_proj.isIdempotentElem.eq, h]
  have hleft_f {z : A} (hz : z ∈ hf_proj.corner) : β_map 1 * z = z := by
    have h := hf_proj.mem_corner_iff.mp hz
    calc β_map 1 * z = β_map 1 * (β_map 1 * z * β_map 1) := by nth_rw 1 [← h]
      _ = (β_map 1 * β_map 1) * z * β_map 1 := by noncomm_ring
      _ = z := by rw [hf_proj.isIdempotentElem.eq, h]
  have hu₁₂ : u₁ * u₂ = 0 := by
    calc u₁ * u₂ = (u₁ * γ_map 1) * (β_map 1 * u₂) := by rw [hright_e hu₁_mem, hleft_f hu₂_mem]
      _ = u₁ * (γ_map 1 * β_map 1) * u₂ := by noncomm_ring
      _ = 0 := by rw [hef0, mul_zero, zero_mul]
  have hγβ0 : γ_map x * β_map (α x) = 0 := by
    calc γ_map x * β_map (α x)
        = (γ_map x * γ_map 1) * (β_map 1 * β_map (α x)) := by
          rw [hright_e hγx_mem, hleft_f hβx_mem]
      _ = γ_map x * (γ_map 1 * β_map 1) * β_map (α x) := by noncomm_ring
      _ = 0 := by rw [hef0, mul_zero, zero_mul]
  have hcut_add : CStarAlgebra.cutDown (2 * τ) (γ_map x + β_map (α x)) = u₁ + u₂ := by
    dsimp [u₁, u₂]
    rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
    exact CStarAlgebra.cfcₙ_add_of_mul_eq_zero (map_nonneg γ_map hx).isSelfAdjoint
      (map_nonneg β_map (map_nonneg α hx)).isSelfAdjoint hγβ0
      (CStarAlgebra.continuous_cutFun (2 * τ))
      (CStarAlgebra.cutFun_zero_of_nonneg (by positivity))
  have hsum_eq : CuntzSemigroup.ofLevelOne u₁ (CStarAlgebra.cutDown_nonneg _ _) +
      CuntzSemigroup.ofLevelOne u₂ (CStarAlgebra.cutDown_nonneg _ _) =
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (γ_map x + β_map (α x)))
        (CStarAlgebra.cutDown_nonneg _ _) := by
    have hsub : (⟨u₁ + u₂, add_nonneg (CStarAlgebra.cutDown_nonneg _ _)
        (CStarAlgebra.cutDown_nonneg _ _)⟩ : {w : A // 0 ≤ w}) =
        ⟨CStarAlgebra.cutDown (2 * τ) (γ_map x + β_map (α x)),
          CStarAlgebra.cutDown_nonneg _ _⟩ :=
      Subtype.ext hcut_add.symm
    rw [← CuntzSemigroup.ofLevelOne_add_eq_of_mul_eq_zero _ _ hu₁₂]
    exact congrArg (fun z : {w : A // 0 ≤ w} ↦ CuntzSemigroup.ofLevelOne z.1 z.2) hsub
  rw [hsum_eq, CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff]
  have hcut_split : CStarAlgebra.cutDown (2 * τ) (γ_map x + β_map (α x)) =
      CStarAlgebra.cutDown τ (CStarAlgebra.cutDown τ (γ_map x + β_map (α x))) := by
    rw [CStarAlgebra.cutDown_cutDown _ hτ.le hτ.le]; congr 1; ring
  have hrem_rev : ‖(γ_map x + β_map (α x)) - x‖ ≤ τ := by
    rw [norm_sub_rev, ← sub_sub]; exact hrem
  rw [hcut_split]
  exact (CStarAlgebra.cuntzSubequiv_cutDown (CStarAlgebra.cutDown_nonneg _ _) hτ.le).trans
    (cuntzSubequiv_cutDown_of_norm_sub_le
      (add_nonneg (map_nonneg γ_map hx) (map_nonneg β_map (map_nonneg α hx)))
      hx hτ.le hrem_rev)

/-- Unified Stage-1 pushforward-comparison-pullback: pushes $k \langle a_0 \rangle \le
l \langle b_i \rangle$ along $\alpha : A \to_{\mathrm{CP}} B$, applies $(r, k, l)$-comparison in
$\mathrm{W}(B)$, and pulls the resulting sum inequality back along $\beta_n : B \to_{\mathrm{CP}} A$
with target cut-down $\mu \ge 0$. -/
theorem eventually_stageOne_cutDown_le_sum
    {r k l : ℕ}
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hB_comp : ∀ (x : CuntzSemigroup B) (y : Fin r → CuntzSemigroup B),
      (∀ i, k • x ≤ l • y i) → x ≤ ∑ i, y i)
    {a₀ : A} (ha₀ : 0 ≤ a₀) {b : Fin r → A} (hb : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ‖b i‖ ≤ 1)
    (V : Fin r → CStarMatrix (Fin k) (Fin k) A)
    {δ₀ η μ : ℝ} (hδ₀ : 0 < δ₀) (hη : 0 < η) (hμ : 0 ≤ μ)
    (hη_V : ∀ i, 2 * (k : ℝ) ^ 2 * (k : ℝ) * (‖V i‖ + 1) ^ 2 * η ≤ δ₀)
    (hμ_V : ∀ i, ((k : ℝ) * (k : ℝ) * ‖V i‖) ^ 2 * (k : ℝ) * μ ≤ 2 * δ₀)
    (hV : ∀ i, ‖V i * CStarMatrix.ofMatrix (Matrix.diagonal fun j : Fin k ↦
        if j.val < l then b i else 0) * (V i).conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ a₀)‖ < δ₀)
    {F : Finset A} (h0F : (0 : A) ∈ F) (hbF : ∀ i, b i ∈ F)
    (hVF : ∀ i p q, V i p q ∈ F) (hVbF : ∀ i p q, V i p q * b i ∈ F)
    (hVstarF : ∀ i p q, star (V i p q) ∈ F)
    (α : A →CP B) (β : ℕ → B →CP A) (hαc : IsContractiveCP α) (hαemb : IsApproxEmbedding α F η)
    (hβc : ∀ n, IsContractiveCP (β n))
    (hβmul : ∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (10 * δ₀) (β n (α a₀)))
        (CStarAlgebra.cutDown_nonneg (10 * δ₀) (β n (α a₀))) ≤
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown μ (β n (α (b i))))
        (CStarAlgebra.cutDown_nonneg μ (β n (α (b i)))) := by
  classical
  have hB_sum : CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (6 * δ₀) (α a₀))
      (CStarAlgebra.cutDown_nonneg (6 * δ₀) (α a₀)) ≤
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown μ (α (b i)))
        (CStarAlgebra.cutDown_nonneg μ (α (b i))) := by
    refine hB_comp _ _ fun i ↦ ?_
    have hVα := norm_map_cstarMatrix_diag_compression_lt (V i) (fun _ : Fin k ↦ a₀)
      (fun j : Fin k ↦ if j.val < l then b i else 0)
      (fun j ↦ by
        split_ifs
        · exact hb1 i
        · simp)
      (fun p q ↦ hVF i p q)
      (fun j ↦ by
        split_ifs
        · exact hbF i
        · exact h0F)
      (fun p q ↦ by
        split_ifs
        · exact hVbF i p q
        · simp [h0F])
      (fun p q ↦ hVstarF i p q)
      hη (hη_V i) α hαc hαemb (hV i)
    have hnorm_map : ‖(V i).map α‖ ≤ ‖V i‖ := hαc.norm_map_cstarMatrix_le k (V i)
    have hμ_map : ((k : ℝ) * (k : ℝ) * ‖(V i).map α‖) ^ 2 * (k : ℝ) * μ ≤ 2 * δ₀ := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)) hμ).trans (hμ_V i)
      exact mul_le_mul_of_nonneg_left hnorm_map (by positivity)
    have hpush := sum_ofLevelOne_cutDown_map_le_sum_cutDown_of_diag_compression
      (idCP B) (fun _ ↦ le_rfl) ((V i).map α)
      (fun _ ↦ map_nonneg α ha₀)
      (fun j ↦ map_nonneg α (by
        split_ifs
        · exact hb i
        · exact le_rfl))
      (by positivity : 0 < 2 * δ₀) hμ hVα (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (by rw [mul_zero]; positivity :
        (k : ℝ) ^ 2 * (k : ℝ) * (‖(V i).map α‖ + 1) * (0 : ℝ) ≤ 2 * δ₀) hμ_map
    have hlhs : (∑ _ : Fin k, CuntzSemigroup.ofLevelOne
        (CStarAlgebra.cutDown (3 * (2 * δ₀)) (idCP B (α a₀)))
        (CStarAlgebra.cutDown_nonneg (3 * (2 * δ₀)) (idCP B (α a₀)))) =
        k • CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (6 * δ₀) (α a₀))
          (CStarAlgebra.cutDown_nonneg (6 * δ₀) (α a₀)) := by
      have h6 : 3 * (2 * δ₀) = 6 * δ₀ := by ring
      simp [h6, Finset.sum_const, Finset.card_univ]
    have hcut0 : CStarAlgebra.cutDown μ (0 : B) = 0 :=
      (CStarAlgebra.cutDown_eq_zero_iff le_rfl hμ).mpr (by simp [hμ])
    have hrhs : (∑ j : Fin k, CuntzSemigroup.ofLevelOne
        (CStarAlgebra.cutDown μ (idCP B (α (if j.val < l then b i else 0))))
        (CStarAlgebra.cutDown_nonneg μ _)) ≤
        l • CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown μ (α (b i)))
          (CStarAlgebra.cutDown_nonneg μ (α (b i))) := by
      have hsplit : (∑ j : Fin k, CuntzSemigroup.ofLevelOne
          (CStarAlgebra.cutDown μ (idCP B (α (if j.val < l then b i else 0))))
          (CStarAlgebra.cutDown_nonneg μ _)) =
          ∑ j : Fin k, if j.val < l then
            CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown μ (α (b i)))
              (CStarAlgebra.cutDown_nonneg μ (α (b i))) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          split_ifs
          · simp
          · exact (CuntzSemigroup.ofLevelOne_eq_zero_iff _).mpr (by simp [hcut0])
      rw [hsplit, ← Finset.sum_filter, Finset.sum_const]
      have hcard : (Finset.univ.filter fun j : Fin k ↦ j.val < l).card ≤ l := by
        calc (Finset.univ.filter fun j : Fin k ↦ j.val < l).card
            ≤ (Finset.image Fin.val (Finset.univ.filter fun j : Fin k ↦ j.val < l)).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).ge
          _ ≤ (Finset.range l).card := Finset.card_le_card fun x hx ↦ by
              rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          _ = l := Finset.card_range l
      exact nsmul_le_nsmul_left (CuntzSemigroup.zero_le _) hcard
    rw [← hlhs]; exact hpush.trans hrhs
  obtain ⟨W, hW⟩ := exists_cstarMatrix_compression_of_sum_ofLevelOne_le
    (fun _ : Fin 1 ↦ CStarAlgebra.cutDown_nonneg (6 * δ₀) (α a₀))
    (fun i : Fin r ↦ CStarAlgebra.cutDown_nonneg μ (α (b i)))
    (by simpa [Finset.sum_const] using hB_sum) hδ₀
  let σ : ℝ := δ₀ / (((1 : ℝ) * (r : ℝ) * ‖W‖) ^ 2 * (r : ℝ) + 1)
  have hσ : 0 < σ := by positivity
  have hσ_small : ((1 : ℝ) * (r : ℝ) * ‖W‖) ^ 2 * (r : ℝ) * σ ≤ δ₀ := by
    have hden : 0 < ((1 : ℝ) * (r : ℝ) * ‖W‖) ^ 2 * (r : ℝ) + 1 := by positivity
    calc ((1 : ℝ) * (r : ℝ) * ‖W‖) ^ 2 * (r : ℝ) * σ
        ≤ (((1 : ℝ) * (r : ℝ) * ‖W‖) ^ 2 * (r : ℝ) + 1) * σ := by nlinarith [hσ.le]
      _ = δ₀ := by dsimp [σ]; field_simp
  have hev_pull := eventually_sum_ofLevelOne_cutDown_map_le_sum_cutDown β hβc hβmul W
    (fun _ : Fin 1 ↦ CStarAlgebra.cutDown_nonneg (6 * δ₀) (α a₀))
    (fun i : Fin r ↦ CStarAlgebra.cutDown_nonneg μ (α (b i)))
    hδ₀ hσ.le hW (by simpa using hσ_small)
  have hev_comm_a := eventually_cutDown_map_sub_lt β hβc hβmul
    (map_nonneg α ha₀) (by positivity : 0 ≤ 6 * δ₀) hδ₀
  have hev_comm_b : ∀ᶠ n in atTop, ∀ i : Fin r,
      ‖β n (CStarAlgebra.cutDown μ (α (b i))) -
        CStarAlgebra.cutDown μ (β n (α (b i)))‖ < σ :=
    Filter.eventually_all.mpr fun i ↦ eventually_cutDown_map_sub_lt β hβc hβmul
      (map_nonneg α (hb i)) hμ hσ
  filter_upwards [hev_pull, hev_comm_a, hev_comm_b] with n hn_pull hn_comm_a hn_comm_b
  have h1 : CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (10 * δ₀) (β n (α a₀)))
      (CStarAlgebra.cutDown_nonneg (10 * δ₀) (β n (α a₀))) ≤
      CuntzSemigroup.ofLevelOne
        (CStarAlgebra.cutDown (3 * δ₀) (β n (CStarAlgebra.cutDown (6 * δ₀) (α a₀))))
        (CStarAlgebra.cutDown_nonneg (3 * δ₀) _) := by
    rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff]
    have hcut_eq : CStarAlgebra.cutDown (10 * δ₀) (β n (α a₀)) =
        CStarAlgebra.cutDown (4 * δ₀) (CStarAlgebra.cutDown (6 * δ₀) (β n (α a₀))) := by
      rw [CStarAlgebra.cutDown_cutDown _ (by positivity) (by positivity)]; congr 1; ring
    have hnorm_bd :
        ‖CStarAlgebra.cutDown (6 * δ₀) (β n (α a₀)) -
          CStarAlgebra.cutDown (3 * δ₀) (β n (CStarAlgebra.cutDown (6 * δ₀) (α a₀)))‖ ≤
        4 * δ₀ := by
      let x₁ := CStarAlgebra.cutDown (6 * δ₀) (β n (α a₀))
      let x₂ := β n (CStarAlgebra.cutDown (6 * δ₀) (α a₀))
      let x₃ := CStarAlgebra.cutDown (3 * δ₀) x₂
      have htri : ‖x₁ - x₃‖ ≤ ‖x₁ - x₂‖ + ‖x₂ - x₃‖ := by
        rw [show x₁ - x₃ = (x₁ - x₂) + (x₂ - x₃) by abel]; exact norm_add_le _ _
      have h12 : ‖x₁ - x₂‖ ≤ δ₀ := by rw [norm_sub_rev]; exact hn_comm_a.le
      have h23 : ‖x₂ - x₃‖ ≤ 3 * δ₀ := by
        rw [norm_sub_rev]
        exact CStarAlgebra.norm_cutDown_sub_self_le
          (map_nonneg (β n) (CStarAlgebra.cutDown_nonneg _ _)) (by positivity)
      linarith
    rw [hcut_eq]
    exact cuntzSubequiv_cutDown_of_norm_sub_le
      (CStarAlgebra.cutDown_nonneg _ _) (CStarAlgebra.cutDown_nonneg _ _)
      (by positivity : 0 ≤ 4 * δ₀) hnorm_bd
  have h2 : (∑ i : Fin r, CuntzSemigroup.ofLevelOne
      (CStarAlgebra.cutDown σ (β n (CStarAlgebra.cutDown μ (α (b i)))))
      (CStarAlgebra.cutDown_nonneg σ _)) ≤
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown μ (β n (α (b i))))
        (CStarAlgebra.cutDown_nonneg μ (β n (α (b i)))) :=
    Finset.sum_le_sum fun i _ ↦ (CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff _ _).mpr
      (cuntzSubequiv_cutDown_of_norm_sub_le
        (map_nonneg (β n) (CStarAlgebra.cutDown_nonneg _ _))
        (CStarAlgebra.cutDown_nonneg _ _) hσ.le (hn_comm_b i).le)
  have hpull' : CuntzSemigroup.ofLevelOne
      (CStarAlgebra.cutDown (3 * δ₀) (β n (CStarAlgebra.cutDown (6 * δ₀) (α a₀))))
      (CStarAlgebra.cutDown_nonneg (3 * δ₀) _) ≤
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne
        (CStarAlgebra.cutDown σ (β n (CStarAlgebra.cutDown μ (α (b i)))))
        (CStarAlgebra.cutDown_nonneg σ _) := by
    simpa [Finset.sum_const] using hn_pull
  exact h1.trans (hpull'.trans h2)

/-- Finite set of transformed matrix entries $\{f(i, M_i(p, q)) : i < r,\, p, q < k\}$. -/
def cstarMatrixEntryFinset {A : Type*} [DecidableEq A] {r k : ℕ}
    (M : Fin r → CStarMatrix (Fin k) (Fin k) A) (f : Fin r → A → A) : Finset A :=
  Finset.univ.biUnion fun i : Fin r ↦
    Finset.univ.biUnion fun p : Fin k ↦
      Finset.univ.image fun q : Fin k ↦ f i (M i p q)

/-- Every entry $f(i, M_i(p, q))$ belongs to `cstarMatrixEntryFinset M f`. -/
theorem mem_cstarMatrixEntryFinset {A : Type*} [DecidableEq A] {r k : ℕ}
    (M : Fin r → CStarMatrix (Fin k) (Fin k) A) (f : Fin r → A → A)
    (i : Fin r) (p q : Fin k) :
    f i (M i p q) ∈ cstarMatrixEntryFinset M f :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
      Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩⟩

end ComparisonHelpers

section PurelyPositiveTargetCase

/-- Purely positive target comparison pullback: if $a, b_0, \dots, b_{r-1} \in A_+$ are contractive,
$b_{i_0}$ is purely positive for some $i_0 < r$, and $k \langle a \rangle \le l \langle b_i \rangle$
($l < k$) for all $i < r$ in $A \in \mathrm{ATA}\mathcal{P}'$, then
$\langle (a - \varepsilon)_+ \rangle \le \sum_{i < r} \langle b_i \rangle$. -/
theorem levelOne_cutDown_le_sum_caseI
    {P' : CStarProperty.{u}}
    {r k l : ℕ} (hr : 1 ≤ r) (hlk : l < k)
    (hP'_comp : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], P' B →
      ∀ (x : CuntzSemigroup B) (y : Fin r → CuntzSemigroup B),
        (∀ i, k • x ≤ l • y i) → x ≤ ∑ i, y i)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P' A)
    {a : A} (ha : 0 ≤ a) (ha1 : ‖a‖ ≤ 1)
    {b : Fin r → A} (hb : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ‖b i‖ ≤ 1)
    (hle : ∀ i : Fin r,
      k • CuntzSemigroup.ofLevelOne a ha ≤ l • CuntzSemigroup.ofLevelOne (b i) (hb i))
    {i₀ : Fin r} (hb_pp : IsPurelyPositive (b i₀))
    {ε : ℝ} (hε : 0 < ε) :
    CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε a)
        (CStarAlgebra.cutDown_nonneg ε a) ≤
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne (b i) (hb i) := by
  classical
  let δ : ℝ := ε / 20
  have hδ : 0 < δ := by positivity
  choose V hV using fun i : Fin r ↦
    exists_diag_compression_of_nsmul_ofLevelOne_le hlk.le ha (hb i) (hle i) hδ
  let MV₁ : ℝ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i ↦
    ((k : ℝ) * (k : ℝ) * ‖V i‖) ^ 2 * (k : ℝ)
  have hMV₁_ge : ∀ i : Fin r, ((k : ℝ) * (k : ℝ) * ‖V i‖) ^ 2 * (k : ℝ) ≤ MV₁ := fun i ↦
    Finset.le_sup' (fun j ↦ ((k : ℝ) * (k : ℝ) * ‖V j‖) ^ 2 * (k : ℝ)) (Finset.mem_univ i)
  have hMV₁_nn : 0 ≤ MV₁ := le_trans (by positivity) (hMV₁_ge ⟨0, hr⟩)
  let τ : ℝ := min (δ / 2) (δ / (MV₁ + 1))
  have hτ : 0 < τ := lt_min (half_pos hδ) (div_pos hδ (by positivity))
  have hτ_le_δ2 : τ ≤ δ / 2 := min_le_left _ _
  obtain ⟨d, hd, hd0, _, _, _, hd_sum⟩ :=
    exists_pos_orthog_cutDown_of_isPurelyPositive hb_pp hτ
  have hτ_V : ∀ i : Fin r, ((k : ℝ) * (k : ℝ) * ‖V i‖) ^ 2 * (k : ℝ) * (2 * τ) ≤ 2 * δ :=
    fun i ↦ by
      have h1 : τ ≤ δ / (MV₁ + 1) := min_le_right _ _
      have h2 : ((k : ℝ) * (k : ℝ) * ‖V i‖) ^ 2 * (k : ℝ) * τ ≤ δ := by
        calc ((k : ℝ) * (k : ℝ) * ‖V i‖) ^ 2 * (k : ℝ) * τ
            ≤ (MV₁ + 1) * (δ / (MV₁ + 1)) := by
              refine mul_le_mul ?_ h1 hτ.le (by positivity)
              linarith [hMV₁_ge i]
          _ = δ := by field_simp
      linarith
  let MV₂ : ℝ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i ↦
    2 * (k : ℝ) ^ 2 * (k : ℝ) * (‖V i‖ + 1) ^ 2
  have hMV₂_ge : ∀ i : Fin r, 2 * (k : ℝ) ^ 2 * (k : ℝ) * (‖V i‖ + 1) ^ 2 ≤ MV₂ := fun i ↦
    Finset.le_sup' (fun j ↦ 2 * (k : ℝ) ^ 2 * (k : ℝ) * (‖V j‖ + 1) ^ 2) (Finset.mem_univ i)
  have hMV₂_nn : 0 ≤ MV₂ := le_trans (by positivity) (hMV₂_ge ⟨0, hr⟩)
  let η : ℝ := min τ (δ / (MV₂ + 1))
  have hη : 0 < η := lt_min hτ (div_pos hδ (by positivity))
  have hη_le_τ : η ≤ τ := min_le_left _ _
  have hη_le_δ : η ≤ δ := hη_le_τ.trans (hτ_le_δ2.trans (by linarith))
  have hη_V : ∀ i : Fin r, 2 * (k : ℝ) ^ 2 * (k : ℝ) * (‖V i‖ + 1) ^ 2 * η ≤ δ := fun i ↦ by
    have h1 : η ≤ δ / (MV₂ + 1) := min_le_right _ _
    calc 2 * (k : ℝ) ^ 2 * (k : ℝ) * (‖V i‖ + 1) ^ 2 * η
        ≤ (MV₂ + 1) * (δ / (MV₂ + 1)) :=
          mul_le_mul (by linarith [hMV₂_ge i]) h1 hη.le (by positivity)
      _ = δ := by field_simp
  let F : Finset A :=
    ({0, a, d} : Finset A) ∪ Finset.univ.image b ∪
      cstarMatrixEntryFinset V (fun _ x ↦ x) ∪
      cstarMatrixEntryFinset V (fun _ x ↦ star x) ∪
      cstarMatrixEntryFinset V (fun i x ↦ x * b i)
  have h0F : (0 : A) ∈ F := by simp only [F, Finset.mem_union, Finset.mem_insert]; tauto
  have haF : a ∈ F := by simp only [F, Finset.mem_union, Finset.mem_insert]; tauto
  have hbF (i : Fin r) : b i ∈ F := by
    have := Finset.mem_image_of_mem b (Finset.mem_univ i)
    simp only [F, Finset.mem_union]; tauto
  have hVF (i : Fin r) (p q : Fin k) : V i p q ∈ F := by
    have := mem_cstarMatrixEntryFinset V (fun _ x ↦ x) i p q
    simp only [F, Finset.mem_union]; tauto
  have hVstarF (i : Fin r) (p q : Fin k) : star (V i p q) ∈ F := by
    have := mem_cstarMatrixEntryFinset V (fun _ x ↦ star x) i p q
    simp only [F, Finset.mem_union]; tauto
  have hVbF (i : Fin r) (p q : Fin k) : V i p q * b i ∈ F := by
    have := mem_cstarMatrixEntryFinset V (fun j x ↦ x * b j) i p q
    simp only [F, Finset.mem_union]; tauto
  obtain ⟨B, iCS, iPO, iSOR, hPB, α, β, γ, hβc, _, horth, ⟨hα1, _⟩, hrem, hαemb,
    ⟨hβmul, _⟩, hcuntz⟩ := hA.2 η hη F d hd hd0
  let _ : CStarAlgebra B := iCS; let _ : PartialOrder B := iPO; let _ : StarOrderedRing B := iSOR
  have hαc : IsContractiveCP α := isContractiveCP_of_map_one hα1
  obtain ⟨n, hn_stage1⟩ := (eventually_stageOne_cutDown_le_sum (hP'_comp B hPB)
    ha hb hb1 V hδ hη (by positivity : 0 ≤ 2 * τ) hη_V hτ_V hV
    h0F hbF hVF hVbF hVstarF α β hαc hαemb hβc hβmul).exists
  have ha_rem : ‖a - (γ n a + β n (α a))‖ ≤ δ := by
    rw [← sub_sub]; exact (hrem a haF n).le.trans hη_le_δ
  have ha_split :
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (12 * δ) a)
        (CStarAlgebra.cutDown_nonneg (12 * δ) a) ≤
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown δ (γ n a))
        (CStarAlgebra.cutDown_nonneg δ (γ n a)) +
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (10 * δ) (β n (α a)))
        (CStarAlgebra.cutDown_nonneg (10 * δ) (β n (α a))) := by
    have h1 := CuntzSemigroup.ofLevelOne_cutDown_le_add_of_norm_sub_le
      ha (map_nonneg (γ n) ha) (map_nonneg (β n) (map_nonneg α ha))
      hδ.le hδ.le (by positivity : 0 ≤ 10 * δ) ha_rem
    exact (ofLevelOne_cutDown_mono (by positivity)
      (show δ + δ + 10 * δ ≤ 12 * δ by linarith)).trans h1
  have hγa_le_d :
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown δ (γ n a))
        (CStarAlgebra.cutDown_nonneg δ (γ n a)) ≤
      CuntzSemigroup.ofLevelOne d hd := by
    rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff]
    have ha_le1 : a ≤ (1 : A) := by
      have h1 := ha.isSelfAdjoint.le_algebraMap_norm_self
      rw [Algebra.algebraMap_eq_smul_one] at h1
      exact h1.trans (smul_le_of_le_one_left zero_le_one ha1)
    exact ((CStarAlgebra.cuntzSubequiv_cutDown (map_nonneg (γ n) ha) hδ.le).trans
      (CStarAlgebra.CuntzSubequiv.of_le (map_nonneg (γ n) ha)
        (OrderHomClass.mono (γ n) ha_le1))).trans (hcuntz n)
  have hβb_le :
      (∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (β n (α (b i))))
        (CStarAlgebra.cutDown_nonneg (2 * τ) (β n (α (b i))))) ≤
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown τ (b i))
        (CStarAlgebra.cutDown_nonneg τ (b i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have horth_i : γ n (b i) * β n (α (b i)) = 0 := (horth n (b i) (α (b i))).1
    have hcut_sum : CStarAlgebra.cutDown (2 * τ) (γ n (b i) + β n (α (b i))) =
        CStarAlgebra.cutDown (2 * τ) (γ n (b i)) +
          CStarAlgebra.cutDown (2 * τ) (β n (α (b i))) := by
      rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
      exact CStarAlgebra.cfcₙ_add_of_mul_eq_zero
        (map_nonneg (γ n) (hb i)).isSelfAdjoint
        (map_nonneg (β n) (map_nonneg α (hb i))).isSelfAdjoint
        horth_i (CStarAlgebra.continuous_cutFun (2 * τ))
        (CStarAlgebra.cutFun_zero_of_nonneg (by positivity))
    have hle_sum : CStarAlgebra.cutDown (2 * τ) (β n (α (b i))) ≤
        CStarAlgebra.cutDown (2 * τ) (γ n (b i) + β n (α (b i))) := by
      rw [hcut_sum]; exact le_add_of_nonneg_left (CStarAlgebra.cutDown_nonneg _ _)
    have hrem_b : ‖(γ n (b i) + β n (α (b i))) - CStarAlgebra.cutDown τ (b i)‖ ≤ 2 * τ := by
      have h1 : ‖(γ n (b i) + β n (α (b i))) - b i‖ ≤ τ := by
        rw [norm_sub_rev, ← sub_sub]
        exact (hrem (b i) (hbF i) n).le.trans hη_le_τ
      have h2 : ‖b i - CStarAlgebra.cutDown τ (b i)‖ ≤ τ := by
        rw [norm_sub_rev]
        exact CStarAlgebra.norm_cutDown_sub_self_le (hb i) hτ.le
      have htri : ‖(γ n (b i) + β n (α (b i))) - CStarAlgebra.cutDown τ (b i)‖ ≤
          ‖(γ n (b i) + β n (α (b i))) - b i‖ + ‖b i - CStarAlgebra.cutDown τ (b i)‖ := by
        rw [show (γ n (b i) + β n (α (b i))) - CStarAlgebra.cutDown τ (b i) =
          ((γ n (b i) + β n (α (b i))) - b i) + (b i - CStarAlgebra.cutDown τ (b i)) by abel]
        exact norm_add_le _ _
      linarith
    rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff]
    refine (CStarAlgebra.CuntzSubequiv.of_le (CStarAlgebra.cutDown_nonneg _ _) hle_sum).trans ?_
    exact cuntzSubequiv_cutDown_of_norm_sub_le
      (add_nonneg (map_nonneg (γ n) (hb i)) (map_nonneg (β n) (map_nonneg α (hb i))))
      (CStarAlgebra.cutDown_nonneg τ (b i)) (by positivity) hrem_b
  have hsum_b :
      CuntzSemigroup.ofLevelOne d hd +
        ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown τ (b i))
          (CStarAlgebra.cutDown_nonneg τ (b i)) ≤
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne (b i) (hb i) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ CuntzSemigroup.ofLevelOne (b i) (hb i))
      (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ
        (fun i ↦ CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown τ (b i))
          (CStarAlgebra.cutDown_nonneg τ (b i)))
        (Finset.mem_univ i₀),
      ← add_assoc]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
    · rw [add_comm]; exact hd_sum
    · rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff]
      exact CStarAlgebra.cuntzSubequiv_cutDown (hb i) hτ.le
  have h12_le_ε : 12 * δ ≤ ε := by dsimp [δ]; linarith
  exact (ofLevelOne_cutDown_mono (by positivity) h12_le_ε).trans
    (ha_split.trans ((add_le_add hγa_le_d (hn_stage1.trans hβb_le)).trans hsum_b))

end PurelyPositiveTargetCase

end Papers.arxiv_2101_09881

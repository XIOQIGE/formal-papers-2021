module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dereich, S. Kassing, "On minimal
   representations of shallow ReLU networks", arXiv:2108.05643 (v1),
   https://arxiv.org/abs/2108.05643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05643.PiecewiseAffineCounterexample
public import Papers.arxiv_2108_05643.GenericRepresentability
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Representability of Piecewise Affine Functions under General Position

Formalizes Theorem 4.3 (``, Eq. ``) of Dereich and Kassing
(`arXiv:2108.05643v1`) under standard Lean axioms: every continuous piecewise affine function
`f : \mathbb{R}^{d_0} \to \mathbb{R}` whose distinct breaklines `S_1, \dots, S_n` satisfy the
intersection-dimension general-position condition `\dim(\bigcap_{j \in \rho(x)} S_j) =
d_0 - \#\rho(x)` is representable by a shallow ReLU network with `n + 2` hidden neurons.

## Main declarations

- `Papers.arxiv_2108_05643.ArrangementInGeneralPosition`,
  `Papers.arxiv_2108_05643.arrangementInGeneralPosition_def`,
  `Papers.arxiv_2108_05643.arrangementInGeneralPosition_iff`,
  `Papers.arxiv_2108_05643.not_arrangementInGeneralPosition_iff`,
  `Papers.arxiv_2108_05643.vectorSpan_iInter_activeHyperplanes`: general-position dimension
  condition Eq. `` and bridge to redundant hyperplane intersections.
- `Papers.arxiv_2108_05643.piecewiseAffine_representable_of_dim_inter`: Theorem 4.3
  (``): representability with `n + 2` hidden neurons (`HasWidthRep (n + 2) f`).

## Source correspondence

- `Parameter_space_arXiv.tex`, Section 4, Theorem 4.3 (``, Eq. ``,
  lines 790–802 & 823–1001): `ArrangementInGeneralPosition`,
  `not_arrangementInGeneralPosition_iff`, `piecewiseAffine_representable_of_dim_inter`.

## Formalization Notes

None.
-/

public section

open Filter Function Module Set Topology
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2108_05643

/-! ### Theorem 4.3 (``): Representability under general position -/

/-- General-position intersection-dimension condition Eq. `` (lines 793–796):
for every `x \in \mathbb{R}^{d_0}` lying on at least one breakline,
`\dim(\bigcap_{j \in \rho(x)} S_j) = d_0 - \#\rho(x)`, stated in `ℤ` to prevent `ℕ`-subtraction
truncation when `\#\rho(x) > d_0`. -/
def ArrangementInGeneralPosition {d₀ n : ℕ}
    (S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)) : Prop :=
  ∀ x : InputSpace d₀, (activeHyperplanes S x).Nonempty →
    (Module.finrank ℝ
      (vectorSpan ℝ (⋂ j ∈ activeHyperplanes S x, (S j : Set (InputSpace d₀)))) : ℤ) =
      (d₀ : ℤ) - ((activeHyperplanes S x).card : ℤ)

theorem arrangementInGeneralPosition_def {d₀ n : ℕ}
    (S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)) :
    ArrangementInGeneralPosition S ↔
      ∀ x : InputSpace d₀, (activeHyperplanes S x).Nonempty →
        (Module.finrank ℝ
          (vectorSpan ℝ (⋂ j ∈ activeHyperplanes S x, (S j : Set (InputSpace d₀)))) : ℤ) =
          (d₀ : ℤ) - ((activeHyperplanes S x).card : ℤ) := by
  rfl

/-- Vector span of the intersection of active hyperplanes at `x` equals the infimum of their
direction submodules. -/
theorem vectorSpan_iInter_activeHyperplanes {d₀ n : ℕ}
    (S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀))
    (x : InputSpace d₀) :
    vectorSpan ℝ (⋂ j ∈ activeHyperplanes S x, (S j : Set (InputSpace d₀))) =
      ⨅ j ∈ activeHyperplanes S x, (S j).direction := by
  let A : AffineSubspace ℝ (InputSpace d₀) :=
    ⨅ j : {j : Fin n // j ∈ activeHyperplanes S x}, (S j.1).toAffineSubspace
  have hcoe : (A : Set (InputSpace d₀)) =
      ⋂ j ∈ activeHyperplanes S x, (S j : Set (InputSpace d₀)) := by
    simp only [A, AffineSubspace.coe_iInf,
      HyperplaneArrangement.AffineHyperplane.coe_toAffineSubspace]
    ext y; simp
  have hxA : x ∈ A := by
    rw [← SetLike.mem_coe, hcoe, mem_iInter₂]
    exact fun j hj ↦ mem_activeHyperplanes_iff.mp hj
  rw [← hcoe, ← AffineSubspace.direction_eq_vectorSpan,
    AffineSubspace.direction_iInf_of_mem_iInf _ x hxA]
  ext v; simp only [Submodule.mem_iInf, Subtype.forall]; rfl

@[simp]
theorem arrangementInGeneralPosition_iff {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)} :
    ArrangementInGeneralPosition S ↔
      ∀ x : InputSpace d₀, (activeHyperplanes S x).Nonempty →
        Module.finrank ℝ ↥(⨅ j ∈ activeHyperplanes S x, (S j).direction) +
          (activeHyperplanes S x).card = d₀ := by
  rw [arrangementInGeneralPosition_def]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  rw [vectorSpan_iInter_activeHyperplanes S x]
  constructor <;> intro h <;> omega

/-- Failure of `ArrangementInGeneralPosition S` is equivalent to the existence of `k \ge 1` and
strictly increasing indices `j_1 < \dots < j_k` with
`\emptyset \neq S_{j_1} \cap \dots \cap S_{j_{k-1}} \subseteq S_{j_k}` (Remark 4.4, line 805).
-/
theorem not_arrangementInGeneralPosition_iff {d₀ n : ℕ}
    (S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)) :
    ¬ ArrangementInGeneralPosition S ↔
      ∃ (k : ℕ) (hk : 1 ≤ k) (j : Fin k → Fin n),
        StrictMono j ∧
        (⋂ m : Fin (k - 1),
          (S (j ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le k 1)⟩) :
            Set (InputSpace d₀))).Nonempty ∧
        (⋂ m : Fin (k - 1),
          (S (j ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le k 1)⟩) :
            Set (InputSpace d₀))) ⊆
          (S (j ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) : Set (InputSpace d₀)) := by
  rw [arrangementInGeneralPosition_def]
  exact not_intersectionDimCond_iff_exists_subset_hyperplane S

private lemma iInf_orthogonal_singleton_eq {d₀ n : ℕ}
    (m : Fin n → InputSpace d₀) (I : Finset (Fin n)) :
    (⨅ j ∈ I, (ℝ ∙ m j)ᗮ) = (Submodule.span ℝ (m '' (I : Set (Fin n))))ᗮ := by
  ext v
  simp only [Submodule.mem_iInf, Submodule.mem_orthogonal]
  refine ⟨fun hv u hu ↦ Submodule.span_induction
      (by rintro _ ⟨j, hj, rfl⟩; exact hv j hj (m j) (Submodule.subset_span (Set.mem_singleton _)))
      (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hu,
    fun hv j hj u hu ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hu
  rcases hu with ⟨r, rfl⟩
  rw [real_inner_smul_left, hv (m j) (Submodule.subset_span ⟨j, hj, rfl⟩), mul_zero]

/-- Under `ArrangementInGeneralPosition S`, the active normals `(m_j)_{j \in \rho(x)}` are linearly
independent (lines 849–853). -/
private lemma linearIndependent_activeNormals {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {m : Fin n → InputSpace d₀} {o : Fin n → ℝ}
    (hm_ne : ∀ k : Fin n, m k ≠ 0)
    (hS : ∀ k : Fin n, S k = affineHyperplaneOfBreakline (hm_ne k) (o k))
    (hdim : ArrangementInGeneralPosition S) (x : InputSpace d₀) :
    LinearIndependent ℝ (fun j : {j : Fin n // j ∈ activeHyperplanes S x} ↦ m j.1) := by
  by_cases hne : (activeHyperplanes S x).Nonempty
  · have hcond := (arrangementInGeneralPosition_iff.mp hdim) x hne
    have hdir : (⨅ j ∈ activeHyperplanes S x, (S j).direction) =
        (Submodule.span ℝ (m '' (activeHyperplanes S x : Set (Fin n))))ᗮ := by
      rw [← iInf_orthogonal_singleton_eq]
      exact iInf_congr fun j ↦ iInf_congr fun _ ↦ by
        rw [hS j, direction_affineHyperplaneOfBreakline]
    rw [hdir] at hcond
    have horth := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ (m '' (activeHyperplanes S x : Set (Fin n))))
    rw [finrank_euclideanSpace_fin] at horth
    rw [linearIndependent_iff_card_eq_finrank_span]
    have hrange : Set.range (fun j : {j : Fin n // j ∈ activeHyperplanes S x} ↦ m j.1) =
        m '' (activeHyperplanes S x : Set (Fin n)) := by ext v; simp
    rw [hrange, Fintype.card_coe, Set.finrank]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : IsEmpty {j : Fin n // j ∈ activeHyperplanes S x} :=
      ⟨fun j ↦ by rw [hne] at j; exact Finset.notMem_empty j.1 j.2⟩
    exact linearIndependent_empty_type

/-- Surjectivity of `y ↦ (⟪v_i, y⟫_ℝ)_i` when `v` is linearly independent (lines 853–857). -/
private lemma exists_inner_eq_of_linearIndependent {d₀ : ℕ} {ι : Type*} [Finite ι]
    {v : ι → InputSpace d₀} (hv : LinearIndependent ℝ v) (c : ι → ℝ) :
    ∃ y : InputSpace d₀, ∀ i : ι, ⟪v i, y⟫_ℝ = c i := by
  let _ := Fintype.ofFinite ι
  let L : InputSpace d₀ →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun y i ↦ ⟪v i, y⟫_ℝ
      map_add' := fun _ _ ↦ funext fun _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ real_inner_smul_right _ _ _ }
  have hker : LinearMap.ker L = (Submodule.span ℝ (Set.range v))ᗮ := by
    ext y
    simp only [LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_orthogonal]
    refine ⟨fun hy u hu ↦ Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hu,
      fun hy ↦ funext fun i ↦ hy (v i) (Submodule.subset_span ⟨i, rfl⟩)⟩
    rintro _ ⟨i, rfl⟩; exact congrFun hy i
  have hrank : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ (LinearMap.ker L) = d₀ := by
    simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_range_add_finrank_ker L
  have horth := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range v))
  rw [finrank_euclideanSpace_fin] at horth
  have hspan_card : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = Fintype.card ι :=
    finrank_span_eq_card hv
  have hrange_top : LinearMap.range L = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, hker] at *; omega)
  obtain ⟨y, hy⟩ : c ∈ LinearMap.range L := hrange_top.symm ▸ Submodule.mem_top
  exact ⟨y, fun i ↦ congrFun hy i⟩

/-- Restriction of `ArrangementInGeneralPosition` to the first `n` hyperplanes. -/
private lemma arrangementInGeneralPosition_of_sub {d₀ n : ℕ}
    {S : Fin (n + 1) → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {m : Fin (n + 1) → InputSpace d₀} {o : Fin (n + 1) → ℝ}
    (hm_ne : ∀ k, m k ≠ 0)
    (hS : ∀ k, S k = affineHyperplaneOfBreakline (hm_ne k) (o k))
    (hdim : ArrangementInGeneralPosition S) :
    ArrangementInGeneralPosition (S ∘ Fin.castSucc) := by
  rw [arrangementInGeneralPosition_iff]
  intro x _
  have hli := linearIndependent_activeNormals hm_ne hS hdim x
  let emb : {j : Fin n // j ∈ activeHyperplanes (S ∘ Fin.castSucc) x} →
      {k : Fin (n + 1) // k ∈ activeHyperplanes S x} :=
    fun j ↦ ⟨j.1.castSucc,
      (mem_activeHyperplanes_iff (S := S) (j := j.1.castSucc)).mpr
        ((mem_activeHyperplanes_iff (S := S ∘ Fin.castSucc) (j := j.1)).mp j.2)⟩
  have hli_sub : LinearIndependent ℝ
      (fun j : {j : Fin n // j ∈ activeHyperplanes (S ∘ Fin.castSucc) x} ↦ m j.1.castSucc) :=
    hli.comp emb fun j₁ j₂ h ↦ Subtype.ext (Fin.castSucc_injective n (congrArg Subtype.val h))
  have hdir :
      (⨅ j ∈ activeHyperplanes (S ∘ Fin.castSucc) x, ((S ∘ Fin.castSucc) j).direction) =
        (Submodule.span ℝ ((fun j ↦ m j.castSucc) ''
          (activeHyperplanes (S ∘ Fin.castSucc) x : Set (Fin n))))ᗮ := by
    rw [← iInf_orthogonal_singleton_eq]
    exact iInf_congr fun j ↦ iInf_congr fun _ ↦ by
      simp only [Function.comp_apply, hS, direction_affineHyperplaneOfBreakline]
  rw [hdir]
  have horth := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ((fun j ↦ m j.castSucc) ''
      (activeHyperplanes (S ∘ Fin.castSucc) x : Set (Fin n))))
  rw [finrank_euclideanSpace_fin] at horth
  have hspan_card : Module.finrank ℝ
      (Submodule.span ℝ ((fun j ↦ m j.castSucc) ''
        (activeHyperplanes (S ∘ Fin.castSucc) x : Set (Fin n)))) =
      (activeHyperplanes (S ∘ Fin.castSucc) x).card := by
    have h := finrank_span_eq_card hli_sub
    have hrange : Set.range (fun j : {j : Fin n // j ∈ activeHyperplanes (S ∘ Fin.castSucc) x} ↦
        m j.1.castSucc) = (fun j ↦ m j.castSucc) ''
          (activeHyperplanes (S ∘ Fin.castSucc) x : Set (Fin n)) := by ext v; simp
    rw [hrange, Fintype.card_coe] at h; exact h
  omega

/-- Perturbation lemma (lines 848–867): if `x \in \overline{\mathcal{C}(\sigma)}` and
`\sigma' \in \{\pm 1\}^n` agrees with `\sigma` outside `\rho(x)`, then
`x \in \overline{\mathcal{C}(\sigma')}` and `\mathcal{C}(\sigma')` is nonempty. -/
private lemma mem_closure_signCell_of_agree_outside_active {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {m : Fin n → InputSpace d₀} {o : Fin n → ℝ}
    (hm_ne : ∀ k, m k ≠ 0)
    (hS : ∀ k, S k = affineHyperplaneOfBreakline (hm_ne k) (o k))
    (hdim : ArrangementInGeneralPosition S)
    {σ σ' : Fin n → ℝ} (hσ' : IsOrientationVec σ') {x : InputSpace d₀}
    (hx_cl : x ∈ closure (signCell m o σ))
    (hagree : ∀ k : Fin n, k ∉ activeHyperplanes S x → σ' k = σ k) :
    x ∈ closure (signCell m o σ') ∧ (signCell m o σ').Nonempty := by
  have hσ'_iff := isOrientationVec_iff.mp hσ'
  have hli := linearIndependent_activeNormals hm_ne hS hdim x
  obtain ⟨y, hy⟩ := exists_inner_eq_of_linearIndependent hli
    (fun j : {j : Fin n // j ∈ activeHyperplanes S x} ↦ σ' j.1)
  have hnonact : ∀ k : Fin n, k ∉ activeHyperplanes S x →
      0 < σ' k * (⟪m k, x⟫_ℝ - o k) := fun k hk ↦ by
    have hxk_ne : ⟪m k, x⟫_ℝ ≠ o k := fun heq ↦
      hk (mem_activeHyperplanes_iff.mpr
        (by rw [hS k, coe_affineHyperplaneOfBreakline, mem_breaklineHyperplane_iff]; exact heq))
    have hσ'ne : σ' k ≠ 0 := by rcases hσ'_iff k with h | h <;> simp [h]
    rw [hagree k hk]
    exact lt_of_le_of_ne (nonneg_of_mem_closure_signCell hx_cl k)
      (Ne.symm (mul_ne_zero (hagree k hk ▸ hσ'ne) (sub_ne_zero.mpr hxk_ne)))
  let U : Set ℝ :=
    ⋂ k ∈ (Finset.univ.filter fun k : Fin n ↦ k ∉ activeHyperplanes S x),
      {t : ℝ | 0 < σ' k * (⟪m k, x + t • y⟫_ℝ - o k)}
  have hU_open : IsOpen U := isOpen_biInter_finset fun k _ ↦
    isOpen_Ioi.preimage (by fun_prop : Continuous fun t : ℝ ↦ σ' k * (⟪m k, x + t • y⟫_ℝ - o k))
  have h0_U : (0 : ℝ) ∈ U := by
    simp only [U, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    intro k hk; rw [zero_smul, add_zero]; exact hnonact k hk
  have hsmall : ∀ t ∈ U, 0 < t → x + t • y ∈ signCell m o σ' := fun t ht htpos ↦
    mem_signCell_iff.mpr fun k ↦ by
      by_cases hk : k ∈ activeHyperplanes S x
      · have hxk : ⟪m k, x⟫_ℝ = o k := by
          simpa [hS k, coe_affineHyperplaneOfBreakline] using mem_activeHyperplanes_iff.mp hk
        have hsq : σ' k * σ' k = 1 := by rcases hσ'_iff k with h | h <;> simp [h]
        rw [inner_add_right, real_inner_smul_right, hxk, hy ⟨k, hk⟩, add_sub_cancel_left]
        calc (0 : ℝ) < t := htpos
          _ = t * (σ' k * σ' k) := by rw [hsq, mul_one]
          _ = σ' k * (t * σ' k) := by ring
      · exact mem_iInter₂.mp ht k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hU_open 0 h0_U
  have hx_cl' : x ∈ closure (signCell m o σ') := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    let t : ℝ := min (δ / 2) (ε / (2 * (‖y‖ + 1)))
    have htpos : 0 < t := lt_min (by linarith) (div_pos hε (by positivity))
    have htU : t ∈ U := hδball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    refine ⟨x + t • y, hsmall t htU htpos, ?_⟩
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    calc t * ‖y‖ ≤ (ε / (2 * (‖y‖ + 1))) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg y)
      _ < (ε / (2 * (‖y‖ + 1))) * (2 * (‖y‖ + 1)) :=
          mul_lt_mul_of_pos_left (by linarith [norm_nonneg y]) (div_pos hε (by positivity))
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have htU : δ / 2 ∈ U := hδball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  exact ⟨hx_cl', ⟨x + (δ / 2) • y, hsmall (δ / 2) htU (by linarith)⟩⟩

private lemma affine_unique_on_open {d₀ : ℕ} {U : Set (InputSpace d₀)} (hU : IsOpen U)
    (hne : U.Nonempty) {a₁ a₂ : InputSpace d₀} {b₁ b₂ : ℝ}
    (h : ∀ x ∈ U, ⟪a₁, x⟫_ℝ + b₁ = ⟪a₂, x⟫_ℝ + b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have ha : a₁ = a₂ := (hasGradientAt_of_eqOn_open hU (fun _ _ ↦ rfl) hx₀).unique
    (hasGradientAt_of_eqOn_open hU h hx₀)
  subst ha; exact ⟨rfl, by linarith [h x₀ hx₀]⟩

private lemma eq_affine_on_closure {d₀ : ℕ} {f : InputSpace d₀ → ℝ} (hf : Continuous f)
    {C : Set (InputSpace d₀)} {a : InputSpace d₀} {b : ℝ}
    (hEq : ∀ x ∈ C, f x = ⟪a, x⟫_ℝ + b) :
    ∀ x ∈ closure C, f x = ⟪a, x⟫_ℝ + b :=
  (isClosed_eq hf (((innerSL ℝ a).continuous).add continuous_const)).closure_subset_iff.mpr hEq

private lemma inner_eq_of_ray_in_closure {d₀ : ℕ} {f : InputSpace d₀ → ℝ} (hf : Continuous f)
    {C₁ C₂ : Set (InputSpace d₀)} {a₁ a₂ : InputSpace d₀} {b₁ b₂ : ℝ}
    (h₁ : ∀ x ∈ C₁, f x = ⟪a₁, x⟫_ℝ + b₁) (h₂ : ∀ x ∈ C₂, f x = ⟪a₂, x⟫_ℝ + b₂)
    {x₀ u : InputSpace d₀} {δ : ℝ} (hδ : 0 < δ)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) δ, x₀ + t • u ∈ closure C₁ ∧ x₀ + t • u ∈ closure C₂) :
    ⟪a₁, u⟫_ℝ = ⟪a₂, u⟫_ℝ := by
  have hcl₁ := eq_affine_on_closure hf h₁
  have hcl₂ := eq_affine_on_closure hf h₂
  have h0 := hray 0 ⟨le_refl 0, hδ.le⟩
  have hδm := hray δ ⟨hδ.le, le_refl δ⟩
  have heq0 : ⟪a₁, x₀⟫_ℝ + b₁ = ⟪a₂, x₀⟫_ℝ + b₂ := by
    have p1 := hcl₁ _ h0.1; have p2 := hcl₂ _ h0.2
    simp only [zero_smul, add_zero] at p1 p2; linarith
  have heqδ : ⟪a₁, x₀ + δ • u⟫_ℝ + b₁ = ⟪a₂, x₀ + δ • u⟫_ℝ + b₂ := by
    have p1 := hcl₁ _ hδm.1; have p2 := hcl₂ _ hδm.2; linarith
  rw [inner_add_right, real_inner_smul_right, inner_add_right, real_inner_smul_right] at heqδ
  exact mul_left_cancel₀ hδ.ne' (by linarith)

private def snocOrient {n : ℕ} (τ : Fin n → ℝ) (s : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc τ s

private lemma isOrientationVec_snocOrient {n : ℕ} {τ : Fin n → ℝ} (hτ : IsOrientationVec τ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) : IsOrientationVec (snocOrient τ s) :=
  isOrientationVec_iff.mpr fun k ↦
    Fin.lastCases (by simpa [snocOrient] using hs)
      (fun i ↦ by simpa [snocOrient] using isOrientationVec_iff.mp hτ i) k

private def flipAt {n : ℕ} (τ : Fin n → ℝ) (k : Fin n) : Fin n → ℝ :=
  Function.update τ k (-τ k)

private lemma isOrientationVec_flipAt {n : ℕ} {τ : Fin n → ℝ} (hτ : IsOrientationVec τ)
    (k : Fin n) : IsOrientationVec (flipAt τ k) :=
  isOrientationVec_iff.mpr fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp only [flipAt, Function.update_self]
      rcases isOrientationVec_iff.mp hτ i with h | h <;> simp [h]
    · simp only [flipAt, Function.update_of_ne hik]; exact isOrientationVec_iff.mp hτ i

/-- If `x` lies in a reduced cell `\mathcal{C}'(\tau)` and on `S_{last}`, then `x` lies in the
closure of both `\mathcal{C}(\tau, 1)` and `\mathcal{C}(\tau, -1)` (and both are nonempty). -/
private lemma mem_closure_snoc_of_red_and_last {d₀ n : ℕ}
    {m : Fin (n + 1) → InputSpace d₀} {o : Fin (n + 1) → ℝ}
    (hm_last : m (Fin.last n) ≠ 0) {τ : Fin n → ℝ} {x : InputSpace d₀}
    (hx_red : x ∈ signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ)
    (hx_last : ⟪m (Fin.last n), x⟫_ℝ = o (Fin.last n)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    x ∈ closure (signCell m o (snocOrient τ s)) ∧
      (signCell m o (snocOrient τ s)).Nonempty := by
  obtain ⟨δ, hδpos, hδball⟩ :=
    Metric.isOpen_iff.mp (isOpen_signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ) x hx_red
  have hnorm_pos : 0 < ‖m (Fin.last n)‖ := norm_pos_iff.mpr hm_last
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hsq : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  have hstep : ∀ (r : ℝ), 0 < r → r < δ →
      x + (s * (r / ‖m (Fin.last n)‖)) • m (Fin.last n) ∈ signCell m o (snocOrient τ s) :=
    fun r hr hrl ↦ mem_signCell_iff.mpr fun j ↦ by
      refine Fin.lastCases ?_ ?_ j
      · simp only [snocOrient, Fin.snoc_last, inner_add_right, real_inner_smul_right, hx_last,
          add_sub_cancel_left]
        have hpos : 0 < (r / ‖m (Fin.last n)‖) * ⟪m (Fin.last n), m (Fin.last n)⟫_ℝ :=
          mul_pos (div_pos hr hnorm_pos) (real_inner_self_pos.mpr hm_last)
        calc (0 : ℝ) < (r / ‖m (Fin.last n)‖) * ⟪m (Fin.last n), m (Fin.last n)⟫_ℝ := hpos
          _ = (s * s) * ((r / ‖m (Fin.last n)‖) * ⟪m (Fin.last n), m (Fin.last n)⟫_ℝ) := by
              rw [hsq, one_mul]
          _ = s * (s * (r / ‖m (Fin.last n)‖) * ⟪m (Fin.last n), m (Fin.last n)⟫_ℝ) := by ring
      · intro i
        have hball : x + (s * (r / ‖m (Fin.last n)‖)) • m (Fin.last n) ∈ Metric.ball x δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_mul, habs, one_mul, abs_of_pos (div_pos hr hnorm_pos),
            div_mul_cancel₀ _ hnorm_pos.ne']
          exact hrl
        simpa [snocOrient] using mem_signCell_iff.mp (hδball hball) i
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_,
    ⟨_, hstep (δ / 2) (by linarith) (by linarith)⟩⟩
  let r : ℝ := min (δ / 2) (ε / 2)
  have hrpos : 0 < r := lt_min (by linarith) (by linarith)
  refine ⟨x + (s * (r / ‖m (Fin.last n)‖)) • m (Fin.last n),
    hstep r hrpos (lt_of_le_of_lt (min_le_left _ _) (by linarith)), ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, habs,
    one_mul, abs_of_pos (div_pos hrpos hnorm_pos), div_mul_cancel₀ _ hnorm_pos.ne']
  exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

private lemma exists_unique_slope_on_signCell {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {m : Fin n → InputSpace d₀} {o : Fin n → ℝ}
    (hS : ∀ k : Fin n, (S k : Set (InputSpace d₀)) = breaklineHyperplane (m k, o k))
    {f : InputSpace d₀ → ℝ} (hf : IsPiecewiseAffineWithBreaklines S f)
    {σ : Fin n → ℝ} (hne : (signCell m o σ).Nonempty) :
    ∃! p : InputSpace d₀ × ℝ, ∀ x ∈ signCell m o σ, f x = ⟪p.1, x⟫_ℝ + p.2 := by
  obtain ⟨a, b, hab⟩ := (isPiecewiseAffineWithBreaklines_iff.mp hf).2.2 _
    (isBreaklineCell_of_signCell_nonempty hS hne)
  refine ⟨(a, b), hab, fun p hp ↦ ?_⟩
  have hEq := affine_unique_on_open (isOpen_signCell m o σ) hne fun x hx ↦
    (hp x hx).symm.trans (hab x hx)
  exact Prod.ext hEq.1 hEq.2

/-- Tangential continuity across `S (Fin.last n)` (lines 885–892): the gradient jump `aPos - aNeg`
is a scalar multiple of `m (Fin.last n)`. -/
private lemma slope_jump_mem_span_last {d₀ n : ℕ}
    {m : Fin (n + 1) → InputSpace d₀} {o : Fin (n + 1) → ℝ}
    (hm_last : m (Fin.last n) ≠ 0)
    {f : InputSpace d₀ → ℝ} (hf : Continuous f) {τ : Fin n → ℝ}
    {aPos aNeg : InputSpace d₀} {bPos bNeg : ℝ}
    (hPos : ∀ x ∈ signCell m o (snocOrient τ 1), f x = ⟪aPos, x⟫_ℝ + bPos)
    (hNeg : ∀ x ∈ signCell m o (snocOrient τ (-1)), f x = ⟪aNeg, x⟫_ℝ + bNeg)
    {x₀ : InputSpace d₀}
    (hx₀_red : x₀ ∈ signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ)
    (hx₀_last : ⟪m (Fin.last n), x₀⟫_ℝ = o (Fin.last n)) :
    ∃ c : ℝ, aPos - aNeg = c • m (Fin.last n) := by
  have horth : aPos - aNeg ∈ ((ℝ ∙ m (Fin.last n))ᗮ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hwm : ⟪m (Fin.last n), w⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    obtain ⟨δ, hδpos, hδball⟩ :=
      Metric.isOpen_iff.mp (isOpen_signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ) x₀ hx₀_red
    let δ' : ℝ := δ / (2 * (‖w‖ + 1))
    have hδ'pos : 0 < δ' := div_pos hδpos (by positivity)
    have hray : ∀ t ∈ Set.Icc (0 : ℝ) δ',
        x₀ + t • w ∈ closure (signCell m o (snocOrient τ 1)) ∧
          x₀ + t • w ∈ closure (signCell m o (snocOrient τ (-1))) := fun t ht ↦ by
      have hmem_red : x₀ + t • w ∈ signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ :=
        hδball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg ht.1]
          calc t * ‖w‖ ≤ δ' * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
            _ < δ' * (2 * (‖w‖ + 1)) :=
                mul_lt_mul_of_pos_left (by linarith [norm_nonneg w]) hδ'pos
            _ = δ := div_mul_cancel₀ δ (by positivity))
      have hmem_last : ⟪m (Fin.last n), x₀ + t • w⟫_ℝ = o (Fin.last n) := by
        rw [inner_add_right, real_inner_smul_right, hx₀_last, hwm, mul_zero, add_zero]
      exact ⟨(mem_closure_snoc_of_red_and_last hm_last hmem_red hmem_last (Or.inl rfl)).1,
        (mem_closure_snoc_of_red_and_last hm_last hmem_red hmem_last (Or.inr rfl)).1⟩
    rw [real_inner_comm, inner_sub_left, inner_eq_of_ray_in_closure hf hPos hNeg hδ'pos hray,
      sub_self]
  rw [Submodule.orthogonal_orthogonal] at horth
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp horth
  exact ⟨c, hc.symm⟩

/-- Single-flip invariance of the gradient jump across `S (Fin.last n)` (lines 881–900). -/
private lemma slope_jump_eq_of_flip {d₀ n : ℕ}
    {S : Fin (n + 1) → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {m : Fin (n + 1) → InputSpace d₀} {o : Fin (n + 1) → ℝ}
    (hm_ne : ∀ k, m k ≠ 0)
    (hS : ∀ k, S k = affineHyperplaneOfBreakline (hm_ne k) (o k))
    (hdim : ArrangementInGeneralPosition S)
    {f : InputSpace d₀ → ℝ} (hf : IsPiecewiseAffineWithBreaklines S f)
    {τ : Fin n → ℝ} (hτ : IsOrientationVec τ) (k : Fin n)
    {x : InputSpace d₀}
    (hx_cl : x ∈ closure (signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ))
    (hx_k : x ∈ (S k.castSucc : Set (InputSpace d₀)))
    (hx_last : x ∈ (S (Fin.last n) : Set (InputSpace d₀)))
    {a₁Pos a₁Neg a₂Pos a₂Neg : InputSpace d₀} {b₁Pos b₁Neg b₂Pos b₂Neg : ℝ}
    (h₁Pos : ∀ z ∈ signCell m o (snocOrient τ 1), f z = ⟪a₁Pos, z⟫_ℝ + b₁Pos)
    (h₁Neg : ∀ z ∈ signCell m o (snocOrient τ (-1)), f z = ⟪a₁Neg, z⟫_ℝ + b₁Neg)
    (h₂Pos : ∀ z ∈ signCell m o (snocOrient (flipAt τ k) 1), f z = ⟪a₂Pos, z⟫_ℝ + b₂Pos)
    (h₂Neg : ∀ z ∈ signCell m o (snocOrient (flipAt τ k) (-1)), f z = ⟪a₂Neg, z⟫_ℝ + b₂Neg) :
    a₂Pos - a₂Neg = a₁Pos - a₁Neg := by
  classical
  have hf_cont : Continuous f := (isPiecewiseAffineWithBreaklines_iff.mp hf).2.1
  have hτ_iff := isOrientationVec_iff.mp hτ
  have hS_set : ∀ j, (S j : Set (InputSpace d₀)) = breaklineHyperplane (m j, o j) :=
    fun j ↦ by rw [hS j, coe_affineHyperplaneOfBreakline]
  have hli := linearIndependent_activeNormals hm_ne hS hdim x
  have hk_act : k.castSucc ∈ activeHyperplanes S x := mem_activeHyperplanes_iff.mpr hx_k
  have hlast_act : Fin.last n ∈ activeHyperplanes S x := mem_activeHyperplanes_iff.mpr hx_last
  -- Pick `v` keeping `S k.castSucc` and `S (Fin.last n)` active while pushing into all other
  -- active constraints with sign `τ`; `u` tangent to `S k.castSucc` with `⟪m_last, u⟫ = 1`;
  -- `w` tangent to `S (Fin.last n)` with `⟪m_k, w⟫ = 1`.
  obtain ⟨v, hv⟩ := exists_inner_eq_of_linearIndependent hli
    (fun j : {j : Fin (n + 1) // j ∈ activeHyperplanes S x} ↦
      if j.1 = k.castSucc ∨ j.1 = Fin.last n then 0 else Fin.lastCases 0 τ j.1)
  obtain ⟨u, hu⟩ := exists_inner_eq_of_linearIndependent hli
    (fun j : {j : Fin (n + 1) // j ∈ activeHyperplanes S x} ↦ if j.1 = Fin.last n then 1 else 0)
  obtain ⟨w, hw⟩ := exists_inner_eq_of_linearIndependent hli
    (fun j : {j : Fin (n + 1) // j ∈ activeHyperplanes S x} ↦ if j.1 = k.castSucc then 1 else 0)
  have hwk : ⟪m k.castSucc, w⟫_ℝ = 1 := by simpa using hw ⟨k.castSucc, hk_act⟩
  have hwlast : ⟪m (Fin.last n), w⟫_ℝ = 0 := by
    simpa [(Fin.castSucc_ne_last k).symm] using hw ⟨Fin.last n, hlast_act⟩
  have huk : ⟪m k.castSucc, u⟫_ℝ = 0 := by
    simpa [Fin.castSucc_ne_last k] using hu ⟨k.castSucc, hk_act⟩
  have hulast : ⟪m (Fin.last n), u⟫_ℝ = 1 := by simpa using hu ⟨Fin.last n, hlast_act⟩
  -- Construct `x' = x + ε • v` on `S k.castSucc ∩ S (Fin.last n)` strictly inside all `i ≠ k`.
  let Uv : Set ℝ :=
    ⋂ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.castSucc ∉ activeHyperplanes S x),
      {t : ℝ | 0 < τ i * (⟪m i.castSucc, x + t • v⟫_ℝ - o i.castSucc)}
  have hUv_open : IsOpen Uv := isOpen_biInter_finset fun i _ ↦
    isOpen_Ioi.preimage (by fun_prop : Continuous fun t : ℝ ↦
      τ i * (⟪m i.castSucc, x + t • v⟫_ℝ - o i.castSucc))
  have h0_Uv : (0 : ℝ) ∈ Uv := by
    simp only [Uv, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    intro i hi
    rw [zero_smul, add_zero]
    have hne : ⟪m i.castSucc, x⟫_ℝ ≠ o i.castSucc := fun heq ↦
      hi (mem_activeHyperplanes_iff.mpr (by rw [hS_set, mem_breaklineHyperplane_iff]; exact heq))
    have hτne : τ i ≠ 0 := by rcases hτ_iff i with h | h <;> simp [h]
    exact lt_of_le_of_ne (nonneg_of_mem_closure_signCell hx_cl i)
      (Ne.symm (mul_ne_zero hτne (sub_ne_zero.mpr hne)))
  obtain ⟨δv, hδvpos, hδvball⟩ := Metric.isOpen_iff.mp hUv_open 0 h0_Uv
  let ε : ℝ := δv / 2
  have hεpos : 0 < ε := by positivity
  let x' : InputSpace d₀ := x + ε • v
  have hx'_k : ⟪m k.castSucc, x'⟫_ℝ = o k.castSucc := by
    have hxk' : ⟪m k.castSucc, x⟫_ℝ = o k.castSucc := by simpa [hS_set] using hx_k
    have hvk : ⟪m k.castSucc, v⟫_ℝ = 0 := by simpa using hv ⟨k.castSucc, hk_act⟩
    simp only [x', inner_add_right, real_inner_smul_right, hxk', hvk, mul_zero, add_zero]
  have hx'_last : ⟪m (Fin.last n), x'⟫_ℝ = o (Fin.last n) := by
    have hxl' : ⟪m (Fin.last n), x⟫_ℝ = o (Fin.last n) := by simpa [hS_set] using hx_last
    have hvl : ⟪m (Fin.last n), v⟫_ℝ = 0 := by simpa using hv ⟨Fin.last n, hlast_act⟩
    simp only [x', inner_add_right, real_inner_smul_right, hxl', hvl, mul_zero, add_zero]
  let Uother : Set (InputSpace d₀) :=
    ⋂ i ∈ (Finset.univ.erase k),
      {z : InputSpace d₀ | 0 < τ i * (⟪m i.castSucc, z⟫_ℝ - o i.castSucc)}
  have hUother_open : IsOpen Uother := isOpen_biInter_finset fun i _ ↦
    isOpen_Ioi.preimage (by fun_prop : Continuous fun z : InputSpace d₀ ↦
      τ i * (⟪m i.castSucc, z⟫_ℝ - o i.castSucc))
  have hx'_Uother : x' ∈ Uother := by
    simp only [Uother, mem_iInter, Finset.mem_erase, ne_eq, mem_ofPred_eq]
    intro i ⟨hik, _⟩
    by_cases hi : i.castSucc ∈ activeHyperplanes S x
    · have hxi' : ⟪m i.castSucc, x⟫_ℝ = o i.castSucc := by
        simpa [hS_set] using mem_activeHyperplanes_iff.mp hi
      have hne1 : i.castSucc ≠ k.castSucc := fun h ↦ hik (Fin.castSucc_injective n h)
      have hvi : ⟪m i.castSucc, v⟫_ℝ = τ i := by
        simpa [hne1, Fin.castSucc_ne_last i] using hv ⟨i.castSucc, hi⟩
      have hsq : τ i * τ i = 1 := by rcases hτ_iff i with h | h <;> simp [h]
      simp only [x', inner_add_right, real_inner_smul_right, hxi', hvi, add_sub_cancel_left]
      calc (0 : ℝ) < ε := hεpos
        _ = ε * (τ i * τ i) := by rw [hsq, mul_one]
        _ = τ i * (ε * τ i) := by ring
    · have hεUv : ε ∈ Uv := hδvball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hεpos]; simp only [ε]; linarith)
      exact mem_iInter₂.mp hεUv i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  obtain ⟨δ₀, hδ₀pos, hδ₀ball⟩ := Metric.isOpen_iff.mp hUother_open x' hx'_Uother
  -- Express both gradient jumps as scalar multiples `c₁ • m_last`, `c₂ • m_last`.
  let r₀ : ℝ := δ₀ / (2 * (‖w‖ + 1))
  have hr₀pos : 0 < r₀ := div_pos hδ₀pos (by positivity)
  have hshift_red : ∀ (τ' : Fin n → ℝ) (hτ'eq : ∀ i ≠ k, τ' i = τ i)
      (hτ'k : τ' k = 1 ∨ τ' k = -1),
      x' + (r₀ * τ' k) • w ∈ signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ' ∧
        ⟪m (Fin.last n), x' + (r₀ * τ' k) • w⟫_ℝ = o (Fin.last n) := fun τ' hτ'eq hτ'k ↦ by
    have habs : |τ' k| = 1 := by rcases hτ'k with h | h <;> simp [h]
    have hsq : τ' k * τ' k = 1 := by rcases hτ'k with h | h <;> simp [h]
    refine ⟨mem_signCell_iff.mpr fun i ↦ ?_,
      by rw [inner_add_right, real_inner_smul_right, hx'_last, hwlast, mul_zero, add_zero]⟩
    by_cases hik : i = k
    · subst hik
      simp only [Function.comp_apply, inner_add_right, real_inner_smul_right, hx'_k, hwk, mul_one,
        add_sub_cancel_left]
      calc (0 : ℝ) < r₀ := hr₀pos
        _ = r₀ * (τ' i * τ' i) := by rw [hsq, mul_one]
        _ = τ' i * (r₀ * τ' i) := by ring
    · have hball : x' + (r₀ * τ' k) • w ∈ Metric.ball x' δ₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_mul, habs, mul_one, abs_of_pos hr₀pos]
        calc r₀ * ‖w‖ < r₀ * (2 * (‖w‖ + 1)) :=
              mul_lt_mul_of_pos_left (by linarith [norm_nonneg w]) hr₀pos
          _ = δ₀ := div_mul_cancel₀ δ₀ (by positivity)
      simpa [hτ'eq i hik] using
        mem_iInter₂.mp (hδ₀ball hball) i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
  have h1_pt := hshift_red τ (fun _ _ ↦ rfl) (hτ_iff k)
  have h2_pt := hshift_red (flipAt τ k) (fun i hik ↦ by simp [flipAt, hik])
    (isOrientationVec_iff.mp (isOrientationVec_flipAt hτ k) k)
  obtain ⟨c₁, hc₁⟩ :=
    slope_jump_mem_span_last (hm_ne (Fin.last n)) hf_cont h₁Pos h₁Neg h1_pt.1 h1_pt.2
  obtain ⟨c₂, hc₂⟩ :=
    slope_jump_mem_span_last (hm_ne (Fin.last n)) hf_cont h₂Pos h₂Neg h2_pt.1 h2_pt.2
  -- Show points `z ∈ Uother ∩ S_k` off `S_last` lie in closures of both `τ` and `flipAt τ k` cells.
  have hmem_cl_pair : ∀ (s : ℝ) (z : InputSpace d₀),
      z ∈ Uother → ⟪m k.castSucc, z⟫_ℝ = o k.castSucc →
      0 < s * (⟪m (Fin.last n), z⟫_ℝ - o (Fin.last n)) →
      z ∈ closure (signCell m o (snocOrient τ s)) ∧
        z ∈ closure (signCell m o (snocOrient (flipAt τ k) s)) := fun s z hzU hzk hzlast ↦ by
    have hpt : ∀ (τ' : Fin n → ℝ), (∀ i ≠ k, τ' i = τ i) → (τ' k = 1 ∨ τ' k = -1) →
        z ∈ closure (signCell m o (snocOrient τ' s)) := fun τ' hτ'eq hτ'k ↦ by
      have hopen : IsOpen (Uother ∩ {y : InputSpace d₀ |
          0 < s * (⟪m (Fin.last n), y⟫_ℝ - o (Fin.last n))}) :=
        hUother_open.inter (isOpen_Ioi.preimage
          (by fun_prop : Continuous fun y : InputSpace d₀ ↦
            s * (⟪m (Fin.last n), y⟫_ℝ - o (Fin.last n))))
      obtain ⟨δz, hδzpos, hδzball⟩ := Metric.isOpen_iff.mp hopen z ⟨hzU, hzlast⟩
      have habs : |τ' k| = 1 := by rcases hτ'k with h | h <;> simp [h]
      have hsq : τ' k * τ' k = 1 := by rcases hτ'k with h | h <;> simp [h]
      refine Metric.mem_closure_iff.mpr fun η hη ↦ ?_
      let t : ℝ := min (δz / 2) (η / 2) / (‖w‖ + 1)
      have htpos : 0 < t := div_pos (lt_min (by linarith) (by linarith)) (by positivity)
      have hball : z + (t * τ' k) • w ∈ Metric.ball z δz := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_mul, habs, mul_one, abs_of_pos htpos]
        calc t * ‖w‖ < t * (‖w‖ + 1) := mul_lt_mul_of_pos_left (by linarith) htpos
          _ = min (δz / 2) (η / 2) := div_mul_cancel₀ _ (by positivity)
          _ ≤ δz / 2 := min_le_left _ _
          _ < δz := by linarith
      refine ⟨z + (t * τ' k) • w, mem_signCell_iff.mpr fun j ↦ ?_, ?_⟩
      · refine Fin.lastCases (by simpa [snocOrient] using (hδzball hball).2) (fun i ↦ ?_) j
        by_cases hik : i = k
        · subst hik
          simp only [snocOrient, Fin.snoc_castSucc, inner_add_right, real_inner_smul_right,
            hzk, hwk, mul_one, add_sub_cancel_left]
          calc (0 : ℝ) < t := htpos
            _ = t * (τ' i * τ' i) := by rw [hsq, mul_one]
            _ = τ' i * (t * τ' i) := by ring
        · simpa [snocOrient, hτ'eq i hik] using
            mem_iInter₂.mp (hδzball hball).1 i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_mul, habs, mul_one, abs_of_pos htpos]
        calc t * ‖w‖ < t * (‖w‖ + 1) := mul_lt_mul_of_pos_left (by linarith) htpos
          _ = min (δz / 2) (η / 2) := div_mul_cancel₀ _ (by positivity)
          _ ≤ η / 2 := min_le_right _ _
          _ < η := by linarith
    exact ⟨hpt τ (fun _ _ ↦ rfl) (hτ_iff k),
      hpt (flipAt τ k) (fun i hik ↦ by simp [flipAt, hik])
        (isOrientationVec_iff.mp (isOrientationVec_flipAt hτ k) k)⟩
  let δu : ℝ := δ₀ / (2 * (‖u‖ + 1))
  have hδupos : 0 < δu := div_pos hδ₀pos (by positivity)
  have hray_side : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1),
      ∀ t ∈ Set.Icc (0 : ℝ) (δu / 2),
        (x' + (s * (δu / 2)) • u) + t • (s • u) ∈ closure (signCell m o (snocOrient τ s)) ∧
        (x' + (s * (δu / 2)) • u) + t • (s • u) ∈
          closure (signCell m o (snocOrient (flipAt τ k) s)) := fun s hs t ht ↦ by
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have hsq : s * s = 1 := by rcases hs with rfl | rfl <;> simp
    have hEqz : (x' + (s * (δu / 2)) • u) + t • (s • u) = x' + (s * (δu / 2 + t)) • u := by
      rw [smul_smul, add_assoc, ← add_smul]; congr 2; ring
    rw [hEqz]
    have htsum_pos : 0 < δu / 2 + t := by linarith [ht.1]
    apply hmem_cl_pair s
    · apply hδ₀ball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_mul, habs, one_mul, abs_of_pos htsum_pos]
      calc (δu / 2 + t) * ‖u‖ ≤ δu * ‖u‖ :=
            mul_le_mul_of_nonneg_right (by linarith [ht.2]) (norm_nonneg u)
        _ < δu * (2 * (‖u‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg u]) hδupos
        _ = δ₀ := div_mul_cancel₀ δ₀ (by positivity)
    · rw [inner_add_right, real_inner_smul_right, hx'_k, huk, mul_zero, add_zero]
    · rw [inner_add_right, real_inner_smul_right, hx'_last, hulast, mul_one, add_sub_cancel_left]
      calc (0 : ℝ) < δu / 2 + t := htsum_pos
        _ = (s * s) * (δu / 2 + t) := by rw [hsq, one_mul]
        _ = s * (s * (δu / 2 + t)) := by ring
  have hu_pos : ⟪a₁Pos, u⟫_ℝ = ⟪a₂Pos, u⟫_ℝ := by
    simpa using inner_eq_of_ray_in_closure hf_cont h₁Pos h₂Pos (by linarith : 0 < δu / 2)
      (hray_side 1 (Or.inl rfl))
  have hu_neg : ⟪a₁Neg, u⟫_ℝ = ⟪a₂Neg, u⟫_ℝ := by
    have h := inner_eq_of_ray_in_closure hf_cont h₁Neg h₂Neg (by linarith : 0 < δu / 2)
      (hray_side (-1) (Or.inr rfl))
    simpa [real_inner_smul_right] using h
  have hc_eq : c₂ = c₁ := by
    have hdiff : ⟪a₂Pos - a₂Neg, u⟫_ℝ = ⟪a₁Pos - a₁Neg, u⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left, hu_pos, hu_neg]
    rw [hc₂, hc₁, real_inner_smul_left, real_inner_smul_left, hulast, mul_one, mul_one] at hdiff
    exact hdiff
  rw [hc₂, hc₁, hc_eq]

/-- Path-constancy of the gradient jump along `S (Fin.last n)` (lines 901–906). -/
private lemma exists_const_kink_last {d₀ n : ℕ}
    {S : Fin (n + 1) → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {m : Fin (n + 1) → InputSpace d₀} {o : Fin (n + 1) → ℝ}
    (hm_ne : ∀ k, m k ≠ 0)
    (hS : ∀ k, S k = affineHyperplaneOfBreakline (hm_ne k) (o k))
    (hdim : ArrangementInGeneralPosition S)
    {f : InputSpace d₀ → ℝ} (hf : IsPiecewiseAffineWithBreaklines S f) :
    ∃ Δlast : ℝ, ∀ (τ : Fin n → ℝ), IsOrientationVec τ →
      (signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ ∩
        (S (Fin.last n) : Set (InputSpace d₀))).Nonempty →
      ∀ (aPos aNeg : InputSpace d₀) (bPos bNeg : ℝ),
        (∀ z ∈ signCell m o (snocOrient τ 1), f z = ⟪aPos, z⟫_ℝ + bPos) →
        (∀ z ∈ signCell m o (snocOrient τ (-1)), f z = ⟪aNeg, z⟫_ℝ + bNeg) →
        aPos - aNeg = Δlast • m (Fin.last n) := by
  classical
  have hf_cont : Continuous f := (isPiecewiseAffineWithBreaklines_iff.mp hf).2.1
  have hS_set : ∀ j, (S j : Set (InputSpace d₀)) = breaklineHyperplane (m j, o j) :=
    fun j ↦ by rw [hS j, coe_affineHyperplaneOfBreakline]
  let slopeOf : (Fin (n + 1) → ℝ) → InputSpace d₀ := fun σ ↦
    if h : (signCell m o σ).Nonempty then
      (exists_unique_slope_on_signCell hS_set hf h).choose.1
    else 0
  let biasOf : (Fin (n + 1) → ℝ) → ℝ := fun σ ↦
    if h : (signCell m o σ).Nonempty then
      (exists_unique_slope_on_signCell hS_set hf h).choose.2
    else 0
  have hslopeOf_spec : ∀ σ (h : (signCell m o σ).Nonempty),
      ∀ z ∈ signCell m o σ, f z = ⟪slopeOf σ, z⟫_ℝ + biasOf σ := fun σ h ↦ by
    dsimp only [slopeOf, biasOf]
    split_ifs
    exact (exists_unique_slope_on_signCell hS_set hf h).choose_spec.1
  have hslopeOf_eq : ∀ σ (h : (signCell m o σ).Nonempty) (a : InputSpace d₀) (b : ℝ),
      (∀ z ∈ signCell m o σ, f z = ⟪a, z⟫_ℝ + b) → slopeOf σ = a := fun σ h a b hab ↦
    (affine_unique_on_open (isOpen_signCell m o σ) h fun z hz ↦
      (hslopeOf_spec σ h z hz).symm.trans (hab z hz)).1
  let jumpOf : (Fin n → ℝ) → InputSpace d₀ := fun τ ↦
    slopeOf (snocOrient τ 1) - slopeOf (snocOrient τ (-1))
  -- Lift `x ∈ closure C'(τ) ∩ S_{last}` to nonemptiness of `C(τ, ±1)`.
  have hlift_ne : ∀ (x : InputSpace d₀) (hx_last : x ∈ (S (Fin.last n) : Set (InputSpace d₀)))
      (τ' : Fin n → ℝ) (hτ' : IsOrientationVec τ')
      (hx_cl' : x ∈ closure (signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ')),
      (signCell m o (snocOrient τ' 1)).Nonempty ∧ (signCell m o (snocOrient τ' (-1))).Nonempty := by
    intro x hx_last τ' hτ' hx_cl'
    have hli := linearIndependent_activeNormals hm_ne hS hdim x
    have hpert : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1),
        (signCell m o (snocOrient τ' s)).Nonempty := fun s hs ↦ by
      obtain ⟨y, hy⟩ := exists_inner_eq_of_linearIndependent hli
        (fun j : {j : Fin (n + 1) // j ∈ activeHyperplanes S x} ↦ snocOrient τ' s j.1)
      let Uy : Set ℝ :=
        ⋂ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.castSucc ∉ activeHyperplanes S x),
          {t : ℝ | 0 < τ' i * (⟪m i.castSucc, x + t • y⟫_ℝ - o i.castSucc)}
      have hUy_open : IsOpen Uy := isOpen_biInter_finset fun i _ ↦
        isOpen_Ioi.preimage (by fun_prop : Continuous fun t : ℝ ↦
          τ' i * (⟪m i.castSucc, x + t • y⟫_ℝ - o i.castSucc))
      have h0_Uy : (0 : ℝ) ∈ Uy := by
        simp only [Uy, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
        intro i hi; rw [zero_smul, add_zero]
        have hne : ⟪m i.castSucc, x⟫_ℝ ≠ o i.castSucc := fun heq ↦
          hi (mem_activeHyperplanes_iff.mpr
            (by rw [hS_set, mem_breaklineHyperplane_iff]; exact heq))
        have hne0 : τ' i ≠ 0 := by rcases isOrientationVec_iff.mp hτ' i with h | h <;> simp [h]
        exact lt_of_le_of_ne (nonneg_of_mem_closure_signCell hx_cl' i)
          (Ne.symm (mul_ne_zero hne0 (sub_ne_zero.mpr hne)))
      obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hUy_open 0 h0_Uy
      have htUy : δ / 2 ∈ Uy := hδball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
      refine ⟨x + (δ / 2) • y, mem_signCell_iff.mpr fun j ↦ ?_⟩
      by_cases hj : j ∈ activeHyperplanes S x
      · have hxj : ⟪m j, x⟫_ℝ = o j := by simpa [hS_set] using mem_activeHyperplanes_iff.mp hj
        have hsq : snocOrient τ' s j * snocOrient τ' s j = 1 := by
          rcases isOrientationVec_iff.mp (isOrientationVec_snocOrient hτ' hs) j with h | h <;>
            simp [h]
        rw [inner_add_right, real_inner_smul_right, hxj, hy ⟨j, hj⟩, add_sub_cancel_left]
        calc (0 : ℝ) < δ / 2 := by linarith
          _ = (δ / 2) * (snocOrient τ' s j * snocOrient τ' s j) := by rw [hsq, mul_one]
          _ = snocOrient τ' s j * ((δ / 2) * snocOrient τ' s j) := by ring
      · refine Fin.lastCases (fun h ↦ False.elim (h (mem_activeHyperplanes_iff.mpr hx_last)))
          (fun i hi ↦ ?_) j hj
        simpa [snocOrient] using
          mem_iInter₂.mp htUy i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    exact ⟨hpert 1 (Or.inl rfl), hpert (-1) (Or.inr rfl)⟩
  -- Multi-flip invariance at `x ∈ closure C'(τ₁) ∩ S_{last}` when `τ₁, τ₂` agree off `ρ(x)`.
  have hmulti_flip : ∀ (x : InputSpace d₀) (hx_last : x ∈ (S (Fin.last n) : Set (InputSpace d₀)))
      (τ₁ τ₂ : Fin n → ℝ) (hτ₁ : IsOrientationVec τ₁) (hτ₂ : IsOrientationVec τ₂)
      (hx_cl₁ : x ∈ closure (signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ₁))
      (hagree : ∀ i : Fin n, i.castSucc ∉ activeHyperplanes S x → τ₂ i = τ₁ i),
      jumpOf τ₂ = jumpOf τ₁ := by
    intro x hx_last τ₁ τ₂ hτ₁ hτ₂ hx_cl₁ hagree
    suffices ∀ (F : Finset (Fin n)) (τa τb : Fin n → ℝ),
        IsOrientationVec τa → IsOrientationVec τb →
        x ∈ closure (signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τa) →
        (∀ i ∈ F, i.castSucc ∈ activeHyperplanes S x) →
        (∀ i ∉ F, τb i = τa i) → jumpOf τb = jumpOf τa by
      refine this (Finset.univ.filter fun i ↦ τ₂ i ≠ τ₁ i) τ₁ τ₂ hτ₁ hτ₂ hx_cl₁
        (fun i hi ↦ by by_contra hnot; exact (Finset.mem_filter.mp hi).2 (hagree i hnot))
        (fun i hi ↦ by by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro τa τb _ _ _ _ hEq
      rw [show τb = τa from funext fun i ↦ hEq i (Finset.notMem_empty i)]
    | @insert k F _ ih =>
      intro τa τb hτa hτb hx_cla hsub hEq
      by_cases hk : τb k = τa k
      · refine ih τa τb hτa hτb hx_cla (fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ if hik : i = k then hik ▸ hk
            else hEq i fun hm ↦ (Finset.mem_insert.mp hm).elim hik hi)
      · let τmid : Fin n → ℝ := flipAt τa k
        have hτmid : IsOrientationVec τmid := isOrientationVec_flipAt hτa k
        have hmid_eq : τb k = τmid k := by
          simp only [τmid, flipAt, Function.update_self]
          rcases isOrientationVec_iff.mp hτa k with ha | ha <;>
            rcases isOrientationVec_iff.mp hτb k with hb | hb
          · exact False.elim (hk (hb.trans ha.symm))
          · rw [ha, hb]
          · rw [ha, hb, neg_neg]
          · exact False.elim (hk (hb.trans ha.symm))
        have hx_k : x ∈ (S k.castSucc : Set (InputSpace d₀)) :=
          mem_activeHyperplanes_iff.mp (hsub k (Finset.mem_insert_self k F))
        have hx_cl_mid : x ∈ closure (signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τmid) :=
          (mem_closure_signCell_of_agree_outside_active (fun i ↦ hm_ne i.castSucc)
            (fun i ↦ hS i.castSucc) (arrangementInGeneralPosition_of_sub hm_ne hS hdim) hτmid
            hx_cla fun i hi ↦ by
              have hik : i ≠ k := fun heq ↦ hi (heq ▸ mem_activeHyperplanes_iff.mpr hx_k)
              simp [τmid, flipAt, hik]).1
        have hne_a := hlift_ne x hx_last τa hτa hx_cla
        have hne_mid := hlift_ne x hx_last τmid hτmid hx_cl_mid
        have hstep : jumpOf τmid = jumpOf τa :=
          slope_jump_eq_of_flip hm_ne hS hdim hf hτa k hx_cla hx_k hx_last
            (hslopeOf_spec _ hne_a.1) (hslopeOf_spec _ hne_a.2)
            (hslopeOf_spec _ hne_mid.1) (hslopeOf_spec _ hne_mid.2)
        have hrest : jumpOf τb = jumpOf τmid :=
          ih τmid τb hτmid hτb hx_cl_mid (fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))
            fun i hi ↦ by
              by_cases hik : i = k
              · subst hik; exact hmid_eq
              · rw [hEq i fun hm ↦ (Finset.mem_insert.mp hm).elim hik hi]
                simp [τmid, flipAt, hik]
        exact hrest.trans hstep
  -- Line-segment path `γ(t) = (1 - t) • x₁ + t • x₂` inside `S (Fin.last n)` (lines 901–906).
  have hjump_const : ∀ (τ₁ τ₂ : Fin n → ℝ) (hτ₁ : IsOrientationVec τ₁) (hτ₂ : IsOrientationVec τ₂)
      (x₁ x₂ : InputSpace d₀),
      x₁ ∈ signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ₁ →
      x₁ ∈ (S (Fin.last n) : Set (InputSpace d₀)) →
      x₂ ∈ signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ₂ →
      x₂ ∈ (S (Fin.last n) : Set (InputSpace d₀)) →
      jumpOf τ₂ = jumpOf τ₁ := by
    intro τ₁ τ₂ hτ₁ hτ₂ x₁ x₂ hx₁_red hx₁_last hx₂_red hx₂_last
    let γ : ℝ → InputSpace d₀ := fun t ↦ (1 - t) • x₁ + t • x₂
    have hγ_last : ∀ t : ℝ, γ t ∈ (S (Fin.last n) : Set (InputSpace d₀)) := fun t ↦ by
      have h1 : ⟪m (Fin.last n), x₁⟫_ℝ = o (Fin.last n) := by simpa [hS_set] using hx₁_last
      have h2 : ⟪m (Fin.last n), x₂⟫_ℝ = o (Fin.last n) := by simpa [hS_set] using hx₂_last
      rw [hS_set, mem_breaklineHyperplane_iff]
      simp only [γ, inner_add_right, real_inner_smul_right, h1, h2]; ring
    let crossTimes : Finset ℝ :=
      (Finset.univ.filter fun i : Fin n ↦
        ⟪m i.castSucc, x₂⟫_ℝ ≠ ⟪m i.castSucc, x₁⟫_ℝ ∧
          (o i.castSucc - ⟪m i.castSucc, x₁⟫_ℝ) /
            (⟪m i.castSucc, x₂⟫_ℝ - ⟪m i.castSucc, x₁⟫_ℝ) ∈ Set.Ioo (0 : ℝ) 1).image
      fun i ↦ (o i.castSucc - ⟪m i.castSucc, x₁⟫_ℝ) /
        (⟪m i.castSucc, x₂⟫_ℝ - ⟪m i.castSucc, x₁⟫_ℝ)
    have hcross_iff : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∃ i : Fin n, γ t ∈ (S i.castSucc : Set (InputSpace d₀))) ↔ t ∈ crossTimes :=
      fun t ht ↦ by
        have hlin : ∀ i : Fin n, ⟪m i.castSucc, γ t⟫_ℝ =
            ⟪m i.castSucc, x₁⟫_ℝ + t * (⟪m i.castSucc, x₂⟫_ℝ - ⟪m i.castSucc, x₁⟫_ℝ) :=
          fun i ↦ by simp only [γ, inner_add_right, real_inner_smul_right]; ring
        constructor
        · rintro ⟨i, hi⟩
          rw [hS_set, mem_breaklineHyperplane_iff, hlin i] at hi
          have hd : ⟪m i.castSucc, x₂⟫_ℝ - ⟪m i.castSucc, x₁⟫_ℝ ≠ 0 := fun h0 ↦ by
            rw [h0, mul_zero, add_zero] at hi
            have := mem_signCell_iff.mp hx₁_red i
            simp only [Function.comp_apply, hi, sub_self, mul_zero] at this
            exact lt_irrefl _ this
          have hteq : (o i.castSucc - ⟪m i.castSucc, x₁⟫_ℝ) /
              (⟪m i.castSucc, x₂⟫_ℝ - ⟪m i.castSucc, x₁⟫_ℝ) = t := by
            rw [div_eq_iff hd]; linarith
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            sub_ne_zero.mp hd, hteq.symm ▸ ht⟩, hteq⟩
        · intro ht_mem
          obtain ⟨i, hi, hteq⟩ := Finset.mem_image.mp ht_mem
          have hd := sub_ne_zero.mpr (Finset.mem_filter.mp hi).2.1
          refine ⟨i, ?_⟩
          rw [hS_set, mem_breaklineHyperplane_iff, hlin i, ← hteq, div_mul_cancel₀ _ hd]; ring
    let orientAt : ℝ → Fin n → ℝ := fun t i ↦ Real.sign (⟪m i.castSucc, γ t⟫_ℝ - o i.castSucc)
    have hγ_mem_orientAt : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ crossTimes →
        IsOrientationVec (orientAt t) ∧
          γ t ∈ signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) (orientAt t) :=
      fun t ht ht_nc ↦ by
        have hne : ∀ i : Fin n, ⟪m i.castSucc, γ t⟫_ℝ - o i.castSucc ≠ 0 := fun i h0 ↦ by
          have heq := sub_eq_zero.mp h0
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simp only [γ, sub_zero, one_smul, zero_smul, add_zero] at heq
            have := mem_signCell_iff.mp hx₁_red i
            simp only [Function.comp_apply, heq, sub_self, mul_zero] at this
            exact lt_irrefl _ this
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · simp only [γ, sub_self, zero_smul, one_smul, zero_add] at heq
              have := mem_signCell_iff.mp hx₂_red i
              simp only [Function.comp_apply, heq, sub_self, mul_zero] at this
              exact lt_irrefl _ this
            · exact ht_nc ((hcross_iff t ⟨ht0, ht1⟩).mp
                ⟨i, by rw [hS_set, mem_breaklineHyperplane_iff]; exact heq⟩)
        exact ⟨isOrientationVec_iff.mpr fun i ↦ (Real.sign_apply_eq_of_ne_zero _ (hne i)).symm,
          mem_signCell_iff.mpr fun i ↦ Real.sign_mul_pos_of_ne_zero _ (hne i)⟩
    have hcl_endpoints : ∀ {a b s : ℝ}, 0 ≤ a → b ≤ 1 →
        (∀ t ∈ Set.Ioo a b, t ∉ crossTimes) → s ∈ Set.Ioo a b →
        γ a ∈ closure (signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) (orientAt s)) ∧
          γ b ∈ closure (signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) (orientAt s)) := by
      intro a b s ha hb hdisj hs
      have hconst : ∀ t ∈ Set.Ioo a b, orientAt t = orientAt s := fun t ht ↦ funext fun i ↦ by
        have hno0 : ∀ u ∈ Set.Ioo a b, ⟪m i.castSucc, γ u⟫_ℝ - o i.castSucc ≠ 0 := fun u hu h0 ↦
          hdisj u hu ((hcross_iff u ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩).mp
            ⟨i, by rw [hS_set, mem_breaklineHyperplane_iff]; exact sub_eq_zero.mp h0⟩)
        have hpre := (isPreconnected_Ioo (a := a) (b := b)).image
          (fun u ↦ ⟪m i.castSucc, γ u⟫_ℝ - o i.castSucc)
          (by fun_prop : Continuous fun u ↦ ⟪m i.castSucc, γ u⟫_ℝ - o i.castSucc).continuousOn
        dsimp only [orientAt]
        rcases lt_or_gt_of_ne (hno0 t ht) with h1 | h1 <;>
          rcases lt_or_gt_of_ne (hno0 s hs) with h2 | h2
        · rw [Real.sign_of_neg h1, Real.sign_of_neg h2]
        · obtain ⟨u, hu, hu0⟩ := hpre.Icc_subset ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ ⟨h1.le, h2.le⟩
          exact False.elim (hno0 u hu hu0)
        · obtain ⟨u, hu, hu0⟩ := hpre.Icc_subset ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ ⟨h2.le, h1.le⟩
          exact False.elim (hno0 u hu hu0)
        · rw [Real.sign_of_pos h1, Real.sign_of_pos h2]
      have hsub : γ '' Set.Ioo a b ⊆
          signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) (orientAt s) := by
        rintro _ ⟨t, ht, rfl⟩
        rw [← hconst t ht]
        exact (hγ_mem_orientAt t ⟨le_trans ha ht.1.le, le_trans ht.2.le hb⟩ (hdisj t ht)).2
      have hcont_γ : Continuous γ := by fun_prop
      have hab : a < b := lt_trans hs.1 hs.2
      exact ⟨closure_mono hsub (image_closure_subset_closure_image hcont_γ
          ⟨a, by rw [closure_Ioo hab.ne]; exact ⟨le_refl a, hab.le⟩, rfl⟩),
        closure_mono hsub (image_closure_subset_closure_image hcont_γ
          ⟨b, by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_refl b⟩, rfl⟩)⟩
    -- Helper: if `0 < τa i * v` and `0 ≤ τb i * v` with `τa, τb ∈ {±1}`, then `τb i = τa i`.
    have hsign_eq : ∀ {s₁ s₂ v : ℝ}, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
        0 < s₁ * v → 0 ≤ s₂ * v → s₂ = s₁ := fun hs₁ hs₂ h1 h2 ↦ by
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> linarith
    suffices ∀ (F : Finset ℝ) (a : ℝ), 0 ≤ a → a < 1 →
        (∀ t ∈ crossTimes, a < t → t ∈ F) → (∀ t ∈ F, a < t ∧ t < 1) →
        ∀ (τa : Fin n → ℝ), IsOrientationVec τa →
          γ a ∈ closure (signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τa) →
          (∀ i : Fin n, i.castSucc ∉ activeHyperplanes S (γ a) →
            0 < τa i * (⟪m i.castSucc, γ a⟫_ℝ - o i.castSucc)) →
          jumpOf τ₂ = jumpOf τa by
      refine this crossTimes 0 (le_refl 0) zero_lt_one (fun _ h _ ↦ h)
        (fun t ht ↦ let ⟨_, hi, hEq⟩ := Finset.mem_image.mp ht; hEq ▸ (Finset.mem_filter.mp hi).2.2)
        τ₁ hτ₁ (by simpa [γ] using subset_closure hx₁_red)
        (fun i _ ↦ by simpa [γ] using mem_signCell_iff.mp hx₁_red i)
    intro F
    induction hnF : F.card using Nat.strong_induction_on generalizing F with
    | _ N ih =>
      intro a ha0 ha1 hcov hF_in τa hτa hcl_a hnonact_a
      by_cases hFemp : F = ∅
      · let s : ℝ := (a + 1) / 2
        have hs : s ∈ Set.Ioo a 1 := ⟨by simp only [s]; linarith, by simp only [s]; linarith⟩
        have hno : ∀ t ∈ Set.Ioo a 1, t ∉ crossTimes := fun t ht hmem ↦ by
          have := hcov t hmem ht.1; rw [hFemp] at this; exact Finset.notMem_empty t this
        have hcl_s := hcl_endpoints ha0 (le_refl 1) hno hs
        have hs_mem := hγ_mem_orientAt s ⟨le_trans ha0 hs.1.le, hs.2.le⟩ (hno s hs)
        have hagree : ∀ i : Fin n, i.castSucc ∉ activeHyperplanes S (γ a) →
            orientAt s i = τa i := fun i hi ↦
          hsign_eq (isOrientationVec_iff.mp hτa i) (isOrientationVec_iff.mp hs_mem.1 i)
            (hnonact_a i hi) (nonneg_of_mem_closure_signCell hcl_s.1 i)
        have hτ₂_eq : orientAt s = τ₂ := funext fun i ↦
          hsign_eq (isOrientationVec_iff.mp hτ₂ i) (isOrientationVec_iff.mp hs_mem.1 i)
            (mem_signCell_iff.mp hx₂_red i)
            (nonneg_of_mem_closure_signCell (by simpa [γ] using hcl_s.2) i)
        rw [← hτ₂_eq]
        exact hmulti_flip (γ a) (hγ_last a) τa (orientAt s) hτa hs_mem.1 hcl_a hagree
      · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFemp
        let b : ℝ := F.min' hFne
        have hb_mem : b ∈ F := Finset.min'_mem F hFne
        have hb_in : a < b ∧ b < 1 := hF_in b hb_mem
        let s : ℝ := (a + b) / 2
        have hs : s ∈ Set.Ioo a b :=
          ⟨by simp only [s]; linarith [hb_in.1], by simp only [s]; linarith [hb_in.1]⟩
        have hno : ∀ t ∈ Set.Ioo a b, t ∉ crossTimes := fun t ht hmem ↦
          not_le_of_gt ht.2 (Finset.min'_le F t (hcov t hmem ht.1))
        have hcl_s := hcl_endpoints ha0 hb_in.2.le hno hs
        have hs_mem := hγ_mem_orientAt s ⟨le_trans ha0 hs.1.le, le_trans hs.2.le hb_in.2.le⟩
          (hno s hs)
        have hagree : ∀ i : Fin n, i.castSucc ∉ activeHyperplanes S (γ a) →
            orientAt s i = τa i := fun i hi ↦
          hsign_eq (isOrientationVec_iff.mp hτa i) (isOrientationVec_iff.mp hs_mem.1 i)
            (hnonact_a i hi) (nonneg_of_mem_closure_signCell hcl_s.1 i)
        have hj1 : jumpOf (orientAt s) = jumpOf τa :=
          hmulti_flip (γ a) (hγ_last a) τa (orientAt s) hτa hs_mem.1 hcl_a hagree
        have hnonact_b : ∀ i : Fin n, i.castSucc ∉ activeHyperplanes S (γ b) →
            0 < orientAt s i * (⟪m i.castSucc, γ b⟫_ℝ - o i.castSucc) := fun i hi ↦ by
          have hne : ⟪m i.castSucc, γ b⟫_ℝ ≠ o i.castSucc := fun heq ↦
            hi (mem_activeHyperplanes_iff.mpr
              (by rw [hS_set, mem_breaklineHyperplane_iff]; exact heq))
          have hne0 : orientAt s i ≠ 0 := by
            rcases isOrientationVec_iff.mp hs_mem.1 i with h | h <;> simp [h]
          exact lt_of_le_of_ne (nonneg_of_mem_closure_signCell hcl_s.2 i)
            (Ne.symm (mul_ne_zero hne0 (sub_ne_zero.mpr hne)))
        have hj2 : jumpOf τ₂ = jumpOf (orientAt s) :=
          ih (F.erase b).card (hnF ▸ Finset.card_erase_lt_of_mem hb_mem) (F.erase b) rfl b
            (le_trans ha0 hb_in.1.le) hb_in.2
            (fun t ht htb ↦ Finset.mem_erase.mpr ⟨htb.ne', hcov t ht (lt_trans hb_in.1 htb)⟩)
            (fun t ht ↦ let ⟨htne, htF⟩ := Finset.mem_erase.mp ht
              ⟨lt_of_le_of_ne (Finset.min'_le F t htF) (Ne.symm htne), (hF_in t htF).2⟩)
            (orientAt s) hs_mem.1 hcl_s.2 hnonact_b
        exact hj2.trans hj1
  -- Extract the constant scalar `Δlast`.
  by_cases hex : ∃ (τ₀ : Fin n → ℝ) (_ : IsOrientationVec τ₀),
      (signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ₀ ∩
        (S (Fin.last n) : Set (InputSpace d₀))).Nonempty
  · obtain ⟨τ₀, hτ₀, x₀, hx₀_red, hx₀_last⟩ := hex
    have hx₀_eq : ⟪m (Fin.last n), x₀⟫_ℝ = o (Fin.last n) := by simpa [hS_set] using hx₀_last
    have hne₀_pos := (mem_closure_snoc_of_red_and_last (hm_ne (Fin.last n)) hx₀_red hx₀_eq
      (Or.inl rfl)).2
    have hne₀_neg := (mem_closure_snoc_of_red_and_last (hm_ne (Fin.last n)) hx₀_red hx₀_eq
      (Or.inr rfl)).2
    obtain ⟨Δlast, hΔlast⟩ := slope_jump_mem_span_last (hm_ne (Fin.last n)) hf_cont
      (hslopeOf_spec _ hne₀_pos) (hslopeOf_spec _ hne₀_neg) hx₀_red hx₀_eq
    refine ⟨Δlast, fun τ hτ ⟨x, hx_red, hx_last⟩ aPos aNeg bPos bNeg hPos hNeg ↦ ?_⟩
    have hx_eq : ⟪m (Fin.last n), x⟫_ℝ = o (Fin.last n) := by simpa [hS_set] using hx_last
    have haPos := hslopeOf_eq _ (mem_closure_snoc_of_red_and_last (hm_ne (Fin.last n)) hx_red
      hx_eq (Or.inl rfl)).2 aPos bPos hPos
    have haNeg := hslopeOf_eq _ (mem_closure_snoc_of_red_and_last (hm_ne (Fin.last n)) hx_red
      hx_eq (Or.inr rfl)).2 aNeg bNeg hNeg
    rw [← haPos, ← haNeg]
    change jumpOf τ = Δlast • m (Fin.last n)
    rw [hjump_const τ₀ τ hτ₀ hτ x₀ x hx₀_red hx₀_last hx_red hx_last]
    exact hΔlast
  · exact ⟨0, fun τ hτ hne ↦ False.elim (hex ⟨τ, hτ, hne⟩)⟩

/-- Peeling off the last breakline `S (Fin.last n)` (lines 946–955): `f(x) - Δ_n (⟪m_n, x⟫ - o_n)_+`
is piecewise affine with the first `n` breaklines `S ∘ Fin.castSucc`. -/
private lemma peel_last_breakline {d₀ n : ℕ}
    {S : Fin (n + 1) → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {m : Fin (n + 1) → InputSpace d₀} {o : Fin (n + 1) → ℝ}
    (hm_ne : ∀ k, m k ≠ 0)
    (hS : ∀ k, S k = affineHyperplaneOfBreakline (hm_ne k) (o k))
    (hdim : ArrangementInGeneralPosition S)
    {f : InputSpace d₀ → ℝ} (hf : IsPiecewiseAffineWithBreaklines S f) :
    ∃ Δlast : ℝ,
      IsPiecewiseAffineWithBreaklines (S ∘ Fin.castSucc)
        (fun x ↦ f x - Δlast * Real.relu (⟪m (Fin.last n), x⟫_ℝ - o (Fin.last n))) := by
  obtain ⟨hf_inj, hf_cont, hf_aff⟩ := isPiecewiseAffineWithBreaklines_iff.mp hf
  have hS_set : ∀ j, (S j : Set (InputSpace d₀)) = breaklineHyperplane (m j, o j) :=
    fun j ↦ by rw [hS j, coe_affineHyperplaneOfBreakline]
  obtain ⟨Δlast, hΔlast⟩ := exists_const_kink_last hm_ne hS hdim hf
  let g : InputSpace d₀ → ℝ :=
    fun x ↦ f x - Δlast * Real.relu (⟪m (Fin.last n), x⟫_ℝ - o (Fin.last n))
  have hg_cont : Continuous g :=
    hf_cont.sub (continuous_const.mul (Real.continuous_relu.comp
      (((innerSL ℝ (m (Fin.last n))).continuous).sub continuous_const)))
  refine ⟨Δlast, isPiecewiseAffineWithBreaklines_iff.mpr
    ⟨hf_inj.comp (Fin.castSucc_injective n), hg_cont, fun C hC ↦ ?_⟩⟩
  obtain ⟨τ, hτ, rfl⟩ := exists_signCell_of_isBreaklineCell (fun i ↦ hS_set i.castSucc) hC
  let Cpos := signCell m o (snocOrient τ 1)
  let Cneg := signCell m o (snocOrient τ (-1))
  have hpart : ∀ x ∈ signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ,
      (0 < ⟪m (Fin.last n), x⟫_ℝ - o (Fin.last n) → x ∈ Cpos) ∧
      (⟪m (Fin.last n), x⟫_ℝ - o (Fin.last n) < 0 → x ∈ Cneg) := fun x hx ↦
    ⟨fun hpos ↦ mem_signCell_iff.mpr fun j ↦ Fin.lastCases (by simpa [snocOrient] using hpos)
        (fun i ↦ by simpa [snocOrient] using mem_signCell_iff.mp hx i) j,
      fun hneg ↦ mem_signCell_iff.mpr fun j ↦ Fin.lastCases
        (by simp only [snocOrient, Fin.snoc_last]; linarith)
        (fun i ↦ by simpa [snocOrient] using mem_signCell_iff.mp hx i) j⟩
  by_cases hpos_ne : Cpos.Nonempty
  · obtain ⟨aPos, bPos, hPos⟩ := hf_aff Cpos (isBreaklineCell_of_signCell_nonempty hS_set hpos_ne)
    by_cases hneg_ne : Cneg.Nonempty
    · obtain ⟨aNeg, bNeg, hNeg⟩ :=
        hf_aff Cneg (isBreaklineCell_of_signCell_nonempty hS_set hneg_ne)
      obtain ⟨xp, hxp⟩ := hpos_ne; obtain ⟨xn, hxn⟩ := hneg_ne
      have hxp_red : xp ∈ signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ :=
        mem_signCell_iff.mpr fun i ↦ by
          simpa [snocOrient] using mem_signCell_iff.mp hxp i.castSucc
      have hxn_red : xn ∈ signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ :=
        mem_signCell_iff.mpr fun i ↦ by
          simpa [snocOrient] using mem_signCell_iff.mp hxn i.castSucc
      have hpre := (convex_signCell (m ∘ Fin.castSucc) (o ∘ Fin.castSucc) τ).isPreconnected.image
        (fun z ↦ ⟪m (Fin.last n), z⟫_ℝ - o (Fin.last n))
        (((innerSL ℝ (m (Fin.last n))).continuous).sub continuous_const).continuousOn
      have hxp_gt : 0 < ⟪m (Fin.last n), xp⟫_ℝ - o (Fin.last n) := by
        simpa [snocOrient] using mem_signCell_iff.mp hxp (Fin.last n)
      have hxn_lt : ⟪m (Fin.last n), xn⟫_ℝ - o (Fin.last n) < 0 := by
        have := mem_signCell_iff.mp hxn (Fin.last n)
        simp only [snocOrient, Fin.snoc_last] at this; linarith
      obtain ⟨x₀, hx₀_red, hx₀_zero⟩ :=
        hpre.Icc_subset ⟨xn, hxn_red, rfl⟩ ⟨xp, hxp_red, rfl⟩ ⟨hxn_lt.le, hxp_gt.le⟩
      have hx₀_eq : ⟪m (Fin.last n), x₀⟫_ℝ = o (Fin.last n) := sub_eq_zero.mp hx₀_zero
      have hjump := hΔlast τ hτ
        ⟨x₀, hx₀_red, by rw [hS_set, mem_breaklineHyperplane_iff]; exact hx₀_eq⟩
        aPos aNeg bPos bNeg hPos hNeg
      have ha_eq : aPos - Δlast • m (Fin.last n) = aNeg := by rw [← hjump]; abel
      have hb_eq : bPos + Δlast * o (Fin.last n) = bNeg := by
        have h1 := eq_affine_on_closure hf_cont hPos x₀
          (mem_closure_snoc_of_red_and_last (hm_ne (Fin.last n)) hx₀_red hx₀_eq (Or.inl rfl)).1
        have h2 := eq_affine_on_closure hf_cont hNeg x₀
          (mem_closure_snoc_of_red_and_last (hm_ne (Fin.last n)) hx₀_red hx₀_eq (Or.inr rfl)).1
        have hdiff : ⟪aPos, x₀⟫_ℝ - ⟪aNeg, x₀⟫_ℝ = Δlast * o (Fin.last n) := by
          rw [← inner_sub_left, hjump, real_inner_smul_left, hx₀_eq]
        linarith
      have hg_pos : ∀ x ∈ Cpos, g x = ⟪aNeg, x⟫_ℝ + bNeg := fun x hx ↦ by
        have hgt : 0 < ⟪m (Fin.last n), x⟫_ℝ - o (Fin.last n) := by
          simpa [snocOrient] using mem_signCell_iff.mp hx (Fin.last n)
        simp only [g, hPos x hx, Real.relu_of_nonneg hgt.le]
        rw [← ha_eq, ← hb_eq, inner_sub_left, real_inner_smul_left]; ring
      refine ⟨aNeg, bNeg, fun x hx ↦ ?_⟩
      rcases lt_trichotomy (⟪m (Fin.last n), x⟫_ℝ - o (Fin.last n)) 0 with hlt | heq | hgt
      · simp only [hNeg x ((hpart x hx).2 hlt), Real.relu_of_nonpos hlt.le, mul_zero, sub_zero]
      · exact eq_affine_on_closure hg_cont hg_pos x
          (mem_closure_snoc_of_red_and_last (hm_ne (Fin.last n)) hx (sub_eq_zero.mp heq)
            (Or.inl rfl)).1
      · exact hg_pos x ((hpart x hx).1 hgt)
    · refine ⟨aPos - Δlast • m (Fin.last n), bPos + Δlast * o (Fin.last n), fun x hx ↦ ?_⟩
      rcases lt_trichotomy (⟪m (Fin.last n), x⟫_ℝ - o (Fin.last n)) 0 with hlt | heq | hgt
      · exact False.elim (hneg_ne ⟨x, (hpart x hx).2 hlt⟩)
      · exact False.elim (hneg_ne (mem_closure_snoc_of_red_and_last (hm_ne (Fin.last n)) hx
          (sub_eq_zero.mp heq) (Or.inr rfl)).2)
      · simp only [hPos x ((hpart x hx).1 hgt), Real.relu_of_nonneg hgt.le,
          inner_sub_left, real_inner_smul_left]; ring
  · by_cases hneg_ne : Cneg.Nonempty
    · obtain ⟨aNeg, bNeg, hNeg⟩ :=
        hf_aff Cneg (isBreaklineCell_of_signCell_nonempty hS_set hneg_ne)
      refine ⟨aNeg, bNeg, fun x hx ↦ ?_⟩
      rcases lt_trichotomy (⟪m (Fin.last n), x⟫_ℝ - o (Fin.last n)) 0 with hlt | heq | hgt
      · simp only [hNeg x ((hpart x hx).2 hlt), Real.relu_of_nonpos hlt.le, mul_zero, sub_zero]
      · exact False.elim (hpos_ne (mem_closure_snoc_of_red_and_last (hm_ne (Fin.last n)) hx
          (sub_eq_zero.mp heq) (Or.inl rfl)).2)
      · exact False.elim (hpos_ne ⟨x, (hpart x hx).1 hgt⟩)
    · refine ⟨0, 0, fun x hx ↦ False.elim ?_⟩
      rcases lt_trichotomy (⟪m (Fin.last n), x⟫_ℝ - o (Fin.last n)) 0 with hlt | heq | hgt
      · exact hneg_ne ⟨x, (hpart x hx).2 hlt⟩
      · exact hpos_ne (mem_closure_snoc_of_red_and_last (hm_ne (Fin.last n)) hx
          (sub_eq_zero.mp heq) (Or.inl rfl)).2
      · exact hpos_ne ⟨x, (hpart x hx).1 hgt⟩

/-- Theorem 4.3 (``, lines 790–802 & 823–1001): if
`f : \mathbb{R}^{d_0} \to \mathbb{R}` is continuous and piecewise affine with distinct breaklines
`S_1, \dots, S_n` satisfying the general-position intersection-dimension condition
Eq. ``, then `f` is representable by a shallow ReLU network with `n + 2` hidden
neurons (`HasWidthRep (n + 2) f`). -/
theorem piecewiseAffine_representable_of_dim_inter {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {f : InputSpace d₀ → ℝ}
    (hf : IsPiecewiseAffineWithBreaklines S f)
    (hdim : ArrangementInGeneralPosition S) :
    HasWidthRep (n + 2) f := by
  have hdecomp : ∀ (k : ℕ) (Sk : Fin k → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀))
      (fk : InputSpace d₀ → ℝ),
      IsPiecewiseAffineWithBreaklines Sk fk → ArrangementInGeneralPosition Sk →
      ∃ (m : Fin k → InputSpace d₀) (o Δ : Fin k → ℝ) (a : InputSpace d₀) (b : ℝ),
        ∀ x : InputSpace d₀,
          fk x = (∑ j : Fin k, Δ j * Real.relu (⟪m j, x⟫_ℝ - o j)) + ⟪a, x⟫_ℝ + b := by
    intro k
    induction k with
    | zero =>
      intro S0 f0 hf0 _
      have hunion : unionBreaklines S0 = ∅ := by ext x; simp [mem_unionBreaklines_iff]
      have hcell : IsBreaklineCell S0 Set.univ := isBreaklineCell_iff.mpr (by
        refine ⟨0, by simp [hunion], ?_⟩
        rw [hunion, compl_empty, connectedComponentIn_univ]
        exact (Set.eq_univ_of_univ_subset
          ((convex_univ (𝕜 := ℝ) (E := InputSpace d₀)).isPreconnected.subset_connectedComponent
            (mem_univ 0))).symm)
      obtain ⟨a, b, hab⟩ := (isPiecewiseAffineWithBreaklines_iff.mp hf0).2.2 Set.univ hcell
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, a, b, fun x ↦ by simpa using hab x (mem_univ x)⟩
    | succ k ih =>
      intro Sk fk hfk hdimk
      let O := standardOrientationCone d₀
      choose B hB using fun j : Fin (k + 1) ↦
        exists_unique_breakline_of_affineHyperplane O (Sk j)
      let m : Fin (k + 1) → InputSpace d₀ := fun j ↦ (B j).1
      let o : Fin (k + 1) → ℝ := fun j ↦ (B j).2
      have hm_ne : ∀ j : Fin (k + 1), m j ≠ 0 := fun j ↦
        O.ne_zero_of_mem_unitSphere (hB j).1.1
      have hSk : ∀ j : Fin (k + 1), Sk j = affineHyperplaneOfBreakline (hm_ne j) (o j) := fun j ↦
        SetLike.ext fun x ↦ by
          rw [← SetLike.mem_coe, (hB j).1.2, mem_breaklineHyperplane_iff,
            mem_affineHyperplaneOfBreakline_iff]
      obtain ⟨Δlast, hpeel⟩ := peel_last_breakline hm_ne hSk hdimk hfk
      obtain ⟨m', o', Δ', a, b, hEq'⟩ := ih (Sk ∘ Fin.castSucc) _ hpeel
        (arrangementInGeneralPosition_of_sub hm_ne hSk hdimk)
      refine ⟨Fin.snoc m' (m (Fin.last k)), Fin.snoc o' (o (Fin.last k)),
        Fin.snoc Δ' Δlast, a, b, fun x ↦ ?_⟩
      have hx' := hEq' x
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; linarith
  obtain ⟨m, o, Δ, a, b, hEq⟩ := hdecomp n S f hf hdim
  let W1 : Fin (n + 2) → InputSpace d₀ := Fin.snoc (Fin.snoc m a) (-a)
  let b1 : Fin (n + 2) → ℝ := Fin.snoc (Fin.snoc (fun j ↦ -o j) 0) 0
  let W2 : Fin (n + 2) → ℝ := Fin.snoc (Fin.snoc Δ 1) (-1)
  refine hasWidthRep_iff.mpr ⟨(W1, b1, W2, b), funext fun x ↦ ?_⟩
  rw [response_apply, hEq x, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [W1, b1, W2, Fin.snoc_last, Fin.snoc_castSucc, add_zero, one_mul, neg_one_mul,
    inner_neg_left, ← sub_eq_add_neg]
  linarith [relu_sub_relu_neg ⟪a, x⟫_ℝ]

end Papers.arxiv_2108_05643

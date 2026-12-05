module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Toader, Jerome Boulanger, Yury
   Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan, "Image
   reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise",
   arXiv:2108.03642 (v1), https://arxiv.org/abs/2108.03642. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03642.FidelityCoercivity
public import Papers.arxiv_2108_03642.TotalVariationReg

/-!
# Well-Posedness of the Reduced and Joint Variational Regularisation Problems

This module establishes the equivalence between the reduced variational regularisation problem
(over `L^p_+(Ω)`) and the joint variational regularisation problem (over `L^p_+(Ω) × L²_+(Ω)`),
together with existence, universal uniqueness of `(L u*, v*)`, and conditional uniqueness of `u*`
for both problems on bounded preconnected Lipschitz domains `Ω ⊂ ℝ³` (`1 ≤ p < 3 / 2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_03642.mem_l1ProbSimplex_of_infConvFidelity_ne_top`,
  `Papers.arxiv_2108_03642.apply_mem_l1ProbSimplex_of_varRegObjective_ne_top`,
  `Papers.arxiv_2108_03642.exists_feasible_const_of_mapsTo_lpNonnegCone`: simplex membership,
  objective finiteness, and strict feasibility from cone-positivity of `L`.
* `Papers.arxiv_2108_03642.iInf_jointVarRegObjective_eq_varRegObjective`,
  `Papers.arxiv_2108_03642.jointVarRegObjective_infConvMinimizer_eq_varRegObjective`,
  `Papers.arxiv_2108_03642.isJointVarRegMinimizer_iff_isVarRegMinimizer`: exact equivalence
  between the reduced and joint variational regularisation problems.
* `Papers.arxiv_2108_03642.exists_isVarRegMinimizer`,
  `Papers.arxiv_2108_03642.exists_isVarRegMinimizer_of_mapsTo_lpNonnegCone`,
  `Papers.arxiv_2108_03642.exists_isJointVarRegMinimizer_of_mapsTo_lpNonnegCone`,
  `Papers.arxiv_2108_03642.apply_eq_and_infConvMinimizer_eq_of_isVarRegMinimizer`,
  `Papers.arxiv_2108_03642.existsUnique_isVarRegMinimizer_of_injOn`,
  `Papers.arxiv_2108_03642.existsUnique_isJointVarRegMinimizer_of_injOn`,
  `Papers.arxiv_2108_03642.existsUnique_isVarRegMinimizer_of_injective`,
  `Papers.arxiv_2108_03642.existsUnique_isJointVarRegMinimizer_of_injective`: existence of
  minimisers via Rellich-Kondrachov compactness, universal uniqueness of `(L u*, v*)`, and
  uniqueness of `u*` and `(u*, v*)` under injectivity on `L^p_+(Ω)`.

## Source correspondence

* `arXiv:2108.03642v1`, Section 3.1 (``): `` (Eq. (3.5)),
  `` (Eq. (3.6)), equivalence via Proposition 1 (``),
  and Proposition 4 (``).

## Formalization Notes

* In `arXiv:2108.03642v1`, Section 3.1, Proposition 4 (``) asserts
  unconditional uniqueness of the minimiser `u*` for `` and
  ``. Strict convexity of `g ↦ infConvFidelity Ω g f` guarantees uniqueness
  of `(L u*, v*)` (`apply_eq_and_infConvMinimizer_eq_of_isVarRegMinimizer`), whereas `u*` itself
  need not be unique when `L` is not injective on `L^p_+(Ω)`. Full uniqueness holds under
  `Set.InjOn L (lpNonnegCone Ω p)` (`existsUnique_isVarRegMinimizer_of_injOn`,
  `existsUnique_isJointVarRegMinimizer_of_injOn`).
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Simplex Membership and Objective Finiteness -/

/-- If `infConvFidelity Ω g f ≠ ⊤`, then `g` belongs to the `L¹` probability simplex
`l1ProbSimplex Ω`. -/
theorem mem_l1ProbSimplex_of_infConvFidelity_ne_top {Ω : Opens Space3} {g : LpSpace Ω 1}
    {f : LpSpace Ω 2} (h : infConvFidelity Ω g f ≠ ⊤) :
    g ∈ l1ProbSimplex Ω := by
  by_contra hnot
  apply h
  rw [infConvFidelity_apply]
  refine iInf₂_eq_top.mpr fun v _ ↦ ?_
  rw [klDivergence_eq_top_of_not_mem (fun hmem ↦ hnot hmem.2), EReal.coe_add_top]

/-- Finiteness of the reduced regularisation objective `varRegObjective Ω p L f α u` implies cone
and BV membership of `u`, finiteness of `infConvFidelity Ω (L u) f`, and `L u ∈ l1ProbSimplex Ω`. -/
theorem apply_mem_l1ProbSimplex_of_varRegObjective_ne_top {Ω : Opens Space3} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ}
    {u : LpSpace Ω p} (h : varRegObjective Ω p L f α u ≠ ⊤) :
    u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω u ∧
      infConvFidelity Ω (L u) f ≠ ⊤ ∧ L u ∈ l1ProbSimplex Ω := by
  have hmem : u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω u := by
    by_contra hnot
    exact h (varRegObjective_of_not_mem hnot)
  have hfid : infConvFidelity Ω (L u) f ≠ ⊤ := by
    intro htop
    apply h
    rw [varRegObjective_of_mem hmem.1 hmem.2, htop, EReal.top_add_coe]
  exact ⟨hmem.1, hmem.2, hfid, mem_l1ProbSimplex_of_infConvFidelity_ne_top hfid⟩

private lemma varRegObjective_nonneg {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) {α : ℝ} (hα : 0 ≤ α)
    (u : LpSpace Ω p) :
    0 ≤ varRegObjective Ω p L f α u := by
  by_cases hmem : u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω u
  · rw [varRegObjective_of_mem hmem.1 hmem.2]
    exact add_nonneg (infConvFidelity_nonneg Ω (L u) f)
      (EReal.coe_nonneg.mpr (mul_nonneg hα ENNReal.toReal_nonneg))
  · rw [varRegObjective_of_not_mem hmem]
    exact le_top

private lemma varRegObjective_ne_bot {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) {α : ℝ} (hα : 0 ≤ α)
    (u : LpSpace Ω p) :
    varRegObjective Ω p L f α u ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (varRegObjective_nonneg L f hα u))

private lemma varRegObjective_eq_infConvFidelity_add_coe_mul_tv {Ω : Opens Space3}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) {α : ℝ} (hα : 0 < α)
    {u : LpSpace Ω p} (hu : u ∈ lpNonnegCone Ω p) :
    varRegObjective Ω p L f α u =
      infConvFidelity Ω (L u) f + (α : EReal) * tvExtended Ω p u := by
  by_cases hbv : TauCeti.MemBV volume Ω (u : Space3 → ℝ)
  · rw [varRegObjective_of_mem hu hbv, tvExtended_of_memBV hbv]
    have hfin : TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ) ≠ ∞ :=
      hbv.totalVariationOn_lt_top.ne
    have hcoe : (TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toEReal =
        (((TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toReal : ℝ) : EReal) := by
      have h1 : (ENNReal.ofReal
          (TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toReal).toEReal =
          (TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toEReal := by
        rw [ENNReal.ofReal_toReal hfin]
      rw [← h1, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hcoe, ← EReal.coe_mul]
  · have hnot : ¬(u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω u) := fun h ↦ hbv h.2
    rw [varRegObjective_of_not_mem hnot, tvExtended_of_not_memBV hbv,
      EReal.coe_mul_top_of_pos hα, EReal.add_top_of_ne_bot (infConvFidelity_ne_bot Ω (L u) f)]

private lemma tvExtended_ne_top_of_varRegObjective_ne_top {Ω : Opens Space3} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ}
    {u : LpSpace Ω p} (h : varRegObjective Ω p L f α u ≠ ⊤) :
    tvExtended Ω p u ≠ ⊤ := by
  rcases apply_mem_l1ProbSimplex_of_varRegObjective_ne_top h with ⟨_, hbv, _, _⟩
  rw [tvExtended_of_memBV hbv]
  exact EReal.coe_ennreal_eq_top_iff.not.mpr hbv.totalVariationOn_lt_top.ne

private lemma ereal_add_coe_le_iff {a b : EReal} {c : ℝ} :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add h le_rfl⟩
  have h1 := add_le_add h (le_rfl : ((-c : ℝ) : EReal) ≤ ((-c : ℝ) : EReal))
  simpa only [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] using h1

private lemma tendsto_ereal_le_of_lsc {X : Type*} [TopologicalSpace X] {g : X → EReal}
    (hg : LowerSemicontinuous g) {x_seq : ℕ → X} {x : X} (hx : Tendsto x_seq atTop (𝓝 x))
    {b : ℝ} (hle : ∀ k, g (x_seq k) ≤ (b : EReal)) :
    g x ≤ (b : EReal) :=
  (hg.isClosed_preimage (b : EReal)).mem_of_tendsto hx (Filter.Eventually.of_forall hle)

/-- When `Ω` is bounded, `constOneLp Ω hbdd p ∉ ker L`, and `L` maps `lpNonnegCone Ω p` into
`lpNonnegCone Ω 1`, a positive scalar multiple `c • constOneLp Ω hbdd p` is feasible for every
`f : LpSpace Ω 2` and `α : ℝ` (with `L (c • constOneLp Ω hbdd p) ∈ l1ProbSimplex Ω` and
`varRegObjective Ω p L f α (c • constOneLp Ω hbdd p) ≠ ⊤`). -/
theorem exists_feasible_const_of_mapsTo_lpNonnegCone {Ω : Opens Space3}
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hpos : ∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1) :
    ∃ c : ℝ, 0 < c ∧
      c • constOneLp Ω hbdd p ∈ lpNonnegCone Ω p ∧
      TauCeti.MemBV volume Ω ((c • constOneLp Ω hbdd p : LpSpace Ω p) : Space3 → ℝ) ∧
      L (c • constOneLp Ω hbdd p) ∈ l1ProbSimplex Ω ∧
      ∀ (f : LpSpace Ω 2) (α : ℝ),
        varRegObjective Ω p L f α (c • constOneLp Ω hbdd p) ≠ ⊤ := by
  let e₁ : LpSpace Ω p := constOneLp Ω hbdd p
  have he₁_cone : e₁ ∈ lpNonnegCone Ω p := constOneLp_mem_lpNonnegCone Ω hbdd p
  have hLe₁_cone : L e₁ ∈ lpNonnegCone Ω 1 := hpos e₁ he₁_cone
  have hLe₁_ne : L e₁ ≠ 0 := fun h0 ↦ hker (LinearMap.mem_ker.mpr h0)
  have hLe₁_norm : 0 < ‖L e₁‖ := norm_pos_iff.mpr hLe₁_ne
  let m : ℝ := ∫ x in (Ω : Set Space3), (L e₁ : Space3 → ℝ) x
  have hm_eq : m = ‖L e₁‖ := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    symm
    refine integral_congr_ae ?_
    filter_upwards [mem_lpNonnegCone_iff.mp hLe₁_cone] with x hx
    exact Real.norm_of_nonneg hx
  have hm_pos : 0 < m := hm_eq.symm ▸ hLe₁_norm
  let c : ℝ := m⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hm_pos
  have hc_cone : c • e₁ ∈ lpNonnegCone Ω p := by
    rw [mem_lpNonnegCone_iff]
    filter_upwards [Lp.coeFn_smul c e₁, mem_lpNonnegCone_iff.mp he₁_cone] with x hx h1
    rw [hx, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc_pos.le h1
  have hbv_const : TauCeti.MemBV volume Ω (fun _ : Space3 ↦ c) := by
    refine TauCeti.memBV_iff.mpr ⟨integrableOn_const (hs := hbdd.measure_lt_top.ne), ?_⟩
    rw [TauCeti.totalVariationOn_const]
    exact ENNReal.zero_lt_top
  have hc_ae : ((c • e₁ : LpSpace Ω p) : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
      fun _ ↦ c := by
    filter_upwards [Lp.coeFn_smul c e₁, coeFn_constOneLp Ω hbdd p] with x hsm h1
    rw [hsm, Pi.smul_apply, h1, smul_eq_mul, mul_one]
  have hc_bv : TauCeti.MemBV volume Ω ((c • e₁ : LpSpace Ω p) : Space3 → ℝ) :=
    (TauCeti.memBV_congr_ae hc_ae).mpr hbv_const
  have hLc_simplex : L (c • e₁) ∈ l1ProbSimplex Ω := by
    rw [mem_l1ProbSimplex_iff]
    refine ⟨hpos (c • e₁) hc_cone, ?_⟩
    rw [map_smul]
    have hae : ((c • L e₁ : LpSpace Ω 1) : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
        fun x ↦ c * (L e₁ : Space3 → ℝ) x := by
      filter_upwards [Lp.coeFn_smul c (L e₁)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    rw [integral_congr_ae hae, integral_const_mul]
    exact inv_mul_cancel₀ hm_pos.ne'
  refine ⟨c, hc_pos, hc_cone, hc_bv, hLc_simplex, fun f α ↦ ?_⟩
  rw [varRegObjective_of_mem hc_cone hc_bv]
  have hfid : infConvFidelity Ω (L (c • e₁)) f ≠ ⊤ :=
    infConvFidelity_ne_top hbdd.measure_lt_top hLc_simplex f
  exact EReal.add_ne_top hfid (EReal.coe_ne_top _)

/-! ### 2. Exactness and Equivalence of Reduced and Joint Variational Regularisation -/

/-- Infimising the joint objective `jointVarRegObjective Ω p L f α u v` over `v ∈ lpNonnegCone Ω 2`
recovers the reduced objective `varRegObjective Ω p L f α u`. -/
theorem iInf_jointVarRegObjective_eq_varRegObjective (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) (α : ℝ) (u : LpSpace Ω p) :
    (⨅ v ∈ lpNonnegCone Ω 2, jointVarRegObjective Ω p L f α u v) =
      varRegObjective Ω p L f α u := by
  by_cases hmem : u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω u
  · rw [varRegObjective_of_mem hmem.1 hmem.2, infConvFidelity_apply]
    let reg : ℝ := α * (TauCeti.totalVariationOn volume Ω u).toReal
    change (⨅ v ∈ lpNonnegCone Ω 2, jointVarRegObjective Ω p L f α u v) =
      (⨅ v ∈ lpNonnegCone Ω 2,
        (((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v (L u))) + (reg : EReal)
    have hpull : ∀ v ∈ lpNonnegCone Ω 2,
        jointVarRegObjective Ω p L f α u v =
          (((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v (L u)) + (reg : EReal) :=
      fun v hv ↦ jointVarRegObjective_of_mem hmem.1 hv hmem.2
    refine le_antisymm ?_ ?_
    · refine (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot reg))
        (Or.inl (EReal.coe_ne_top reg))).mp ?_
      refine le_iInf₂ fun v hv ↦ ?_
      refine (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot reg))
        (Or.inl (EReal.coe_ne_top reg))).mpr ?_
      rw [← hpull v hv]
      exact iInf₂_le v hv
    · refine le_iInf₂ fun v hv ↦ ?_
      rw [hpull v hv]
      exact add_le_add (iInf₂_le v hv) le_rfl
  · rw [varRegObjective_of_not_mem hmem]
    refine iInf₂_eq_top.mpr fun v _ ↦ ?_
    exact jointVarRegObjective_of_not_mem fun h ↦ hmem ⟨h.1, h.2.2⟩

/-- When `volume (Ω : Set Space3) < ∞` and `L u ∈ l1ProbSimplex Ω`, evaluating the joint objective
at `v = infConvMinimizer Ω (L u) f` recovers `varRegObjective Ω p L f α u`. -/
theorem jointVarRegObjective_infConvMinimizer_eq_varRegObjective {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) (α : ℝ) {u : LpSpace Ω p}
    (hu_simplex : L u ∈ l1ProbSimplex Ω) :
    jointVarRegObjective Ω p L f α u (infConvMinimizer Ω (L u) f) =
      varRegObjective Ω p L f α u := by
  have hv_cone : infConvMinimizer Ω (L u) f ∈ lpNonnegCone Ω 2 :=
    infConvMinimizer_mem_lpNonnegCone hfin hu_simplex f
  by_cases hmem : u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω u
  · rw [jointVarRegObjective_of_mem hmem.1 hv_cone hmem.2,
      varRegObjective_of_mem hmem.1 hmem.2,
      ← infConvFidelity_eq_at_infConvMinimizer hfin hu_simplex f]
  · rw [jointVarRegObjective_of_not_mem fun h ↦ hmem ⟨h.1, h.2.2⟩,
      varRegObjective_of_not_mem hmem]

/-- Equivalence between joint minimisers `(u, v)` of (3.6) and reduced minimisers `u` of (3.5)
paired with the exact infimal-convolution minimiser `v = infConvMinimizer Ω (L u) f`. -/
theorem isJointVarRegMinimizer_iff_isVarRegMinimizer {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ}
    {u : LpSpace Ω p} {v : LpSpace Ω 2} :
    IsJointVarRegMinimizer Ω p L f α u v ↔
      IsVarRegMinimizer Ω p L f α u ∧ v = infConvMinimizer Ω (L u) f := by
  constructor
  · intro hj
    rcases isJointVarRegMinimizer_iff.mp hj with ⟨hu_cone, hv_cone, hj_top, hj_min⟩
    have hmem : u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω u := by
      by_contra hnot
      exact hj_top (jointVarRegObjective_of_not_mem fun h ↦ hnot ⟨h.1, h.2.2⟩)
    have hj_eq : jointVarRegObjective Ω p L f α u v =
        (((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v (L u)) +
          ((α * (TauCeti.totalVariationOn volume Ω u).toReal : ℝ) : EReal) :=
      jointVarRegObjective_of_mem hmem.1 hv_cone hmem.2
    have hkl_top : klDivergence Ω v (L u) ≠ ⊤ := by
      intro htop
      apply hj_top
      rw [hj_eq, htop, EReal.coe_add_top, EReal.top_add_coe]
    have hLu_simplex : L u ∈ l1ProbSimplex Ω := by
      by_contra hnot
      exact hkl_top (klDivergence_eq_top_of_not_mem fun h ↦ hnot h.2)
    have hv_eq_min : v = infConvMinimizer Ω (L u) f := by
      refine (eq_infConvMinimizer_iff hfin hLu_simplex).mpr ⟨hv_cone, ?_⟩
      refine le_antisymm ?_ ?_
      · rw [infConvFidelity_apply]
        exact biInf_le _ hv_cone
      · have hle := hj_min u hu_cone (infConvMinimizer Ω (L u) f)
          (infConvMinimizer_mem_lpNonnegCone hfin hLu_simplex f)
        rw [hj_eq,
          jointVarRegObjective_infConvMinimizer_eq_varRegObjective hfin L f α hLu_simplex,
          varRegObjective_of_mem hmem.1 hmem.2] at hle
        exact ereal_add_coe_le_iff.mp hle
    have hred_eq : varRegObjective Ω p L f α u = jointVarRegObjective Ω p L f α u v := by
      rw [hv_eq_min,
        jointVarRegObjective_infConvMinimizer_eq_varRegObjective hfin L f α hLu_simplex]
    refine ⟨isVarRegMinimizer_iff.mpr ⟨hu_cone, hred_eq ▸ hj_top, fun u' hu' ↦ ?_⟩, hv_eq_min⟩
    rw [hred_eq, ← iInf_jointVarRegObjective_eq_varRegObjective Ω p L f α u']
    exact le_iInf₂ fun v' hv' ↦ hj_min u' hu' v' hv'
  · rintro ⟨hred, rfl⟩
    rcases isVarRegMinimizer_iff.mp hred with ⟨hu_cone, hred_top, hred_min⟩
    obtain ⟨_, _, _, hLu_simplex⟩ := apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hred_top
    have hv_cone : infConvMinimizer Ω (L u) f ∈ lpNonnegCone Ω 2 :=
      infConvMinimizer_mem_lpNonnegCone hfin hLu_simplex f
    have hj_eq : jointVarRegObjective Ω p L f α u (infConvMinimizer Ω (L u) f) =
        varRegObjective Ω p L f α u :=
      jointVarRegObjective_infConvMinimizer_eq_varRegObjective hfin L f α hLu_simplex
    refine isJointVarRegMinimizer_iff.mpr
      ⟨hu_cone, hv_cone, hj_eq ▸ hred_top, fun u' hu' v' hv' ↦ ?_⟩
    rw [hj_eq]
    calc varRegObjective Ω p L f α u
        ≤ varRegObjective Ω p L f α u' := hred_min u' hu'
      _ = ⨅ w ∈ lpNonnegCone Ω 2, jointVarRegObjective Ω p L f α u' w :=
          (iInf_jointVarRegObjective_eq_varRegObjective Ω p L f α u').symm
      _ ≤ jointVarRegObjective Ω p L f α u' v' := biInf_le _ hv'

/-! ### 3. Proposition 4: Existence, Universal Uniqueness of `(L u*, v*)`, and Conditional
Uniqueness -/

/-- Direct-method existence for the reduced variational regularisation problem (3.5) on a nonempty
bounded preconnected Lipschitz domain `Ω ⊂ ℝ³` in the subcritical range `1 ≤ p < 3 / 2`, assuming
`0 < α`, `constOneLp Ω hbdd p ∉ ker L`, and existence of a finite-objective feasible element. -/
theorem exists_isVarRegMinimizer {Ω : Opens Space3} (hne : (Ω : Set Space3).Nonempty)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (hconn : IsPreconnected (Ω : Set Space3))
    (hlip : (Ω : Set Space3).IsLipschitzDomain Space2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p < 3 / 2) (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) {α : ℝ} (hα : 0 < α)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hfeas : ∃ u₀ ∈ lpNonnegCone Ω p, varRegObjective Ω p L f α u₀ ≠ ⊤) :
    ∃ u, IsVarRegMinimizer Ω p L f α u := by
  have hvol_pos : 0 < volume (Ω : Set Space3) := Ω.isOpen.measure_pos volume hne
  have hvol_fin : volume (Ω : Set Space3) < ∞ := hbdd.measure_lt_top
  let S : Set (LpSpace Ω p) := {u | u ∈ lpNonnegCone Ω p ∧ varRegObjective Ω p L f α u ≠ ⊤}
  obtain ⟨u₀, hu₀_cone, hu₀_top⟩ := hfeas
  have hS_ne : S.Nonempty := ⟨u₀, hu₀_cone, hu₀_top⟩
  let valSet : Set ℝ := (fun u ↦ (varRegObjective Ω p L f α u).toReal) '' S
  have hval_ne : valSet.Nonempty := hS_ne.image _
  have hval_bdd : BddBelow valSet :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact EReal.toReal_nonneg (varRegObjective_nonneg L f hα.le u)⟩
  let m : ℝ := sInf valSet
  have hmin_seq : ∀ n : ℕ, ∃ u ∈ S,
      (varRegObjective Ω p L f α u).toReal < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : m < m + 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨y, ⟨u, huS, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hval_ne hlt
    exact ⟨u, huS, hy⟩
  choose u_seq hu_mem hu_lt using hmin_seq
  have hobj_bdd : ∀ n, varRegObjective Ω p L f α (u_seq n) ≤ ((m + 1 : ℝ) : EReal) := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have htr_le : (varRegObjective Ω p L f α (u_seq n)).toReal ≤ m + 1 :=
      (hu_lt n).le.trans (by linarith)
    rw [← EReal.coe_toReal (hu_mem n).2 (varRegObjective_ne_bot L f hα.le (u_seq n))]
    exact EReal.coe_le_coe_iff.mpr htr_le
  have hfid_bdd : ∀ n, infConvFidelity Ω (L (u_seq n)) f ≤ ((m + 1 : ℝ) : EReal) := by
    intro n
    have hobj := hobj_bdd n
    rw [varRegObjective_eq_infConvFidelity_add_coe_mul_tv L f hα (hu_mem n).1] at hobj
    exact (le_add_of_nonneg_right (EReal.mul_nonneg (EReal.coe_nonneg.mpr hα.le)
      (tvExtended_nonneg Ω p (u_seq n)))).trans hobj
  let C_fid : ℝ := infConvCoercivityConst Ω
  have hC_fid_pos : 0 < C_fid := infConvCoercivityConst_pos hvol_pos hvol_fin
  have hLu_bdd : ∀ n, ‖L (u_seq n)‖ ≤ Real.sqrt ((m + 1) / C_fid) + ‖l2ToL1 Ω f‖ := by
    intro n
    have hcoerc : ((C_fid * ‖L (u_seq n) - l2ToL1 Ω f‖ ^ 2 : ℝ) : EReal) ≤
        ((m + 1 : ℝ) : EReal) :=
      (coercive_infConvFidelity hvol_pos hvol_fin f (L (u_seq n))).trans (hfid_bdd n)
    rw [EReal.coe_le_coe_iff] at hcoerc
    have hsq : ‖L (u_seq n) - l2ToL1 Ω f‖ ^ 2 ≤ (m + 1) / C_fid :=
      (le_div_iff₀' hC_fid_pos).mpr hcoerc
    have hdiff : ‖L (u_seq n) - l2ToL1 Ω f‖ ≤ Real.sqrt ((m + 1) / C_fid) :=
      Real.le_sqrt_of_sq_le hsq
    calc ‖L (u_seq n)‖ = ‖(L (u_seq n) - l2ToL1 Ω f) + l2ToL1 Ω f‖ := by abel_nf
      _ ≤ ‖L (u_seq n) - l2ToL1 Ω f‖ + ‖l2ToL1 Ω f‖ := norm_add_le _ _
      _ ≤ Real.sqrt ((m + 1) / C_fid) + ‖l2ToL1 Ω f‖ := add_le_add hdiff le_rfl
  have htv_bdd : ∀ n, tvExtended Ω p (u_seq n) ≤ (((m + 1) / α : ℝ) : EReal) := by
    intro n
    have hobj := hobj_bdd n
    rw [varRegObjective_eq_infConvFidelity_add_coe_mul_tv L f hα (hu_mem n).1] at hobj
    have hmul : (α : EReal) * tvExtended Ω p (u_seq n) ≤ ((m + 1 : ℝ) : EReal) :=
      (le_add_of_nonneg_left (infConvFidelity_nonneg Ω (L (u_seq n)) f)).trans hobj
    have htop := tvExtended_ne_top_of_varRegObjective_ne_top (hu_mem n).2
    rw [← EReal.coe_toReal htop (tvExtended_ne_bot Ω p (u_seq n)), ← EReal.coe_mul,
      EReal.coe_le_coe_iff] at hmul
    rw [← EReal.coe_toReal htop (tvExtended_ne_bot Ω p (u_seq n)), EReal.coe_le_coe_iff]
    exact (le_div_iff₀' hα).mpr hmul
  obtain ⟨C_coerc, hC_coerc_pos, hcoerc⟩ :=
    exists_norm_le_apply_add_tvExtended hlip hbdd hconn hp.le L hker
  have hnorm_bdd : ∀ n, ‖u_seq n‖ ≤
      C_coerc * (Real.sqrt ((m + 1) / C_fid) + ‖l2ToL1 Ω f‖ + (m + 1) / α) := by
    intro n
    have htop := tvExtended_ne_top_of_varRegObjective_ne_top (hu_mem n).2
    have htv_tr : (tvExtended Ω p (u_seq n)).toReal ≤ (m + 1) / α := by
      have h1 := htv_bdd n
      rw [← EReal.coe_toReal htop (tvExtended_ne_bot Ω p (u_seq n)), EReal.coe_le_coe_iff] at h1
      exact h1
    refine (hcoerc (u_seq n) htop).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (hLu_bdd n) htv_tr) hC_coerc_pos.le
  obtain ⟨u, φ, hφ, hlim, htv_u_bdd⟩ :=
    exists_convergent_subseq_of_bdd_norm_and_tvExtended hlip hbdd hp hnorm_bdd htv_bdd
  have hu_cone : u ∈ lpNonnegCone Ω p :=
    (isClosed_lpNonnegCone Ω p).mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun k ↦ (hu_mem (φ k)).1)
  have hlsc_fid : LowerSemicontinuous (fun w : LpSpace Ω p ↦ infConvFidelity Ω (L w) f) :=
    (lowerSemicontinuous_infConvFidelity_left hvol_fin f).comp L.continuous
  have hlsc_tv : LowerSemicontinuous (tvExtended Ω p) := lowerSemicontinuous_tvExtended hbdd p
  have htv_u_top : tvExtended Ω p u ≠ ⊤ := (htv_u_bdd.trans_lt (EReal.coe_lt_top _)).ne
  have hfid_u_top : infConvFidelity Ω (L u) f ≠ ⊤ := by
    have hle := tendsto_ereal_le_of_lsc hlsc_fid hlim fun k ↦ hfid_bdd (φ k)
    exact (hle.trans_lt (EReal.coe_lt_top _)).ne
  have hu_obj_top : varRegObjective Ω p L f α u ≠ ⊤ := by
    rw [varRegObjective_eq_infConvFidelity_add_coe_mul_tv L f hα hu_cone]
    exact EReal.add_ne_top hfid_u_top
      ((EReal.mul_ne_top (α : EReal) (tvExtended Ω p u)).mpr
        ⟨Or.inl (EReal.coe_ne_bot α), Or.inl (EReal.coe_nonneg.mpr hα.le),
          Or.inl (EReal.coe_ne_top α), Or.inr htv_u_top⟩)
  have hu_obj_le_m : varRegObjective Ω p L f α u ≤ (m : EReal) := by
    rw [← EReal.coe_toReal hu_obj_top (varRegObjective_ne_bot L f hα.le u), EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let a : ℝ := (infConvFidelity Ω (L u) f).toReal - ε / 3
    let b : ℝ := (tvExtended Ω p u).toReal - ε / (3 * α)
    have hopen_fid :
        IsOpen ((fun w : LpSpace Ω p ↦ infConvFidelity Ω (L w) f) ⁻¹' Ioi (a : EReal)) :=
      hlsc_fid.isOpen_preimage (a : EReal)
    have hu_in_fid :
        u ∈ (fun w : LpSpace Ω p ↦ infConvFidelity Ω (L w) f) ⁻¹' Ioi (a : EReal) := by
      change (a : EReal) < infConvFidelity Ω (L u) f
      rw [← EReal.coe_toReal hfid_u_top (infConvFidelity_ne_bot Ω (L u) f), EReal.coe_lt_coe_iff]
      dsimp [a]; linarith
    have hopen_tv : IsOpen (tvExtended Ω p ⁻¹' Ioi (b : EReal)) :=
      hlsc_tv.isOpen_preimage (b : EReal)
    have hu_in_tv : u ∈ tvExtended Ω p ⁻¹' Ioi (b : EReal) := by
      change (b : EReal) < tvExtended Ω p u
      rw [← EReal.coe_toReal htv_u_top (tvExtended_ne_bot Ω p u), EReal.coe_lt_coe_iff]
      dsimp [b]; have hpos : 0 < ε / (3 * α) := by positivity
      linarith
    have h1_δ : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hev : ∀ᶠ k in atTop,
        (a : EReal) < infConvFidelity Ω (L (u_seq (φ k))) f ∧
        (b : EReal) < tvExtended Ω p (u_seq (φ k)) ∧
        1 / ((φ k : ℝ) + 1) < ε / 3 :=
      (hlim.eventually (hopen_fid.mem_nhds hu_in_fid)).and
        ((hlim.eventually (hopen_tv.mem_nhds hu_in_tv)).and
          (h1_δ.eventually (gt_mem_nhds (by positivity))))
    obtain ⟨k, hfk, htk, hdk⟩ := hev.exists
    have hk_top := (hu_mem (φ k)).2
    have hfk_top : infConvFidelity Ω (L (u_seq (φ k))) f ≠ ⊤ :=
      (apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hk_top).2.2.1
    have htk_top : tvExtended Ω p (u_seq (φ k)) ≠ ⊤ :=
      tvExtended_ne_top_of_varRegObjective_ne_top hk_top
    rw [← EReal.coe_toReal hfk_top (infConvFidelity_ne_bot Ω (L (u_seq (φ k))) f),
      EReal.coe_lt_coe_iff] at hfk
    rw [← EReal.coe_toReal htk_top (tvExtended_ne_bot Ω p (u_seq (φ k))),
      EReal.coe_lt_coe_iff] at htk
    have hobj_k_eq : (varRegObjective Ω p L f α (u_seq (φ k))).toReal =
        (infConvFidelity Ω (L (u_seq (φ k))) f).toReal +
          α * (tvExtended Ω p (u_seq (φ k))).toReal := by
      have h1 := varRegObjective_eq_infConvFidelity_add_coe_mul_tv L f hα (hu_mem (φ k)).1
      rw [← EReal.coe_toReal hk_top (varRegObjective_ne_bot L f hα.le _),
        ← EReal.coe_toReal hfk_top (infConvFidelity_ne_bot Ω (L (u_seq (φ k))) f),
        ← EReal.coe_toReal htk_top (tvExtended_ne_bot Ω p _),
        ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
      exact h1
    have hobj_u_eq : (varRegObjective Ω p L f α u).toReal =
        (infConvFidelity Ω (L u) f).toReal + α * (tvExtended Ω p u).toReal := by
      have h1 := varRegObjective_eq_infConvFidelity_add_coe_mul_tv L f hα hu_cone
      rw [← EReal.coe_toReal hu_obj_top (varRegObjective_ne_bot L f hα.le u),
        ← EReal.coe_toReal hfid_u_top (infConvFidelity_ne_bot Ω (L u) f),
        ← EReal.coe_toReal htv_u_top (tvExtended_ne_bot Ω p u),
        ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
      exact h1
    have hmul_b : α * b < α * (tvExtended Ω p (u_seq (φ k))).toReal :=
      mul_lt_mul_of_pos_left htk hα
    have hαb : α * b = α * (tvExtended Ω p u).toReal - ε / 3 := by
      dsimp [b]; field_simp [hα.ne']
    have hlt_m : (varRegObjective Ω p L f α (u_seq (φ k))).toReal < m + ε / 3 :=
      (hu_lt (φ k)).trans (by linarith)
    dsimp [a] at hfk
    linarith [hobj_u_eq, hobj_k_eq, hfk, hmul_b, hαb, hlt_m]
  refine ⟨u, isVarRegMinimizer_iff.mpr ⟨hu_cone, hu_obj_top, fun u' hu' ↦ ?_⟩⟩
  by_cases hu'_top : varRegObjective Ω p L f α u' = ⊤
  · rw [hu'_top]; exact le_top
  · have hm_le : m ≤ (varRegObjective Ω p L f α u').toReal :=
      csInf_le hval_bdd ⟨u', ⟨hu', hu'_top⟩, rfl⟩
    refine hu_obj_le_m.trans ?_
    rw [← EReal.coe_toReal hu'_top (varRegObjective_ne_bot L f hα.le u'), EReal.coe_le_coe_iff]
    exact hm_le

/-- Existence of a reduced variational regularisation minimiser (3.5) when `L` maps
`lpNonnegCone Ω p` into `lpNonnegCone Ω 1` (without needing an external feasibility hypothesis),
covering `lightSheetCLM` for nonnegative kernels. -/
theorem exists_isVarRegMinimizer_of_mapsTo_lpNonnegCone {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2) (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1)
    (f : LpSpace Ω 2) {α : ℝ} (hα : 0 < α)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hpos : ∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1) :
    ∃ u, IsVarRegMinimizer Ω p L f α u := by
  obtain ⟨c, -, hc_cone, -, -, hc_fin⟩ :=
    exists_feasible_const_of_mapsTo_lpNonnegCone hbdd L hker hpos
  exact exists_isVarRegMinimizer hne hbdd hconn hlip hp L f hα hker
    ⟨c • constOneLp Ω hbdd p, hc_cone, hc_fin f α⟩

/-- Existence of a joint variational regularisation minimiser `(u, v)` of (3.6) when `L` maps
`lpNonnegCone Ω p` into `lpNonnegCone Ω 1`. -/
theorem exists_isJointVarRegMinimizer_of_mapsTo_lpNonnegCone {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2) (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1)
    (f : LpSpace Ω 2) {α : ℝ} (hα : 0 < α)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hpos : ∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1) :
    ∃ u v, IsJointVarRegMinimizer Ω p L f α u v := by
  obtain ⟨u, hu⟩ := exists_isVarRegMinimizer_of_mapsTo_lpNonnegCone hne hbdd hconn hlip hp L f
    hα hker hpos
  exact ⟨u, infConvMinimizer Ω (L u) f,
    (isJointVarRegMinimizer_iff_isVarRegMinimizer hbdd.measure_lt_top).mpr ⟨hu, rfl⟩⟩

/-- Universal uniqueness of `(L u*, v*)` for any two reduced minimisers `u₁, u₂` of (3.5) on a
finite-volume open domain `Ω` with `0 ≤ α`: necessarily `L u₁ = L u₂` and
`infConvMinimizer Ω (L u₁) f = infConvMinimizer Ω (L u₂) f`. -/
theorem apply_eq_and_infConvMinimizer_eq_of_isVarRegMinimizer {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ} (hα : 0 ≤ α)
    {u₁ u₂ : LpSpace Ω p} (hu₁ : IsVarRegMinimizer Ω p L f α u₁)
    (hu₂ : IsVarRegMinimizer Ω p L f α u₂) :
    L u₁ = L u₂ ∧ infConvMinimizer Ω (L u₁) f = infConvMinimizer Ω (L u₂) f := by
  rcases isVarRegMinimizer_iff.mp hu₁ with ⟨hu₁_cone, hu₁_top, hu₁_min⟩
  rcases isVarRegMinimizer_iff.mp hu₂ with ⟨hu₂_cone, hu₂_top, hu₂_min⟩
  obtain ⟨-, hbv₁, hfid₁_top, hLu₁_simplex⟩ :=
    apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hu₁_top
  obtain ⟨-, hbv₂, hfid₂_top, hLu₂_simplex⟩ :=
    apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hu₂_top
  have hL_eq : L u₁ = L u₂ := by
    by_contra hne
    let θ : ℝ := 1 / 2
    have hθ : θ ∈ Ioo (0 : ℝ) 1 := by norm_num [θ]
    let u_mid : LpSpace Ω p := (1 - θ) • u₁ + θ • u₂
    have hmid_cone : u_mid ∈ lpNonnegCone Ω p :=
      convex_lpNonnegCone Ω p hu₁_cone hu₂_cone (by norm_num [θ]) (by norm_num [θ])
        (by norm_num [θ])
    have hbv_mid : TauCeti.MemBV volume Ω (u_mid : Space3 → ℝ) := by
      have hae : ((u_mid : LpSpace Ω p) : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
          (1 - θ) • (u₁ : Space3 → ℝ) + θ • (u₂ : Space3 → ℝ) := by
        filter_upwards [Lp.coeFn_add ((1 - θ) • u₁) (θ • u₂), Lp.coeFn_smul (1 - θ) u₁,
          Lp.coeFn_smul θ u₂] with x hadd hs1 hs2
        rw [hadd, Pi.add_apply, Pi.add_apply, hs1, hs2]
      exact (TauCeti.memBV_congr_ae hae).mpr ((hbv₁.smul _).add (hbv₂.smul _))
    have hL_mid : L u_mid = (1 - θ) • L u₁ + θ • L u₂ := by
      rw [map_add, map_smul, map_smul]
    have hfid_strict : infConvFidelity Ω (L u_mid) f <
        ((1 - θ : ℝ) : EReal) * infConvFidelity Ω (L u₁) f +
          ((θ : ℝ) : EReal) * infConvFidelity Ω (L u₂) f := by
      rw [hL_mid]
      exact strictConvex_infConvFidelity_left hfin hLu₁_simplex hLu₂_simplex hne hθ f
    have htv_conv : tvExtended Ω p u_mid ≤
        ((1 - θ : ℝ) : EReal) * tvExtended Ω p u₁ +
          ((θ : ℝ) : EReal) * tvExtended Ω p u₂ :=
      tvExtended_smul_add_smul_le Ω p (by norm_num [θ]) (by norm_num [θ]) u₁ u₂
    have hfid₁_ne_bot := infConvFidelity_ne_bot Ω (L u₁) f
    have hfid₂_ne_bot := infConvFidelity_ne_bot Ω (L u₂) f
    lift infConvFidelity Ω (L u₁) f to ℝ using ⟨hfid₁_top, hfid₁_ne_bot⟩ with r₁ hr₁
    lift infConvFidelity Ω (L u₂) f to ℝ using ⟨hfid₂_top, hfid₂_ne_bot⟩ with r₂ hr₂
    have htv₁_top : tvExtended Ω p u₁ ≠ ⊤ := tvExtended_ne_top_of_varRegObjective_ne_top hu₁_top
    have htv₂_top : tvExtended Ω p u₂ ≠ ⊤ := tvExtended_ne_top_of_varRegObjective_ne_top hu₂_top
    lift tvExtended Ω p u₁ to ℝ using ⟨htv₁_top, tvExtended_ne_bot Ω p u₁⟩ with t₁ ht₁
    lift tvExtended Ω p u₂ to ℝ using ⟨htv₂_top, tvExtended_ne_bot Ω p u₂⟩ with t₂ ht₂
    have hobj_eq : varRegObjective Ω p L f α u₁ = varRegObjective Ω p L f α u₂ :=
      le_antisymm (hu₁_min u₂ hu₂_cone) (hu₂_min u₁ hu₁_cone)
    have hmid_le : varRegObjective Ω p L f α u_mid < varRegObjective Ω p L f α u₁ := by
      have htv_mid_top : tvExtended Ω p u_mid ≠ ⊤ := by
        rw [tvExtended_of_memBV hbv_mid]
        exact EReal.coe_ennreal_eq_top_iff.not.mpr hbv_mid.totalVariationOn_lt_top.ne
      have hfid_mid_top : infConvFidelity Ω (L u_mid) f ≠ ⊤ := by
        intro htop
        rw [htop, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hfid_strict
        exact not_top_lt hfid_strict
      lift infConvFidelity Ω (L u_mid) f to ℝ using
        ⟨hfid_mid_top, infConvFidelity_ne_bot Ω (L u_mid) f⟩ with r_m hr_m
      lift tvExtended Ω p u_mid to ℝ using
        ⟨htv_mid_top, tvExtended_ne_bot Ω p u_mid⟩ with t_m ht_m
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_lt_coe_iff] at hfid_strict
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at htv_conv
      have htv_tr1 : (TauCeti.totalVariationOn volume Ω (u₁ : Space3 → ℝ)).toReal = t₁ := by
        have h1 : (tvExtended Ω p u₁).toReal = t₁ := by rw [← ht₁]; rfl
        rw [tvExtended_of_memBV hbv₁] at h1
        rwa [EReal.toReal_coe_ennreal] at h1
      have htv_tr2 : (TauCeti.totalVariationOn volume Ω (u₂ : Space3 → ℝ)).toReal = t₂ := by
        have h1 : (tvExtended Ω p u₂).toReal = t₂ := by rw [← ht₂]; rfl
        rw [tvExtended_of_memBV hbv₂] at h1
        rwa [EReal.toReal_coe_ennreal] at h1
      have htv_trm : (TauCeti.totalVariationOn volume Ω (u_mid : Space3 → ℝ)).toReal = t_m := by
        have h1 : (tvExtended Ω p u_mid).toReal = t_m := by rw [← ht_m]; rfl
        rw [tvExtended_of_memBV hbv_mid] at h1
        rwa [EReal.toReal_coe_ennreal] at h1
      rw [varRegObjective_of_mem hu₁_cone hbv₁, varRegObjective_of_mem hu₂_cone hbv₂,
        ← hr₁, ← hr₂, htv_tr1, htv_tr2, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_eq_coe_iff] at hobj_eq
      rw [varRegObjective_of_mem hmid_cone hbv_mid, varRegObjective_of_mem hu₁_cone hbv₁,
        ← hr_m, ← hr₁, htv_trm, htv_tr1, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      have h_mul_tv : α * t_m ≤ α * ((1 - θ) * t₁ + θ * t₂) :=
        mul_le_mul_of_nonneg_left htv_conv hα
      have h_theta : (1 - θ) * (r₁ + α * t₁) + θ * (r₂ + α * t₂) = r₁ + α * t₁ := by
        rw [← hobj_eq]; ring
      linarith [hfid_strict, h_mul_tv, h_theta]
    exact not_lt_of_ge (hu₁_min u_mid hmid_cone) hmid_le
  exact ⟨hL_eq, by rw [hL_eq]⟩

/-- Conditional uniqueness for the reduced variational regularisation problem (3.5) when `L` is
injective on `lpNonnegCone Ω p`. -/
theorem existsUnique_isVarRegMinimizer_of_injOn {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2) (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1)
    (f : LpSpace Ω 2) {α : ℝ} (hα : 0 < α)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hfeas : ∃ u₀ ∈ lpNonnegCone Ω p, varRegObjective Ω p L f α u₀ ≠ ⊤)
    (hinj : Set.InjOn L (lpNonnegCone Ω p)) :
    ∃! u, IsVarRegMinimizer Ω p L f α u := by
  obtain ⟨u, hu⟩ := exists_isVarRegMinimizer hne hbdd hconn hlip hp L f hα hker hfeas
  refine ⟨u, hu, fun u' hu' ↦ ?_⟩
  have hLeq := (apply_eq_and_infConvMinimizer_eq_of_isVarRegMinimizer hbdd.measure_lt_top hα.le
    hu' hu).1
  exact hinj (isVarRegMinimizer_iff.mp hu').1 (isVarRegMinimizer_iff.mp hu).1 hLeq

/-- Conditional uniqueness for the joint variational regularisation problem (3.6) when `L` is
injective on `lpNonnegCone Ω p`. -/
theorem existsUnique_isJointVarRegMinimizer_of_injOn {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2) (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1)
    (f : LpSpace Ω 2) {α : ℝ} (hα : 0 < α)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hfeas : ∃ u₀ ∈ lpNonnegCone Ω p, varRegObjective Ω p L f α u₀ ≠ ⊤)
    (hinj : Set.InjOn L (lpNonnegCone Ω p)) :
    ∃! uv : LpSpace Ω p × LpSpace Ω 2, IsJointVarRegMinimizer Ω p L f α uv.1 uv.2 := by
  have hfin : volume (Ω : Set Space3) < ∞ := hbdd.measure_lt_top
  obtain ⟨u, hu, hu_uniq⟩ :=
    existsUnique_isVarRegMinimizer_of_injOn hne hbdd hconn hlip hp L f hα hker hfeas hinj
  refine ⟨(u, infConvMinimizer Ω (L u) f),
    (isJointVarRegMinimizer_iff_isVarRegMinimizer hfin).mpr ⟨hu, rfl⟩, ?_⟩
  rintro ⟨u', v'⟩ huv'
  rcases (isJointVarRegMinimizer_iff_isVarRegMinimizer hfin).mp huv' with ⟨hu', hv'⟩
  have hu_eq : u' = u := hu_uniq u' hu'
  subst hu_eq
  exact Prod.ext rfl hv'

/-- Global-injectivity corollary of `existsUnique_isVarRegMinimizer_of_injOn`. -/
theorem existsUnique_isVarRegMinimizer_of_injective {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2) (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1)
    (f : LpSpace Ω 2) {α : ℝ} (hα : 0 < α)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hfeas : ∃ u₀ ∈ lpNonnegCone Ω p, varRegObjective Ω p L f α u₀ ≠ ⊤)
    (hinj : Function.Injective L) :
    ∃! u, IsVarRegMinimizer Ω p L f α u :=
  existsUnique_isVarRegMinimizer_of_injOn hne hbdd hconn hlip hp L f hα hker hfeas
    (hinj.injOn)

/-- Global-injectivity corollary of `existsUnique_isJointVarRegMinimizer_of_injOn`. -/
theorem existsUnique_isJointVarRegMinimizer_of_injective {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2) (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1)
    (f : LpSpace Ω 2) {α : ℝ} (hα : 0 < α)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hfeas : ∃ u₀ ∈ lpNonnegCone Ω p, varRegObjective Ω p L f α u₀ ≠ ⊤)
    (hinj : Function.Injective L) :
    ∃! uv : LpSpace Ω p × LpSpace Ω 2, IsJointVarRegMinimizer Ω p L f α uv.1 uv.2 :=
  existsUnique_isJointVarRegMinimizer_of_injOn hne hbdd hconn hlip hp L f hα hker hfeas
    (hinj.injOn)

end Papers.arxiv_2108_03642

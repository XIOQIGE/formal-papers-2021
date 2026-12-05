module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, Nik Weaver, "Lipschitz Bernoulli
   utility functions", arXiv:2104.11205, https://arxiv.org/abs/2104.11205, DOI:
   https://doi.org/10.1287/moor.2022.1270. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11205.Preorders
public import Papers.arxiv_2104_11205.KantorovichRubinstein

/-!
# Sections 4.6 & 6.1: Schmeidler's Theorem, Continuity-to-Affinity, and the Affine Core

Formalizes Section 4.6 (Schmeidler's theorem and connectedness of $\Delta_1(X)$) and Section 6.1
(Lemma 6.1 and Proposition 6.2 on the affine core) of Ok & Weaver,
*Lipschitz Bernoulli utility functions* (`arXiv:2104.11205`, lines 1254–1257 and 1485–1578):

- **Main declarations**:
  - `schmeidler_total_of_connected_sections`, `schmeidler_total_of_connected`: Schmeidler's
    theorem that a continuous preorder on a connected space with nonempty strict part and open
    strict contour sets is total.
  - `pDiffKR_mix`, `w1Dist_mix_param_eq`, `continuous_mix_param`, `isPreconnected_univ_w1`,
    `connectedSpace_deltaOne`: affine-isometric embedding of $\Delta_1(X)$ into `KRSpace X` and
    connectedness of `TauCeti.WassersteinSpace 1 X` under `w1Topology X`.
  - `isTVSAffineOn_of_isTVSWeaklyAffineOn_of_continuous`,
    `isDeltaOneAffineOn_of_isDeltaOneWeaklyAffineOn_of_isW1ContinuousOn`,
    `isAffinePreorder_of_isWeaklyAffine_of_isW1Continuous`: Lemma 6.1 (`\label{walemma}`),
    showing every weakly affine continuous preorder on a convex set in a topological vector space
    (and in particular on $\Delta_1(X)$) is affine.
  - `IsAffineCore`, `affineCore`, `affineCore_isPreorder`, `affineCore_isWeaklyAffine`,
    `affineCore_isW1Continuous`, `affineCore_isAffinePreorder`, `affineCore_isAffineCore`:
    Proposition 6.2 (`\label{affprop}`), establishing existence and explicit characterization of
    the affine core of any $W_1$-continuous preorder on $\Delta_1(X)$.
- **Axioms**: standard Lean axioms only.
- **Source correspondence**: Section 4.6 (`main.tex:1254-1257`) and Section 6.1
  (`main.tex:1485-1578`, `\label{walemma}`, `\label{affprop}`).
- **Source discrepancies**: None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2104_11205

/-! ### 1. Schmeidler's Theorem (`main.tex:1254-1257`) -/

section Schmeidler

variable {E : Type*} [TopologicalSpace E] [ConnectedSpace E]

private theorem schmeidler_strict_or {r : E → E → Prop} (hpre : IsPreorder E r)
    (hclosed_ge : ∀ e : E, IsClosed {x : E | r x e})
    (hclosed_le : ∀ e : E, IsClosed {x : E | r e x})
    (hopen_gt : ∀ e : E, IsOpen {x : E | StrictPart r x e})
    (hopen_lt : ∀ e : E, IsOpen {x : E | StrictPart r e x})
    {a b : E} (hab : StrictPart r a b) (z : E) :
    StrictPart r z b ∨ StrictPart r a z := by
  let S : Set E := {x : E | StrictPart r x b ∨ StrictPart r a x}
  have hS_open : IsOpen S := (hopen_gt b).union (hopen_lt a)
  have hS_eq : S = {x : E | r x b ∨ r a x} := by
    ext x
    constructor
    · rintro (h | h)
      · exact Or.inl ((strictPart_apply r x b).1 h).1
      · exact Or.inr ((strictPart_apply r a x).1 h).1
    · rintro (hxb | hax)
      · by_cases hbx : r b x
        · refine Or.inr ((strictPart_apply r a x).2
            ⟨hpre.trans a b x ((strictPart_apply r a b).1 hab).1 hbx,
              fun hxa ↦ ((strictPart_apply r a b).1 hab).2 (hpre.trans b x a hbx hxa)⟩)
        · exact Or.inl ((strictPart_apply r x b).2 ⟨hxb, hbx⟩)
      · by_cases hxa : r x a
        · refine Or.inl ((strictPart_apply r x b).2
            ⟨hpre.trans x a b hxa ((strictPart_apply r a b).1 hab).1,
              fun hbx ↦ ((strictPart_apply r a b).1 hab).2 (hpre.trans b x a hbx hxa)⟩)
        · exact Or.inr ((strictPart_apply r a x).2 ⟨hax, hxa⟩)
  have hS_closed : IsClosed S := hS_eq ▸ (hclosed_ge b).union (hclosed_le a)
  have hS_ne : S.Nonempty := ⟨a, Or.inl hab⟩
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  have hz : z ∈ S := by rw [hS_univ]; exact mem_univ z
  exact hz

private theorem schmeidler_contra_of_strict_gt {r : E → E → Prop} (hpre : IsPreorder E r)
    (hclosed_ge : ∀ e : E, IsClosed {x : E | r x e})
    (hclosed_le : ∀ e : E, IsClosed {x : E | r e x})
    (hopen_gt : ∀ e : E, IsOpen {x : E | StrictPart r x e})
    (hopen_lt : ∀ e : E, IsOpen {x : E | StrictPart r e x})
    {a x y : E} (hax : StrictPart r a x) (hxy : ¬ r x y) (hyx : ¬ r y x) : False := by
  let U : Set E := {z : E | StrictPart r z x}
  have hU_open : IsOpen U := hopen_gt x
  have hU_ne : U.Nonempty := ⟨a, hax⟩
  have hx_not_U : x ∉ U := StrictPart.irrefl x
  have hU_not_closed : ¬ IsClosed U := fun hcl ↦
    hx_not_U (by rw [IsClopen.eq_univ ⟨hcl, hU_open⟩ hU_ne]; exact mem_univ x)
  have hU_ne_cl : closure U ≠ U := fun h ↦ hU_not_closed (h ▸ isClosed_closure)
  have h_diff_ne : (closure U \ U).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact hU_ne_cl (subset_antisymm h subset_closure)
  obtain ⟨p, hp_cl, hp_not_U⟩ := h_diff_ne
  have hU_sub_x : U ⊆ {z : E | r z x} := fun _ hz ↦ ((strictPart_apply r _ x).1 hz).1
  have hU_sub_y : U ⊆ {z : E | r z y} := fun z hz ↦ by
    rcases schmeidler_strict_or hpre hclosed_ge hclosed_le hopen_gt hopen_lt hz y with h | h
    · exact False.elim (hyx ((strictPart_apply r y x).1 h).1)
    · exact ((strictPart_apply r z y).1 h).1
  have hpx : r p x := (hclosed_ge x).closure_subset_iff.2 hU_sub_x hp_cl
  have hpy : r p y := (hclosed_ge y).closure_subset_iff.2 hU_sub_y hp_cl
  have hxp : r x p := by
    by_contra hnxp
    exact hp_not_U ((strictPart_apply r p x).2 ⟨hpx, hnxp⟩)
  exact hxy (hpre.trans x p y hxp hpy)

/-- Sharp form of Schmeidler's theorem requiring only closed weak contour sections
`{x | r x e}` and `{x | r e x}` rather than closedness of the full graph. -/
theorem schmeidler_total_of_connected_sections {r : E → E → Prop} (hpre : IsPreorder E r)
    (hclosed_ge : ∀ e : E, IsClosed {x : E | r x e})
    (hclosed_le : ∀ e : E, IsClosed {x : E | r e x})
    (hstrict : ∃ a b : E, StrictPart r a b)
    (hopen_gt : ∀ e : E, IsOpen {x : E | StrictPart r x e})
    (hopen_lt : ∀ e : E, IsOpen {x : E | StrictPart r e x}) :
    Std.Total r := by
  refine ⟨fun x y ↦ ?_⟩
  by_contra h
  push Not at h
  obtain ⟨hxy, hyx⟩ := h
  obtain ⟨a, b, hab⟩ := hstrict
  rcases schmeidler_strict_or hpre hclosed_ge hclosed_le hopen_gt hopen_lt hab x with hxb | hax
  · have hpre_op : IsPreorder E (fun u v ↦ r v u) :=
      { refl := hpre.refl, trans := fun u v w huv hvw ↦ hpre.trans w v u hvw huv }
    have hbx_op : StrictPart (fun u v ↦ r v u) b x :=
      (strictPart_apply (fun u v ↦ r v u) b x).2 ((strictPart_apply r x b).1 hxb)
    have hopen_gt_op : ∀ e : E, IsOpen {z : E | StrictPart (fun u v ↦ r v u) z e} := fun e ↦ by
      simpa only [strictPart_apply] using hopen_lt e
    have hopen_lt_op : ∀ e : E, IsOpen {z : E | StrictPart (fun u v ↦ r v u) e z} := fun e ↦ by
      simpa only [strictPart_apply] using hopen_gt e
    exact schmeidler_contra_of_strict_gt hpre_op hclosed_le hclosed_ge hopen_gt_op hopen_lt_op
      hbx_op hyx hxy
  · exact schmeidler_contra_of_strict_gt hpre hclosed_ge hclosed_le hopen_gt hopen_lt
      hax hxy hyx

/-- **Schmeidler's Theorem**: on a connected topological space `E`, a continuous preorder `r`
with nonempty strict part and open strict contour sets `{x | x ≻ e}` and `{x | e ≻ x}` for all
`e : E` is total. -/
theorem schmeidler_total_of_connected {r : E → E → Prop} (hpre : IsPreorder E r)
    (hclosed : IsClosed {z : E × E | r z.1 z.2})
    (hstrict : ∃ a b : E, StrictPart r a b)
    (hopen_gt : ∀ e : E, IsOpen {x : E | StrictPart r x e})
    (hopen_lt : ∀ e : E, IsOpen {x : E | StrictPart r e x}) :
    Std.Total r := by
  have hclosed_ge : ∀ e : E, IsClosed {x : E | r x e} := fun e ↦
    hclosed.preimage (continuous_id.prodMk continuous_const)
  have hclosed_le : ∀ e : E, IsClosed {x : E | r e x} := fun e ↦
    hclosed.preimage (continuous_const.prodMk continuous_id)
  exact schmeidler_total_of_connected_sections hpre hclosed_ge hclosed_le hstrict hopen_gt
    hopen_lt

end Schmeidler

/-! ### 2. Affine-isometric embedding into `KRSpace X` and connectedness of $\Delta_1(X)$ -/

section DeltaOneConnected

section PDiffMix

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Affine identity for `pDiffKR` under convex mixtures `mix`:
`(p ⊕_t q) - r = (1 - t) • (p - r) + t • (q - r)` in `KRSpace X`. -/
theorem pDiffKR_mix (p q r : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pDiffKR (mix p q ht0 ht1) r = (1 - t) • pDiffKR p r + t • pDiffKR q r := by
  apply KRSpace.toSignedMeasure_injective
  ext s hs
  simp only [toSignedMeasure_pDiffKR, toSignedMeasure_add, toSignedMeasure_smul,
    add_apply, sub_apply, smul_apply, Measure.toSignedMeasure_apply_measurable hs, smul_eq_mul]
  rw [deltaOneMeasure_mix p q ht0 ht1]
  have : IsFiniteMeasure (ENNReal.ofReal (1 - t) • deltaOneMeasure p) :=
    Measure.smul_finite (deltaOneMeasure p) ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal t • deltaOneMeasure q) :=
    Measure.smul_finite (deltaOneMeasure q) ENNReal.ofReal_ne_top
  change ((ENNReal.ofReal (1 - t) • deltaOneMeasure p +
      ENNReal.ofReal t • deltaOneMeasure q) s).toReal - (deltaOneMeasure r).real s = _
  rw [add_apply, ENNReal.toReal_add (measure_ne_top _ s) (measure_ne_top _ s),
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.2 ht1), ENNReal.toReal_ofReal ht0]
  change (1 - t) * (deltaOneMeasure p).real s + t * (deltaOneMeasure q).real s -
      (deltaOneMeasure r).real s = _
  ring

end PDiffMix

section W1Connected

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Exact $W_1$-distance along a mixture segment:
$W_1(p \oplus_s q, p \oplus_t q) = |s - t| W_1(p, q)$. -/
theorem w1Dist_mix_param_eq (p q : TauCeti.WassersteinSpace 1 X) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    w1Dist (mix p q hs0 hs1) (mix p q ht0 ht1) = |s - t| * w1Dist p q := by
  have hdiff : pDiffKR (mix p q hs0 hs1) (mix p q ht0 ht1) = (s - t) • pDiffKR q p := by
    calc pDiffKR (mix p q hs0 hs1) (mix p q ht0 ht1)
        = pDiffKR (mix p q hs0 hs1) p + pDiffKR p (mix p q ht0 ht1) :=
            (pDiffKR_add_pDiffKR _ p _).symm
      _ = pDiffKR (mix p q hs0 hs1) p - pDiffKR (mix p q ht0 ht1) p := by
            rw [← pDiffKR_neg (mix p q ht0 ht1) p, sub_eq_add_neg]
      _ = ((1 - s) • pDiffKR p p + s • pDiffKR q p) -
            ((1 - t) • pDiffKR p p + t • pDiffKR q p) := by
            rw [pDiffKR_mix p q p hs0 hs1, pDiffKR_mix p q p ht0 ht1]
      _ = s • pDiffKR q p - t • pDiffKR q p := by simp [pDiffKR_self]
      _ = (s - t) • pDiffKR q p := (sub_smul s t _).symm
  rw [← norm_pDiffKR_eq_w1Dist, hdiff, norm_smul, Real.norm_eq_abs, norm_pDiffKR_eq_w1Dist,
    w1Dist_comm q p]

/-- For fixed `p₀ ∈ Δ₁(X)`, `p ↦ pDiffKR p p₀` is an isometry from `(Δ₁(X), W₁)` into `KRSpace X`.
-/
theorem isometry_pDiffKR (p₀ : TauCeti.WassersteinSpace 1 X) :
    @Isometry (TauCeti.WassersteinSpace 1 X) (KRSpace X)
      (w1MetricSpace X).toPseudoMetricSpace.toPseudoEMetricSpace inferInstance
      (fun p ↦ pDiffKR p p₀) := by
  let _inst : MetricSpace (TauCeti.WassersteinSpace 1 X) := w1MetricSpace X
  refine Isometry.of_dist_eq fun p q ↦ ?_
  rw [dist_eq_norm, show pDiffKR p p₀ - pDiffKR q p₀ = pDiffKR p q by
    rw [sub_eq_add_neg, pDiffKR_neg, pDiffKR_add_pDiffKR], norm_pDiffKR_eq_w1Dist]
  rfl

/-- Mixture paths `t ↦ p ⊕_t q` are continuous from `[0, 1]` to `(Δ₁(X), W₁)`. -/
theorem continuous_mix_param (p q : TauCeti.WassersteinSpace 1 X) :
    @Continuous (Set.Icc (0 : ℝ) 1) (TauCeti.WassersteinSpace 1 X)
      inferInstance (w1Topology X) (fun t ↦ mix p q t.2.1 t.2.2) := by
  let _inst : MetricSpace (TauCeti.WassersteinSpace 1 X) := w1MetricSpace X
  have hlip : LipschitzWith ⟨w1Dist p q, w1Dist_nonneg p q⟩
      (fun t : Set.Icc (0 : ℝ) 1 ↦ mix p q t.2.1 t.2.2) := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    change w1Dist (mix p q s.2.1 s.2.2) (mix p q t.2.1 t.2.2) ≤ w1Dist p q * dist s t
    rw [w1Dist_mix_param_eq p q s.2.1 s.2.2 t.2.1 t.2.2, Subtype.dist_eq, Real.dist_eq, mul_comm]
  exact hlip.continuous

/-- `Set.univ : Set (TauCeti.WassersteinSpace 1 X)` is preconnected in `w1Topology X`. -/
theorem isPreconnected_univ_w1 :
    @IsPreconnected (TauCeti.WassersteinSpace 1 X) (w1Topology X) Set.univ := by
  let _inst : TopologicalSpace (TauCeti.WassersteinSpace 1 X) := w1Topology X
  rcases isEmpty_or_nonempty (TauCeti.WassersteinSpace 1 X) with h_emp | h_ne
  · rw [Set.eq_empty_of_isEmpty (Set.univ : Set (TauCeti.WassersteinSpace 1 X))]
    exact isPreconnected_empty
  · obtain ⟨p₀⟩ := h_ne
    have h_union : (Set.univ : Set (TauCeti.WassersteinSpace 1 X)) =
        ⋃ q : TauCeti.WassersteinSpace 1 X,
          Set.range (fun t : Set.Icc (0 : ℝ) 1 ↦ mix p₀ q t.2.1 t.2.2) := by
      ext q
      simp only [mem_univ, mem_iUnion, mem_range, true_iff]
      exact ⟨q, ⟨1, zero_le_one, le_rfl⟩, mix_one p₀ q⟩
    rw [h_union]
    have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace ⟨⟨0, le_rfl, zero_le_one⟩, isPreconnected_Icc⟩
    refine isPreconnected_iUnion
      ⟨p₀, mem_iInter.2 fun q ↦ ⟨⟨0, le_rfl, zero_le_one⟩, mix_zero p₀ q⟩⟩ fun q ↦ ?_
    rw [← Set.image_univ]
    exact isPreconnected_univ.image _ (continuous_mix_param p₀ q).continuousOn

/-- `(TauCeti.WassersteinSpace 1 X, w1Topology X)` is a connected topological space whenever `X`
is nonempty. Intentionally proved as a theorem rather than an orphan global `instance`. -/
theorem connectedSpace_deltaOne [Nonempty X] :
    @ConnectedSpace (TauCeti.WassersteinSpace 1 X) (w1Topology X) := by
  let _inst : TopologicalSpace (TauCeti.WassersteinSpace 1 X) := w1Topology X
  exact {
    isPreconnected_univ := isPreconnected_univ_w1
    toNonempty := ⟨diracDeltaOne (Classical.arbitrary X)⟩
  }

end W1Connected

end DeltaOneConnected

/-! ### 3. Lemma 6.1 (`\label{walemma}`, `main.tex:1506-1537`) -/

section Lemma6_1

/-- Any weakly affine, continuous preorder on a convex subset `S` of a real topological vector
space `E` is affine. -/
theorem isTVSAffineOn_of_isTVSWeaklyAffineOn_of_continuous
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E} {r : E → E → Prop}
    (hS : Convex ℝ S) (hpre : IsPreorderOn S r) (hwa : IsTVSWeaklyAffineOn S r)
    (hclosed : IsClosed {z : S × S | r z.1.1 z.2.1}) :
    IsTVSAffineOn S r := by
  rw [isTVSWeaklyAffineOn_iff] at hwa
  rw [isTVSAffineOn_iff]
  intro p q s hp hq hs t ht0 ht1
  refine ⟨hwa hp hq hs ht0 ht1, fun h_mix ↦ ?_⟩
  let A : Set ℝ := {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ r ((1 - u) • p + u • s) ((1 - u) • q + u • s)}
  have hA_ne : A.Nonempty := ⟨t, ⟨ht0, ht1⟩, h_mix⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ hu ↦ hu.1.1⟩
  set α : ℝ := sInf A
  have hα0 : 0 ≤ α := le_csInf hA_ne fun _ hu ↦ hu.1.1
  have hα_le_t : α ≤ t := csInf_le hA_bdd ⟨⟨ht0, ht1⟩, h_mix⟩
  have hα1 : α < 1 := lt_of_le_of_lt hα_le_t ht1
  obtain ⟨u, _, hu_lim, hu_mem⟩ := exists_seq_tendsto_sInf hA_ne hA_bdd
  have hmem_p (v : Set.Icc (0 : ℝ) 1) : (1 - v.1) • p + v.1 • s ∈ S :=
    hS hp hs (sub_nonneg.2 v.2.2) v.2.1 (sub_add_cancel 1 v.1)
  have hmem_q (v : Set.Icc (0 : ℝ) 1) : (1 - v.1) • q + v.1 • s ∈ S :=
    hS hq hs (sub_nonneg.2 v.2.2) v.2.1 (sub_add_cancel 1 v.1)
  let φ : Set.Icc (0 : ℝ) 1 → S × S := fun v ↦
    (⟨(1 - v.1) • p + v.1 • s, hmem_p v⟩, ⟨(1 - v.1) • q + v.1 • s, hmem_q v⟩)
  have hφ_cont : Continuous φ := by
    have h1 : Continuous fun v : Set.Icc (0 : ℝ) 1 ↦ (1 - v.1) • p + v.1 • s :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have h2 : Continuous fun v : Set.Icc (0 : ℝ) 1 ↦ (1 - v.1) • q + v.1 • s :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    exact (h1.subtype_mk hmem_p).prodMk (h2.subtype_mk hmem_q)
  let vseq : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨u n, (hu_mem n).1.1, (hu_mem n).1.2.le⟩
  have hv_lim : Tendsto vseq atTop (𝓝 ⟨α, hα0, hα1.le⟩) := tendsto_subtype_rng.2 hu_lim
  have hφ_lim : Tendsto (fun n ↦ φ (vseq n)) atTop (𝓝 (φ ⟨α, hα0, hα1.le⟩)) :=
    hφ_cont.continuousAt.tendsto.comp hv_lim
  have hα_r : r ((1 - α) • p + α • s) ((1 - α) • q + α • s) :=
    hclosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun n ↦ (hu_mem n).2)
  have h2α : 0 < 2 - α := by linarith
  set β : ℝ := (1 - α) / (2 - α)
  have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.2 hα1.le) h2α.le
  have hβ1 : β < 1 := (div_lt_one h2α).2 (by linarith)
  set pα : E := (1 - α) • p + α • s
  set qα : E := (1 - α) • q + α • s
  have hpα : pα ∈ S := hS hp hs (sub_nonneg.2 hα1.le) hα0 (sub_add_cancel 1 α)
  have hqα : qα ∈ S := hS hq hs (sub_nonneg.2 hα1.le) hα0 (sub_add_cancel 1 α)
  have h1 : r ((1 - β) • pα + β • p) ((1 - β) • qα + β • p) :=
    hwa hpα hqα hp hβ0 hβ1 hα_r
  have h2 : r ((1 - β) • pα + β • q) ((1 - β) • qα + β • q) :=
    hwa hpα hqα hq hβ0 hβ1 hα_r
  have hcoeff1 : (1 - β) * (1 - α) = β := by
    dsimp [β]; field_simp [h2α.ne']; ring
  have hcoeff2 : (1 - β) * (1 - α) + β = 1 - α / (2 - α) := by
    dsimp [β]; field_simp [h2α.ne']; ring
  have hcoeff3 : (1 - β) * α = α / (2 - α) := by
    dsimp [β]; field_simp [h2α.ne']; ring
  have hmid : (1 - β) • qα + β • p = (1 - β) • pα + β • q := by
    dsimp [pα, qα]
    simp only [smul_add, smul_smul, hcoeff1]
    abel
  have hlhs : (1 - β) • pα + β • p = (1 - α / (2 - α)) • p + (α / (2 - α)) • s := by
    dsimp [pα]
    rw [smul_add, smul_smul, smul_smul, add_right_comm, ← add_smul, hcoeff2, hcoeff3]
  have hrhs : (1 - β) • qα + β • q = (1 - α / (2 - α)) • q + (α / (2 - α)) • s := by
    dsimp [qα]
    rw [smul_add, smul_smul, smul_smul, add_right_comm, ← add_smul, hcoeff2, hcoeff3]
  have hmem_l : (1 - β) • pα + β • p ∈ S :=
    hS hpα hp (sub_nonneg.2 hβ1.le) hβ0 (sub_add_cancel 1 β)
  have hmem_m : (1 - β) • qα + β • p ∈ S :=
    hS hqα hp (sub_nonneg.2 hβ1.le) hβ0 (sub_add_cancel 1 β)
  have hmem_r : (1 - β) • qα + β • q ∈ S :=
    hS hqα hq (sub_nonneg.2 hβ1.le) hβ0 (sub_add_cancel 1 β)
  have htrans : r ((1 - α / (2 - α)) • p + (α / (2 - α)) • s)
      ((1 - α / (2 - α)) • q + (α / (2 - α)) • s) := by
    rw [← hlhs, ← hrhs]
    exact hpre.trans hmem_l hmem_m hmem_r h1 (hmid ▸ h2)
  have h_half_mem : α / (2 - α) ∈ A :=
    ⟨⟨div_nonneg hα0 h2α.le, (div_lt_one h2α).2 (by linarith)⟩, htrans⟩
  have hα_le_half : α ≤ α / (2 - α) := csInf_le hA_bdd h_half_mem
  have hα_zero : α = 0 := by
    have hmul : α * (2 - α) ≤ α := (le_div_iff₀ h2α).1 hα_le_half
    nlinarith
  simpa [pα, qα, hα_zero] using hα_r

/-- Convex-subset specialization to $\Delta_1(X)$: any weakly affine, $W_1$-continuous preorder
on a convex subset `S ⊆ Δ₁(X)` is affine on `S`. -/
theorem isDeltaOneAffineOn_of_isDeltaOneWeaklyAffineOn_of_isW1ContinuousOn
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {S : Set (TauCeti.WassersteinSpace 1 X)}
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hS : IsDeltaOneConvex S) (hpre : IsPreorderOn S r) (hwa : IsDeltaOneWeaklyAffineOn S r)
    (hcont : IsW1ContinuousOn S r) :
    IsDeltaOneAffineOn S r := by
  let _inst : MetricSpace (TauCeti.WassersteinSpace 1 X) := w1MetricSpace X
  rw [isDeltaOneConvex_iff] at hS
  rw [isDeltaOneWeaklyAffineOn_iff] at hwa
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · rw [isDeltaOneAffineOn_iff]; intro p _ _ hp; exact False.elim hp
  let ι : TauCeti.WassersteinSpace 1 X → KRSpace X := fun p ↦ pDiffKR p p₀
  have hι_iso : Isometry ι := isometry_pDiffKR p₀
  have hι_inj : Function.Injective ι := hι_iso.injective
  have hι_mix : ∀ (p q : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      ι (mix p q ht0 ht1) = (1 - t) • ι p + t • ι q :=
    fun p q _ ht0 ht1 ↦ pDiffKR_mix p q p₀ ht0 ht1
  let T : Set (KRSpace X) := ι '' S
  let r' : KRSpace X → KRSpace X → Prop := fun μ ν ↦
    ∃ p ∈ S, ∃ q ∈ S, ι p = μ ∧ ι q = ν ∧ r p q
  have hr'_iff : ∀ {p q : TauCeti.WassersteinSpace 1 X}, p ∈ S → q ∈ S →
      (r' (ι p) (ι q) ↔ r p q) := fun {p q} hp hq ↦
    ⟨fun ⟨p', _, q', _, hp', hq', h⟩ ↦ by
      rw [← hι_inj hp', ← hι_inj hq']; exact h,
      fun h ↦ ⟨p, hp, q, hq, rfl, rfl, h⟩⟩
  have hT_conv : Convex ℝ T := by
    intro μ hμ ν hν a b ha hb hab
    obtain ⟨p, hp, rfl⟩ := hμ
    obtain ⟨q, hq, rfl⟩ := hν
    have hb1 : b ≤ 1 := by linarith
    refine ⟨mix p q hb hb1, hS hp hq hb hb1, ?_⟩
    rw [hι_mix p q hb hb1, show 1 - b = a by linarith]
  have hT_pre : IsPreorderOn T r' := by
    rw [isPreorderOn_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hr'_iff hp hp).2 (hpre.refl hp)
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨s, hs, rfl⟩ hpq hqs
      exact (hr'_iff hp hs).2
        (hpre.trans hp hq hs ((hr'_iff hp hq).1 hpq) ((hr'_iff hq hs).1 hqs))
  have hT_wa : IsTVSWeaklyAffineOn T r' := by
    rw [isTVSWeaklyAffineOn_iff]
    rintro _ _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨s, hs, rfl⟩ t ht0 ht1 hpq
    rw [← hι_mix p s ht0 ht1.le, ← hι_mix q s ht0 ht1.le,
      hr'_iff (hS hp hs ht0 ht1.le) (hS hq hs ht0 ht1.le)]
    exact hwa hp hq hs ht0 ht1 ((hr'_iff hp hq).1 hpq)
  have hT_closed : IsClosed {z : T × T | r' z.1.1 z.2.1} := by
    let eS : S ≃ₜ T :=
      (hι_iso.isEmbedding.comp Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
        (Homeomorph.setCongr (by ext x; simp [T, Set.range_comp]))
    let e : S × S ≃ₜ T × T := eS.prodCongr eS
    have he_val : ∀ z : S × S, (e z).1.1 = ι z.1.1 ∧ (e z).2.1 = ι z.2.1 :=
      fun _ ↦ ⟨rfl, rfl⟩
    rw [isW1ContinuousOn_iff] at hcont
    have him : e '' {z : S × S | r z.1.1 z.2.1} = {z : T × T | r' z.1.1 z.2.1} := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.1.1, z.1.2, z.2.1, z.2.2, (he_val z).1.symm, (he_val z).2.symm, hz⟩
      · rintro ⟨p, hp, q, hq, hwp, hwq, hrpq⟩
        exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), hrpq, Prod.ext (Subtype.ext hwp) (Subtype.ext hwq)⟩
    rw [← him, e.isClosed_image]
    exact hcont
  have hT_aff := isTVSAffineOn_of_isTVSWeaklyAffineOn_of_continuous hT_conv hT_pre hT_wa hT_closed
  rw [isTVSAffineOn_iff] at hT_aff
  rw [isDeltaOneAffineOn_iff]
  intro p q s hp hq hs t ht0 ht1
  have h := hT_aff ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨s, hs, rfl⟩ ht0 ht1
  rw [← hι_mix p s ht0 ht1.le, ← hι_mix q s ht0 ht1.le,
    hr'_iff hp hq, hr'_iff (hS hp hs ht0 ht1.le) (hS hq hs ht0 ht1.le)] at h
  exact h

/-- Full-domain continuity-to-affinity on $\Delta_1(X)$: any weakly affine, $W_1$-continuous
preorder on `TauCeti.WassersteinSpace 1 X` is affine. -/
theorem isAffinePreorder_of_isWeaklyAffine_of_isW1Continuous
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (hwa : IsWeaklyAffine r)
    (hcont : IsW1ContinuousPreorder r) :
    IsAffinePreorder r :=
  isDeltaOneAffineOn_of_isDeltaOneWeaklyAffineOn_of_isW1ContinuousOn
    univ_isDeltaOneConvex (isPreorderOn_of_isPreorder hpre Set.univ) hwa hcont

end Lemma6_1

/-! ### 4. Affine Core and Proposition 6.2 (`\label{affprop}`, `main.tex:1487-1578`) -/

section AffineCoreSection

section BasicDefs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- `rAff` is the affine core of `r` on `TauCeti.WassersteinSpace 1 X`, i.e., the largest affine
subrelation of `r`. -/
def IsAffineCore
    (r rAff : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) : Prop :=
  (∀ p q, rAff p q → r p q) ∧ IsAffinePreorder rAff ∧
    ∀ r', (∀ p q, r' p q → r p q) → IsAffinePreorder r' → ∀ p q, r' p q → rAff p q

theorem isAffineCore_def
    (r rAff : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsAffineCore r rAff =
      ((∀ p q, rAff p q → r p q) ∧ IsAffinePreorder rAff ∧
        ∀ r', (∀ p q, r' p q → r p q) → IsAffinePreorder r' → ∀ p q, r' p q → rAff p q) := by
  rw [IsAffineCore]

@[simp] theorem isAffineCore_iff
    (r rAff : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsAffineCore r rAff ↔
      (∀ p q, rAff p q → r p q) ∧ IsAffinePreorder rAff ∧
        ∀ r', (∀ p q, r' p q → r p q) → IsAffinePreorder r' → ∀ p q, r' p q → rAff p q := by
  rw [IsAffineCore]

theorem IsAffineCore.iff_of_isAffineCore
    {r r₁ r₂ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (h₁ : IsAffineCore r r₁) (h₂ : IsAffineCore r r₂) (p q : TauCeti.WassersteinSpace 1 X) :
    r₁ p q ↔ r₂ p q :=
  ⟨h₂.2.2 r₁ h₁.1 h₁.2.1 p q, h₁.2.2 r₂ h₂.1 h₂.2.1 p q⟩

theorem IsAffineCore.unique
    {r r₁ r₂ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (h₁ : IsAffineCore r r₁) (h₂ : IsAffineCore r r₂) : r₁ = r₂ :=
  funext fun p ↦ funext fun q ↦ propext (h₁.iff_of_isAffineCore h₂ p q)

/-- A relation `r` is its own affine core iff `r` is affine. -/
theorem isAffineCore_self_iff
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsAffineCore r r ↔ IsAffinePreorder r := by
  rw [isAffineCore_iff]
  exact ⟨fun h ↦ h.2.1, fun haff ↦ ⟨fun _ _ h ↦ h, haff, fun _ hsub _ _ _ hpq ↦ hsub _ _ hpq⟩⟩

/-- Explicit candidate for the affine core: `p ≽_aff q` iff `p ⊕_t s ≽ q ⊕_t s` for all
`s ∈ Δ₁(X)` and `t ∈ [0, 1]`. -/
def affineCore (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (p q : TauCeti.WassersteinSpace 1 X) : Prop :=
  ∀ (s : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
    r (mix p s ht0 ht1) (mix q s ht0 ht1)

theorem affineCore_def (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (p q : TauCeti.WassersteinSpace 1 X) :
    affineCore r p q =
      (∀ (s : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        r (mix p s ht0 ht1) (mix q s ht0 ht1)) := by
  rw [affineCore]

@[simp] theorem affineCore_iff
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (p q : TauCeti.WassersteinSpace 1 X) :
    affineCore r p q ↔
      ∀ (s : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        r (mix p s ht0 ht1) (mix q s ht0 ht1) := by
  rw [affineCore]

theorem affineCore_sub (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    {p q : TauCeti.WassersteinSpace 1 X} (h : affineCore r p q) : r p q := by
  have h0 := (affineCore_iff r p q).1 h p le_rfl zero_le_one
  simpa [mix_zero] using h0

theorem affineCore_isPreorder
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) :
    IsPreorder (TauCeti.WassersteinSpace 1 X) (affineCore r) :=
  { refl := fun p s _ ht0 ht1 ↦ hpre.refl (mix p s ht0 ht1),
    trans := fun p q u hpq hqu s _ ht0 ht1 ↦
      hpre.trans _ _ _ ((affineCore_iff r p q).1 hpq s ht0 ht1)
        ((affineCore_iff r q u).1 hqu s ht0 ht1) }

theorem affineCore_isWeaklyAffine
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsWeaklyAffine (affineCore r) := by
  rw [isWeaklyAffine_iff]
  intro p q z t ht0 ht1 hpq
  rw [affineCore_iff] at hpq ⊢
  intro s a ha0 ha1
  set β : ℝ := a + (1 - a) * t
  have hβ0 : 0 ≤ β := by dsimp [β]; nlinarith
  have hβ1 : β ≤ 1 := by dsimp [β]; nlinarith
  rcases eq_or_lt_of_le hβ0 with hβ_zero | hβ_pos
  · have ha_zero : a = 0 := by dsimp [β] at hβ_zero; nlinarith
    have ht_zero : t = 0 := by
      have hmul : (1 - a) * t = 0 := by dsimp [β] at hβ_zero; linarith
      rw [ha_zero, sub_zero, one_mul] at hmul
      exact hmul
    have hp_eq : mix (mix p z ht0 ht1.le) s ha0 ha1 = p := by
      rw [mix_eq_mix_of_params _ s ha0 ha1 le_rfl zero_le_one ha_zero, mix_zero,
        mix_eq_mix_of_params p z ht0 ht1.le le_rfl zero_le_one ht_zero, mix_zero]
    have hq_eq : mix (mix q z ht0 ht1.le) s ha0 ha1 = q := by
      rw [mix_eq_mix_of_params _ s ha0 ha1 le_rfl zero_le_one ha_zero, mix_zero,
        mix_eq_mix_of_params q z ht0 ht1.le le_rfl zero_le_one ht_zero, mix_zero]
    rw [hp_eq, hq_eq]
    simpa [mix_zero] using hpq p le_rfl zero_le_one
  · rw [mix_mix_right_assoc p z s ht0 ht1.le ha0 ha1 hβ_pos,
      mix_mix_right_assoc q z s ht0 ht1.le ha0 ha1 hβ_pos]
    exact hpq _ hβ_pos.le hβ1

end BasicDefs

section Prop6_2

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

theorem affineCore_isW1Continuous
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hcont : IsW1ContinuousPreorder r) :
    IsW1ContinuousPreorder (affineCore r) := by
  rw [isW1ContinuousPreorder_iff_seq_closed_w1Dist] at hcont ⊢
  intro ps qs p q hseq htp htq
  rw [affineCore_iff]
  intro s t ht0 ht1
  refine hcont (fun n ↦ mix (ps n) s ht0 ht1) (fun n ↦ mix (qs n) s ht0 ht1)
    (mix p s ht0 ht1) (mix q s ht0 ht1)
    (fun n ↦ (affineCore_iff r (ps n) (qs n)).1 (hseq n) s ht0 ht1) ?_ ?_
  · have h_eq : (fun n ↦ w1Dist (mix (ps n) s ht0 ht1) (mix p s ht0 ht1)) =
        fun n ↦ (1 - t) * w1Dist (ps n) p :=
      funext fun n ↦ w1Dist_mix_left (ps n) p s ht0 ht1
    rw [h_eq]
    simpa using htp.const_mul (1 - t)
  · have h_eq : (fun n ↦ w1Dist (mix (qs n) s ht0 ht1) (mix q s ht0 ht1)) =
        fun n ↦ (1 - t) * w1Dist (qs n) q :=
      funext fun n ↦ w1Dist_mix_left (qs n) q s ht0 ht1
    rw [h_eq]
    simpa using htq.const_mul (1 - t)

/-- Affinity of `affineCore r` for any $W_1$-continuous preorder `r` on $\Delta_1(X)$. -/
theorem affineCore_isAffinePreorder
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (hcont : IsW1ContinuousPreorder r) :
    IsAffinePreorder (affineCore r) :=
  isAffinePreorder_of_isWeaklyAffine_of_isW1Continuous
    (affineCore_isPreorder hpre) (affineCore_isWeaklyAffine r) (affineCore_isW1Continuous hcont)

/-- Existence and explicit characterization of the affine core: for any $W_1$-continuous preorder
`r` on `TauCeti.WassersteinSpace 1 X`, `affineCore r` is the affine core of `r`. -/
theorem affineCore_isAffineCore
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (hcont : IsW1ContinuousPreorder r) :
    IsAffineCore r (affineCore r) := by
  rw [isAffineCore_iff]
  refine ⟨fun _ _ h ↦ affineCore_sub r h, affineCore_isAffinePreorder hpre hcont,
    fun r' hr'_sub hr'_aff p q hpq ↦ ?_⟩
  rw [affineCore_iff]
  intro s t ht0 ht1
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · rw [mix_eq_mix_of_params p s ht0 le_rfl zero_le_one le_rfl rfl, mix_one,
      mix_eq_mix_of_params q s ht0 le_rfl zero_le_one le_rfl rfl, mix_one]
    exact hpre.refl s
  · exact hr'_sub _ _ (((isAffinePreorder_iff r').1 hr'_aff p q s ht0 ht_lt).1 hpq)

/-- Uniqueness characterization of the affine core for a $W_1$-continuous preorder on
`TauCeti.WassersteinSpace 1 X`. -/
theorem isAffineCore_iff_eq_affineCore
    {r rAff : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (hcont : IsW1ContinuousPreorder r) :
    IsAffineCore r rAff ↔ rAff = affineCore r :=
  ⟨fun h ↦ h.unique (affineCore_isAffineCore hpre hcont),
    fun h ↦ h ▸ affineCore_isAffineCore hpre hcont⟩

end Prop6_2

end AffineCoreSection

end Papers.arxiv_2104_11205

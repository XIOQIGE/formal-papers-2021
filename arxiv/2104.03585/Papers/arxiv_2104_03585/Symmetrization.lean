module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "An alternative approach to sharp $L^1$ estimates for the dyadic maximal operator",
   arXiv:2104.03585 (v2), https://arxiv.org/abs/2104.03585. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03585.AtomlessRealization
public import Papers.arxiv_2104_03585.Rearrangement
public import Papers.arxiv_2104_03585.TreeShellPartition

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Nikolidakis–Melas Symmetrization Principle (`Theorem \ref{T3}`)

Formalizes the constructive lower bound and exact equality in the Nikolidakis–Melas
symmetrization principle (`Theorem \ref{T3}`, Theorem 2.4, Section 2, lines 274–281 of
`arXiv:2104.03585v2`): for every measurable tree $\mathcal{T}$ on an atomless probability
space $(X, \mathcal{A}, \mu)$, every nonnegative antitone left-continuous function
$g : (0, 1] \to [0, \infty)$, any two monotone nonnegative functions
$G_1, G_2 : [0, \infty) \to [0, \infty)$, and every $k \in (0, 1]$,
$$\sup\left\{\int_K (G_1 \circ \mathcal{M}_{\mathcal{T}}\phi)(G_2 \circ \phi)\,d\mu :
  \phi^* = g,\ \mu(K) = k\right\}
  = \int_0^k G_1\!\left(\frac{1}{t}\int_0^t g(u)\,du\right) G_2(g(t))\,dt$$
unconditionally in $\mathbb{R}_{\ge 0}\infty$ (without boundedness assumptions), together with
the Bochner-integral corollary `symmetrization_principle_real` for integrable $g$ and
integrable right-hand side.
-/

namespace Papers.arxiv_2104_03585

open MeasureTheory Set Filter ENNReal
open scoped Topology

public section

section SymmetrizationLowerBound

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] [IsAtomless μ]

private noncomputable def iocExtend (f : ℝ → ℝ) : ℝ → ℝ :=
  Function.extend (Subtype.val : Ioc (0 : ℝ) 1 → ℝ) (fun t : Ioc (0 : ℝ) 1 ↦ f t) (fun _ ↦ 0)

private lemma iocExtend_eq {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    iocExtend f t = f t :=
  Subtype.val_injective.extend_apply (fun s : Ioc (0 : ℝ) 1 ↦ f s) (fun _ ↦ (0 : ℝ)) ⟨t, ht⟩

private lemma measurable_iocExtend {f : ℝ → ℝ} (hf : AntitoneOn f (Ioc (0 : ℝ) 1)) :
    Measurable (iocExtend f) := by
  have hsub : Antitone (fun t : Ioc (0 : ℝ) 1 ↦ f t) := fun t s hts ↦ hf t.2 s.2 hts
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable_extend
    hsub.measurable measurable_const

private noncomputable def iciExtend (G : ℝ → ℝ) : ℝ → ℝ :=
  Function.extend (Subtype.val : Ici (0 : ℝ) → ℝ) (fun y : Ici (0 : ℝ) ↦ G y) (fun _ ↦ 0)

private lemma iciExtend_eq {G : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) : iciExtend G y = G y :=
  Subtype.val_injective.extend_apply (fun s : Ici (0 : ℝ) ↦ G s) (fun _ ↦ (0 : ℝ)) ⟨y, hy⟩

private lemma measurable_iciExtend {G : ℝ → ℝ} (hG : MonotoneOn G (Ici 0)) :
    Measurable (iciExtend G) := by
  have hsub : Monotone (fun y : Ici (0 : ℝ) ↦ G y) := fun a b hab ↦ hG a.2 b.2 hab
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurable_extend
    hsub.measurable measurable_const

omit [IsProbabilityMeasure μ] [IsAtomless μ] in
private lemma lintegral_atomPullback {g : ℝ → ℝ}
    (hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {E : Set X} (hE : MeasurableSet E) (hE_fin : μ E ≠ ⊤) (F : DyadicFiltration μ E) :
    ∫⁻ x in E, ENNReal.ofReal (atomPullback g a b F x) ∂μ =
      ENNReal.ofReal ((b - a)⁻¹) * μ E * ∫⁻ t in Ioc a b, ENNReal.ofReal (g t) := by
  let ψ := atomPullback g a b F
  have hψ_meas : Measurable ψ := measurable_atomPullback hg_anti ha hab hb hE F
  have hψ_nn : ∀ x, 0 ≤ ψ x := atomPullback_nonneg hg_nn ha hab hb F
  have hg_ext_meas : Measurable (iocExtend g) := measurable_iocExtend hg_anti
  have hg_ext_eq : ∀ t ∈ Ioc a b, iocExtend g t = g t := fun t ht ↦
    iocExtend_eq ⟨lt_of_le_of_lt ha ht.1, ht.2.trans hb⟩
  have h1 : ∫⁻ x in E, ENNReal.ofReal (ψ x) ∂μ =
      ∫⁻ y in Ioi (0 : ℝ), μ.restrict E {x | y < ψ x} :=
    lintegral_eq_lintegral_meas_lt (μ.restrict E)
      (Eventually.of_forall hψ_nn) hψ_meas.aemeasurable
  have h2 : ∫⁻ t in Ioc a b, ENNReal.ofReal (iocExtend g t) =
      ∫⁻ y in Ioi (0 : ℝ), (volume.restrict (Ioc a b)) {t | y < iocExtend g t} :=
    lintegral_eq_lintegral_meas_lt (volume.restrict (Ioc a b))
      (Eventually.of_forall fun t ↦ by
        by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · rw [iocExtend_eq ht]; exact hg_nn t ht
        · have hzero : iocExtend g t = 0 :=
            Function.extend_apply' (fun s : Ioc (0 : ℝ) 1 ↦ g s) (fun _ ↦ (0 : ℝ)) t
              (fun ⟨s, hs⟩ ↦ ht (hs ▸ s.2))
          rw [hzero]
          exact le_rfl)
      hg_ext_meas.aemeasurable
  have hg_congr : ∫⁻ t in Ioc a b, ENNReal.ofReal (g t) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (iocExtend g t) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hg_ext_eq t ht]
  rw [h1, hg_congr, h2, ← lintegral_const_mul' _ _ (mul_ne_top ENNReal.ofReal_ne_top hE_fin)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [Measure.restrict_apply' hE, Measure.restrict_apply' measurableSet_Ioc]
  have hset_psi : {x | y < ψ x} ∩ E = {x ∈ E | y < ψ x} := by ext x; simp [and_comm]
  have hset_g : {t | y < iocExtend g t} ∩ Ioc a b = {t ∈ Ioc a b | y < g t} := by
    ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc]
    exact ⟨fun ⟨hgt, ht⟩ ↦ ⟨ht, by rwa [hg_ext_eq t ht] at hgt⟩,
      fun ⟨ht, hgt⟩ ↦ ⟨by rwa [hg_ext_eq t ht], ht⟩⟩
  rw [hset_psi, hset_g, measure_atomPullback_gt hg_anti ha hab hb hE hE_fin F hy.le]
  ring

omit [IsProbabilityMeasure μ] [IsAtomless μ] in
private lemma sum_filter_Fin_eq_Ico {N a b : ℕ} (hb : b ≤ N) (f : ℕ → ℝ≥0∞) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a ≤ j.1 ∧ j.1 < b), f j.1 =
      ∑ r ∈ Finset.Ico a b, f r := by
  refine Finset.sum_bij (fun j _ ↦ j.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
  · intro j hj; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] using hj
  · intro r hr; simp only [Finset.mem_Ico] at hr; exact ⟨⟨r, by omega⟩, by simp [hr], rfl⟩

omit [IsProbabilityMeasure μ] [IsAtomless μ] in
private lemma card_filter_Fin_eq_Ico {N a b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter (fun j : Fin N ↦ a ≤ j.1 ∧ j.1 < b)).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun j _ ↦ j.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro j hj; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] using hj
  · intro r hr; simp only [Finset.mem_Ico] at hr; exact ⟨⟨r, by omega⟩, by simp [hr], rfl⟩

omit [IsProbabilityMeasure μ] [IsAtomless μ] in
private lemma lintegral_Ioc_cells {N : ℕ} (hN : 0 < N) {a b : ℕ} (hab : a ≤ b)
    (f : ℝ → ℝ≥0∞) :
    ∑ j ∈ Finset.Ico a b,
        ∫⁻ t in Ioc ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ)), f t =
      ∫⁻ t in Ioc ((a : ℝ) / (N : ℝ)) ((b : ℝ) / (N : ℝ)), f t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, Ioc_self, Measure.restrict_empty,
      lintegral_zero_measure]
  | succ d ih =>
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega)]
    have h1 : ((a : ℝ) / (N : ℝ)) ≤ (((a + d : ℕ) : ℝ) / (N : ℝ)) :=
      (div_le_div_iff_of_pos_right hN_pos).mpr (by exact_mod_cast (by omega : a ≤ a + d))
    have h2 : (((a + d : ℕ) : ℝ) / (N : ℝ)) ≤ (((a + d + 1 : ℕ) : ℝ) / (N : ℝ)) :=
      (div_le_div_iff_of_pos_right hN_pos).mpr (by exact_mod_cast (by omega : a + d ≤ a + d + 1))
    have hdisj : Disjoint (Ioc ((a : ℝ) / (N : ℝ)) (((a + d : ℕ) : ℝ) / (N : ℝ)))
        (Ioc (((a + d : ℕ) : ℝ) / (N : ℝ)) (((a + d + 1 : ℕ) : ℝ) / (N : ℝ))) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
    rw [← lintegral_add_measure, ← Measure.restrict_union hdisj measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc h1 h2]

omit [IsProbabilityMeasure μ] [IsAtomless μ] in
private lemma lintegral_Ioc_eq_top_of_Ioc_one {g : ℝ → ℝ}
    (hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1))
    (hg_int : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u) = ⊤)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u) = ⊤ := by
  have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioc t 1) := by
    rw [disjoint_iff_forall_ne]; intro u hu v hv huv; linarith [hu.2, hv.1, huv]
  have hsplit : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u) =
      (∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u)) +
        ∫⁻ u in Ioc t 1, ENNReal.ofReal (g u) := by
    rw [← Ioc_union_Ioc_eq_Ioc ht.1.le ht.2,
      Measure.restrict_union hdisj measurableSet_Ioc, lintegral_add_measure]
  have htail_lt : ∫⁻ u in Ioc t 1, ENNReal.ofReal (g u) < ⊤ := by
    have hle : ∫⁻ u in Ioc t 1, ENNReal.ofReal (g u) ≤ ∫⁻ _ in Ioc t 1, ENNReal.ofReal (g t) :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
        ENNReal.ofReal_le_ofReal (hg_anti ht ⟨ht.1.trans hu.1, hu.2⟩ hu.1.le))
    refine hle.trans_lt ?_
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [hg_int] at hsplit
  exact (ENNReal.add_eq_top.mp hsplit.symm).resolve_right htail_lt.ne

omit [IsProbabilityMeasure μ] [IsAtomless μ] in
private lemma monotoneENNReal_runningAvg_ofReal_eq {g G₁ : ℝ → ℝ}
    (hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hg_int : IntegrableOn g (Ioc 0 1))
    (hG₁_mono : MonotoneOn G₁ (Ici 0))
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    monotoneENNReal G₁ ((ENNReal.ofReal t)⁻¹ *
        ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u)) =
      ENNReal.ofReal (G₁ (t⁻¹ * ∫ u in (0 : ℝ)..t, g u)) := by
  have hg_t_int : IntegrableOn g (Ioc 0 t) := hg_int.mono_set (Ioc_subset_Ioc_right ht.2)
  have hg_t_nn : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) t), 0 ≤ g u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hg_nn u ⟨hu.1, hu.2.trans ht.2⟩
  have hboch := ofReal_integral_eq_lintegral_ofReal hg_t_int hg_t_nn
  have hAg_nn : 0 ≤ t⁻¹ * ∫ u in (0 : ℝ)..t, g u := mul_nonneg (inv_nonneg.mpr ht.1.le)
    (by rw [intervalIntegral.integral_of_le ht.1.le]
        exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hg_nn u ⟨hu.1, hu.2.trans ht.2⟩)
  rw [← hboch, ← intervalIntegral.integral_of_le ht.1.le, ← ENNReal.ofReal_inv_of_pos ht.1,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le), monotoneENNReal_ofReal hG₁_mono hAg_nn]

omit [IsAtomless μ] in
private lemma integrable_of_leftDecreasingRearrangement_eqOn
    {g : ℝ → ℝ} {ϕ : X → ℝ} (hϕ_meas : Measurable ϕ)
    (hϕ_rearr : EqOn (leftDecreasingRearrangement μ ϕ) g (Ioc 0 1))
    (hg_int : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u) < ⊤) :
    Integrable ϕ μ := by
  have heq := equimeasurable_leftDecreasingRearrangement (μ := μ) hϕ_meas
  have hlint := heq.lintegral_eq
    (ENNReal.measurable_ofReal.comp
      (measurable_leftDecreasingRearrangement (μ := μ) hϕ_meas)).aemeasurable
    (ENNReal.measurable_ofReal.comp
      (by simpa only [Real.norm_eq_abs] using hϕ_meas.norm)).aemeasurable
  have hcongr : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (leftDecreasingRearrangement μ ϕ t) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (g t) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ congrArg ENNReal.ofReal (hϕ_rearr ht)
  have hfin : ∫⁻ x, ‖ϕ x‖ₑ ∂μ < ⊤ := by
    have hnorm : (fun x ↦ ENNReal.ofReal |ϕ x|) = (fun x ↦ ‖ϕ x‖ₑ) := by
      ext x; exact (Real.eNorm_eq_ofReal_abs (ϕ x)).symm
    rw [← hnorm, ← hlint, hcongr]; exact hg_int
  exact ⟨hϕ_meas.aestronglyMeasurable, hfin⟩

private lemma exists_subset_union_shells
    (T : MeasurableTree μ) {N : ℕ} (hN : 1 ≤ N) (P : TreeShellPartition T N)
    {m_lo m_hi : ℕ} (hlo_hi : m_lo ≤ m_hi) (hhi_N : m_hi ≤ N)
    {k : ℝ} (hk1 : k ≤ 1) (hsub_k : ((m_hi : ℝ) - (m_lo : ℝ)) / (N : ℝ) ≤ k) :
    ∃ K : Set X, MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
      (⋃ j ∈ Finset.univ.filter (fun j : Fin N ↦ m_lo ≤ j.1 ∧ j.1 < m_hi), P.shell j.1) ⊆
        K := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let S_mid : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ m_lo ≤ j.1 ∧ j.1 < m_hi)
  let B_mid : Set X := ⋃ j ∈ S_mid, P.shell j.1
  have hB_meas : MeasurableSet B_mid :=
    MeasurableSet.biUnion (Finset.countable_toSet S_mid) fun j _ ↦ P.measurable_shell j.1
  have hdiff_nn : 0 ≤ ((m_hi : ℝ) - (m_lo : ℝ)) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo_hi)) hN_pos.le
  have hB_vol : μ B_mid = ENNReal.ofReal (((m_hi : ℝ) - (m_lo : ℝ)) / (N : ℝ)) := by
    rw [show B_mid = ⋃ j ∈ S_mid, P.shell j.1 from rfl,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ P.shell_disjoint hne)
        fun j _ ↦ P.measurable_shell j.1]
    simp_rw [P.measure_shell]
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_Fin_eq_Ico hhi_N,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Nat.cast_sub hlo_hi]; ring
  have hcompl_ge : ENNReal.ofReal (k - ((m_hi : ℝ) - (m_lo : ℝ)) / (N : ℝ)) ≤ μ B_midᶜ := by
    rw [prob_compl_eq_one_sub hB_meas, hB_vol, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hdiff_nn]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨E, hE_meas, hE_sub, hE_vol⟩ :=
    IsAtomless.exists_subset_measure_eq (μ := μ) hB_meas.compl hcompl_ge
  refine ⟨B_mid ∪ E, hB_meas.union hE_meas, ?_, subset_union_left⟩
  have hdisj : Disjoint B_mid E := Set.disjoint_left.mpr fun _ hxB hxE ↦ hE_sub hxE hxB
  rw [measure_union hdisj hE_meas, hB_vol, hE_vol,
    ← ENNReal.ofReal_add hdiff_nn (sub_nonneg.mpr hsub_k), add_sub_cancel]

omit [IsProbabilityMeasure μ] [IsAtomless μ] in
private lemma lintegral_biUnion_monotone {B : ℕ → Set ℝ} {U : Set ℝ}
    (hB_meas : ∀ n, MeasurableSet (B n)) (hB_mono : Monotone B)
    (hB_union : (⋃ n, B n) = U) (hU_meas : MeasurableSet U)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t in U, f t = ⨆ n : ℕ, ∫⁻ t in B n, f t := by
  have hseq_meas : ∀ n : ℕ, Measurable (fun t ↦ (B n).indicator f t) :=
    fun n ↦ hf.indicator (hB_meas n)
  have hseq_mono : Monotone (fun n t ↦ (B n).indicator f t) :=
    fun _ _ hmn t ↦ indicator_le_indicator_of_subset (hB_mono hmn) (fun _ ↦ zero_le) t
  have hsup_eq : (fun t ↦ ⨆ n : ℕ, (B n).indicator f t) = U.indicator f := by
    ext t
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht]
      rw [← hB_union] at ht
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup_of_le n (by rw [indicator_of_mem hn]))
      by_cases hm : t ∈ B m
      · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm]; exact zero_le
    · rw [indicator_of_notMem ht]
      rw [← hB_union] at ht
      refine le_antisymm (iSup_le fun m ↦ ?_) zero_le
      rw [indicator_of_notMem (fun hm ↦ ht (mem_iUnion.mpr ⟨m, hm⟩))]
  rw [← lintegral_indicator hU_meas, ← hsup_eq, lintegral_iSup hseq_meas hseq_mono]
  exact iSup_congr fun n ↦ lintegral_indicator (hB_meas n) f

omit [IsProbabilityMeasure μ] [IsAtomless μ] in
private lemma setIntegral_Ioc_sub_Ioc_le {f : ℝ → ℝ} {a c d b C : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hf_int : IntegrableOn f (Ioc a b))
    (hf_le : ∀ t ∈ Ioc a b, f t ≤ C) :
    (∫ t in Ioc a b, f t) - ∫ t in Ioc c d, f t ≤ C * (c - a) + C * (b - d) := by
  have hdisj1 : Disjoint (Ioc a c) (Ioc c d) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hdisj2 : Disjoint (Ioc a d) (Ioc d b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hsub1 : Ioc a c ⊆ Ioc a b := Ioc_subset_Ioc_right (hcd.trans hdb)
  have hsub2 : Ioc c d ⊆ Ioc a b := Ioc_subset_Ioc hac hdb
  have hsub3 : Ioc d b ⊆ Ioc a b := Ioc_subset_Ioc_left (hac.trans hcd)
  have hsub12 : Ioc a d ⊆ Ioc a b := Ioc_subset_Ioc_right hdb
  have hsplit : ∫ t in Ioc a b, f t =
      (∫ t in Ioc a c, f t) + (∫ t in Ioc c d, f t) + ∫ t in Ioc d b, f t := by
    rw [← Ioc_union_Ioc_eq_Ioc (hac.trans hcd) hdb,
      setIntegral_union hdisj2 measurableSet_Ioc (hf_int.mono_set hsub12) (hf_int.mono_set hsub3),
      ← Ioc_union_Ioc_eq_Ioc hac hcd,
      setIntegral_union hdisj1 measurableSet_Ioc (hf_int.mono_set hsub1) (hf_int.mono_set hsub2)]
  have htail1 : ∫ t in Ioc a c, f t ≤ C * (c - a) :=
    (setIntegral_mono_on (hf_int.mono_set hsub1) (integrableOn_const (by simp))
      measurableSet_Ioc fun t ht ↦ hf_le t (hsub1 ht)).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hac), mul_comm])
  have htail2 : ∫ t in Ioc d b, f t ≤ C * (b - d) :=
    (setIntegral_mono_on (hf_int.mono_set hsub3) (integrableOn_const (by simp))
      measurableSet_Ioc fun t ht ↦ hf_le t (hsub3 ht)).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hdb), mul_comm])
  linarith

omit [IsProbabilityMeasure μ] [IsAtomless μ] in
private lemma tendsto_min_one_floor_add_one_div {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun n : ℕ ↦
      min (1 : ℝ) (((Nat.floor (t * ((n + 2 : ℕ) : ℝ)) : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)))
      atTop (𝓝 t) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    exact hcomp.congr fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring
  have h1 : Tendsto (fun n : ℕ ↦
      ((Nat.floor (t * ((n + 2 : ℕ) : ℝ)) : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hinv) (fun n ↦ ?_) (fun n ↦ ?_)
    · exact (le_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one _).le
    · have hN_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hN_pos, add_mul]; push_cast
      rw [inv_mul_cancel₀ (show ((n : ℝ) + 2) ≠ 0 by positivity)]
      have hfl : (Nat.floor (t * ((n : ℝ) + 2)) : ℝ) ≤ t * ((n : ℝ) + 2) := by
        have := Nat.floor_le (mul_nonneg ht0 (Nat.cast_nonneg (n + 2)))
        push_cast at this; exact this
      linarith
  simpa only [min_eq_right ht1] using (tendsto_const_nhds (x := (1 : ℝ))).min h1

/-- Constructive realization at scale $N \ge 2$: given a `TreeShellPartition T N` and any
nonnegative antitone left-continuous function $g$ on $(0, 1]$ (without boundedness assumptions),
constructs a measurable function $\phi : X \to [0, \infty)$ whose left-continuous decreasing
rearrangement coincides with $g$ on $(0, 1]$, whose tree maximal function dominates
$\frac{1}{(m+1)/N}\int_0^{(m+1)/N} g(u)\,du$ in $\mathbb{R}_{\ge 0}\infty$ on shell $S_m$, and
such that $G_2 \circ \phi$ matches $G_2 \circ g$ on each shell. -/
theorem exists_dyadicRealization_at_scale
    (T : MeasurableTree μ) {N : ℕ} (hN : 2 ≤ N) (P : TreeShellPartition T N)
    {g : ℝ → ℝ}
    (hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1))
    (hg_left : ∀ t ∈ Ioc (0 : ℝ) 1, ContinuousWithinAt g (Iic t) t) :
    ∃ ϕ : X → ℝ,
      Measurable ϕ ∧
      (∀ x, 0 ≤ ϕ x) ∧
      EqOn (leftDecreasingRearrangement μ ϕ) g (Ioc (0 : ℝ) 1) ∧
      (∀ m : Fin N, ∀ x ∈ P.shell m.1,
        (ENNReal.ofReal (((m.1 : ℝ) + 1) / (N : ℝ)))⁻¹ *
          ∫⁻ u in Ioc (0 : ℝ) (((m.1 : ℝ) + 1) / (N : ℝ)), ENNReal.ofReal (g u) ≤
        dyadicTreeMaximal T ϕ x) ∧
      ∀ (G₂ : ℝ → ℝ), (∀ y : ℝ, 0 ≤ y → 0 ≤ G₂ y) → MonotoneOn G₂ (Ici 0) →
        ∀ j : Fin N,
          ∫⁻ x in P.shell j.1, ENNReal.ofReal (G₂ (ϕ x)) ∂μ =
            ∫⁻ t in Ioc ((j.1 : ℝ) / (N : ℝ)) (((j.1 : ℝ) + 1) / (N : ℝ)),
              ENNReal.ofReal (G₂ (g t)) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfam_ne : ∀ j : Fin N, (P.family (j.1 + 1)).Nonempty := by
    intro j; by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hvol0 : μ (P.cumSet (j.1 + 1)) = 0 := by
      rw [P.cumSet_eq_sUnion (by omega) (by omega), hemp, sUnion_empty, measure_empty]
    rw [P.measure_cumSet (by omega)] at hvol0
    exact (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < ((j.1 +
      1 : ℕ) : ℝ) / (N : ℝ))).ne' hvol0
  have henum_ex : ∀ j : Fin N, ∃ seqI : ℕ → Set X, P.family (j.1 + 1) = range seqI :=
    fun j ↦ (P.family_countable (by omega) (by omega)).exists_eq_range (hfam_ne j)
  let seqI : Fin N → ℕ → Set X := fun j ↦ (henum_ex j).choose
  have hseqI_range : ∀ j : Fin N, P.family (j.1 + 1) = range (seqI j) :=
    fun j ↦ (henum_ex j).choose_spec
  have hseqI_mem : ∀ (j : Fin N) (n : ℕ), seqI j n ∈ P.family (j.1 + 1) := fun j n ↦ by
    rw [hseqI_range j]; exact mem_range_self n
  let piece : Fin N → ℕ → Set X := fun j n ↦ (seqI j n ∩ P.shell j.1) \ ⋃ r < n, seqI j r
  have hpiece_meas : ∀ j n, MeasurableSet (piece j n) := fun j n ↦
    ((T.measurableSet' _ (P.family_subset (by omega) (by omega) (hseqI_mem j n))).inter
      (P.measurable_shell j.1)).diff
      (MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦
        T.measurableSet' _ (P.family_subset (by omega) (by omega) (hseqI_mem j r)))
  have hpiece_sub : ∀ j n, piece j n ⊆ seqI j n ∩ P.shell j.1 := fun _ _ ↦ sdiff_subset
  have hpiece_disj : Pairwise (Function.onFun Disjoint fun p : Fin N × ℕ ↦ piece p.1 p.2) := by
    rintro ⟨j₁, n₁⟩ ⟨j₂, n₂⟩ hne
    by_cases hj : j₁ = j₂
    · subst hj
      wlog hlt : n₁ < n₂ generalizing n₁ n₂
      · have hn : n₁ ≠ n₂ := fun h ↦ hne (by simp [h])
        exact (this (n₁ := n₂) (n₂ := n₁) (by simp [hn.symm])
          (lt_of_le_of_ne (not_lt.mp hlt) hn.symm)).symm
      refine disjoint_iff_inter_eq_empty.mpr ?_
      ext x; simp only [piece, mem_inter_iff, Set.mem_sdiff, mem_iUnion, mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨⟨hx1, _⟩, _⟩, ⟨_, hnot⟩⟩; exact hnot ⟨n₁, hlt, hx1⟩
    · refine disjoint_iff_inter_eq_empty.mpr ?_
      ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hx1, hx2⟩
      exact disjoint_left.mp (P.shell_disjoint hj) (hpiece_sub j₁ n₁ hx1).2 (hpiece_sub j₂ n₂ hx2).2
  have hpiece_vol_of_first : ∀ (j : Fin N) (n : ℕ), (∀ r < n, seqI j r ≠ seqI j n) →
      μ (piece j n) = μ (seqI j n ∩ P.shell j.1) := by
    intro j n hfirst
    have hnull : μ (⋃ r ∈ {r : ℕ | r < n}, (seqI j n ∩ seqI j r)) = 0 := by
      rw [measure_biUnion_null_iff (to_countable _)]
      exact fun r hr ↦ P.family_aeDisjoint (by omega) (by omega) (hseqI_mem j n)
        (hseqI_mem j r) (Ne.symm (hfirst r hr))
    refine le_antisymm (measure_mono (hpiece_sub j n)) ?_
    have hsub_u : seqI j n ∩ P.shell j.1 ⊆
        piece j n ∪ ⋃ r ∈ {r : ℕ | r < n}, (seqI j n ∩ seqI j r) := by
      rintro x ⟨hxI, hxS⟩
      by_cases hex : ∃ r < n, x ∈ seqI j r
      · obtain ⟨r, hr, hxr⟩ := hex
        exact Or.inr (mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨hr, ⟨hxI, hxr⟩⟩⟩)
      · push Not at hex
        exact Or.inl ⟨⟨hxI, hxS⟩, by simpa only [mem_iUnion, not_exists, not_and] using hex⟩
    calc μ (seqI j n ∩ P.shell j.1)
        ≤ μ (piece j n ∪ ⋃ r ∈ {r : ℕ | r < n}, (seqI j n ∩ seqI j r)) := measure_mono hsub_u
      _ ≤ μ (piece j n) + μ (⋃ r ∈ {r : ℕ | r < n}, (seqI j n ∩ seqI j r)) := measure_union_le _ _
      _ = μ (piece j n) := by rw [hnull, add_zero]
  have hunion_piece_shell : ∀ j : Fin N, (⋃ n : ℕ, piece j n) = P.shell j.1 := by
    intro j; ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨n, hxn⟩ ↦ (hpiece_sub j n hxn).2, fun hxS ↦ ?_⟩
    have hxC : x ∈ P.cumSet (j.1 + 1) := (P.shell_eq j.1 ▸ hxS).1
    rw [P.cumSet_eq_sUnion (by omega) (by omega), hseqI_range j] at hxC
    obtain ⟨I, ⟨n, rfl⟩, hxI⟩ := mem_sUnion.mp hxC
    classical
    have hex : ∃ r : ℕ, x ∈ seqI j r := ⟨n, hxI⟩
    refine ⟨Nat.find hex, ⟨Nat.find_spec hex, hxS⟩, ?_⟩
    simp only [mem_iUnion, not_exists]; exact fun r hr ↦ Nat.find_min hex hr
  have hpiece_tsum_shell : ∀ j : Fin N, ∑' n : ℕ, μ (piece j n) = μ (P.shell j.1) := by
    intro j
    have hdisj_j : Pairwise (Function.onFun (AEDisjoint μ) (piece j)) := fun m n hmn ↦
      (hpiece_disj (show (⟨j, m⟩ : Fin N × ℕ) ≠ ⟨j, n⟩ by simp [hmn])).aedisjoint
    rw [← hunion_piece_shell j, measure_iUnion₀ hdisj_j fun n ↦ (hpiece_meas j n).nullMeasurableSet]
  let filt : (j : Fin N) → (n : ℕ) → DyadicFiltration μ (piece j n) := fun j n ↦
    Classical.choice (exists_dyadicFiltration (hpiece_meas j n) (measure_ne_top μ _))
  let a_j : Fin N → ℝ := fun j ↦ (j.1 : ℝ) / (N : ℝ)
  let b_j : Fin N → ℝ := fun j ↦ ((j.1 : ℝ) + 1) / (N : ℝ)
  have ha_nn : ∀ j : Fin N, 0 ≤ a_j j := fun j ↦ by dsimp [a_j]; positivity
  have hab_lt : ∀ j : Fin N, a_j j < b_j j := fun j ↦ by
    dsimp [a_j, b_j]; rw [div_lt_div_iff_of_pos_right hN_pos]; linarith
  have hb_le : ∀ j : Fin N, b_j j ≤ 1 := fun j ↦ by
    dsimp [b_j]; rw [div_le_one hN_pos]; exact_mod_cast j.2
  have hba_eq : ∀ j : Fin N, b_j j - a_j j = 1 / (N : ℝ) := fun j ↦ by
    dsimp [a_j, b_j]; ring
  let ψ : Fin N → ℕ → X → ℝ := fun j n ↦ atomPullback g (a_j j) (b_j j) (filt j n)
  let ϕ : X → ℝ := fun x ↦ ∑ j : Fin N, ∑' n : ℕ, ψ j n x
  have hψ_support : ∀ j n x, x ∉ piece j n → ψ j n x = 0 :=
    fun j n _ hx ↦ atomPullback_eq_zero_of_notMem g (a_j j) (b_j j) (filt j n) hx
  have hψ_nn : ∀ j n x, 0 ≤ ψ j n x :=
    fun j n x ↦ atomPullback_nonneg hg_nn (ha_nn j) (hab_lt j) (hb_le j) (filt j n) x
  have hϕ_eq_at : ∀ (j : Fin N) (n : ℕ) {x : X}, x ∈ piece j n → ϕ x = ψ j n x := by
    intro j n x hx
    have htsum_j : ∑' r : ℕ, ψ j r x = ψ j n x := tsum_eq_single n fun r hr ↦
      hψ_support j r x fun hxr ↦ disjoint_left.mp
        (hpiece_disj (show (⟨j, r⟩ : Fin N × ℕ) ≠ ⟨j, n⟩ by simp [hr])) hxr hx
    have hsum : ∑ j' : Fin N, ∑' r : ℕ, ψ j' r x = ∑' r : ℕ, ψ j r x := by
      refine Finset.sum_eq_single j (fun j' _ hj' ↦ ?_) (fun hnot ↦ (hnot (Finset.mem_univ j)).elim)
      rw [tsum_congr fun r ↦ hψ_support j' r x fun hxr ↦
        disjoint_left.mp (hpiece_disj (show (⟨j', r⟩ : Fin N × ℕ) ≠ ⟨j, n⟩ by simp [hj'])) hxr hx,
        tsum_zero]
    dsimp only [ϕ]; rw [hsum, htsum_j]
  have hϕ_zero_outside : ∀ x, (∀ (j : Fin N) (n : ℕ), x ∉ piece j n) → ϕ x = 0 := by
    intro x hnot; dsimp only [ϕ]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [tsum_congr fun n ↦ hψ_support j n x (hnot j n), tsum_zero]
  have hϕ_nn : ∀ x, 0 ≤ ϕ x := fun x ↦ by
    by_cases hex : ∃ (j : Fin N) (n : ℕ), x ∈ piece j n
    · obtain ⟨j, n, hx⟩ := hex; rw [hϕ_eq_at j n hx]; exact hψ_nn j n x
    · push Not at hex; rw [hϕ_zero_outside x hex]
  have hϕ_meas : Measurable ϕ := by
    have heq_fun : ϕ = fun x ↦ ∑ j : Fin N, ∑' n : ℕ, (piece j n).indicator (ψ j n) x := by
      ext x; dsimp only [ϕ]; congr 1 with j; congr 1 with n
      by_cases hx : x ∈ piece j n
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hψ_support j n x hx]
    rw [heq_fun]
    refine Finset.measurable_sum _ fun j _ ↦ measurable_of_tendsto_metrizable
      (f := fun K : ℕ ↦ fun x ↦ ∑ n ∈ Finset.range K, (piece j n).indicator (ψ j n) x)
      (fun K ↦ Finset.measurable_sum _ fun n _ ↦
        (measurable_atomPullback hg_anti (ha_nn j) (hab_lt j) (hb_le j)
          (hpiece_meas j n) (filt j n)).indicator (hpiece_meas j n))
      (tendsto_pi_nhds.mpr fun x ↦ Summable.tendsto_sum_tsum_nat ?_)
    classical
    refine summable_of_ne_finset_zero (s := Finset.range (1 +
      if hex : ∃ n, x ∈ piece j n then hex.choose else 0)) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    by_cases hex : ∃ n, x ∈ piece j n
    · rw [dite_eq_left hex] at hn
      have hne : n ≠ hex.choose := by omega
      exact indicator_of_notMem (fun hxn ↦ disjoint_left.mp
        (hpiece_disj (show (⟨j, n⟩ : Fin N × ℕ) ≠ ⟨j, hex.choose⟩ by simp [hne]))
        hxn hex.choose_spec) _
    · push Not at hex; simp [indicator_of_notMem (hex n)]
  have hsuper_eq : ∀ {y : ℝ}, 0 ≤ y →
      μ {x : X | y < ϕ x} = volume {t ∈ Ioc (0 : ℝ) 1 | y < g t} := by
    intro y hy
    have hset_eq : {x : X | y < ϕ x} =
        ⋃ p : Fin N × ℕ, {x ∈ piece p.1 p.2 | y < ψ p.1 p.2 x} := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hgt ↦ ?_, fun ⟨⟨j, n⟩, hx, hgt⟩ ↦ by rwa [hϕ_eq_at j n hx]⟩
      by_cases hex : ∃ (j : Fin N) (n : ℕ), x ∈ piece j n
      · obtain ⟨j, n, hx⟩ := hex; rw [hϕ_eq_at j n hx] at hgt; exact ⟨⟨j, n⟩, hx, hgt⟩
      · push Not at hex; rw [hϕ_zero_outside x hex] at hgt; linarith
    have hdisj_sup : Pairwise (Function.onFun Disjoint fun p : Fin N × ℕ ↦
        {x ∈ piece p.1 p.2 | y < ψ p.1 p.2 x}) :=
      fun _ _ hne ↦ (hpiece_disj hne).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
    have hmeas_sup : ∀ p : Fin N × ℕ, MeasurableSet {x ∈ piece p.1 p.2 | y < ψ p.1 p.2 x} :=
      fun p ↦ (hpiece_meas p.1 p.2).inter (measurableSet_lt measurable_const
        (measurable_atomPullback hg_anti (ha_nn p.1) (hab_lt p.1) (hb_le p.1)
          (hpiece_meas p.1 p.2) (filt p.1 p.2)))
    rw [hset_eq, measure_iUnion (fun _ _ hne ↦ hdisj_sup hne) hmeas_sup, tsum_prod']
    have hterm_p : ∀ (j : Fin N) (n : ℕ),
        μ {x ∈ piece j n | y < ψ j n x} =
          ENNReal.ofReal (N : ℝ) * volume {t ∈ Ioc (a_j j) (b_j j) | y < g t} *
            μ (piece j n) := fun j n ↦ by
      rw [measure_atomPullback_gt hg_anti (ha_nn j) (hab_lt j) (hb_le j)
        (hpiece_meas j n) (measure_ne_top μ _) (filt j n) hy, hba_eq j, one_div, inv_inv]
    simp_rw [hterm_p, ENNReal.tsum_mul_left, hpiece_tsum_shell, P.measure_shell]
    have hcancel : ∀ j : Fin N,
        ENNReal.ofReal (N : ℝ) * volume {t ∈ Ioc (a_j j) (b_j j) | y < g t} *
          ENNReal.ofReal (1 / (N : ℝ)) = volume {t ∈ Ioc (a_j j) (b_j j) | y < g t} := fun j ↦ by
      rw [mul_comm (ENNReal.ofReal (N : ℝ)), mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        mul_one_div_cancel hN_pos.ne', ENNReal.ofReal_one, mul_one]
    simp_rw [hcancel]
    have hIoc_union : {t ∈ Ioc (0 : ℝ) 1 | y < g t} =
        ⋃ j : Fin N, {t ∈ Ioc (a_j j) (b_j j) | y < g t} := by
      ext t; simp only [mem_ofPred_eq, mem_Ioc, mem_iUnion, a_j, b_j]
      refine ⟨fun ⟨⟨ht0, ht1⟩, hgt⟩ ↦ ?_,
        fun ⟨j, ⟨ht_lo, ht_hi⟩, hgt⟩ ↦ ⟨⟨lt_of_le_of_lt (by positivity) ht_lo,
          ht_hi.trans (hb_le j)⟩, hgt⟩⟩
      have hpos_tN : 0 < t * (N : ℝ) := by positivity
      have hceil_pos : 1 ≤ Nat.ceil (t * (N : ℝ)) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos_tN).ne'
      have hceil_le : Nat.ceil (t * (N : ℝ)) ≤ N := Nat.ceil_le.mpr (by nlinarith)
      refine ⟨⟨Nat.ceil (t * (N : ℝ)) - 1, by omega⟩, ⟨?_, ?_⟩, hgt⟩
      · rw [div_lt_iff₀ hN_pos, Nat.cast_sub hceil_pos, Nat.cast_one]
        linarith [Nat.ceil_lt_add_one hpos_tN.le]
      · rw [le_div_iff₀ hN_pos]
        have hsub1 : ((Nat.ceil (t * (N : ℝ)) - 1 : ℕ) : ℝ) + 1 =
            (Nat.ceil (t * (N : ℝ)) : ℝ) := by rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
        rw [hsub1]; exact Nat.le_ceil (t * (N : ℝ))
    have hIoc_disj : Pairwise (Function.onFun Disjoint fun j : Fin N ↦
        {t ∈ Ioc (a_j j) (b_j j) | y < g t}) := by
      intro j₁ j₂ hne
      wlog hlt : j₁ < j₂ generalizing j₁ j₂
      · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
      refine disjoint_iff_inter_eq_empty.mpr ?_
      ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false, a_j,
        b_j]
      rintro ⟨⟨⟨_, hle1⟩, _⟩, ⟨⟨hgt2, _⟩, _⟩⟩
      rw [le_div_iff₀ hN_pos] at hle1; rw [div_lt_iff₀ hN_pos] at hgt2
      have hj_le : ((j₁.1 : ℝ) + 1) ≤ (j₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    have hIoc_meas : ∀ j : Fin N, MeasurableSet {t ∈ Ioc (a_j j) (b_j j) | y < g t} := by
      intro j
      have heq_s : {t ∈ Ioc (a_j j) (b_j j) | y < g t} =
          Ioc (a_j j) (b_j j) ∩ {t : ℝ | y < iocExtend g t} := by
        ext t; simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioc]
        exact ⟨fun ⟨ht, hgt⟩ ↦ ⟨ht, by rwa [iocExtend_eq ⟨lt_of_le_of_lt (ha_nn j) ht.1,
          ht.2.trans (hb_le j)⟩]⟩,
          fun ⟨ht, hgt⟩ ↦ ⟨ht, by rwa [iocExtend_eq ⟨lt_of_le_of_lt (ha_nn j) ht.1,
            ht.2.trans (hb_le j)⟩] at hgt⟩⟩
      rw [heq_s]
      exact measurableSet_Ioc.inter
        (measurableSet_lt measurable_const (measurable_iocExtend hg_anti))
    rw [hIoc_union, measure_iUnion (fun _ _ hne ↦ hIoc_disj hne) hIoc_meas]
  have hrearr_eq : EqOn (leftDecreasingRearrangement μ ϕ) g (Ioc (0 : ℝ) 1) := by
    intro t ht
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hy0 : 0 < g t + ε := by linarith [hg_nn t ht]
      refine leftDecreasingRearrangement_le_of_measure_lt hy0 ?_
      have habs_eq : {x : X | g t + ε < |ϕ x|} = {x : X | g t + ε < ϕ x} := by
        ext x; simp [abs_of_nonneg (hϕ_nn x)]
      rw [habs_eq, hsuper_eq hy0.le]
      obtain ⟨U, hU_open, htU, hU_sub⟩ :=
        mem_nhdsWithin.mp ((tendsto_order.1 (hg_left t ht)).2 (g t + ε) (by linarith))
      obtain ⟨r, _, hr_ball⟩ := Metric.isOpen_iff.mp hU_open t htU
      set s₀ : ℝ := max (t / 2) (t - r / 2)
      have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (half_pos ht.1) (le_max_left _ _)
      have hs₀_lt_t : s₀ < t := max_lt (half_lt_self ht.1) (by linarith)
      have hgs₀ : g s₀ < g t + ε := hU_sub ⟨hr_ball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : t - r / 2 ≤ s₀ := le_max_right _ _
        constructor <;> linarith), hs₀_lt_t.le⟩
      have hsub_s₀ : {s ∈ Ioc (0 : ℝ) 1 | g t + ε < g s} ⊆ Ioc 0 s₀ := by
        rintro s ⟨hs, hgt_s⟩; refine ⟨hs.1, ?_⟩; by_contra hnot_le; push Not at hnot_le
        have hle_s₀ := hg_anti ⟨hs₀_pos, hs₀_lt_t.le.trans ht.2⟩ hs hnot_le.le; linarith
      exact (measure_mono hsub_s₀).trans_lt
        (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_lt_ofReal_iff ht.1).mpr (by linarith))
    · refine le_csInf (leftDecreasingRearrangement_set_nonempty hϕ_meas ht.1) fun y hy ↦ ?_
      by_contra hlt_g; push Not at hlt_g
      have habs_eq : {x : X | y < |ϕ x|} = {x : X | y < ϕ x} := by
        ext x; simp [abs_of_nonneg (hϕ_nn x)]
      have hy2 := hy.2; rw [habs_eq, hsuper_eq hy.1.le] at hy2
      have hsub_io : Ioc 0 t ⊆ {s ∈ Ioc (0 : ℝ) 1 | y < g s} := fun s hs ↦
        ⟨⟨hs.1, hs.2.trans ht.2⟩,
          lt_of_lt_of_le hlt_g (hg_anti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2)⟩
      have hvol_ge : ENNReal.ofReal t ≤ volume {s ∈ Ioc (0 : ℝ) 1 | y < g s} :=
        (by rw [Real.volume_Ioc, sub_zero] : ENNReal.ofReal t = volume (Ioc 0 t)).trans_le
          (measure_mono hsub_io)
      exact not_lt_of_ge hvol_ge hy2
  have hpiece_setLIntegral : ∀ (H : ℝ → ℝ) (hH_nn : ∀ y : ℝ, 0 ≤ y → 0 ≤ H y)
      (hH_mono : MonotoneOn H (Ici 0)) (j : Fin N) (n : ℕ),
      ∫⁻ x in piece j n, ENNReal.ofReal (H (ϕ x)) ∂μ =
        μ (piece j n) * ENNReal.ofReal (N : ℝ) *
          ∫⁻ t in Ioc (a_j j) (b_j j), ENNReal.ofReal (H (g t)) := by
    intro H hH_nn hH_mono j n
    let Hg : ℝ → ℝ := fun t ↦ H (g t)
    have hHg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ Hg t := fun t ht ↦ hH_nn _ (hg_nn t ht)
    have hHg_anti : AntitoneOn Hg (Ioc (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ hle ↦
      hH_mono (hg_nn t₂ ht₂) (hg_nn t₁ ht₁) (hg_anti ht₁ ht₂ hle)
    have hnull_U0 : μ {x ∈ piece j n | dyadicUniformRV (filt j n) x ≤ 0} = 0 := by
      simpa using measure_dyadicUniformRV_le (measure_ne_top μ _) (filt j n) le_rfl (by norm_num)
    have hae_eq : ∀ᵐ x ∂μ.restrict (piece j n),
        ENNReal.ofReal (H (ϕ x)) =
          ENNReal.ofReal (atomPullback Hg (a_j j) (b_j j) (filt j n) x) := by
      have hnot_U0 : ∀ᵐ x ∂μ.restrict (piece j n),
          x ∈ piece j n ∧ 0 < dyadicUniformRV (filt j n) x := by
        rw [ae_restrict_iff' (hpiece_meas j n)]
        have hcomp :
            {x : X | ¬ (x ∈ piece j n → x ∈ piece j n ∧ 0 < dyadicUniformRV (filt j n) x)} ⊆
            {x ∈ piece j n | dyadicUniformRV (filt j n) x ≤ 0} := fun x hx ↦ by
          simp only [mem_ofPred_eq, not_forall, not_and, not_lt] at hx ⊢
          exact ⟨hx.1, hx.2 hx.1⟩
        exact measure_mono_null hcomp hnull_U0
      refine hnot_U0.mono fun x ⟨hxP, hxU⟩ ↦ ?_
      congr 1; rw [hϕ_eq_at j n hxP]; dsimp only [ψ, Hg]
      rw [atomPullback_def, atomPullback_def, ite_eq_left ⟨hxP, hxU⟩, ite_eq_left ⟨hxP, hxU⟩]
    rw [lintegral_congr_ae hae_eq,
      lintegral_atomPullback hHg_nn hHg_anti (ha_nn j) (hab_lt j) (hb_le j)
        (hpiece_meas j n) (measure_ne_top μ _) (filt j n),
      hba_eq j, one_div, inv_inv, mul_comm (ENNReal.ofReal (N : ℝ)) (μ (piece j n))]
  have hmax_lb : ∀ m : Fin N, ∀ x ∈ P.shell m.1,
      (ENNReal.ofReal (((m.1 : ℝ) + 1) / (N : ℝ)))⁻¹ *
        ∫⁻ u in Ioc (0 : ℝ) (((m.1 : ℝ) + 1) / (N : ℝ)), ENNReal.ofReal (g u) ≤
      dyadicTreeMaximal T ϕ x := by
    intro m x hxS
    have hxC : x ∈ P.cumSet (m.1 + 1) := (P.shell_eq m.1 ▸ hxS).1
    rw [P.cumSet_eq_sUnion (by omega) (by omega)] at hxC
    obtain ⟨I, hImem, hxI⟩ := mem_sUnion.mp hxC
    have hI_sets : I ∈ T.sets := P.family_subset (by omega) (by omega) hImem
    have hI_meas : MeasurableSet I := T.measurableSet' I hI_sets
    have hI_pos : 0 < μ I := T.pos_measure I hI_sets
    have hI_fin : μ I ≠ ⊤ := measure_ne_top μ I
    have havg_le : (μ I)⁻¹ * ∫⁻ u in I, ENNReal.ofReal (ϕ u) ∂μ ≤ dyadicTreeMaximal T ϕ x := by
      have h1 := avg_le_dyadicTreeMaximal (ϕ := ϕ) hI_sets hxI
      rwa [setLIntegral_congr_fun hI_meas fun u _ ↦ Real.eNorm_of_nonneg (hϕ_nn u)] at h1
    let S_le : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ 0 ≤ j.1 ∧ j.1 < m.1 + 1)
    have hI_decomp : I = ⋃ j ∈ S_le, (I ∩ P.shell j.1) := by
      ext u; simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion,
        mem_inter_iff]
      refine ⟨fun huI ↦ ?_, fun ⟨_, _, huI, _⟩ ↦ huI⟩
      obtain ⟨j, huj⟩ := mem_iUnion.mp (P.iUnion_shell.symm ▸ mem_univ u)
      refine ⟨j, ⟨Nat.zero_le _, ?_⟩, huI, huj⟩
      by_contra hge; push Not at hge
      have huC : u ∈ P.cumSet (m.1 + 1) := by
        rw [P.cumSet_eq_sUnion (by omega) (by omega)]; exact mem_sUnion.mpr ⟨I, hImem, huI⟩
      exact (P.shell_eq j.1 ▸ huj).2 (P.cumSet_mono hge huC)
    have hI_disj_S : (S_le : Set (Fin N)).PairwiseDisjoint (fun j : Fin N ↦ I ∩ P.shell j.1) :=
      fun _ _ _ _ hne ↦ (P.shell_disjoint hne).mono inter_subset_right inter_subset_right
    have hI_lint_sum :
        ∫⁻ u in I, ENNReal.ofReal (ϕ u) ∂μ =
          ∑ j ∈ S_le, ∫⁻ u in I ∩ P.shell j.1, ENNReal.ofReal (ϕ u) ∂μ := by
      have h1 := lintegral_biUnion_finset (μ := μ) hI_disj_S
        (fun j _ ↦ hI_meas.inter (P.measurable_shell j.1)) (fun u ↦ ENNReal.ofReal (ϕ u))
      rwa [← hI_decomp] at h1
    have hshell_term : ∀ j ∈ S_le,
        ∫⁻ u in I ∩ P.shell j.1, ENNReal.ofReal (ϕ u) ∂μ =
          (ENNReal.ofReal (1 / ((m.1 + 1 : ℕ) : ℝ)) * μ I * ENNReal.ofReal (N : ℝ)) *
            ∫⁻ t in Ioc (a_j j) (b_j j), ENNReal.ofReal (g t) := by
      intro j hj
      have hj_le : j.1 < m.1 + 1 := (Finset.mem_filter.mp hj).2.2
      let Idx : Set ℕ := {n : ℕ | seqI j n ⊆ I ∧ ∀ r < n, seqI j r ≠ seqI j n}
      have hIdx_sub : (⋃ n : Idx, piece j n.1) ⊆ I ∩ P.shell j.1 := fun u hu ↦ by
        obtain ⟨n, hun⟩ := mem_iUnion.mp hu
        exact ⟨n.2.1 (hpiece_sub j n.1 hun).1, (hpiece_sub j n.1 hun).2⟩
      have hIdx_meas : ∀ n : Idx, MeasurableSet (piece j n.1) := fun n ↦ hpiece_meas j n.1
      have hIdx_disj : Pairwise (Function.onFun Disjoint fun n : Idx ↦ piece j n.1) :=
        fun n₁ n₂ hne ↦ hpiece_disj
          (show (⟨j, n₁.1⟩ : Fin N × ℕ) ≠ ⟨j, n₂.1⟩ from
            fun h ↦ hne (Subtype.ext (Prod.mk.inj h).2))
      let ℱ_Ij : Set (Set X) := {J ∈ P.family (j.1 + 1) | J ⊆ I}
      let toFam : Idx → ℱ_Ij := fun n ↦ ⟨seqI j n.1, hseqI_mem j n.1, n.2.1⟩
      have htoFam_bij : Function.Bijective toFam := by
        refine ⟨fun n₁ n₂ heq ↦ ?_, fun J ↦ ?_⟩
        · have hset_eq : seqI j n₁.1 = seqI j n₂.1 := congrArg Subtype.val heq
          by_contra hne
          rcases lt_trichotomy n₁.1 n₂.1 with hlt | heq' | hgt
          · exact n₂.2.2 n₁.1 hlt hset_eq
          · exact hne (Subtype.ext heq')
          · exact n₁.2.2 n₂.1 hgt hset_eq.symm
        · classical
          have hex : ∃ r : ℕ, seqI j r = J.1 := by
            have hJmem := J.2.1; rw [hseqI_range j] at hJmem; exact mem_range.mp hJmem
          refine ⟨⟨Nat.find hex, ?_, fun r hr hreq ↦
            Nat.find_min hex hr (hreq.trans (Nat.find_spec hex))⟩, Subtype.ext (Nat.find_spec hex)⟩
          rw [Nat.find_spec hex]; exact J.2.2
      have hℱIj_sub : ℱ_Ij ⊆ T.sets := fun J hJ ↦ P.family_subset (by omega) (by omega) hJ.1
      have hℱIj_cnt : ℱ_Ij.Countable :=
        (P.family_countable (by omega) (by omega)).mono (sep_subset _ _)
      have hℱIj_disj : ℱ_Ij.Pairwise (AEDisjoint μ) :=
        (P.family_aeDisjoint (by omega) (by omega)).mono (sep_subset _ _)
      have hpiece_j : ∀ J ∈ P.family (j.1 + 1), J ⊆ I ∨ AEDisjoint μ I J :=
        fun J hJ ↦ P.sub_or_aeDisjoint_of_le (by omega) (by omega) (by omega) J hJ I hImem
      have hnull_rem : μ (⋃ J ∈ {J ∈ P.family (j.1 + 1) | ¬ J ⊆ I}, (I ∩ J)) = 0 := by
        rw [measure_biUnion_null_iff ((P.family_countable (by omega) (by omega)).mono
          (sep_subset _ _))]
        intro J hJ; rcases hpiece_j J hJ.1 with hJI | hdisj
        · exact (hJ.2 hJI).elim
        · exact hdisj
      have hsub_sh : I ∩ P.shell j.1 ⊆
          ((⋃₀ ℱ_Ij) ∩ P.shell j.1) ∪ ⋃ J ∈ {J ∈ P.family (j.1 + 1) | ¬ J ⊆ I}, (I ∩ J) := by
        rintro u ⟨huI, huS⟩
        have huC : u ∈ P.cumSet (j.1 + 1) := (P.shell_eq j.1 ▸ huS).1
        rw [P.cumSet_eq_sUnion (by omega) (by omega)] at huC
        obtain ⟨J, hJm, huJ⟩ := mem_sUnion.mp huC
        by_cases hJI : J ⊆ I
        · exact Or.inl ⟨⟨J, ⟨hJm, hJI⟩, huJ⟩, huS⟩
        · exact Or.inr (mem_iUnion.mpr ⟨J, mem_iUnion.mpr ⟨⟨hJm, hJI⟩, ⟨huI, huJ⟩⟩⟩)
      have hvol_sh : μ ((⋃₀ ℱ_Ij) ∩ P.shell j.1) = μ (I ∩ P.shell j.1) :=
        le_antisymm (measure_mono (inter_subset_inter (sUnion_subset fun _ hJ ↦ hJ.2) Subset.rfl))
          ((measure_mono hsub_sh).trans ((measure_union_le _ _).trans_eq (by rw [hnull_rem,
            add_zero])))
      have hsUnion_sh : ((⋃₀ ℱ_Ij) ∩ P.shell j.1) = ⋃ J : ℱ_Ij, (J.1 ∩ P.shell j.1) := by
        ext u; simp only [mem_inter_iff, mem_sUnion, mem_iUnion]
        exact ⟨fun ⟨⟨J, hJF, huJ⟩, huS⟩ ↦ ⟨⟨J, hJF⟩, huJ, huS⟩,
          fun ⟨J, huJ, huS⟩ ↦ ⟨⟨J.1, J.2, huJ⟩, huS⟩⟩
      have hdisj_sh :
          Pairwise (Function.onFun (AEDisjoint μ) fun J : ℱ_Ij ↦ J.1 ∩ P.shell j.1) :=
        fun J₁ J₂ hne ↦ nonpos_iff_eq_zero.mp
          ((measure_mono (inter_subset_inter inter_subset_left inter_subset_left)).trans
            (hℱIj_disj J₁.2 J₂.2 (fun h ↦ hne (Subtype.ext h))).le)
      have : Countable ℱ_Ij := hℱIj_cnt.to_subtype
      have hsum_J : ∑' J : ℱ_Ij, μ (J.1 ∩ P.shell j.1) = μ (I ∩ P.shell j.1) := by
        rw [← hvol_sh, hsUnion_sh, measure_iUnion₀ hdisj_sh fun J ↦
          ((T.measurableSet' J.1 (hℱIj_sub J.2)).inter (P.measurable_shell j.1)).nullMeasurableSet]
      have hIdx_vol_sum : ∑' n : Idx, μ (piece j n.1) = μ (I ∩ P.shell j.1) := by
        have heq1 : (∑' n : Idx, μ (piece j n.1)) = ∑' n : Idx, μ (seqI j n.1 ∩ P.shell j.1) :=
          tsum_congr fun n ↦ hpiece_vol_of_first j n.1 n.2.2
        have heq2 : (∑' n : Idx, μ (seqI j n.1 ∩ P.shell j.1)) =
            ∑' n : Idx, μ ((Equiv.ofBijective toFam htoFam_bij n).1 ∩ P.shell j.1) :=
          tsum_congr fun n ↦ by simp [toFam]
        rw [heq1, heq2, (Equiv.ofBijective toFam htoFam_bij).tsum_eq
          (fun J : ℱ_Ij ↦ μ (J.1 ∩ P.shell j.1)), hsum_J]
      have hIdx_ae : (⋃ n : Idx, piece j n.1) =ᵐ[μ] I ∩ P.shell j.1 := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (sdiff_eq_empty.mpr hIdx_sub ▸ Subset.rfl) measure_empty, ?_⟩
        rw [measure_sdiff hIdx_sub
          (MeasurableSet.iUnion hIdx_meas).nullMeasurableSet (measure_ne_top μ _),
          measure_iUnion (fun _ _ hne ↦ hIdx_disj hne) hIdx_meas, hIdx_vol_sum, tsub_self]
      rw [← setLIntegral_congr hIdx_ae, lintegral_iUnion hIdx_meas hIdx_disj _]
      have hterm_lint : ∀ n : Idx,
          ∫⁻ u in piece j n.1, ENNReal.ofReal (ϕ u) ∂μ =
            μ (piece j n.1) * (ENNReal.ofReal (N : ℝ) *
              ∫⁻ t in Ioc (a_j j) (b_j j), ENNReal.ofReal (g t)) := fun n ↦ by
        simpa only [id_eq, mul_assoc] using
          hpiece_setLIntegral id (fun _ hy ↦ hy) (fun _ _ _ _ hle ↦ hle) j n.1
      simp_rw [hterm_lint, ENNReal.tsum_mul_right, hIdx_vol_sum,
        P.measure_inter_shell (by omega) (by omega) I hImem j.1 hj_le, mul_assoc]
    have hsum_range :
        ∑ j ∈ S_le, ∫⁻ t in Ioc (a_j j) (b_j j), ENNReal.ofReal (g t) =
          ∫⁻ t in Ioc (0 : ℝ) (((m.1 : ℝ) + 1) / (N : ℝ)), ENNReal.ofReal (g t) := by
      have h1 : ∀ j : Fin N,
          ∫⁻ t in Ioc (a_j j) (b_j j), ENNReal.ofReal (g t) =
            ∫⁻ t in Ioc ((j.1 : ℝ) / (N : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
              ENNReal.ofReal (g t) := fun j ↦ by
        dsimp only [a_j, b_j]; congr 3; push_cast; ring
      simp_rw [h1]
      rw [sum_filter_Fin_eq_Ico (show m.1 + 1 ≤ N from m.2)
          (fun r ↦ ∫⁻ t in Ioc ((r : ℝ) / (N : ℝ)) (((r + 1 : ℕ) : ℝ) / (N : ℝ)),
            ENNReal.ofReal (g t)),
        lintegral_Ioc_cells (by omega) (Nat.zero_le _)]
      congr 2; simp [Nat.cast_add, Nat.cast_one, zero_div]
    have hcoeff :
        (μ I)⁻¹ * (ENNReal.ofReal (1 / ((m.1 + 1 : ℕ) : ℝ)) * μ I * ENNReal.ofReal (N : ℝ)) =
          (ENNReal.ofReal (((m.1 : ℝ) + 1) / (N : ℝ)))⁻¹ := by
      calc (μ I)⁻¹ * (ENNReal.ofReal (1 / ((m.1 + 1 : ℕ) : ℝ)) * μ I * ENNReal.ofReal (N : ℝ))
          = ((μ I)⁻¹ * μ I) *
              (ENNReal.ofReal (1 / ((m.1 + 1 : ℕ) : ℝ)) * ENNReal.ofReal (N : ℝ)) := by ring
        _ = 1 * ENNReal.ofReal ((1 / ((m.1 + 1 : ℕ) : ℝ)) * (N : ℝ)) := by
            rw [ENNReal.inv_mul_cancel hI_pos.ne' hI_fin, ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal ((((m.1 : ℝ) + 1) / (N : ℝ))⁻¹) := by
            rw [one_mul]; congr 1; rw [inv_div]; push_cast; ring
        _ = (ENNReal.ofReal (((m.1 : ℝ) + 1) / (N : ℝ)))⁻¹ :=
            ENNReal.ofReal_inv_of_pos (by positivity)
    refine havg_le.trans' ?_
    rw [hI_lint_sum, Finset.sum_congr rfl hshell_term, ← Finset.mul_sum, hsum_range,
      ← mul_assoc, hcoeff]
  have hG₂_shell : ∀ (G₂ : ℝ → ℝ) (hG₂_nn : ∀ y : ℝ, 0 ≤ y → 0 ≤ G₂ y)
      (hG₂_mono : MonotoneOn G₂ (Ici 0)) (j : Fin N),
      ∫⁻ x in P.shell j.1, ENNReal.ofReal (G₂ (ϕ x)) ∂μ =
        ∫⁻ t in Ioc ((j.1 : ℝ) / (N : ℝ)) (((j.1 : ℝ) + 1) / (N : ℝ)),
          ENNReal.ofReal (G₂ (g t)) := by
    intro G₂ hG₂_nn hG₂_mono j
    have hdisj_j : Pairwise (Function.onFun Disjoint (piece j)) := fun m n hmn ↦
      hpiece_disj (show (⟨j, m⟩ : Fin N × ℕ) ≠ ⟨j, n⟩ by simp [hmn])
    rw [← hunion_piece_shell j, lintegral_iUnion (hpiece_meas j) hdisj_j _]
    simp_rw [hpiece_setLIntegral G₂ hG₂_nn hG₂_mono j, mul_assoc, ENNReal.tsum_mul_right]
    rw [hpiece_tsum_shell j, P.measure_shell j, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hN_pos.ne',
      ENNReal.ofReal_one, one_mul]
  exact ⟨ϕ, hϕ_meas, hϕ_nn, hrearr_eq, hmax_lb, hG₂_shell⟩

/-- The Nikolidakis–Melas symmetrization principle (`Theorem \ref{T3}`, Theorem 2.4, Section 2,
lines 274–281 of `arXiv:2104.03585v2`): for every measurable tree $\mathcal{T}$ on an atomless
probability space $(X, \mathcal{A}, \mu)$, every nonnegative antitone left-continuous function
$g : (0, 1] \to [0, \infty)$, any two monotone nonnegative functions
$G_1, G_2 : [0, \infty) \to [0, \infty)$, and every $k \in (0, 1]$,
$$\sup\left\{\int_K (G_1 \circ \mathcal{M}_{\mathcal{T}}\phi)(G_2 \circ \phi)\,d\mu :
  \phi^* = g,\ \mu(K) = k\right\}
  = \int_0^k G_1\!\left(\frac{1}{t}\int_0^t g(u)\,du\right) G_2(g(t))\,dt$$
unconditionally in $\mathbb{R}_{\ge 0}\infty$. -/
theorem symmetrization_principle
    (T : MeasurableTree μ) {g : ℝ → ℝ}
    (hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1))
    (hg_left : ∀ t ∈ Ioc (0 : ℝ) 1, ContinuousWithinAt g (Iic t) t)
    {G₁ G₂ : ℝ → ℝ}
    (hG₁_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ G₁ x) (hG₁_mono : MonotoneOn G₁ (Ici 0))
    (hG₂_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ G₂ x) (hG₂_mono : MonotoneOn G₂ (Ici 0))
    {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) :
    ⨆ (ϕ : X → ℝ) (_ : Measurable ϕ) (_ : ∀ x, 0 ≤ ϕ x)
        (_ : EqOn (leftDecreasingRearrangement μ ϕ) g (Ioc (0 : ℝ) 1))
        (K : Set X) (_ : MeasurableSet K) (_ : μ K = ENNReal.ofReal k),
      ∫⁻ x in K, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
        ENNReal.ofReal (G₂ (ϕ x)) ∂μ =
    ∫⁻ t in Ioc (0 : ℝ) k,
      monotoneENNReal G₁ ((ENNReal.ofReal t)⁻¹ *
        ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u)) *
      ENNReal.ofReal (G₂ (g t)) := by
  let lhs : ℝ≥0∞ :=
    ⨆ (ϕ : X → ℝ) (_ : Measurable ϕ) (_ : ∀ x, 0 ≤ ϕ x)
        (_ : EqOn (leftDecreasingRearrangement μ ϕ) g (Ioc (0 : ℝ) 1))
        (K : Set X) (_ : MeasurableSet K) (_ : μ K = ENNReal.ofReal k),
      ∫⁻ x in K, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
        ENNReal.ofReal (G₂ (ϕ x)) ∂μ
  let rhs : ℝ≥0∞ :=
    ∫⁻ t in Ioc (0 : ℝ) k,
      monotoneENNReal G₁ ((ENNReal.ofReal t)⁻¹ *
        ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u)) *
      ENNReal.ofReal (G₂ (g t))
  change lhs = rhs
  have hub : lhs ≤ rhs := by
    refine iSup_le fun ϕ ↦ iSup_le fun hϕ_meas ↦ iSup_le fun hϕ_nn ↦
      iSup_le fun hϕ_rearr ↦ iSup_le fun K ↦ iSup_le fun hK_meas ↦ iSup_le fun hK_vol ↦ ?_
    exact symmetrization_principle_le T hg_nn hg_anti hG₁_nn hG₁_mono hG₂_nn hG₂_mono
      hk0 hk1 hϕ_meas hϕ_nn hϕ_rearr hK_meas hK_vol
  refine le_antisymm hub ?_
  have hg_ext_meas : Measurable (iocExtend g) := measurable_iocExtend hg_anti
  have hG₂_ext_meas : Measurable (iciExtend G₂) := measurable_iciExtend hG₂_mono
  have hG₂g_meas : Measurable (fun t ↦ ENNReal.ofReal (iciExtend G₂ (iocExtend g t))) :=
    ENNReal.measurable_ofReal.comp (hG₂_ext_meas.comp hg_ext_meas)
  have hG₂g_eq : ∀ t ∈ Ioc (0 : ℝ) 1,
      ENNReal.ofReal (iciExtend G₂ (iocExtend g t)) = ENNReal.ofReal (G₂ (g t)) := fun t ht ↦ by
    rw [iocExtend_eq ht, iciExtend_eq (hg_nn t ht)]
  have hG₂g_aem :
      AEMeasurable (fun t ↦ ENNReal.ofReal (G₂ (g t))) (volume.restrict (Ioc (0 : ℝ) k)) :=
    hG₂g_meas.aemeasurable.congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hG₂g_eq t ⟨ht.1, ht.2.trans hk1⟩)
  have hG₂ϕ_meas_fn : ∀ {ϕ : X → ℝ}, Measurable ϕ → (∀ x, 0 ≤ ϕ x) →
      Measurable (fun x ↦ ENNReal.ofReal (G₂ (ϕ x))) := by
    intro ϕ hϕm hϕnn
    have heq : (fun x ↦ ENNReal.ofReal (G₂ (ϕ x))) =
        fun x ↦ ENNReal.ofReal (iciExtend G₂ (ϕ x)) := by
      ext x; rw [iciExtend_eq (hϕnn x)]
    rw [heq]; exact ENNReal.measurable_ofReal.comp (hG₂_ext_meas.comp hϕm)
  by_cases hg_int : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u) = ⊤
  · have hrhs_eq : rhs =
        monotoneENNReal G₁ ⊤ * ∫⁻ t in Ioc (0 : ℝ) k, ENNReal.ofReal (G₂ (g t)) := by
      dsimp only [rhs]
      rw [← lintegral_const_mul'' _ hG₂g_aem]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [lintegral_Ioc_eq_top_of_Ioc_one hg_anti hg_int ⟨ht.1, ht.2.trans hk1⟩,
        ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
    have happrox_lb : ∀ n : ℕ,
        monotoneENNReal G₁ ⊤ *
            ∫⁻ t in Ioc (0 : ℝ) (k - 1 / ((n + 2 : ℕ) : ℝ)), ENNReal.ofReal (G₂ (g t)) ≤
          lhs := by
      intro n
      let N := n + 2
      have hN : 2 ≤ N := by dsimp [N]; omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      obtain ⟨P⟩ := exists_treeShellPartition T (show 1 ≤ N by dsimp [N]; omega)
      obtain ⟨ϕ, hϕ_meas, hϕ_nn, hϕ_rearr, hmax_lb, hG₂_shell⟩ :=
        exists_dyadicRealization_at_scale T hN P hg_nn hg_anti hg_left
      have hmax_top : ∀ x : X, dyadicTreeMaximal T ϕ x = ⊤ := by
        intro x
        obtain ⟨j, hj⟩ := mem_iUnion.mp (P.iUnion_shell.symm ▸ mem_univ x)
        have hmem : ((j.1 : ℝ) + 1) / (N : ℝ) ∈ Ioc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast j.2)⟩
        have hlb := hmax_lb j x hj
        rw [lintegral_Ioc_eq_top_of_Ioc_one hg_anti hg_int hmem,
          ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at hlb
        exact top_le_iff.mp hlb
      let m := Nat.floor (k * (N : ℝ))
      have hm_le_N : m ≤ N := Nat.floor_le_of_le (by nlinarith)
      let c_m : ℝ := (m : ℝ) / (N : ℝ)
      have hc_le_k : c_m ≤ k := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
      have hk_sub_le_cm : k - 1 / (N : ℝ) ≤ c_m := by
        have h1 : k ≤ ((m : ℝ) + 1) / (N : ℝ) :=
          (le_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one (k * (N : ℝ))).le
        linarith [show ((m : ℝ) + 1) / (N : ℝ) = c_m + 1 / (N : ℝ) by dsimp [c_m]; ring]
      obtain ⟨K, hK_meas, hK_vol, hB_sub_K⟩ := exists_subset_union_shells T
        (show 1 ≤ N by omega) P (Nat.zero_le m) hm_le_N hk1 (by simpa [c_m] using hc_le_k)
      let S_lt : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ 0 ≤ j.1 ∧ j.1 < m)
      have hB_eq :
          ∫⁻ x in ⋃ j ∈ S_lt, P.shell j.1, ENNReal.ofReal (G₂ (ϕ x)) ∂μ =
            ∫⁻ t in Ioc (0 : ℝ) c_m, ENNReal.ofReal (G₂ (g t)) := by
        rw [lintegral_biUnion_finset (fun _ _ _ _ hne ↦ P.shell_disjoint hne)
          (fun j _ ↦ P.measurable_shell j.1)]
        simp_rw [hG₂_shell G₂ hG₂_nn hG₂_mono]
        have h1 : ∀ j : Fin N,
            ∫⁻ t in Ioc ((j.1 : ℝ) / (N : ℝ)) (((j.1 : ℝ) + 1) / (N : ℝ)),
                ENNReal.ofReal (G₂ (g t)) =
              ∫⁻ t in Ioc ((j.1 : ℝ) / (N : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
                ENNReal.ofReal (G₂ (g t)) := fun j ↦ by congr 3; push_cast; ring
        simp_rw [h1]
        rw [sum_filter_Fin_eq_Ico hm_le_N
            (fun r ↦ ∫⁻ t in Ioc ((r : ℝ) / (N : ℝ)) (((r + 1 : ℕ) : ℝ) / (N : ℝ)),
              ENNReal.ofReal (G₂ (g t))),
          lintegral_Ioc_cells (by omega) (Nat.zero_le m)]
        simp [c_m]
      have hle_K :
          monotoneENNReal G₁ ⊤ * ∫⁻ t in Ioc (0 : ℝ) (k - 1 / (N : ℝ)), ENNReal.ofReal (G₂ (g t)) ≤
            ∫⁻ x in K, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
              ENNReal.ofReal (G₂ (ϕ x)) ∂μ := by
        calc monotoneENNReal G₁ ⊤ *
              ∫⁻ t in Ioc (0 : ℝ) (k - 1 / (N : ℝ)), ENNReal.ofReal (G₂ (g t))
            ≤ monotoneENNReal G₁ ⊤ * ∫⁻ t in Ioc (0 : ℝ) c_m, ENNReal.ofReal (G₂ (g t)) :=
              mul_le_mul_of_nonneg_left (lintegral_mono_set (Ioc_subset_Ioc_right hk_sub_le_cm))
                zero_le
          _ = monotoneENNReal G₁ ⊤ *
                ∫⁻ x in ⋃ j ∈ S_lt, P.shell j.1, ENNReal.ofReal (G₂ (ϕ x)) ∂μ := by rw [hB_eq]
          _ ≤ monotoneENNReal G₁ ⊤ * ∫⁻ x in K, ENNReal.ofReal (G₂ (ϕ x)) ∂μ :=
              mul_le_mul_of_nonneg_left (lintegral_mono_set hB_sub_K) zero_le
          _ = ∫⁻ x in K, monotoneENNReal G₁ ⊤ * ENNReal.ofReal (G₂ (ϕ x)) ∂μ :=
              (lintegral_const_mul _ (hG₂ϕ_meas_fn hϕ_meas hϕ_nn)).symm
          _ = ∫⁻ x in K, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
                ENNReal.ofReal (G₂ (ϕ x)) ∂μ :=
              setLIntegral_congr_fun hK_meas fun x _ ↦ by rw [hmax_top x]
      exact hle_K.trans (le_iSup₂_of_le ϕ hϕ_meas
        (le_iSup₂_of_le hϕ_nn hϕ_rearr (le_iSup₂_of_le K hK_meas (le_iSup_of_le hK_vol le_rfl))))
    let A_seq : ℕ → Set ℝ := fun n ↦ Ioc (0 : ℝ) (k - 1 / ((n + 2 : ℕ) : ℝ))
    have hA_mono : Monotone A_seq := fun m n hmn ↦ Ioc_subset_Ioc_right (by
      have hdiv : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
      linarith)
    have hA_union : (⋃ n : ℕ, A_seq n) = Ioo (0 : ℝ) k := by
      ext t; simp only [A_seq, mem_iUnion, mem_Ioc, mem_Ioo]
      refine ⟨fun ⟨n, ht0, htle⟩ ↦ ⟨ht0, by
        have hpos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
        linarith⟩, fun ⟨ht0, htk⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr htk)
      have hle : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      exact ⟨n, ht0, by linarith⟩
    have hlim_rhs : ∫⁻ t in Ioc (0 : ℝ) k, ENNReal.ofReal (G₂ (g t)) =
        ⨆ n : ℕ, ∫⁻ t in A_seq n, ENNReal.ofReal (G₂ (g t)) := by
      have hcongr_k : ∫⁻ t in Ioc (0 : ℝ) k, ENNReal.ofReal (G₂ (g t)) =
          ∫⁻ t in Ioo (0 : ℝ) k, ENNReal.ofReal (iciExtend G₂ (iocExtend g t)) := by
        rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
        exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
          (hG₂g_eq t ⟨ht.1, ht.2.le.trans hk1⟩).symm
      rw [hcongr_k, lintegral_biUnion_monotone (fun _ ↦ measurableSet_Ioc) hA_mono
        hA_union measurableSet_Ioo hG₂g_meas]
      refine iSup_congr fun n ↦ setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hpos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      exact hG₂g_eq t ⟨ht.1, (ht.2.trans (by linarith)).trans hk1⟩
    rw [hrhs_eq, hlim_rhs, ENNReal.mul_iSup]
    exact iSup_le happrox_lb
  · have hg_int_lt : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u) < ⊤ :=
      lt_top_iff_ne_top.mpr hg_int
    have hg_intOn : IntegrableOn g (Ioc (0 : ℝ) 1) := by
      have hg_aem : AEStronglyMeasurable g (volume.restrict (Ioc (0 : ℝ) 1)) :=
        hg_ext_meas.aemeasurable.aestronglyMeasurable.congr
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ iocExtend_eq ht)
      have hg_fin : ∫⁻ u in Ioc (0 : ℝ) 1, ‖g u‖ₑ < ⊤ := by
        rwa [setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ Real.eNorm_of_nonneg (hg_nn u hu)]
      exact ⟨hg_aem, hg_fin⟩
    let H₁ : ℝ → ℝ := fun t ↦ t⁻¹ * ∫ u in (0 : ℝ)..t, g u
    let target : ℝ → ℝ := fun t ↦ G₁ (H₁ t) * G₂ (g t)
    have hH₁_anti : AntitoneOn H₁ (Ioc (0 : ℝ) 1) := by
      have hbase := antitoneOn_runningAvg_indicator_Ioc hg_nn hg_anti hg_intOn
      intro s hs t ht hst
      have hrew : ∀ r ∈ Ioc (0 : ℝ) 1,
          H₁ r = r⁻¹ * ∫ u in (0 : ℝ)..r, (Ioc 0 1).indicator g u := fun r hr ↦ by
        dsimp only [H₁]; congr 1
        rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
          (indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu.1, hu.2.trans hr.2⟩) g).symm
      rw [hrew s hs, hrew t ht]; exact hbase hs.1 ht.1 hst
    have hH₁_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ H₁ t := fun t ht ↦ mul_nonneg (inv_nonneg.mpr ht.1.le)
      (by rw [intervalIntegral.integral_of_le ht.1.le]
          exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hg_nn u ⟨hu.1, hu.2.trans ht.2⟩)
    have htarget_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ target t := fun t ht ↦
      mul_nonneg (hG₁_nn _ (hH₁_nn t ht)) (hG₂_nn _ (hg_nn t ht))
    have hrhs_eq : rhs = ∫⁻ t in Ioc (0 : ℝ) k, ENNReal.ofReal (target t) := by
      dsimp only [rhs, target]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hk1⟩
      rw [monotoneENNReal_runningAvg_ofReal_eq hg_nn hg_intOn hG₁_mono ht1,
        ENNReal.ofReal_mul (hG₁_nn _ (hH₁_nn t ht1))]
    have hdelta_lb : ∀ {δ : ℝ}, 0 < δ → δ < k →
        ∫⁻ t in Ioc δ k, ENNReal.ofReal (target t) ≤ lhs := by
      intro δ hδ0 hδk
      have hδ_mem : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ0, hδk.le.trans hk1⟩
      let Cδ : ℝ := G₁ (H₁ δ) * G₂ (g δ)
      have hCδ_nn : 0 ≤ Cδ := mul_nonneg (hG₁_nn _ (hH₁_nn δ hδ_mem)) (hG₂_nn _ (hg_nn δ hδ_mem))
      have hg_le_δ : ∀ t ∈ Icc δ 1, g t ≤ g δ := fun t ht ↦
        hg_anti hδ_mem ⟨hδ0.trans_le ht.1, ht.2⟩ ht.1
      have hH₁_le_δ : ∀ t ∈ Icc δ 1, H₁ t ≤ H₁ δ := fun t ht ↦
        hH₁_anti hδ_mem ⟨hδ0.trans_le ht.1, ht.2⟩ ht.1
      let F₁ : ℝ → ℝ := fun t ↦
        if ht : δ ≤ t ∧ t ≤ 1 then G₁ (H₁ t) else if t < δ then G₁ (H₁ δ) else 0
      have hF₁_anti : Antitone F₁ := by
        intro t₁ t₂ hle
        dsimp only [F₁]
        by_cases h1 : δ ≤ t₁ ∧ t₁ ≤ 1
        · rw [dite_eq_left h1]
          have ht₁ : t₁ ∈ Ioc (0 : ℝ) 1 := ⟨hδ0.trans_le h1.1, h1.2⟩
          by_cases h2 : δ ≤ t₂ ∧ t₂ ≤ 1
          · rw [dite_eq_left h2]
            have ht₂ : t₂ ∈ Ioc (0 : ℝ) 1 := ⟨hδ0.trans_le h2.1, h2.2⟩
            exact hG₁_mono (hH₁_nn t₂ ht₂) (hH₁_nn t₁ ht₁) (hH₁_anti ht₁ ht₂ hle)
          · rw [dite_eq_right h2, ite_eq_right (fun h ↦ by linarith [h1.1])]
            exact hG₁_nn _ (hH₁_nn t₁ ht₁)
        · rw [dite_eq_right h1]
          by_cases h1_lt : t₁ < δ
          · rw [ite_eq_left h1_lt]
            by_cases h2 : δ ≤ t₂ ∧ t₂ ≤ 1
            · rw [dite_eq_left h2]
              exact hG₁_mono (hH₁_nn t₂ ⟨hδ0.trans_le h2.1, h2.2⟩) (hH₁_nn δ hδ_mem)
                (hH₁_le_δ t₂ h2)
            · rw [dite_eq_right h2]
              by_cases h2_lt : t₂ < δ
              · rw [ite_eq_left h2_lt]
              · rw [ite_eq_right h2_lt]; exact hG₁_nn _ (hH₁_nn δ hδ_mem)
          · rw [ite_eq_right h1_lt]
            have ht₁_gt1 : 1 < t₁ := by by_contra hle1; exact h1 ⟨not_lt.mp h1_lt, not_lt.mp hle1⟩
            have h2 : ¬ (δ ≤ t₂ ∧ t₂ ≤ 1) := fun h2' ↦ by linarith [h2'.2]
            rw [dite_eq_right h2, ite_eq_right (fun h ↦ by linarith)]
      have hF₁_eq : ∀ t ∈ Icc δ 1, F₁ t = G₁ (H₁ t) := fun t ht ↦ dite_eq_left ht
      let stepF : ℕ → ℝ → ℝ := fun n t ↦
        if ht : t ∈ Ioc δ k then
          F₁ (min 1 (((Nat.floor (t * ((n + 2 : ℕ) : ℝ)) : ℝ) + 1) / ((n + 2 : ℕ) : ℝ))) * G₂ (g t)
        else 0
      have hstepF_bound : ∀ n : ℕ, ∀ t ∈ Ioc δ k, 0 ≤ stepF n t ∧ stepF n t ≤ Cδ := by
        intro n t ht
        dsimp only [stepF]; rw [dite_eq_left ht]
        set b := min (1 : ℝ) (((Nat.floor (t * ((n + 2 : ℕ) : ℝ)) : ℝ) + 1) / ((n + 2 : ℕ) : ℝ))
        have hN_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        have ht_le_b : t ≤ b := le_min (ht.2.trans hk1)
          ((le_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one _).le)
        have hb_mem : b ∈ Icc δ 1 := ⟨ht.1.le.trans ht_le_b, min_le_left _ _⟩
        have hb01 : b ∈ Ioc (0 : ℝ) 1 := ⟨hδ0.trans_le hb_mem.1, hb_mem.2⟩
        have ht01 : t ∈ Ioc (0 : ℝ) 1 := ⟨hδ0.trans ht.1, ht.2.trans hk1⟩
        rw [hF₁_eq b hb_mem]
        exact ⟨mul_nonneg (hG₁_nn _ (hH₁_nn b hb01)) (hG₂_nn _ (hg_nn t ht01)),
          mul_le_mul (hG₁_mono (hH₁_nn b hb01) (hH₁_nn δ hδ_mem) (hH₁_le_δ b hb_mem))
            (hG₂_mono (hg_nn t ht01) (hg_nn δ hδ_mem) (hg_le_δ t ⟨ht.1.le, ht.2.trans hk1⟩))
            (hG₂_nn _ (hg_nn t ht01)) (hG₁_nn _ (hH₁_nn δ hδ_mem))⟩
      have hstepF_tendsto : ∀ᵐ t ∂volume.restrict (Ioc δ k),
          Tendsto (fun n ↦ stepF n t) atTop (𝓝 (target t)) := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hsub_bad : {t : ℝ | ¬ (t ∈ Ioc δ k →
            Tendsto (fun n ↦ stepF n t) atTop (𝓝 (target t)))} ⊆
            {t : ℝ | ¬ ContinuousAt F₁ t} ∪ {k} := by
          intro t ht; simp only [mem_ofPred_eq, not_forall] at ht
          obtain ⟨ht_mem, hnot_lim⟩ := ht
          by_cases htk : t = k
          · exact Or.inr (mem_singleton_iff.mpr htk)
          · left; intro hcont; apply hnot_lim
            have hF_lim := hcont.tendsto.comp
              (tendsto_min_one_floor_add_one_div (hδ0.trans ht_mem.1).le (ht_mem.2.trans hk1))
            rw [hF₁_eq t ⟨ht_mem.1.le, ht_mem.2.trans hk1⟩] at hF_lim
            exact (hF_lim.mul_const (G₂ (g t))).congr fun n ↦ by
              dsimp only [Function.comp_apply, stepF]; rw [dite_eq_left ht_mem]
        exact measure_mono_null hsub_bad (by
          rw [measure_union_null_iff]
          exact ⟨hF₁_anti.countable_not_continuousAt.measure_zero volume, measure_singleton k⟩)
      have hstepF_meas : ∀ n : ℕ, AEStronglyMeasurable (stepF n) (volume.restrict (Ioc δ k)) := by
        intro n
        have hfl_meas : Measurable (fun x : ℝ ↦ (Nat.floor x : ℝ)) :=
          Monotone.measurable (f := fun x : ℝ ↦ (Nat.floor x : ℝ))
            fun _ _ h ↦ Nat.cast_le.mpr (Nat.floor_mono h)
        have hφ_meas : Measurable (fun t ↦
            F₁ (min 1 (((Nat.floor (t * ((n + 2 : ℕ) : ℝ)) : ℝ) + 1) / ((n + 2 : ℕ) : ℝ))) *
              iciExtend G₂ (iocExtend g t)) :=
          (hF₁_anti.measurable.comp (measurable_const.min
            (((hfl_meas.comp (measurable_id.mul measurable_const)).add
              measurable_const).div measurable_const))).mul (hG₂_ext_meas.comp hg_ext_meas)
        refine hφ_meas.aemeasurable.aestronglyMeasurable.congr
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
        have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨hδ0.trans ht.1, ht.2.trans hk1⟩
        dsimp only [stepF]; rw [dite_eq_left ht, iocExtend_eq ht1, iciExtend_eq (hg_nn t ht1)]
      have htarget_int : IntegrableOn target (Ioc δ k) := by
        have htarget_meas : AEStronglyMeasurable target (volume.restrict (Ioc δ k)) :=
          (hF₁_anti.measurable.mul
            (hG₂_ext_meas.comp hg_ext_meas)).aemeasurable.aestronglyMeasurable.congr
            ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
              have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨hδ0.trans ht.1, ht.2.trans hk1⟩
              dsimp only [Pi.mul_apply, Function.comp_apply, target]
              rw [hF₁_eq t ⟨ht.1.le, ht1.2⟩, iocExtend_eq ht1, iciExtend_eq (hg_nn t ht1)])
        refine Integrable.mono' (g := fun _ ↦ Cδ) (integrableOn_const (by simp)) htarget_meas
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
        have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨hδ0.trans ht.1, ht.2.trans hk1⟩
        have ht_cc : t ∈ Icc δ 1 := ⟨ht.1.le, ht1.2⟩
        rw [Real.norm_of_nonneg (htarget_nn t ht1)]
        exact mul_le_mul (hG₁_mono (hH₁_nn t ht1) (hH₁_nn δ hδ_mem) (hH₁_le_δ t ht_cc))
          (hG₂_mono (hg_nn t ht1) (hg_nn δ hδ_mem) (hg_le_δ t ht_cc))
          (hG₂_nn _ (hg_nn t ht1)) (hG₁_nn _ (hH₁_nn δ hδ_mem))
      have hdom : Tendsto (fun n ↦ ∫ t in Ioc δ k, stepF n t) atTop
          (𝓝 (∫ t in Ioc δ k, target t)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ Cδ) hstepF_meas
          (integrableOn_const (by simp))
          (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
            rw [Real.norm_of_nonneg (hstepF_bound n t ht).1]; exact (hstepF_bound n t ht).2)
          hstepF_tendsto
      rw [(ofReal_integral_eq_lintegral_ofReal htarget_int
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
          htarget_nn t ⟨hδ0.trans ht.1, ht.2.trans hk1⟩)).symm]
      by_cases hlhs_top : lhs = ⊤
      · rw [hlhs_top]; exact le_top
      rw [ENNReal.ofReal_le_iff_le_toReal hlhs_top]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hdom (ε / 2) (half_pos hε)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((2 * Cδ) / (ε / 2))
      obtain ⟨n₃, hn₃⟩ := exists_nat_gt (2 / (k - δ))
      let n := max n₁ (max n₂ n₃)
      let N := n + 2
      have hN : 2 ≤ N := by dsimp [N]; omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have htail_eps : (2 * Cδ) / (N : ℝ) ≤ ε / 2 := by
        have hlt : (2 * Cδ) / (ε / 2) < (N : ℝ) :=
          lt_of_lt_of_le hn₂ (by exact_mod_cast (by omega : n₂ ≤ N))
        rw [div_le_iff₀ hN_pos]
        linarith [(div_lt_iff₀ (half_pos hε)).mp hlt]
      have hgap_N : 2 / (N : ℝ) ≤ k - δ := by
        have hlt : 2 / (k - δ) < (N : ℝ) :=
          lt_of_lt_of_le hn₃ (by exact_mod_cast (by omega : n₃ ≤ N))
        rw [div_le_iff₀ hN_pos]
        linarith [(div_lt_iff₀ (sub_pos.mpr hδk)).mp hlt]
      have hdom_n : (∫ t in Ioc δ k, target t) - ε / 2 ≤ ∫ t in Ioc δ k, stepF n t := by
        have hd := hn₁ n (le_max_left n₁ (max n₂ n₃)); rw [Real.dist_eq, abs_lt] at hd; linarith
      obtain ⟨P⟩ := exists_treeShellPartition T (show 1 ≤ N by dsimp [N]; omega)
      obtain ⟨ϕ, hϕ_meas, hϕ_nn, hϕ_rearr, hmax_lb, hG₂_shell⟩ :=
        exists_dyadicRealization_at_scale T hN P hg_nn hg_anti hg_left
      let m_lo := Nat.ceil (δ * (N : ℝ))
      let m_hi := Nat.floor (k * (N : ℝ))
      let c_lo : ℝ := (m_lo : ℝ) / (N : ℝ)
      let c_hi : ℝ := (m_hi : ℝ) / (N : ℝ)
      have hmlo_lt : (m_lo : ℝ) < δ * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hmhi_gt : k * (N : ℝ) - 1 < (m_hi : ℝ) := by
        linarith [Nat.lt_floor_add_one (k * (N : ℝ))]
      have hmlo_lt_mhi : m_lo < m_hi := by
        have hgap' : δ * (N : ℝ) + 2 ≤ k * (N : ℝ) := by
          have h1 := (div_le_iff₀ hN_pos).mp hgap_N; nlinarith
        exact_mod_cast (by linarith : (m_lo : ℝ) < (m_hi : ℝ))
      have hmhi_le_N : m_hi ≤ N := Nat.floor_le_of_le (by nlinarith)
      have hδ_le_clo : δ ≤ c_lo := (le_div_iff₀ hN_pos).mpr (Nat.le_ceil (δ * (N : ℝ)))
      have hclo_sub_δ : c_lo - δ ≤ 1 / (N : ℝ) := by
        dsimp [c_lo]; rw [sub_le_iff_le_add, div_le_iff₀ hN_pos, add_mul,
          one_div_mul_cancel hN_pos.ne']
        linarith
      have hchi_le_k : c_hi ≤ k := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
      have hk_sub_chi : k - c_hi ≤ 1 / (N : ℝ) := by
        have h1 : k ≤ ((m_hi : ℝ) + 1) / (N : ℝ) :=
          (le_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one (k * (N : ℝ))).le
        linarith [show ((m_hi : ℝ) + 1) / (N : ℝ) = c_hi + 1 / (N : ℝ) by dsimp [c_hi]; ring]
      have hclo_le_chi : c_lo ≤ c_hi :=
        (div_le_div_iff_of_pos_right hN_pos).mpr (by exact_mod_cast hmlo_lt_mhi.le)
      let S_mid : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ m_lo ≤ j.1 ∧ j.1 < m_hi)
      obtain ⟨K, hK_meas, hK_vol, hB_sub_K⟩ := exists_subset_union_shells T
        (show 1 ≤ N by omega) P hmlo_lt_mhi.le hmhi_le_N hk1
        (by linarith [show ((m_hi : ℝ) - (m_lo : ℝ)) / (N : ℝ) =
          c_hi - c_lo by dsimp [c_lo, c_hi]; ring])
      have hstepF_intOn : IntegrableOn (stepF n) (Ioc δ k) :=
        Integrable.mono' (g := fun _ ↦ Cδ) (integrableOn_const (by simp)) (hstepF_meas n)
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
            rw [Real.norm_of_nonneg (hstepF_bound n t ht).1]; exact (hstepF_bound n t ht).2)
      have hcell_lb : ∀ j ∈ S_mid,
          ∫⁻ t in Ioc ((j.1 : ℝ) / (N : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
              ENNReal.ofReal (stepF n t) ≤
            ∫⁻ x in P.shell j.1, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
              ENNReal.ofReal (G₂ (ϕ x)) ∂μ := by
        intro j hj
        obtain ⟨hj_lo, hj_hi⟩ := (Finset.mem_filter.mp hj).2
        let b_j : ℝ := ((j.1 : ℝ) + 1) / (N : ℝ)
        rw [show (((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)) = b_j by dsimp [b_j]; push_cast; ring]
        have hb_mem : b_j ∈ Ioc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast j.2)⟩
        have hstep_ae :
            (fun t ↦ ENNReal.ofReal (stepF n t)) =ᵐ[volume.restrict (Ioc ((j.1 : ℝ) / (N : ℝ)) b_j)]
              fun t ↦ ENNReal.ofReal (G₁ (H₁ b_j)) * ENNReal.ofReal (G₂ (g t)) := by
          have hae_ioo : ∀ᵐ t ∂volume.restrict (Ioc ((j.1 : ℝ) / (N : ℝ)) b_j),
              t ∈ Ioo ((j.1 : ℝ) / (N : ℝ)) b_j := by
            rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioo
          refine hae_ioo.mono fun t ht ↦ ?_
          have ht_δk : t ∈ Ioc δ k := ⟨lt_of_le_of_lt (hδ_le_clo.trans (by
              dsimp [c_lo]; rw [div_le_div_iff_of_pos_right hN_pos]; exact_mod_cast hj_lo)) ht.1,
            ht.2.le.trans (le_trans (by
              dsimp [b_j, c_hi]; rw [div_le_div_iff_of_pos_right hN_pos]
              exact_mod_cast Nat.succ_le_of_lt hj_hi) hchi_le_k)⟩
          have hfloor_eq : Nat.floor (t * (N : ℝ)) = j.1 := by
            rw [Nat.floor_eq_iff (mul_nonneg (hδ0.trans ht_δk.1).le hN_pos.le)]
            exact ⟨(div_le_iff₀ hN_pos).mp ht.1.le, (lt_div_iff₀ hN_pos).mp ht.2⟩
          have hb_cc : b_j ∈ Icc δ 1 := ⟨hδ_le_clo.trans (by
            dsimp [c_lo, b_j]; rw [div_le_div_iff_of_pos_right hN_pos]
            exact_mod_cast (by omega : m_lo ≤ j.1 + 1)), hb_mem.2⟩
          dsimp only [stepF]; rw [dite_eq_left ht_δk]
          have hmin_eq :
              min (1 : ℝ) (((Nat.floor (t * ((n + 2 : ℕ) : ℝ)) : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) =
                b_j := by
            change min (1 : ℝ) (((Nat.floor (t * (N : ℝ)) : ℝ) + 1) / (N : ℝ)) = b_j
            rw [hfloor_eq]; exact min_eq_right hb_mem.2
          rw [hmin_eq, hF₁_eq b_j hb_cc, ENNReal.ofReal_mul (hG₁_nn _ (hH₁_nn b_j hb_mem))]
        have hG₂_aem_j :
            AEMeasurable (fun t ↦ ENNReal.ofReal (G₂ (g t)))
              (volume.restrict (Ioc ((j.1 : ℝ) / (N : ℝ)) b_j)) := by
          have hsub1 : Ioc ((j.1 : ℝ) / (N : ℝ)) b_j ⊆ Ioc (0 : ℝ) 1 := fun _ ht ↦
            ⟨lt_of_le_of_lt (by positivity) ht.1, ht.2.trans hb_mem.2⟩
          exact (hG₂g_meas.aemeasurable.mono_measure (Measure.restrict_mono hsub1 le_rfl)).congr
            ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hG₂g_eq t (hsub1 ht))
        rw [lintegral_congr_ae hstep_ae, lintegral_const_mul'' _ hG₂_aem_j,
          ← hG₂_shell G₂ hG₂_nn hG₂_mono j, ← lintegral_const_mul _ (hG₂ϕ_meas_fn hϕ_meas hϕ_nn)]
        refine setLIntegral_mono_ae' (P.measurable_shell j.1)
          (Eventually.of_forall fun x hx ↦ mul_le_mul_of_nonneg_right ?_ zero_le)
        have hlb_x' : ENNReal.ofReal (H₁ b_j) ≤ dyadicTreeMaximal T ϕ x := by
          have hboch := ofReal_integral_eq_lintegral_ofReal
            (hg_intOn.mono_set (Ioc_subset_Ioc_right hb_mem.2))
            ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hg_nn u ⟨hu.1,
              hu.2.trans hb_mem.2⟩)
          have h1 : ENNReal.ofReal (H₁ b_j) = (ENNReal.ofReal b_j)⁻¹ *
              ∫⁻ u in Ioc (0 : ℝ) b_j, ENNReal.ofReal (g u) := by
            rw [← hboch, ← intervalIntegral.integral_of_le hb_mem.1.le,
              ← ENNReal.ofReal_inv_of_pos hb_mem.1,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr hb_mem.1.le)]
          exact h1.trans_le (hmax_lb j x hx)
        exact (monotoneENNReal_ofReal hG₁_mono (hH₁_nn b_j hb_mem)).symm.trans_le
          (monotoneENNReal_mono G₁ hlb_x')
      have hmid_enn_le_lhs : ENNReal.ofReal (∫ t in Ioc c_lo c_hi, stepF n t) ≤ lhs := by
        have hsub_clo_chi : Ioc c_lo c_hi ⊆ Ioc δ k :=
          fun _ ht ↦ ⟨hδ_le_clo.trans_lt ht.1, ht.2.trans hchi_le_k⟩
        calc ENNReal.ofReal (∫ t in Ioc c_lo c_hi, stepF n t)
            = ∫⁻ t in Ioc c_lo c_hi, ENNReal.ofReal (stepF n t) :=
              ofReal_integral_eq_lintegral_ofReal (hstepF_intOn.mono_set hsub_clo_chi)
                ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
                  (hstepF_bound n t (hsub_clo_chi ht)).1)
          _ = ∑ j ∈ S_mid,
                ∫⁻ t in Ioc ((j.1 : ℝ) / (N : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
                  ENNReal.ofReal (stepF n t) := by
              rw [sum_filter_Fin_eq_Ico hmhi_le_N
                  (fun r ↦ ∫⁻ t in Ioc ((r : ℝ) / (N : ℝ)) (((r + 1 : ℕ) : ℝ) / (N : ℝ)),
                    ENNReal.ofReal (stepF n t)),
                lintegral_Ioc_cells (by omega) hmlo_lt_mhi.le]
          _ ≤ ∑ j ∈ S_mid, ∫⁻ x in P.shell j.1,
                monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) * ENNReal.ofReal (G₂ (ϕ x)) ∂μ :=
              Finset.sum_le_sum hcell_lb
          _ = ∫⁻ x in ⋃ j ∈ S_mid, P.shell j.1,
                monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) * ENNReal.ofReal (G₂ (ϕ x)) ∂μ :=
              (lintegral_biUnion_finset (fun _ _ _ _ hne ↦ P.shell_disjoint hne)
                (fun j _ ↦ P.measurable_shell j.1) _).symm
          _ ≤ ∫⁻ x in K, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
                ENNReal.ofReal (G₂ (ϕ x)) ∂μ := lintegral_mono_set hB_sub_K
          _ ≤ lhs := le_iSup₂_of_le ϕ hϕ_meas (le_iSup₂_of_le hϕ_nn hϕ_rearr
              (le_iSup₂_of_le K hK_meas (le_iSup_of_le hK_vol le_rfl)))
      have hmid_real_le : ∫ t in Ioc c_lo c_hi, stepF n t ≤ lhs.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hlhs_top).mp hmid_enn_le_lhs
      have htail_bound :
          (∫ t in Ioc δ k, stepF n t) - ∫ t in Ioc c_lo c_hi, stepF n t ≤ ε / 2 :=
        (setIntegral_Ioc_sub_Ioc_le hδ_le_clo hclo_le_chi hchi_le_k hstepF_intOn
          fun t ht ↦ (hstepF_bound n t ht).2).trans (by
            calc Cδ * (c_lo - δ) + Cδ * (k - c_hi)
                ≤ Cδ * (1 / (N : ℝ)) + Cδ * (1 / (N : ℝ)) :=
                  add_le_add (mul_le_mul_of_nonneg_left hclo_sub_δ hCδ_nn)
                    (mul_le_mul_of_nonneg_left hk_sub_chi hCδ_nn)
              _ = (2 * Cδ) / (N : ℝ) := by ring
              _ ≤ ε / 2 := htail_eps)
      linarith
    have htarget_meas :
        Measurable (fun t ↦ ENNReal.ofReal (iciExtend G₁ (iocExtend H₁ t) *
          iciExtend G₂ (iocExtend g t))) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_iciExtend hG₁_mono).comp (measurable_iocExtend hH₁_anti)).mul
          (hG₂_ext_meas.comp hg_ext_meas))
    have htarget_eq_01 : ∀ t ∈ Ioc (0 : ℝ) 1,
        ENNReal.ofReal (iciExtend G₁ (iocExtend H₁ t) * iciExtend G₂ (iocExtend g t)) =
          ENNReal.ofReal (target t) := fun t ht ↦ by
      dsimp only [target]
      rw [iocExtend_eq ht, iciExtend_eq (hH₁_nn t ht), iocExtend_eq ht, iciExtend_eq (hg_nn t ht)]
    let B : ℕ → Set ℝ := fun m ↦ Ioc (k / ((m + 2 : ℕ) : ℝ)) k
    have hB_mono : Monotone B := fun _ _ hmn _ ht ↦
      ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hk0.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 2)) ht.1, ht.2⟩
    have hB_union : (⋃ m : ℕ, B m) = Ioc (0 : ℝ) k := by
      ext t; simp only [B, mem_iUnion, mem_Ioc]
      refine ⟨fun ⟨m, ht_lo, htk⟩ ↦ ⟨lt_of_le_of_lt (by positivity) ht_lo, htk⟩,
        fun ⟨ht0, htk⟩ ↦ ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos ht0 hk0)
      have h1 : k / ((m + 2 : ℕ) : ℝ) ≤ k * (1 / ((m : ℝ) + 1)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hk0.le (by positivity) (by push_cast; linarith)
      exact ⟨m, h1.trans_lt ((lt_div_iff₀' hk0).mp hm), htk⟩
    rw [hrhs_eq]
    have hrhs_congr :
        ∫⁻ t in Ioc (0 : ℝ) k, ENNReal.ofReal (target t) =
          ∫⁻ t in Ioc (0 : ℝ) k, ENNReal.ofReal (iciExtend G₁ (iocExtend H₁ t) *
            iciExtend G₂ (iocExtend g t)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        (htarget_eq_01 t ⟨ht.1, ht.2.trans hk1⟩).symm
    rw [hrhs_congr, lintegral_biUnion_monotone (fun _ ↦ measurableSet_Ioc) hB_mono
      hB_union measurableSet_Ioc htarget_meas]
    refine iSup_le fun m ↦ ?_
    have hδm_pos : 0 < k / ((m + 2 : ℕ) : ℝ) := by positivity
    have hδm_lt : k / ((m + 2 : ℕ) : ℝ) < k := by
      rw [div_lt_iff₀ (by positivity)]
      have hgt1 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
      nlinarith
    rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      htarget_eq_01 t ⟨hδm_pos.trans ht.1, ht.2.trans hk1⟩]
    exact hdelta_lb hδm_pos hδm_lt

/-- Bochner-integral equality in the Nikolidakis–Melas symmetrization principle
(`Theorem \ref{T3}`, Theorem 2.4, Section 2, lines 274–281 of `arXiv:2104.03585v2`) for
integrable $g$ and integrable right-hand side, deduced from `symmetrization_principle` and
`symmetrization_principle_real_le`. -/
theorem symmetrization_principle_real
    (T : MeasurableTree μ) {g : ℝ → ℝ}
    (hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1))
    (hg_left : ∀ t ∈ Ioc (0 : ℝ) 1, ContinuousWithinAt g (Iic t) t)
    (hg_int : IntegrableOn g (Ioc (0 : ℝ) 1))
    {G₁ G₂ : ℝ → ℝ}
    (hG₁_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ G₁ x) (hG₁_mono : MonotoneOn G₁ (Ici 0))
    (hG₂_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ G₂ x) (hG₂_mono : MonotoneOn G₂ (Ici 0))
    {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hrhs_int : IntegrableOn
      (fun t ↦ G₁ (t⁻¹ * ∫ u in (0 : ℝ)..t, g u) * G₂ (g t)) (Ioc 0 k)) :
    sSup {val : ℝ | ∃ (ϕ : X → ℝ) (K : Set X),
      Measurable ϕ ∧ (∀ x, 0 ≤ ϕ x) ∧
      EqOn (leftDecreasingRearrangement μ ϕ) g (Ioc (0 : ℝ) 1) ∧
      MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
      val = ∫ x in K, G₁ (dyadicTreeMaximalReal T ϕ x) * G₂ (ϕ x) ∂μ} =
    ∫ t in (0 : ℝ)..k, G₁ (t⁻¹ * ∫ u in (0 : ℝ)..t, g u) * G₂ (g t) := by
  let S : Set ℝ := {val : ℝ | ∃ (ϕ : X → ℝ) (K : Set X),
    Measurable ϕ ∧ (∀ x, 0 ≤ ϕ x) ∧
    EqOn (leftDecreasingRearrangement μ ϕ) g (Ioc (0 : ℝ) 1) ∧
    MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
    val = ∫ x in K, G₁ (dyadicTreeMaximalReal T ϕ x) * G₂ (ϕ x) ∂μ}
  let rhs : ℝ := ∫ t in (0 : ℝ)..k, G₁ (t⁻¹ * ∫ u in (0 : ℝ)..t, g u) * G₂ (g t)
  have hub : ∀ val ∈ S, val ≤ rhs := by
    rintro val ⟨ϕ, K, hϕ_meas, hϕ_nn, hϕ_rearr, hK_meas, hK_vol, rfl⟩
    exact symmetrization_principle_real_le T hg_nn hg_anti hg_int
      hG₁_nn hG₁_mono hG₂_nn hG₂_mono hk0 hk1 hϕ_meas hϕ_nn hϕ_rearr hK_meas hK_vol hrhs_int
  have hne : S.Nonempty := by
    obtain ⟨P⟩ := exists_treeShellPartition T (N := 2) (by omega)
    obtain ⟨ϕ, hϕ_meas, hϕ_nn, hϕ_rearr, _, _⟩ :=
      exists_dyadicRealization_at_scale T (by omega) P hg_nn hg_anti hg_left
    obtain ⟨K, hK_meas, _, hK_vol⟩ :=
      IsAtomless.exists_subset_measure_eq (μ := μ) MeasurableSet.univ (t := ENNReal.ofReal k)
        (by rw [measure_univ]; exact ENNReal.ofReal_le_one.mpr hk1)
    exact ⟨_, ϕ, K, hϕ_meas, hϕ_nn, hϕ_rearr, hK_meas, hK_vol, rfl⟩
  refine le_antisymm (csSup_le hne hub) ?_
  have hAg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ t⁻¹ * ∫ u in (0 : ℝ)..t, g u := fun t ht ↦
    mul_nonneg (inv_nonneg.mpr ht.1.le) (by
      rw [intervalIntegral.integral_of_le ht.1.le]
      exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hg_nn u ⟨hu.1, hu.2.trans ht.2⟩)
  have hg_lint_lt : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hg_nn u hu)]
    exact ENNReal.ofReal_lt_top
  have hsym := symmetrization_principle T hg_nn hg_anti hg_left
    hG₁_nn hG₁_mono hG₂_nn hG₂_mono hk0 hk1
  have hrhs_enn_eq :
      ∫⁻ t in Ioc (0 : ℝ) k,
          monotoneENNReal G₁ ((ENNReal.ofReal t)⁻¹ *
            ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u)) *
          ENNReal.ofReal (G₂ (g t)) =
        ENNReal.ofReal rhs := by
    have hcongr :
        ∫⁻ t in Ioc (0 : ℝ) k,
            monotoneENNReal G₁ ((ENNReal.ofReal t)⁻¹ *
              ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u)) *
            ENNReal.ofReal (G₂ (g t)) =
          ∫⁻ t in Ioc (0 : ℝ) k,
            ENNReal.ofReal (G₁ (t⁻¹ * ∫ u in (0 : ℝ)..t, g u) * G₂ (g t)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hk1⟩
        rw [monotoneENNReal_runningAvg_ofReal_eq hg_nn hg_int hG₁_mono ht1,
          ENNReal.ofReal_mul (hG₁_nn _ (hAg_nn t ht1))]
    rw [hcongr]; dsimp only [rhs]; rw [intervalIntegral.integral_of_le hk0.le]
    exact (ofReal_integral_eq_lintegral_ofReal hrhs_int
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        mul_nonneg (hG₁_nn _ (hAg_nn t ⟨ht.1, ht.2.trans hk1⟩))
          (hG₂_nn _ (hg_nn t ⟨ht.1, ht.2.trans hk1⟩)))).symm
  rw [hrhs_enn_eq] at hsym
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hrhs_eps : rhs ≤ ε
  · obtain ⟨_, ϕ, K, hϕ_meas, hϕ_nn, hϕ_rearr, hK_meas, hK_vol, rfl⟩ := hne
    have hval_nn : 0 ≤ ∫ x in K, G₁ (dyadicTreeMaximalReal T ϕ x) * G₂ (ϕ x) ∂μ :=
      integral_nonneg fun x ↦
        mul_nonneg (hG₁_nn _ (dyadicTreeMaximalReal_nonneg T ϕ x)) (hG₂_nn _ (hϕ_nn x))
    exact hrhs_eps.trans (le_add_of_nonneg_left (hval_nn.trans (le_csSup ⟨rhs, hub⟩
      ⟨ϕ, K, hϕ_meas, hϕ_nn, hϕ_rearr, hK_meas, hK_vol, rfl⟩)))
  · push Not at hrhs_eps
    have hlt_enn : ENNReal.ofReal (rhs - ε) < ENNReal.ofReal rhs :=
      (ENNReal.ofReal_lt_ofReal_iff (hε.trans hrhs_eps)).mpr (by linarith)
    rw [← hsym] at hlt_enn
    obtain ⟨ϕ, hlt_enn⟩ := lt_iSup_iff.mp hlt_enn
    obtain ⟨hϕ_meas, hlt_enn⟩ := lt_iSup_iff.mp hlt_enn
    obtain ⟨hϕ_nn, hlt_enn⟩ := lt_iSup_iff.mp hlt_enn
    obtain ⟨hϕ_rearr, hlt_enn⟩ := lt_iSup_iff.mp hlt_enn
    obtain ⟨K, hlt_enn⟩ := lt_iSup_iff.mp hlt_enn
    obtain ⟨hK_meas, hlt_enn⟩ := lt_iSup_iff.mp hlt_enn
    obtain ⟨hK_vol, hlt_enn⟩ := lt_iSup_iff.mp hlt_enn
    have hϕ_int : Integrable ϕ μ :=
      integrable_of_leftDecreasingRearrangement_eqOn hϕ_meas hϕ_rearr hg_lint_lt
    have hM_lt := ae_dyadicTreeMaximal_lt_top T hϕ_meas hϕ_int
    let lhsFn : X → ℝ := fun x ↦ G₁ (dyadicTreeMaximalReal T ϕ x) * G₂ (ϕ x)
    have hlhs_nn : ∀ x, 0 ≤ lhsFn x := fun x ↦
      mul_nonneg (hG₁_nn _ ENNReal.toReal_nonneg) (hG₂_nn _ (hϕ_nn x))
    have hlhs_meas : Measurable lhsFn := by
      have heq : lhsFn = fun x ↦
          iciExtend G₁ (dyadicTreeMaximalReal T ϕ x) * iciExtend G₂ (ϕ x) := by
        ext x; dsimp only [lhsFn]
        rw [iciExtend_eq (dyadicTreeMaximalReal_nonneg T ϕ x), iciExtend_eq (hϕ_nn x)]
      rw [heq]
      exact ((measurable_iciExtend hG₁_mono).comp (measurable_dyadicTreeMaximalReal T ϕ)).mul
        ((measurable_iciExtend hG₂_mono).comp hϕ_meas)
    have hlhs_eq :
        ∫⁻ x in K, ENNReal.ofReal (lhsFn x) ∂μ =
          ∫⁻ x in K, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
            ENNReal.ofReal (G₂ (ϕ x)) ∂μ :=
      lintegral_congr_ae (ae_restrict_of_ae (hM_lt.mono fun x hx ↦ by
        dsimp only [lhsFn]
        rw [ENNReal.ofReal_mul (hG₁_nn _ (dyadicTreeMaximalReal_nonneg T ϕ x)),
          dyadicTreeMaximalReal_def, (ENNReal.ofReal_toReal hx.ne).symm,
          monotoneENNReal_ofReal hG₁_mono ENNReal.toReal_nonneg,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]))
    have hlhs_lt_top : ∫⁻ x in K, ENNReal.ofReal (lhsFn x) ∂μ < ⊤ := by
      rw [hlhs_eq]
      have hle := symmetrization_principle_le T hg_nn hg_anti hG₁_nn hG₁_mono hG₂_nn hG₂_mono
        hk0 hk1 hϕ_meas hϕ_nn hϕ_rearr hK_meas hK_vol
      rw [hrhs_enn_eq] at hle
      exact hle.trans_lt ENNReal.ofReal_lt_top
    have hlhs_int : IntegrableOn lhsFn K μ := ⟨hlhs_meas.aestronglyMeasurable, by
      change ∫⁻ x in K, ‖lhsFn x‖ₑ ∂μ < ⊤
      simp_rw [Real.eNorm_of_nonneg (hlhs_nn _)]; exact hlhs_lt_top⟩
    have hlhs_boch := ofReal_integral_eq_lintegral_ofReal hlhs_int (Eventually.of_forall hlhs_nn)
    rw [← hlhs_eq, ← hlhs_boch] at hlt_enn
    have hpos_int : 0 < ∫ x in K, lhsFn x ∂μ :=
      ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hlt_enn)
    have hreal_lt : rhs - ε < ∫ x in K, lhsFn x ∂μ :=
      (ENNReal.ofReal_lt_ofReal_iff hpos_int).mp hlt_enn
    have hle_sup := hreal_lt.le.trans (le_csSup ⟨rhs, hub⟩
      ⟨ϕ, K, hϕ_meas, hϕ_nn, hϕ_rearr, hK_meas, hK_vol, rfl⟩)
    linarith

end SymmetrizationLowerBound

end

end Papers.arxiv_2104_03585

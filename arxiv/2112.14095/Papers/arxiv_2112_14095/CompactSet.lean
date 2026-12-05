module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos Cantero, Joan Orobitg,
   "Skeleton for the one-dimensional aggregation equation", arXiv:2112.14095v2,
   https://arxiv.org/abs/2112.14095v2. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2112_14095.Flow

/-!
# Blow-Up Skeleton of Compact Null Sets

This module formalizes Section 3 (`\label{skecompact}`) of Cantero and Orobitg:

Given any compact set $K_1 \subset \mathbb{R}$ with $|K_1| = 0$, minimal enclosing closed interval
$[c, d]$, and finite Borel measure $\mu_1$ with $\mathrm{supp}(\mu_1) = K_1$ and
$\mu_1(K_1) = 2L$, decomposing $U_1 := [c, d] \setminus K_1 = \bigcup_i (a_{i,1}, b_{i,1})$ into
connected component intervals, shifting each component by the transport velocity
$$v_i = \frac{1}{2}\left\{\mu_1\left(K_1 \cap \left[\frac{a_{i,1}+b_{i,1}}{2}, d\right]\right)
  - \mu_1\left(K_1 \cap \left[c, \frac{a_{i,1}+b_{i,1}}{2}\right]\right)\right\}$$
to $(a_{i,0}, b_{i,0}) = (a_{i,1} - v_i, b_{i,1} - v_i)$, and setting
$K_0 := [c - L, d + L] \setminus \bigcup_i (a_{i,0}, b_{i,0})$ yields a compact set $K_0$ of
Lebesgue measure $|K_0| = 2L$ whose skeleton is $X_1(K_0) = K_1$ and whose evolving patch
measures $\mathrm{d}\mu_t = \rho(\cdot, t)\,\mathrm{d}x$ converge weakly as $t \to 1^-$ to $\mu_1$.

## Main declarations

- `Papers.arxiv_2112_14095.ComponentIndex`: connected-component index type for a bounded open
  subset of $\mathbb{R}$.
- `Papers.arxiv_2112_14095.componentLeft`, `Papers.arxiv_2112_14095.componentRight`:
  endpoints $(a_{i,1}, b_{i,1})$ of each connected component of $U_1$.
- `Papers.arxiv_2112_14095.componentVelocity`: the constant transport velocity $v_i$
  (`\eqref{3.1}`) assigned to component $(a_{i,1}, b_{i,1})$.
- `Papers.arxiv_2112_14095.shiftedGap`: the shifted initial gap interval
  $(a_{i,0}, b_{i,0}) = (a_{i,1} - v_i, b_{i,1} - v_i)$.
- `Papers.arxiv_2112_14095.reconstructedCompactSet`: the initial compact patch
  $K_0 = [c - L, d + L] \setminus U_0$.
- `Papers.arxiv_2112_14095.thm_skeleton_compact`: Theorem 3.1 (`\label{compact}`), realizing
  any finite measure supported on a compact Lebesgue null set $K_1$ as the weak blow-up limit
  of a compact patch $K_0$ with $|K_0| = 2L$ and skeleton $X_1(K_0) = K_1$.

## Source correspondence

- Section 3:
  - Theorem (`\label{compact}`): `ComponentIndex`, `componentLeft`, `componentRight`,
    `componentVelocity`, `shiftedGap`, `reconstructedCompactSet`, `thm_skeleton_compact`.
-/

@[expose] public section

namespace Papers.arxiv_2112_14095

open MeasureTheory Set Filter Topology

/-- Connected-component quotient index type for a subset $U \subseteq \mathbb{R}$. -/
def ComponentIndex (U : Set ℝ) : Type :=
  Quotient (Setoid.ker fun x : U ↦ connectedComponentIn U x.1)

/-- Left endpoint $a_{i,1} = \inf C_i$ of a connected component $C_i$ of $U$. -/
noncomputable def componentLeft (U : Set ℝ) (i : ComponentIndex U) : ℝ :=
  sInf (connectedComponentIn U (Quotient.out i).1)

/-- Right endpoint $b_{i,1} = \sup C_i$ of a connected component $C_i$ of $U$. -/
noncomputable def componentRight (U : Set ℝ) (i : ComponentIndex U) : ℝ :=
  sSup (connectedComponentIn U (Quotient.out i).1)

private lemma connectedComponentIn_eq_Ioo {U : Set ℝ} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (x : U) :
    connectedComponentIn U x.1 =
      Ioo (sInf (connectedComponentIn U x.1)) (sSup (connectedComponentIn U x.1)) := by
  set C := connectedComponentIn U x.1
  have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr x.2
  have hC_open : IsOpen C := hU_open.connectedComponentIn
  have hC_bdd : Bornology.IsBounded C := hU_bdd.subset (connectedComponentIn_subset U x.1)
  apply Subset.antisymm
  · intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open y hy
    have hlt_mem : y - ε / 2 ∈ C := hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith))
    have hgt_mem : y + ε / 2 ∈ C := hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith))
    have hlo : sInf C < y :=
      lt_of_le_of_lt (csInf_le hC_bdd.bddBelow hlt_mem) (by linarith)
    have hhi : y < sSup C :=
      lt_of_lt_of_le (by linarith) (le_csSup hC_bdd.bddAbove hgt_mem)
    exact ⟨hlo, hhi⟩
  · exact hC_conn.Ioo_csInf_csSup_subset hC_bdd.bddBelow hC_bdd.bddAbove

private lemma component_decomp {U : Set ℝ} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) :
    Countable (ComponentIndex U) ∧
      (∀ i : ComponentIndex U, componentLeft U i < componentRight U i) ∧
      (∀ i : ComponentIndex U, Ioo (componentLeft U i) (componentRight U i) ⊆ U) ∧
      Pairwise (fun i j : ComponentIndex U ↦
        Disjoint (Ioo (componentLeft U i) (componentRight U i))
          (Ioo (componentLeft U j) (componentRight U j))) ∧
      U = ⋃ i : ComponentIndex U, Ioo (componentLeft U i) (componentRight U i) := by
  have hcomp_eq : ∀ i : ComponentIndex U,
      Ioo (componentLeft U i) (componentRight U i) =
        connectedComponentIn U (Quotient.out i).1 :=
    fun i ↦ (connectedComponentIn_eq_Ioo hU_open hU_bdd (Quotient.out i)).symm
  have hlt : ∀ i : ComponentIndex U, componentLeft U i < componentRight U i := by
    intro i
    rw [← nonempty_Ioo, hcomp_eq i]
    exact ⟨(Quotient.out i).1, mem_connectedComponentIn (Quotient.out i).2⟩
  have hsub : ∀ i : ComponentIndex U, Ioo (componentLeft U i) (componentRight U i) ⊆ U := by
    intro i
    rw [hcomp_eq i]
    exact connectedComponentIn_subset U _
  have hdisj : Pairwise fun i j : ComponentIndex U ↦
      Disjoint (Ioo (componentLeft U i) (componentRight U i))
        (Ioo (componentLeft U j) (componentRight U j)) := by
    intro i j hij
    rw [hcomp_eq i, hcomp_eq j, Set.disjoint_left]
    intro z hzi hzj
    apply hij
    have h1 : connectedComponentIn U (Quotient.out i).1 = connectedComponentIn U z :=
      connectedComponentIn_eq hzi
    have h2 : connectedComponentIn U (Quotient.out j).1 = connectedComponentIn U z :=
      connectedComponentIn_eq hzj
    rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound (s := Setoid.ker fun x : U ↦ connectedComponentIn U x.1) (h1.trans h2.symm)
  have hcount : Countable (ComponentIndex U) :=
    hdisj.countable_of_isOpen_disjoint (fun _ ↦ isOpen_Ioo) (fun i ↦ nonempty_Ioo.mpr (hlt i))
  have hunion : U = ⋃ i : ComponentIndex U, Ioo (componentLeft U i) (componentRight U i) := by
    ext z
    simp only [mem_iUnion, hcomp_eq]
    constructor
    · intro hz
      let q : ComponentIndex U := Quotient.mk _ ⟨z, hz⟩
      refine ⟨q, ?_⟩
      have hmk : connectedComponentIn U (Quotient.out q).1 = connectedComponentIn U z :=
        Quotient.exact (Quotient.out_eq q)
      rw [hmk]
      exact mem_connectedComponentIn hz
    · rintro ⟨i, hzi⟩
      exact connectedComponentIn_subset U _ hzi
  exact ⟨hcount, hlt, hsub, hdisj, hunion⟩

/-- Transport velocity $v_i$ (`\eqref{3.1}`) assigned to the $i$-th gap $(a_{i,1}, b_{i,1})$ of
$U_1 = [c, d] \setminus K_1$:
$$v_i = \frac{1}{2}\left\{\mu_1\left(K_1 \cap \left[\frac{a_{i,1}+b_{i,1}}{2}, d\right]\right)
  - \mu_1\left(K_1 \cap \left[c, \frac{a_{i,1}+b_{i,1}}{2}\right]\right)\right\}.$$ -/
noncomputable def componentVelocity (μ₁ : Measure ℝ) (K₁ : Set ℝ) (c d : ℝ)
    (U₁ : Set ℝ) (i : ComponentIndex U₁) : ℝ :=
  let m := (componentLeft U₁ i + componentRight U₁ i) / 2
  (1 / 2 : ℝ) * (μ₁.real (K₁ ∩ Icc m d) - μ₁.real (K₁ ∩ Icc c m))

/-- Shifted initial gap interval $(a_{i,0}, b_{i,0}) = (a_{i,1} - v_i, b_{i,1} - v_i)$. -/
noncomputable def shiftedGap (μ₁ : Measure ℝ) (K₁ : Set ℝ) (c d : ℝ)
    (U₁ : Set ℝ) (i : ComponentIndex U₁) : Set ℝ :=
  let v := componentVelocity μ₁ K₁ c d U₁ i
  Ioo (componentLeft U₁ i - v) (componentRight U₁ i - v)

/-- Reconstructed initial compact set $K_0 = [c - L, d + L] \setminus \bigcup_i (a_{i,0}, b_{i,0})$
in Theorem 3.1 (`\label{compact}`). -/
noncomputable def reconstructedCompactSet (μ₁ : Measure ℝ) (K₁ : Set ℝ) (c d L : ℝ) : Set ℝ :=
  Icc (c - L) (d + L) \ ⋃ i : ComponentIndex (Icc c d \ K₁),
    shiftedGap μ₁ K₁ c d (Icc c d \ K₁) i

/-- **Theorem 3.1 (`\label{compact}`)**: Let $K_1 \subset \mathbb{R}$ be a compact set with
$|K_1| = 0$ and minimal enclosing closed interval $[c, d]$, and let $\mu_1$ be a finite Borel
measure with $\mathrm{supp}(\mu_1) = K_1$ and $\mu_1(K_1) = 2L$. Then there exists a
compact set $K_0 \subset \mathbb{R}$ with $|K_0| = 2L$ such that the skeleton is
$\Omega_1 = K_1$ and the evolving measures $\mathrm{d}\mu_t = \rho(\cdot, t)\,\mathrm{d}x$
converge weakly as $t \to 1^-$ to $\mu_1$. -/
theorem thm_skeleton_compact (K₁ : Set ℝ) (hK₁_compact : IsCompact K₁)
    (hK₁_ne : K₁.Nonempty) (hK₁_null : volume K₁ = 0)
    {c d L : ℝ} (hc : c = sInf K₁) (hd : d = sSup K₁)
    (μ₁ : Measure ℝ) [IsFiniteMeasure μ₁] (hμ₁_supp : μ₁.support = K₁)
    (hμ₁_mass : μ₁.real K₁ = 2 * L) :
    let K₀ := reconstructedCompactSet μ₁ K₁ c d L
    IsCompact K₀ ∧ volume.real K₀ = 2 * L ∧
      ∃ (hmeas : MeasurableSet K₀) (hfin : volume K₀ ≠ ⊤),
        skeleton K₀ = K₁ ∧
        Tendsto (evolvingFiniteMeasure K₀ hmeas hfin) (nhdsWithin 1 (Iio 1))
          (nhds ⟨μ₁, inferInstance⟩) := by
  intro K₀
  have hK₁_sub : K₁ ⊆ Icc c d := by
    intro x hx
    rw [hc, hd]
    exact ⟨csInf_le hK₁_compact.bddBelow hx, le_csSup hK₁_compact.bddAbove hx⟩
  have hc_mem : c ∈ K₁ := hc ▸ hK₁_compact.sInf_mem hK₁_ne
  have hd_mem : d ∈ K₁ := hd ▸ hK₁_compact.sSup_mem hK₁_ne
  have hcd : c ≤ d := (hK₁_sub hc_mem).2
  have hμ₁_compl : μ₁ K₁ᶜ = 0 := by
    have hae : μ₁.support ∈ ae μ₁ := μ₁.support_mem_ae
    rwa [mem_ae_iff, hμ₁_supp] at hae
  have hμ₁_real_inter : ∀ S : Set ℝ, μ₁.real (K₁ ∩ S) = μ₁.real S := by
    intro S
    have hm := measure_inter_add_sdiff S hK₁_compact.measurableSet (μ := μ₁)
    have hnull : μ₁ (S \ K₁) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hμ₁_compl
    rw [hnull, add_zero, inter_comm] at hm
    simp only [measureReal_def, hm]
  have hμ₁_univ : μ₁.real univ = 2 * L := by
    have h := hμ₁_real_inter univ
    rw [inter_univ] at h
    linarith
  set U₁ : Set ℝ := Icc c d \ K₁
  have hU₁_open : IsOpen U₁ := by
    have heq : U₁ = Ioo c d \ K₁ := by
      ext x
      simp only [U₁, Set.mem_sdiff, mem_Icc, mem_Ioo]
      constructor
      · rintro ⟨⟨hcx, hxd⟩, hxK⟩
        refine ⟨⟨lt_of_le_of_ne hcx ?_, lt_of_le_of_ne hxd ?_⟩, hxK⟩
        · rintro rfl; exact hxK hc_mem
        · rintro rfl; exact hxK hd_mem
      · rintro ⟨⟨hcx, hxd⟩, hxK⟩
        exact ⟨⟨hcx.le, hxd.le⟩, hxK⟩
    rw [heq]
    exact isOpen_Ioo.sdiff hK₁_compact.isClosed
  have hU₁_bdd : Bornology.IsBounded U₁ :=
    (Metric.isBounded_Icc c d).subset sdiff_subset
  obtain ⟨hcount, hlt₁, hsubU₁, hdisj₁, hunion₁⟩ := component_decomp hU₁_open hU₁_bdd
  let a₁ : ComponentIndex U₁ → ℝ := componentLeft U₁
  let b₁ : ComponentIndex U₁ → ℝ := componentRight U₁
  let v : ComponentIndex U₁ → ℝ := componentVelocity μ₁ K₁ c d U₁
  let a₀ : ComponentIndex U₁ → ℝ := fun i ↦ a₁ i - v i
  let b₀ : ComponentIndex U₁ → ℝ := fun i ↦ b₁ i - v i
  let U₀ : Set ℝ := ⋃ i, Ioo (a₀ i) (b₀ i)
  have hbounds₁ : ∀ i, c ≤ a₁ i ∧ b₁ i ≤ d := by
    intro i
    have hlt_i : a₁ i < b₁ i := hlt₁ i
    have hsub_i : Ioo (a₁ i) (b₁ i) ⊆ Icc c d := (hsubU₁ i).trans sdiff_subset
    have hca : c ≤ a₁ i := by
      by_contra hlt
      push Not at hlt
      let m := (a₁ i + min c (b₁ i)) / 2
      have hm_gt : a₁ i < m := by
        dsimp [m]; linarith [lt_min hlt hlt_i]
      have hm_lt : m < min c (b₁ i) := by
        dsimp [m]; linarith [lt_min hlt hlt_i]
      have hmid : m ∈ Ioo (a₁ i) (b₁ i) := ⟨hm_gt, hm_lt.trans_le (min_le_right _ _)⟩
      exact not_lt.mpr (hsub_i hmid).1 (hm_lt.trans_le (min_le_left _ _))
    have hbd : b₁ i ≤ d := by
      by_contra hlt
      push Not at hlt
      let m := (max (a₁ i) d + b₁ i) / 2
      have hm_gt : max (a₁ i) d < m := by
        dsimp [m]; linarith [max_lt hlt_i hlt]
      have hm_lt : m < b₁ i := by
        dsimp [m]; linarith [max_lt hlt_i hlt]
      have hmid : m ∈ Ioo (a₁ i) (b₁ i) := ⟨(le_max_left _ _).trans_lt hm_gt, hm_lt⟩
      exact not_lt.mpr (hsub_i hmid).2 ((le_max_right _ _).trans_lt hm_gt)
    exact ⟨hca, hbd⟩
  have hgap_disj_K₁ : ∀ i, Ioo (a₁ i) (b₁ i) ∩ K₁ = ∅ := by
    intro i
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hzU, hzK⟩
    exact (hsubU₁ i hzU).2 hzK
  have hv_eq : ∀ i, v i = L - μ₁.real (Iic (a₁ i)) ∧
      v i = μ₁.real (Ici (b₁ i)) - L := by
    intro i
    set m := (a₁ i + b₁ i) / 2
    have hm1 : a₁ i < m := by dsimp [m]; linarith [hlt₁ i]
    have hm2 : m < b₁ i := by dsimp [m]; linarith [hlt₁ i]
    have hIcc_r : K₁ ∩ Icc m d = K₁ ∩ Ici (b₁ i) := by
      ext z
      simp only [mem_inter_iff, mem_Icc, mem_Ici]
      constructor
      · rintro ⟨hzK, hmz, _⟩
        refine ⟨hzK, ?_⟩
        by_contra hlt
        push Not at hlt
        have hz_in : z ∈ Ioo (a₁ i) (b₁ i) := ⟨hm1.trans_le hmz, hlt⟩
        exact (hsubU₁ i hz_in).2 hzK
      · rintro ⟨hzK, hbz⟩
        exact ⟨hzK, hm2.le.trans hbz, (hK₁_sub hzK).2⟩
    have hIcc_l : K₁ ∩ Icc c m = K₁ ∩ Iic (a₁ i) := by
      ext z
      simp only [mem_inter_iff, mem_Icc, mem_Iic]
      constructor
      · rintro ⟨hzK, _, hzm⟩
        refine ⟨hzK, ?_⟩
        by_contra hlt
        push Not at hlt
        have hz_in : z ∈ Ioo (a₁ i) (b₁ i) := ⟨hlt, hzm.trans_lt hm2⟩
        exact (hsubU₁ i hz_in).2 hzK
      · rintro ⟨hzK, hza⟩
        exact ⟨hzK, (hK₁_sub hzK).1, hza.trans hm1.le⟩
    have hv_simp : v i = (1 / 2 : ℝ) * (μ₁.real (Ici (b₁ i)) - μ₁.real (Iic (a₁ i))) := by
      simp only [v, componentVelocity, a₁, b₁]
      rw [hIcc_r, hIcc_l, hμ₁_real_inter, hμ₁_real_inter]
    have hsum_lr : μ₁.real (Iic (a₁ i)) + μ₁.real (Ici (b₁ i)) = 2 * L := by
      have hunion_lr : Iic (a₁ i) ∪ Ici (b₁ i) = (Ioo (a₁ i) (b₁ i))ᶜ := by
        ext z
        simp only [mem_union, mem_Iic, mem_Ici, mem_compl_iff, mem_Ioo, not_and_or, not_lt]
      have hdisj_lr : Disjoint (Iic (a₁ i)) (Ici (b₁ i)) := by
        rw [Set.disjoint_left]; intro z h1 h2; exact not_lt.mpr (h2.trans h1) (hlt₁ i)
      have hm_u := measureReal_union (h₁ := measure_ne_top μ₁ _) (h₂ := measure_ne_top μ₁ _)
        hdisj_lr measurableSet_Ici
      rw [hunion_lr] at hm_u
      have hgap_null : μ₁ (Ioo (a₁ i) (b₁ i)) = 0 := by
        have hsub_compl : Ioo (a₁ i) (b₁ i) ⊆ K₁ᶜ := fun z hz hzK ↦ (hsubU₁ i hz).2 hzK
        exact measure_mono_null hsub_compl hμ₁_compl
      have hcompl_univ : μ₁.real (Ioo (a₁ i) (b₁ i))ᶜ = μ₁.real univ := by
        have hc : μ₁ (Ioo (a₁ i) (b₁ i))ᶜ = μ₁ univ - μ₁ (Ioo (a₁ i) (b₁ i)) :=
          measure_compl measurableSet_Ioo (measure_ne_top μ₁ _)
        rw [hgap_null, tsub_zero] at hc
        simp only [measureReal_def, hc]
      rw [hcompl_univ, hμ₁_univ] at hm_u
      exact hm_u.symm
    constructor <;> linarith
  have hab₀ : ∀ i, a₀ i < b₀ i := fun i ↦ by
    simp only [a₀, b₀]; linarith [hlt₁ i]
  have horder₀ : ∀ {i j : ComponentIndex U₁}, b₁ i ≤ a₁ j → b₀ i ≤ a₀ j := by
    intro i j hij
    have h1 := (hv_eq i).1
    have h2 := (hv_eq j).1
    have hmono_μ : μ₁.real (Iic (a₁ i)) ≤ μ₁.real (Iic (a₁ j)) :=
      measureReal_mono (Iic_subset_Iic.mpr ((hlt₁ i).le.trans hij)) (measure_ne_top μ₁ _)
    simp only [a₀, b₀]
    linarith
  have hdisj₀ : Pairwise fun i j ↦ Disjoint (Ioo (a₀ i) (b₀ i)) (Ioo (a₀ j) (b₀ j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hdisj_ij := hdisj₁ hij
    dsimp only at hdisj_ij
    rw [Set.disjoint_left] at hdisj_ij
    rcases le_or_gt (b₁ i) (a₁ j) with hle1 | hgt1
    · exact not_lt.mpr (horder₀ hle1) (hzj.1.trans hzi.2)
    · have hle2 : b₁ j ≤ a₁ i := by
        by_contra hgt2
        push Not at hgt2
        have hw : max (a₁ i) (a₁ j) < min (b₁ i) (b₁ j) :=
          max_lt (lt_min (hlt₁ i) hgt2) (lt_min hgt1 (hlt₁ j))
        obtain ⟨w, hwa, hwb⟩ := exists_between hw
        exact hdisj_ij ⟨(le_max_left _ _).trans_lt hwa, hwb.trans_le (min_le_left _ _)⟩
          ⟨(le_max_right _ _).trans_lt hwa, hwb.trans_le (min_le_right _ _)⟩
      exact not_lt.mpr (horder₀ hle2) (hzi.1.trans hzj.2)
  have hU₀_sub : U₀ ⊆ Ioo (c - L) (d + L) := by
    rintro z ⟨_, ⟨i, rfl⟩, hzi⟩
    have hca : c - L ≤ a₀ i := by
      have h1 := (hv_eq i).1
      have hnonneg : 0 ≤ μ₁.real (Iic (a₁ i)) := measureReal_nonneg
      simp only [a₀]
      linarith [(hbounds₁ i).1]
    have hbd : b₀ i ≤ d + L := by
      have h2 := (hv_eq i).2
      have hnonneg : 0 ≤ μ₁.real (Ici (b₁ i)) := measureReal_nonneg
      simp only [b₀]
      linarith [(hbounds₁ i).2]
    exact ⟨lt_of_le_of_lt hca hzi.1, lt_of_lt_of_le hzi.2 hbd⟩
  have hU₀_open : IsOpen U₀ := isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hK₀_eq : K₀ = Icc (c - L) (d + L) \ U₀ := rfl
  have hK₀_compact : IsCompact K₀ :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_Icc.sdiff hU₀_open, (Metric.isBounded_Icc (c - L) (d + L)).subset sdiff_subset⟩
  have hvol_U₁ : volume U₁ = ENNReal.ofReal (d - c) := by
    have hpart : Icc c d = U₁ ∪ (Icc c d ∩ K₁) := by
      ext z; simp only [U₁, Set.mem_sdiff, mem_union, mem_inter_iff]; tauto
    have hm : volume (Icc c d) = volume U₁ + volume (Icc c d ∩ K₁) := by
      conv_lhs => rw [hpart]
      exact measure_union (disjoint_sdiff_left.mono_right inter_subset_right)
        (measurableSet_Icc.inter hK₁_compact.measurableSet)
    have hnull2 : volume (Icc c d ∩ K₁) = 0 :=
      measure_mono_null inter_subset_right hK₁_null
    rw [Real.volume_Icc, hnull2, add_zero] at hm
    exact hm.symm
  have hvol_U₀ : volume U₀ = ENNReal.ofReal (d - c) := by
    rw [← hvol_U₁, hunion₁, measure_iUnion hdisj₁ (fun _ ↦ measurableSet_Ioo)]
    dsimp only [U₀]
    rw [measure_iUnion hdisj₀ (fun _ ↦ measurableSet_Ioo)]
    refine tsum_congr fun i ↦ ?_
    have hlen : b₀ i - a₀ i = b₁ i - a₁ i := by simp only [a₀, b₀]; ring
    rw [Real.volume_Ioo, Real.volume_Ioo, hlen]
  have hL_nonneg : 0 ≤ L := by
    have hnonneg : 0 ≤ μ₁.real K₁ := measureReal_nonneg
    linarith
  have hK₀_mass : volume.real K₀ = 2 * L := by
    have hsub_Icc : U₀ ⊆ Icc (c - L) (d + L) := hU₀_sub.trans Ioo_subset_Icc_self
    have hpart : Icc (c - L) (d + L) = K₀ ∪ U₀ := by
      rw [hK₀_eq, sdiff_union_of_subset hsub_Icc]
    have hm : volume (Icc (c - L) (d + L)) = volume K₀ + volume U₀ := by
      conv_lhs => rw [hpart]
      exact measure_union disjoint_sdiff_self_left hU₀_open.measurableSet
    rw [Real.volume_Icc, hvol_U₀] at hm
    have hlen : d + L - (c - L) = (d - c) + 2 * L := by ring
    rw [hlen, ENNReal.ofReal_add (sub_nonneg.mpr hcd) (by linarith)] at hm
    have hfin_K₀ : volume K₀ ≠ ⊤ := hK₀_compact.measure_lt_top.ne
    have hhm := congr_arg ENNReal.toReal hm
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hfin_K₀ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hcd),
      ENNReal.toReal_ofReal (by linarith)] at hhm
    rw [measureReal_def]
    linarith
  have hK₀_sub : K₀ ⊆ Icc (c - L) (d + L) := sdiff_subset
  have hK₀_meas : MeasurableSet K₀ := hK₀_compact.measurableSet
  have hK₀_fin : volume K₀ ≠ ⊤ := hK₀_compact.measure_lt_top.ne
  -- Formula X₁(x) = c + |U₀ ∩ (c - L, x)| on [c - L, d + L]
  have hX₁_eq : ∀ x ∈ Icc (c - L) (d + L),
      limitFlowMap K₀ x = c + volume.real (U₀ ∩ Ioo (c - L) x) := by
    intro x hx
    rw [limitFlowMap_def, initialVelocity_eq_on_Icc hK₀_meas hK₀_sub hK₀_mass hx]
    have hpart : Ioo (c - L) x = (K₀ ∩ Ioo (c - L) x) ∪ (U₀ ∩ Ioo (c - L) x) := by
      ext z
      simp only [hK₀_eq, mem_Ioo, mem_union, mem_inter_iff, Set.mem_sdiff, mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hzU : z ∈ U₀
        · exact Or.inr ⟨hzU, h1, h2⟩
        · exact Or.inl ⟨⟨⟨h1.le, h2.le.trans hx.2⟩, hzU⟩, h1, h2⟩
      · rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;> exact ⟨h1, h2⟩
    have hd : Disjoint (K₀ ∩ Ioo (c - L) x) (U₀ ∩ Ioo (c - L) x) := by
      rw [Set.disjoint_left]; intro z h1 h2; exact h1.1.2 h2.1
    have hm : volume.real (Ioo (c - L) x) =
        volume.real (K₀ ∩ Ioo (c - L) x) + volume.real (U₀ ∩ Ioo (c - L) x) := by
      conv_lhs => rw [hpart]
      exact measureReal_union (h₁ := ne_top_of_le_ne_top hK₀_fin (measure_mono inter_subset_left))
        (h₂ := ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono inter_subset_right))
        hd (hU₀_open.measurableSet.inter measurableSet_Ioo)
    rw [Real.volume_real_Ioo_of_le hx.1] at hm
    linarith
  have hX₁_a₀ : ∀ i, limitFlowMap K₀ (a₀ i) = a₁ i := by
    intro i
    have ha₀_mem : a₀ i ∈ Icc (c - L) (d + L) := by
      have h1 := (hv_eq i).1
      have h2 := (hv_eq i).2
      have hn1 : 0 ≤ μ₁.real (Iic (a₁ i)) := measureReal_nonneg
      have hn2 : 0 ≤ μ₁.real (Ici (b₁ i)) := measureReal_nonneg
      simp only [a₀, b₀] at *
      exact ⟨by linarith [(hbounds₁ i).1], by linarith [(hbounds₁ i).2, hlt₁ i]⟩
    have hU₀_left : U₀ ∩ Ioo (c - L) (a₀ i) =
        ⋃ p : {p : ComponentIndex U₁ // b₁ p ≤ a₁ i}, Ioo (a₀ p.1) (b₀ p.1) := by
      ext z
      simp only [U₀, mem_inter_iff, mem_iUnion, mem_Ioo, Subtype.exists]
      constructor
      · rintro ⟨⟨p, hza, hzb⟩, hcz, hzai⟩
        refine ⟨p, ?_, hza, hzb⟩
        by_contra hgt
        push Not at hgt
        have hle : b₁ i ≤ a₁ p := by
          by_contra hgt2
          push Not at hgt2
          have hdisj_ip := hdisj₁ (fun h : i = p ↦ by subst h; linarith)
          dsimp only at hdisj_ip
          rw [Set.disjoint_left] at hdisj_ip
          have hw : max (a₁ i) (a₁ p) < min (b₁ i) (b₁ p) :=
            max_lt (lt_min (hlt₁ i) hgt) (lt_min hgt2 (hlt₁ p))
          obtain ⟨w, hwa, hwb⟩ := exists_between hw
          exact hdisj_ip ⟨(le_max_left _ _).trans_lt hwa, hwb.trans_le (min_le_left _ _)⟩
            ⟨(le_max_right _ _).trans_lt hwa, hwb.trans_le (min_le_right _ _)⟩
        exact not_lt.mpr (horder₀ hle) (hza.trans (hzai.trans (hab₀ i)))
      · rintro ⟨p, hle, hza, hzb⟩
        have hp_sub := hU₀_sub (mem_iUnion.mpr ⟨p, hza, hzb⟩)
        exact ⟨⟨p, hza, hzb⟩, hp_sub.1, hzb.trans_le (horder₀ hle)⟩
    have hU₁_left : U₁ ∩ Ioo c (a₁ i) =
        ⋃ p : {p : ComponentIndex U₁ // b₁ p ≤ a₁ i}, Ioo (a₁ p.1) (b₁ p.1) := by
      ext z
      simp only [hunion₁, mem_inter_iff, mem_iUnion, mem_Ioo, Subtype.exists]
      constructor
      · rintro ⟨⟨p, hza, hzb⟩, hcz, hzai⟩
        refine ⟨p, ?_, hza, hzb⟩
        by_contra hgt
        push Not at hgt
        have hle : b₁ i ≤ a₁ p := by
          by_contra hgt2
          push Not at hgt2
          have hdisj_ip := hdisj₁ (fun h : i = p ↦ by subst h; linarith)
          dsimp only at hdisj_ip
          rw [Set.disjoint_left] at hdisj_ip
          have hw : max (a₁ i) (a₁ p) < min (b₁ i) (b₁ p) :=
            max_lt (lt_min (hlt₁ i) hgt) (lt_min hgt2 (hlt₁ p))
          obtain ⟨w, hwa, hwb⟩ := exists_between hw
          exact hdisj_ip ⟨(le_max_left _ _).trans_lt hwa, hwb.trans_le (min_le_left _ _)⟩
            ⟨(le_max_right _ _).trans_lt hwa, hwb.trans_le (min_le_right _ _)⟩
        exact not_lt.mpr hle (hza.trans (hzai.trans (hlt₁ i)))
      · rintro ⟨p, hle, hza, hzb⟩
        have hp_sub : Ioo (a₁ p) (b₁ p) ⊆ Ioo c d := by
          intro w hw; exact ⟨(hbounds₁ p).1.trans_lt hw.1, hw.2.trans_le (hbounds₁ p).2⟩
        exact ⟨⟨p, hza, hzb⟩, (hp_sub ⟨hza, hzb⟩).1, hzb.trans_le hle⟩
    have hdisj₀_p : Pairwise fun p₁ p₂ : {p : ComponentIndex U₁ // b₁ p ≤ a₁ i} ↦
        Disjoint (Ioo (a₀ p₁.1) (b₀ p₁.1)) (Ioo (a₀ p₂.1) (b₀ p₂.1)) :=
      fun p₁ p₂ hne ↦ hdisj₀ (Subtype.coe_ne_coe.mpr hne)
    have hdisj₁_p : Pairwise fun p₁ p₂ : {p : ComponentIndex U₁ // b₁ p ≤ a₁ i} ↦
        Disjoint (Ioo (a₁ p₁.1) (b₁ p₁.1)) (Ioo (a₁ p₂.1) (b₁ p₂.1)) :=
      fun p₁ p₂ hne ↦ hdisj₁ (Subtype.coe_ne_coe.mpr hne)
    have hvol_eq : volume (U₀ ∩ Ioo (c - L) (a₀ i)) = volume (U₁ ∩ Ioo c (a₁ i)) := by
      rw [hU₀_left, hU₁_left, measure_iUnion hdisj₀_p (fun _ ↦ measurableSet_Ioo),
        measure_iUnion hdisj₁_p (fun _ ↦ measurableSet_Ioo)]
      refine tsum_congr fun p ↦ ?_
      have hlen : b₀ p.1 - a₀ p.1 = b₁ p.1 - a₁ p.1 := by simp only [a₀, b₀]; ring
      rw [Real.volume_Ioo, Real.volume_Ioo, hlen]
    have hvol_U₁_left : volume.real (U₁ ∩ Ioo c (a₁ i)) = a₁ i - c := by
      have hpart : Ioo c (a₁ i) = (U₁ ∩ Ioo c (a₁ i)) ∪ (K₁ ∩ Ioo c (a₁ i)) := by
        ext z; simp only [U₁, Set.mem_sdiff, mem_union, mem_inter_iff, mem_Icc, mem_Ioo]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hzK : z ∈ K₁
          · exact Or.inr ⟨hzK, h1, h2⟩
          · exact Or.inl ⟨⟨⟨h1.le,
              h2.le.trans ((hlt₁ i).le.trans (hbounds₁ i).2)⟩, hzK⟩, h1, h2⟩
        · rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;> exact ⟨h1, h2⟩
      have hm : volume (Ioo c (a₁ i)) =
          volume (U₁ ∩ Ioo c (a₁ i)) + volume (K₁ ∩ Ioo c (a₁ i)) := by
        conv_lhs => rw [hpart]
        exact measure_union (disjoint_sdiff_left.mono inter_subset_left inter_subset_left)
          (hK₁_compact.measurableSet.inter measurableSet_Ioo)
      have hnull_k : volume (K₁ ∩ Ioo c (a₁ i)) = 0 :=
        measure_mono_null inter_subset_left hK₁_null
      rw [Real.volume_Ioo, hnull_k, add_zero] at hm
      rw [measureReal_def, ← hm, ENNReal.toReal_ofReal (sub_nonneg.mpr (hbounds₁ i).1)]
    rw [hX₁_eq (a₀ i) ha₀_mem, measureReal_def, hvol_eq, ← measureReal_def, hvol_U₁_left]
    ring
  have hX₁_on_gap : ∀ i, ∀ x ∈ Icc (a₀ i) (b₀ i), limitFlowMap K₀ x = x + v i := by
    intro i x hx
    have hgap_sub_U₀ : Ioo (a₀ i) (b₀ i) ⊆ U₀ := subset_iUnion (fun j ↦ Ioo (a₀ j) (b₀ j)) i
    have hgap_disj_K₀ : Ioo (a₀ i) (b₀ i) ⊆ K₀ᶜ := fun z hz hzK ↦ hzK.2 (hgap_sub_U₀ hz)
    have hIoo_sub : Ioo (a₀ i) x ⊆ K₀ᶜ := (Ioo_subset_Ioo_right hx.2).trans hgap_disj_K₀
    have h1 := initialVelocity_sub_eq hK₀_meas hK₀_fin hx.1
    have hdiff : (K₀ ∩ Ioc (a₀ i) x) \ {x} = K₀ ∩ Ioo (a₀ i) x := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioo]
      constructor
      · rintro ⟨⟨hz, haz, hzx⟩, hne⟩; exact ⟨hz, haz, lt_of_le_of_ne hzx hne⟩
      · rintro ⟨hz, haz, hzx⟩; exact ⟨⟨hz, haz, hzx.le⟩, hzx.ne⟩
    have hnull_k : K₀ ∩ Ioo (a₀ i) x = ∅ := by
      rw [eq_empty_iff_forall_notMem]; rintro z ⟨hzK, hz⟩; exact hIoo_sub hz hzK
    have hvol_eq : volume.real (K₀ ∩ Ioc (a₀ i) x) = volume.real (K₀ ∩ Ioo (a₀ i) x) := by
      rw [← hdiff, measureReal_def, measureReal_def, measure_sdiff_null (measure_singleton x)]
    rw [hvol_eq, hnull_k, measureReal_empty] at h1
    have hv_x : initialVelocity K₀ x = initialVelocity K₀ (a₀ i) := by linarith
    have ha₀_eq := hX₁_a₀ i
    simp only [limitFlowMap_def, a₀] at ha₀_eq ⊢
    linarith
  have hX₁_b₀ : ∀ i, limitFlowMap K₀ (b₀ i) = b₁ i := by
    intro i
    rw [hX₁_on_gap i (b₀ i) (right_mem_Icc.mpr (hab₀ i).le)]
    simp only [b₀]; ring
  have hX₁_U₀ : limitFlowMap K₀ '' U₀ = U₁ := by
    rw [hunion₁]
    dsimp only [U₀]
    rw [image_iUnion]
    refine iUnion_congr fun i ↦ ?_
    ext y
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hxa, hxb⟩, rfl⟩
      rw [hX₁_on_gap i x ⟨hxa.le, hxb.le⟩]
      simp only [a₀, b₀] at hxa hxb
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hya, hyb⟩
      refine ⟨y - v i, ?_, ?_⟩
      · simp only [a₀, b₀]; exact ⟨by linarith, by linarith⟩
      · rw [hX₁_on_gap i (y - v i) (by simp only [a₀, b₀]; exact ⟨by linarith, by linarith⟩)]
        ring
  have hX₁_a : limitFlowMap K₀ (c - L) = c := by
    rw [limitFlowMap_def, initialVelocity_of_le_left hK₀_sub hK₀_mass le_rfl]
    ring
  have hX₁_b : limitFlowMap K₀ (d + L) = d := by
    rw [limitFlowMap_def, initialVelocity_of_ge_right hK₀_sub hK₀_mass le_rfl]
    ring
  have hX₁_Icc : limitFlowMap K₀ '' Icc (c - L) (d + L) = Icc c d := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hmono := limitFlowMap_monotone hK₀_meas hK₀_fin
      exact ⟨hX₁_a ▸ hmono hx.1, hX₁_b ▸ hmono hx.2⟩
    · have hcont : ContinuousOn (limitFlowMap K₀) (Icc (c - L) (d + L)) :=
        (limitFlowMap_continuous hK₀_meas hK₀_fin).continuousOn
      have hcd_sub : Icc (limitFlowMap K₀ (c - L)) (limitFlowMap K₀ (d + L)) ⊆
          limitFlowMap K₀ '' Icc (c - L) (d + L) :=
        intermediate_value_Icc (by linarith) hcont
      rwa [hX₁_a, hX₁_b] at hcd_sub
  -- 1. Skeleton equality: X₁(K₀) = K₁
  have hskel : skeleton K₀ = K₁ := by
    apply Subset.antisymm
    · rintro _ ⟨x, hxK₀, rfl⟩
      have hxIcc : limitFlowMap K₀ x ∈ Icc c d :=
        hX₁_Icc ▸ mem_image_of_mem _ (hK₀_sub hxK₀)
      by_contra hxK₁
      have hxU₁ : limitFlowMap K₀ x ∈ U₁ := ⟨hxIcc, hxK₁⟩
      rw [hunion₁] at hxU₁
      obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := hxU₁
      have hmono := limitFlowMap_monotone hK₀_meas hK₀_fin
      have hxa : a₀ i ≤ x := by
        by_contra hlt
        push Not at hlt
        have hle := hmono hlt.le
        rw [hX₁_a₀ i] at hle
        exact not_lt.mpr hle hxi.1
      have hxb : x ≤ b₀ i := by
        by_contra hlt
        push Not at hlt
        have hle := hmono hlt.le
        rw [hX₁_b₀ i] at hle
        exact not_lt.mpr hle hxi.2
      rcases eq_or_lt_of_le hxa with rfl | hgt1
      · rw [hX₁_a₀ i] at hxi
        exact (lt_irrefl _ hxi.1).elim
      · rcases eq_or_lt_of_le hxb with rfl | hlt2
        · rw [hX₁_b₀ i] at hxi
          exact (lt_irrefl _ hxi.2).elim
        · exact hxK₀.2 (mem_iUnion.mpr ⟨i, hgt1, hlt2⟩)
    · intro y hyK₁
      have hyIcc : y ∈ Icc c d := hK₁_sub hyK₁
      rw [← hX₁_Icc] at hyIcc
      obtain ⟨x, hxIcc, rfl⟩ := hyIcc
      refine ⟨x, ⟨hxIcc, ?_⟩, rfl⟩
      intro hxU₀
      have hyU₁ : limitFlowMap K₀ x ∈ U₁ := hX₁_U₀ ▸ mem_image_of_mem _ hxU₀
      exact hyU₁.2 hyK₁
  -- 2. Pushforward identity: (volume.restrict K₀).map X₁ = μ₁
  have hmap_eq : (volume.restrict K₀).map (limitFlowMap K₀) = μ₁ := by
    have hcont := limitFlowMap_continuous hK₀_meas hK₀_fin
    have hfin_map : IsFiniteMeasure ((volume.restrict K₀).map (limitFlowMap K₀)) :=
      ⟨by
        rw [Measure.map_apply hcont.measurable MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact hK₀_fin.lt_top⟩
    -- Key CDF agreement on every gap interval (a₁ i, b₁ i)
    have hcdf_gap : ∀ i, ∀ y ∈ Ioo (a₁ i) (b₁ i),
        ((volume.restrict K₀).map (limitFlowMap K₀)).real (Iic y) = μ₁.real (Iic y) := by
      intro i y hy
      have hpre : K₀ ∩ limitFlowMap K₀ ⁻¹' Iic y = K₀ ∩ Iic (a₀ i) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic]
        constructor
        · rintro ⟨hxK₀, hxy⟩
          refine ⟨hxK₀, ?_⟩
          by_contra hgt
          push Not at hgt
          have hxb : b₀ i ≤ x := by
            by_contra hlt
            push Not at hlt
            exact hxK₀.2 (mem_iUnion.mpr ⟨i, hgt, hlt⟩)
          have hle := limitFlowMap_monotone hK₀_meas hK₀_fin hxb
          rw [hX₁_b₀ i] at hle
          linarith [hy.2]
        · rintro ⟨hxK₀, hxa⟩
          refine ⟨hxK₀, ?_⟩
          have hle := limitFlowMap_monotone hK₀_meas hK₀_fin hxa
          rw [hX₁_a₀ i] at hle
          linarith [hy.1]
      have hK₀_left : volume.real (K₀ ∩ Iic (a₀ i)) = μ₁.real (Iic (a₁ i)) := by
        have ha₀_mem : a₀ i ∈ Icc (c - L) (d + L) := by
          have h1 := (hv_eq i).1
          have h2 := (hv_eq i).2
          have hn1 : 0 ≤ μ₁.real (Iic (a₁ i)) := measureReal_nonneg
          have hn2 : 0 ≤ μ₁.real (Ici (b₁ i)) := measureReal_nonneg
          simp only [a₀, b₀] at *
          exact ⟨by linarith [(hbounds₁ i).1], by linarith [(hbounds₁ i).2, hlt₁ i]⟩
        have hvel := initialVelocity_eq_on_Icc hK₀_meas hK₀_sub hK₀_mass ha₀_mem
        have ha₀_eq := hX₁_a₀ i
        simp only [limitFlowMap_def, hvel, a₀] at ha₀_eq
        have hIic_Ioo : K₀ ∩ Iic (a₀ i) =
            (K₀ ∩ Ioo (c - L) (a₀ i)) ∪ (K₀ ∩ ({c - L, a₀ i} : Set ℝ)) := by
          ext z
          simp only [mem_inter_iff, mem_Iic, mem_union, mem_Ioo, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨hzK₀, hza⟩
            rcases eq_or_lt_of_le (hK₀_sub hzK₀).1 with hcz | hcz
            · exact Or.inr ⟨hzK₀, Or.inl hcz.symm⟩
            · rcases eq_or_lt_of_le hza with rfl | hlt
              · exact Or.inr ⟨hzK₀, Or.inr rfl⟩
              · exact Or.inl ⟨hzK₀, hcz, hlt⟩
          · rintro (⟨hzK₀, _, hlt⟩ | ⟨hzK₀, hcz | rfl⟩)
            · exact ⟨hzK₀, hlt.le⟩
            · subst hcz; exact ⟨hzK₀, ha₀_mem.1⟩
            · exact ⟨hzK₀, le_rfl⟩
        have hnull_pair_vol : volume (K₀ ∩ ({c - L, a₀ i} : Set ℝ)) = 0 :=
          measure_mono_null inter_subset_right
            (measure_union_null (measure_singleton _) (measure_singleton _))
        have hdisj_pair : Disjoint (K₀ ∩ Ioo (c - L) (a₀ i)) (K₀ ∩ ({c - L, a₀ i} : Set ℝ)) := by
          rw [Set.disjoint_left]
          rintro z ⟨_, h1, h2⟩ ⟨_, hz_pair⟩
          simp only [mem_insert_iff, mem_singleton_iff] at hz_pair
          rcases hz_pair with rfl | rfl
          · exact (lt_irrefl _ h1).elim
          · exact (lt_irrefl _ h2).elim
        have hm_left : volume.real (K₀ ∩ Iic (a₀ i)) = volume.real (K₀ ∩ Ioo (c - L) (a₀ i)) := by
          simp only [measureReal_def, hIic_Ioo]
          rw [measure_union hdisj_pair
            (hK₀_meas.inter ((measurableSet_singleton _).union (measurableSet_singleton _))),
            hnull_pair_vol, add_zero]
        have h1 := (hv_eq i).1
        linarith
      have hμ₁_gap : μ₁.real (Iic y) = μ₁.real (Iic (a₁ i)) := by
        have hpart : Iic y = Iic (a₁ i) ∪ Ioc (a₁ i) y :=
          (Iic_union_Ioc_eq_Iic hy.1.le).symm
        have hnull_Ioc : μ₁ (Ioc (a₁ i) y) = 0 := by
          have hsub_compl : Ioc (a₁ i) y ⊆ K₁ᶜ := fun z hz hzK ↦
            (hsubU₁ i ⟨hz.1, hz.2.trans_lt hy.2⟩).2 hzK
          exact measure_mono_null hsub_compl hμ₁_compl
        rw [hpart, measureReal_union (h₁ := measure_ne_top μ₁ _) (h₂ := measure_ne_top μ₁ _)
          (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
        simp [measureReal_def, hnull_Ioc]
      rw [measureReal_def, Measure.map_apply hcont.measurable measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage hcont.measurable), inter_comm,
        hpre, ← measureReal_def, hK₀_left, hμ₁_gap]
    have hIic_eq : ∀ y : ℝ,
        ((volume.restrict K₀).map (limitFlowMap K₀)) (Iic y) = μ₁ (Iic y) := by
      intro y
      rcases lt_or_ge y c with hyc | hcy
      · have hdisj_y : K₀ ∩ limitFlowMap K₀ ⁻¹' Iic y = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          rintro x ⟨hxK₀, hxy⟩
          have hle := limitFlowMap_monotone hK₀_meas hK₀_fin (hK₀_sub hxK₀).1
          rw [hX₁_a] at hle
          exact not_lt.mpr (hle.trans hxy) hyc
        have hsub_c : Iic y ⊆ K₁ᶜ := fun z hz hzK ↦
          not_lt.mpr ((hK₁_sub hzK).1.trans hz) hyc
        rw [Measure.map_apply hcont.measurable measurableSet_Iic,
          Measure.restrict_apply (measurableSet_Iic.preimage hcont.measurable), inter_comm,
          hdisj_y, measure_empty, measure_mono_null hsub_c hμ₁_compl]
      · rcases le_or_gt d y with hdy | hyd
        · have hsub_y : K₀ ⊆ limitFlowMap K₀ ⁻¹' Iic y := by
            intro x hxK₀
            have hle := limitFlowMap_monotone hK₀_meas hK₀_fin (hK₀_sub hxK₀).2
            rw [hX₁_b] at hle
            exact hle.trans hdy
          have hK₁_le : K₁ ⊆ Iic y := fun z hzK ↦ (hK₁_sub hzK).2.trans hdy
          have hμ₁_y : μ₁ (Iic y) = μ₁ K₁ := by
            refine le_antisymm ?_ (measure_mono hK₁_le)
            have hc := measure_compl hK₁_compact.measurableSet (measure_ne_top μ₁ _)
            rw [hμ₁_compl] at hc
            exact (measure_mono (subset_univ _)).trans (tsub_eq_zero_iff_le.mp hc.symm)
          have hvol_K₀ : volume K₀ = ENNReal.ofReal (2 * L) := by
            rw [← hK₀_mass, measureReal_def, ENNReal.ofReal_toReal hK₀_fin]
          rw [Measure.map_apply hcont.measurable measurableSet_Iic,
            Measure.restrict_apply (measurableSet_Iic.preimage hcont.measurable), inter_comm,
            inter_eq_left.mpr hsub_y, hμ₁_y, hvol_K₀, ← hμ₁_mass, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top μ₁ _)]
        · by_cases hyU₁ : y ∈ U₁
          · rw [hunion₁] at hyU₁
            obtain ⟨_, ⟨i, rfl⟩, hyi⟩ := hyU₁
            have hr := hcdf_gap i y hyi
            simp only [measureReal_def] at hr
            exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hr
          · -- y ∈ K₁ with c ≤ y < d: approximate y from the right by points in U₁
            have hex_gap : ∀ u, y < u → u ≤ d → ∃ z ∈ U₁, y < z ∧ z < u := by
              intro u hyu hud
              by_contra hno
              push Not at hno
              have hIoo_sub_K₁ : Ioo y u ⊆ K₁ := by
                intro z hz
                by_contra hzK
                exact not_lt.mpr (hno z ⟨⟨hcy.trans hz.1.le, hz.2.le.trans hud⟩, hzK⟩ hz.1) hz.2
              have hpos : (0 : ENNReal) < volume (Ioo y u) := by
                rw [Real.volume_Ioo]
                exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hyu)
              exact not_le.mpr hpos ((measure_mono hIoo_sub_K₁).trans_eq hK₁_null)
            have hseq : ∃ w : ℕ → ℝ, StrictAnti w ∧ (∀ n, y < w n) ∧ (∀ n, w n ∈ U₁) ∧
                Tendsto w atTop (𝓝 y) := by
              have h0 := hex_gap (min d (y + 1)) (lt_min hyd (by linarith)) (min_le_left _ _)
              choose z0 hz0U hz0_gt hz0_lt using h0
              have hstep : ∀ (n : ℕ) (p : {x : ℝ // x ∈ U₁ ∧ y < x}),
                  ∃ q : {x : ℝ // x ∈ U₁ ∧ y < x}, q.1 < p.1 ∧ q.1 < y + 1 / (n + 2 : ℝ) := by
                intro n p
                let u := min (min p.1 d) (y + 1 / (n + 2 : ℝ))
                have hu_pos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
                have hu_gt : y < u := lt_min (lt_min p.2.2 hyd) (by linarith)
                have hu_le : u ≤ d := (min_le_left _ _).trans (min_le_right _ _)
                obtain ⟨q, hqU, hq_gt, hq_lt⟩ := hex_gap u hu_gt hu_le
                exact ⟨⟨q, hqU, hq_gt⟩, hq_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
                  hq_lt.trans_le (min_le_right _ _)⟩
              choose step hstep_lt hstep_rate using hstep
              let p : ℕ → {x : ℝ // x ∈ U₁ ∧ y < x} :=
                Nat.rec ⟨z0, hz0U, hz0_gt⟩ fun n prev ↦ step n prev
              let w : ℕ → ℝ := fun n ↦ (p n).1
              have hw_anti : StrictAnti w :=
                strictAnti_nat_of_succ_lt fun n ↦ hstep_lt n (p n)
              have hw_gt : ∀ n, y < w n := fun n ↦ (p n).2.2
              have hw_U : ∀ n, w n ∈ U₁ := fun n ↦ (p n).2.1
              have hw_ub : ∀ n, w n ≤ y + 1 / (n + 1 : ℝ) := by
                intro n
                cases n with
                | zero =>
                  have := hz0_lt.trans_le (min_le_right _ _)
                  simpa [w, p] using this.le
                | succ n =>
                  have h1 := hstep_rate n (p n)
                  have h2 : y + 1 / (n + 2 : ℝ) = y + 1 / ((n + 1 : ℕ) + 1 : ℝ) := by
                    push_cast; ring
                  exact h1.le.trans_eq h2
              have ht_ub : Tendsto (fun n : ℕ ↦ y + 1 / (n + 1 : ℝ)) atTop (𝓝 y) := by
                simpa using tendsto_const_nhds.add
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              have hw_tendsto : Tendsto w atTop (𝓝 y) :=
                tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_ub
                  (fun n ↦ (hw_gt n).le) hw_ub
              exact ⟨w, hw_anti, hw_gt, hw_U, hw_tendsto⟩
            obtain ⟨w, hw_anti, hw_gt, hw_U, hw_tendsto⟩ := hseq
            have hInter_eq : (⋂ n : ℕ, Iic (w n)) = Iic y := by
              ext z
              simp only [mem_iInter, mem_Iic]
              exact ⟨fun h ↦ ge_of_tendsto' hw_tendsto h,
                fun hzy n ↦ hzy.trans (hw_gt n).le⟩
            have h_agree : ∀ n : ℕ,
                ((volume.restrict K₀).map (limitFlowMap K₀)) (Iic (w n)) = μ₁ (Iic (w n)) := by
              intro n
              have hwn := hw_U n
              rw [hunion₁] at hwn
              obtain ⟨_, ⟨i, rfl⟩, hwi⟩ := hwn
              have hr := hcdf_gap i (w n) hwi
              simp only [measureReal_def] at hr
              exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hr
            have ht1 : Tendsto
                (fun n ↦ ((volume.restrict K₀).map (limitFlowMap K₀)) (Iic (w n)))
                atTop (𝓝 (((volume.restrict K₀).map (limitFlowMap K₀)) (Iic y))) := by
              rw [← hInter_eq]
              exact tendsto_measure_iInter_atTop
                (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
                (fun _ _ hmn ↦ Iic_subset_Iic.mpr (hw_anti.antitone hmn))
                ⟨0, measure_ne_top _ _⟩
            have ht2 : Tendsto (fun n ↦ μ₁ (Iic (w n))) atTop (𝓝 (μ₁ (Iic y))) := by
              rw [← hInter_eq]
              exact tendsto_measure_iInter_atTop
                (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
                (fun _ _ hmn ↦ Iic_subset_Iic.mpr (hw_anti.antitone hmn))
                ⟨0, measure_ne_top _ _⟩
            simp_rw [h_agree] at ht1
            exact tendsto_nhds_unique ht1 ht2
    exact Measure.ext_of_Iic ((volume.restrict K₀).map (limitFlowMap K₀)) μ₁ hIic_eq
  refine ⟨hK₀_compact, hK₀_mass, hK₀_meas, hK₀_fin, hskel, ?_⟩
  have hlim_eq : limitFiniteMeasure K₀ hK₀_meas hK₀_fin = ⟨μ₁, inferInstance⟩ := by
    apply FiniteMeasure.toMeasure_injective
    simp only [limitFiniteMeasure_toMeasure, FiniteMeasure.toMeasure_mk, hmap_eq]
  rw [← hlim_eq]
  exact tendsto_evolvingFiniteMeasure hK₀_meas hK₀_fin

/-- Intended-domain instantiation of `thm_skeleton_compact` on the two-point compact null set
$K_1 = \{0, 2\}$ ($[c, d] = [0, 2]$) endowed with the unequal finite Borel measure
$\mu_1 = 3\delta_0 + \delta_2$ ($L = 2$), confirming joint hypothesis satisfaction and producing a
compact initial patch $K_0$ with $|K_0| = 4$ and skeleton $X_1(K_0) = \{0, 2\}$. -/
theorem nonvacuity_two_point_compact :
    let K₁ : Set ℝ := {0, 2}
    let μ₁ : Measure ℝ := (3 : ENNReal) • Measure.dirac 0 + (1 : ENNReal) • Measure.dirac 2
    let K₀ := reconstructedCompactSet μ₁ K₁ 0 2 2
    IsCompact K₀ ∧ volume.real K₀ = 4 ∧ skeleton K₀ = K₁ := by
  intro K₁ μ₁ K₀
  have hK₁_compact : IsCompact K₁ := isCompact_singleton.union isCompact_singleton
  have hK₁_ne : K₁.Nonempty := ⟨0, mem_insert _ _⟩
  have hK₁_null : volume K₁ = 0 :=
    measure_union_null (measure_singleton _) (measure_singleton _)
  have hc : (0 : ℝ) = sInf K₁ := by
    refine le_antisymm (le_csInf hK₁_ne ?_) (csInf_le hK₁_compact.bddBelow (mem_insert _ _))
    rintro z (rfl | rfl) <;> norm_num
  have hd : (2 : ℝ) = sSup K₁ := by
    refine le_antisymm (le_csSup hK₁_compact.bddAbove (mem_insert_of_mem _ (mem_singleton _)))
      (csSup_le hK₁_ne ?_)
    rintro z (rfl | rfl) <;> norm_num
  have hfin_μ₁ : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    simp [μ₁]
  have hμ₁_supp : μ₁.support = K₁ := by
    ext x
    rw [← not_iff_not, Measure.notMem_support_iff, Filter.eventually_smallSets]
    simp only [K₁, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · rintro ⟨S, hS_nhds, hS_zero⟩
      have hxS : x ∈ S := mem_of_mem_nhds hS_nhds
      have hxx : μ₁ {x} = 0 := hS_zero {x} (singleton_subset_iff.mpr hxS)
      refine ⟨?_, ?_⟩
      · rintro rfl; simp [μ₁] at hxx
      · rintro rfl; simp [μ₁] at hxx
    · rintro ⟨hx0, hx2⟩
      refine ⟨({0, 2} : Set ℝ)ᶜ, ?_, fun U hU ↦ ?_⟩
      · exact ((isClosed_singleton.union isClosed_singleton).isOpen_compl).mem_nhds
          (by simp [hx0, hx2])
      · have h0 : (0 : ℝ) ∉ U := fun h ↦ hU h (by simp)
        have h2 : (2 : ℝ) ∉ U := fun h ↦ hU h (by simp)
        simp [μ₁, h0, h2]
  have hμ₁_mass : μ₁.real K₁ = 2 * 2 := by
    simp [μ₁, K₁, measureReal_def]
    norm_num
  obtain ⟨hcomp, hmass, _, _, hskel, _⟩ :=
    thm_skeleton_compact K₁ hK₁_compact hK₁_ne hK₁_null hc hd μ₁ hμ₁_supp hμ₁_mass
  exact ⟨hcomp, by linarith, hskel⟩

end Papers.arxiv_2112_14095

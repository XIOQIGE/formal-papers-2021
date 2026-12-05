module

public import PaperLib.LinearAlgebra.Matrix.IntegerLattice
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2110_02893.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Henk, Stefan Kuhlmann, Robert
   Weismantel, "On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases",
   arXiv:2110.02893, https://arxiv.org/abs/2110.02893, DOI: https://doi.org/10.1137/21m145416x.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Lattice Width and Facet Width Relation (Proposition 1.8 and Corollary 1.9)

Formalization of Subsection 1.2 (Proposition 1.8 `\label{proprelationwidth}` and Corollary 1.9
`\label{cordelta=1rel}`) from Henk–Kuhlmann–Weismantel (`arXiv:2110.02893`, *SIAM J. Discrete
Math.* 2022) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

/-! ### Proposition 1.8 and Corollary 1.9 -/

section WidthRelation

/-- Conic Carathéodory theorem: any conic combination of finitely many vectors in `Fin n → ℝ`
can be rewritten as a strictly positive linear combination of a linearly independent subset. -/
private lemma conic_caratheodory {m n : ℕ} (f : Fin m → Fin n → ℝ) (a : Fin n → ℝ) :
    ∀ (k : ℕ) (S : Finset (Fin m)) (c : Fin m → ℝ),
      S.card ≤ k → (∀ i ∈ S, 0 ≤ c i) → (∑ i ∈ S, c i • f i = a) →
      ∃ (T : Finset (Fin m)) (μ : Fin m → ℝ),
        T ⊆ S ∧ (∀ i ∈ T, 0 < μ i) ∧ LinearIndependent ℝ (fun i : T ↦ f i.1) ∧
          ∑ i ∈ T, μ i • f i = a := by
  intro k
  induction k with
  | zero =>
    intro S c hcard _ hsum
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨∅, c, Finset.Subset.rfl, fun _ h ↦ by simp at h, linearIndependent_empty_type, hsum⟩
  | succ k ih =>
    intro S c hcard hc_nn hsum
    let S' : Finset (Fin m) := S.filter fun i ↦ 0 < c i
    have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
    have hsum' : ∑ i ∈ S', c i • f i = a := by
      rw [← hsum]
      refine Finset.sum_subset hS'_sub fun i hiS hiS' ↦ ?_
      have hle : c i ≤ 0 := by
        by_contra hlt
        exact hiS' (Finset.mem_filter.mpr ⟨hiS, lt_of_not_ge hlt⟩)
      rw [le_antisymm hle (hc_nn i hiS), zero_smul]
    by_cases hli : LinearIndependent ℝ (fun i : S' ↦ f i.1)
    · exact ⟨S', c, hS'_sub, fun i hi ↦ (Finset.mem_filter.mp hi).2, hli, hsum'⟩
    · rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨g₀, hg₀_sum, i₁, hi₁⟩ := hli
      let g : S' → ℝ := if 0 < g₀ i₁ then g₀ else -g₀
      have hg_sum : ∑ i : S', g i • f i.1 = 0 := by
        dsimp [g]
        split_ifs
        · exact hg₀_sum
        · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
          exact neg_eq_zero.mpr hg₀_sum
      have hg_pos : 0 < g i₁ := by
        dsimp [g]
        split_ifs with h
        · exact h
        · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hi₁)
      let Spos : Finset S' := Finset.univ.filter fun i : S' ↦ 0 < g i
      have hSpos_ne : Spos.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_pos⟩⟩
      obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
        Spos.exists_min_image (fun i : S' ↦ c i.1 / g i) hSpos_ne
      have hi₀_g : 0 < g i₀ := (Finset.mem_filter.mp hi₀_mem).2
      have hi₀_c : 0 < c i₀.1 := (Finset.mem_filter.mp i₀.2).2
      let t₀ : ℝ := c i₀.1 / g i₀
      have ht₀_nn : 0 ≤ t₀ := (div_pos hi₀_c hi₀_g).le
      let d : Fin m → ℝ := fun j ↦ if hj : j ∈ S' then g ⟨j, hj⟩ else 0
      let c' : Fin m → ℝ := fun j ↦ c j - t₀ * d j
      have hc'_nn : ∀ j ∈ S'.erase i₀.1, 0 ≤ c' j := fun j hj ↦ by
        have hj' : j ∈ S' := Finset.mem_of_mem_erase hj
        have hc_j : 0 < c j := (Finset.mem_filter.mp hj').2
        have hdj : d j = g ⟨j, hj'⟩ := by simp [d, hj']
        dsimp [c']
        rw [hdj]
        by_cases hgj : 0 < g ⟨j, hj'⟩
        · have hle : t₀ ≤ c j / g ⟨j, hj'⟩ :=
            hi₀_min ⟨j, hj'⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgj⟩)
          exact sub_nonneg.mpr ((le_div_iff₀ hgj).mp hle)
        · have hgle : g ⟨j, hj'⟩ ≤ 0 := le_of_not_gt hgj
          have hmul : t₀ * g ⟨j, hj'⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht₀_nn hgle
          linarith
      have hc'_i0 : c' i₀.1 = 0 := by
        have hdi : d i₀.1 = g i₀ := by simp [d, i₀.2]
        dsimp [c', t₀]
        rw [hdi, div_mul_cancel₀ _ hi₀_g.ne', sub_self]
      have hd_sum : ∑ j ∈ S', d j • f j = 0 := by
        rw [← Finset.sum_attach S' (fun j ↦ d j • f j)]
        simpa [d] using hg_sum
      have hsum_erase : ∑ j ∈ S'.erase i₀.1, c' j • f j = a := by
        rw [Finset.sum_erase_eq_sub i₀.2, hc'_i0, zero_smul, sub_zero]
        have hsplit : ∑ j ∈ S', c' j • f j =
            ∑ j ∈ S', c j • f j - t₀ • ∑ j ∈ S', d j • f j := by
          simp only [c', sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
        rw [hsplit, hsum', hd_sum, smul_zero, sub_zero]
      have hcard_lt : (S'.erase i₀.1).card ≤ k := by
        have hlt : (S'.erase i₀.1).card < S'.card := Finset.card_erase_lt_of_mem i₀.2
        have hle : S'.card ≤ S.card := Finset.card_le_card hS'_sub
        omega
      obtain ⟨T, μ, hT_sub, hμ_pos, hT_li, hT_sum⟩ :=
        ih (S'.erase i₀.1) c' hcard_lt hc'_nn hsum_erase
      exact ⟨T, μ, hT_sub.trans ((Finset.erase_subset _ _).trans hS'_sub), hμ_pos, hT_li, hT_sum⟩

/-- Extending a linearly independent subset of rows of a full-column-rank integer matrix `A`
to an invertible `n × n` submatrix `A.submatrix e id`. -/
private lemma exists_det_submatrix_ne_zero_extending {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) (T : Finset (Fin m))
    (hT : LinearIndependent ℝ (fun i : T ↦ (A.map (Int.cast : ℤ → ℝ)).row i.1)) :
    ∃ e : Fin n ↪ Fin m, (T : Set (Fin m)) ⊆ Set.range e ∧ (A.submatrix e id).det ≠ 0 := by
  classical
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hT_on : LinearIndepOn ℝ A_R.row (T : Set (Fin m)) := hT
  let B : Set (Fin m) := hT_on.extend (Set.subset_univ (T : Set (Fin m)))
  have hB_li : LinearIndepOn ℝ A_R.row B := hT_on.linearIndepOn_extend _
  have hspan_top : Submodule.span ℝ (A_R.row '' B) = ⊤ := by
    rw [hT_on.span_image_extend_eq_span_image, Set.image_univ]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank_eq_finrank_span_row, hr, Module.finrank_fin_fun]
  have hB_fin : B.Finite := Set.toFinite B
  let _ : Fintype B := hB_fin.fintype
  have hli_B : LinearIndependent ℝ (fun i : B ↦ A_R.row i.1) := hB_li.linearIndependent
  have hcard : Fintype.card B = n := by
    have hrange : Set.range (fun i : B ↦ A_R.row i.1) = A_R.row '' B := by
      ext y; simp
    have h1 := linearIndependent_iff_card_eq_finrank_span.mp hli_B
    rw [hrange] at h1
    change Fintype.card B = Module.finrank ℝ (Submodule.span ℝ (A_R.row '' B)) at h1
    rw [h1, hspan_top, finrank_top, Module.finrank_fin_fun]
  let eqv : Fin n ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  let e : Fin n ↪ Fin m := eqv.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨e, fun i hi ↦ ?_, fun hdet0 ↦ ?_⟩
  · have hiB : i ∈ B := hT_on.subset_extend (Set.subset_univ (T : Set (Fin m))) hi
    exact ⟨eqv.symm ⟨i, hiB⟩, by simp [e]⟩
  · have hdetR : ((A_R.submatrix e id)ᵀ).det = 0 := by
      rw [Matrix.det_transpose, show A_R.submatrix e id =
        (Int.castRingHom ℝ).mapMatrix (A.submatrix e id) by ext; simp [A_R],
        ← RingHom.map_det, hdet0, map_zero]
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetR
    have hv_sum : ∑ j : Fin n, v j • A_R.row (eqv j).1 = 0 := by
      ext k
      have hk := congrFun hv_eq k
      simpa [Matrix.mulVec, dotProduct, e, mul_comm] using hk
    have hB_li_fin : LinearIndependent ℝ (fun j : Fin n ↦ A_R.row (eqv j).1) :=
      LinearIndependent.comp hli_B eqv eqv.injective
    exact hv_ne (funext fun j ↦ linearIndependent_iff'.mp hB_li_fin Finset.univ v
      (by simpa using hv_sum) j (Finset.mem_univ j))

/-- Key directional lower bound for Proposition 1.8: for every nonzero `a : Fin n → ℤ`,
`facetWidth A b ≤ A.maxFullColMinor * singleWidth a P`. -/
private lemma facetWidth_le_maxFullColMinor_mul_singleWidth {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hbdd : Bornology.IsBounded (polyhedron (A.map (Int.cast : ℤ → ℝ)) b))
    (hne : (polyhedron (A.map (Int.cast : ℤ → ℝ)) b).Nonempty)
    (hfacets : ∀ i : Fin m, IsFacetRow A b i) {a : Fin n → ℤ} (ha : a ≠ 0) :
    facetWidth A b ≤
      (A.maxFullColMinor : ℝ) *
        singleWidth (fun j ↦ (a j : ℝ)) (polyhedron (A.map (Int.cast : ℤ → ℝ)) b) := by
  classical
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let P : Set (Fin n → ℝ) := polyhedron A_R b
  let aR : Fin n → ℝ := fun j ↦ (a j : ℝ)
  have haR : aR ≠ 0 := fun h0 ↦ ha (funext fun j ↦ Int.cast_eq_zero.mp (congrFun h0 j))
  obtain ⟨_, v, hv_ext, w, hw_ext, hvmax, hwmin, hsw⟩ :=
    singleWidth_nonneg_and_exists_extremePoints (isClosed_polyhedron A_R b) hbdd hne aR
  have hvP : v ∈ P := hv_ext.1
  let I := {i : Fin m // (A_R *ᵥ v) i = b i}
  let A_I : Matrix I (Fin n) ℝ := A_R.submatrix Subtype.val id
  have hfarkas_hyp : ∀ d : Fin n → ℝ, A_I *ᵥ d ≤ 0 → aR ⬝ᵥ d ≤ 0 := fun d hd ↦ by
    let s : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ (A_R *ᵥ v) i < b i ∧ 0 < (A_R *ᵥ d) i
    obtain ⟨t, ht_pos, ht_le⟩ : ∃ t : ℝ, 0 < t ∧
        ∀ i ∈ s, t ≤ (b i - (A_R *ᵥ v) i) / (A_R *ᵥ d) i := by
      by_cases hs : s.Nonempty
      · obtain ⟨i_s, hi_mem, hi_min⟩ :=
          s.exists_min_image (fun i ↦ (b i - (A_R *ᵥ v) i) / (A_R *ᵥ d) i) hs
        have hi_p := (Finset.mem_filter.mp hi_mem).2
        exact ⟨_, div_pos (sub_pos.mpr hi_p.1) hi_p.2, hi_min⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        exact ⟨1, zero_lt_one, fun i hi ↦ by simp [hs] at hi⟩
    have hvtP : v + t • d ∈ P := by
      rw [mem_polyhedron_iff]
      intro i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hiI : (A_R *ᵥ v) i = b i
      · have hdi : (A_R *ᵥ d) i ≤ 0 := hd ⟨i, hiI⟩
        nlinarith
      · have hlt : (A_R *ᵥ v) i < b i :=
          lt_of_le_of_ne ((mem_polyhedron_iff.mp hvP) i) hiI
        by_cases hdi : 0 < (A_R *ᵥ d) i
        · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt, hdi⟩
          have hle := (le_div_iff₀ hdi).mp (ht_le i his)
          linarith
        · have hle0 : (A_R *ᵥ d) i ≤ 0 := le_of_not_gt hdi
          nlinarith
    have hmax := hvmax (v + t • d) hvtP
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hmax
    by_contra hlt
    push Not at hlt
    linarith [mul_pos ht_pos hlt]
  obtain ⟨u, hu_nn, hu_eq⟩ := (Matrix.farkas_homogeneous A_I aR).mpr hfarkas_hyp
  let S₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (A_R *ᵥ v) i = b i
  let c₀ : Fin m → ℝ := fun i ↦ if hi : (A_R *ᵥ v) i = b i then u ⟨i, hi⟩ else 0
  have hc₀_nn : ∀ i ∈ S₀, 0 ≤ c₀ i := fun i hi ↦ by
    dsimp [c₀]
    split_ifs with h
    · exact hu_nn _
    · exact absurd (Finset.mem_filter.mp hi).2 h
  have hc₀_sum : ∑ i ∈ S₀, c₀ i • A_R.row i = aR := by
    ext j
    rw [Finset.sum_apply, ← hu_eq, Matrix.mulVec, dotProduct]
    have h1 : (∑ i : I, A_Iᵀ j i * u i) = ∑ i ∈ S₀, c₀ i * A_R i j := by
      refine Finset.sum_bij (fun i _ ↦ i.1)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ ?_)
      dsimp only [A_I, c₀]
      simp only [i.2, ↓reduceDIte, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact mul_comm _ _
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
  obtain ⟨T, μ, hT_sub, hμ_pos, hT_li, hT_sum⟩ :=
    conic_caratheodory A_R.row aR S₀.card S₀ c₀ le_rfl hc₀_nn hc₀_sum
  have hT_ne : T.Nonempty := by
    by_contra hT_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hT_emp
    subst hT_emp
    simp only [Finset.sum_empty] at hT_sum
    exact haR hT_sum.symm
  obtain ⟨i₀, hi₀_T⟩ := hT_ne
  obtain ⟨e, hT_range, hdet_ne⟩ := exists_det_submatrix_ne_zero_extending hr T hT_li
  obtain ⟨j₀, hj₀_eq⟩ := hT_range hi₀_T
  let c : Fin n → ℝ := fun j ↦ if e j ∈ T then μ (e j) else 0
  have hc_j0 : c j₀ = μ i₀ := by simp [c, hj₀_eq, hi₀_T]
  let M : Matrix (Fin n) (Fin n) ℤ := A.submatrix e id
  let M_R : Matrix (Fin n) (Fin n) ℝ := M.map (Int.cast : ℤ → ℝ)
  have hM_mul : M_Rᵀ *ᵥ c = aR := by
    have hsum_e : ∑ j : Fin n, c j • A_R.row (e j) = ∑ i ∈ T, μ i • A_R.row i := by
      let T_pre : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ e j ∈ T
      have h1 : ∑ j : Fin n, c j • A_R.row (e j) = ∑ j ∈ T_pre, μ (e j) • A_R.row (e j) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : e j ∈ T <;> simp [c, hj]
      rw [h1]
      refine Finset.sum_bij (fun j _ ↦ e j)
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)
        (fun j₁ _ j₂ _ h ↦ e.injective h)
        (fun i hi ↦ ?_)
        (fun j _ ↦ rfl)
      obtain ⟨j, hj⟩ := hT_range hi
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj ▸ hi⟩, hj⟩
    ext k
    have hk := congrFun (hsum_e.trans hT_sum) k
    simpa [M_R, M, A_R, Matrix.mulVec, dotProduct, mul_comm] using hk
  have hCramer : (M.det : ℝ) * c j₀ = (((Mᵀ.adjugate *ᵥ a) j₀ : ℤ) : ℝ) := by
    have hadj_mul : M_Rᵀ.adjugate *ᵥ (M_Rᵀ *ᵥ c) = M_R.det • c := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hM_cast : M_Rᵀ = (Int.castRingHom ℝ).mapMatrix Mᵀ := by ext; simp [M_R]
    have hcast_adj : M_Rᵀ.adjugate = (Mᵀ.adjugate).map (Int.castRingHom ℝ) := by
      rw [hM_cast, ← RingHom.map_adjugate]; rfl
    have hlhs := congrFun (hadj_mul.symm.trans (congrArg (M_Rᵀ.adjugate *ᵥ ·) hM_mul)) j₀
    rw [show M_R.det = (M.det : ℝ) by
      rw [show M_R = (Int.castRingHom ℝ).mapMatrix M from rfl, ← RingHom.map_det]; rfl] at hlhs
    rw [Pi.smul_apply, smul_eq_mul, hcast_adj] at hlhs
    simpa [Matrix.mulVec, dotProduct, aR] using hlhs
  have hZ_ne : (Mᵀ.adjugate *ᵥ a) j₀ ≠ 0 := by
    intro h0
    have h0R : (M.det : ℝ) * c j₀ = 0 := by rw [hCramer, h0, Int.cast_zero]
    rcases mul_eq_zero.mp h0R with hdet0 | hc0
    · exact hdet_ne (Int.cast_eq_zero.mp hdet0)
    · linarith [hc_j0 ▸ hμ_pos i₀ hi₀_T]
  have h1_le_Z : (1 : ℤ) ≤ |(Mᵀ.adjugate *ᵥ a) j₀| := Int.one_le_abs hZ_ne
  have h1_le_mul : (1 : ℝ) ≤ (A.maxFullColMinor : ℝ) * μ i₀ := by
    have h1R : (1 : ℝ) ≤ |(M.det : ℝ)| * μ i₀ := by
      have hcast : (1 : ℝ) ≤ |(((Mᵀ.adjugate *ᵥ a) j₀ : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast h1_le_Z
      rwa [← hCramer, abs_mul, hc_j0, abs_of_pos (hμ_pos i₀ hi₀_T)] at hcast
    have hM_le : |(M.det : ℝ)| ≤ (A.maxFullColMinor : ℝ) := by
      rw [← Int.cast_abs]
      exact Int.cast_le.mpr (A.abs_det_submatrix_le_maxFullColMinor e)
    exact h1R.trans (mul_le_mul_of_nonneg_right hM_le (hμ_pos i₀ hi₀_T).le)
  have hmax_pos : (0 : ℝ) < A.maxFullColMinor := by
    by_contra hle
    have h0 : (A.maxFullColMinor : ℝ) = 0 :=
      le_antisymm (le_of_not_gt hle) (Int.cast_nonneg A.maxFullColMinor_nonneg)
    rw [h0, zero_mul] at h1_le_mul
    linarith
  have hinv_le : (A.maxFullColMinor : ℝ)⁻¹ ≤ μ i₀ := by
    rw [inv_le_iff_one_le_mul₀' hmax_pos]
    exact h1_le_mul
  obtain ⟨_, v', hv'_ext, w', hw'_ext, _, hw'min, hsw'⟩ :=
    singleWidth_nonneg_and_exists_extremePoints (isClosed_polyhedron A_R b) hbdd hne (A_R.row i₀)
  have hw'P : w' ∈ P := hw'_ext.1
  have hv_max_i0 : ∀ x ∈ P, A_R.row i₀ ⬝ᵥ x ≤ A_R.row i₀ ⬝ᵥ v := fun x hx ↦ by
    have hi₀_act : (A_R *ᵥ v) i₀ = b i₀ := (Finset.mem_filter.mp (hT_sub hi₀_T)).2
    have hxi₀ : (A_R *ᵥ x) i₀ ≤ b i₀ := mem_polyhedron_iff.mp hx i₀
    change A_R.row i₀ ⬝ᵥ x ≤ A_R.row i₀ ⬝ᵥ v
    have hxv : (A_R *ᵥ x) i₀ ≤ (A_R *ᵥ v) i₀ := hi₀_act ▸ hxi₀
    simpa [Matrix.mulVec, Matrix.row_apply, dotProduct] using hxv
  have hsingle_i0_le : singleWidth (A_R.row i₀) P ≤ A_R.row i₀ ⬝ᵥ v - A_R.row i₀ ⬝ᵥ w' := by
    rw [hsw', dotProduct_sub]
    linarith [hv_max_i0 v' hv'_ext.1]
  have hwidth_chain : μ i₀ * singleWidth (A_R.row i₀) P ≤ singleWidth aR P := by
    have hw_le : aR ⬝ᵥ w ≤ aR ⬝ᵥ w' := hwmin w' hw'P
    have h1 : aR ⬝ᵥ v - aR ⬝ᵥ w' ≤ singleWidth aR P := by
      rw [hsw, dotProduct_sub]; linarith
    have h2 : aR ⬝ᵥ v - aR ⬝ᵥ w' = ∑ i ∈ T, μ i * (A_R.row i ⬝ᵥ v - A_R.row i ⬝ᵥ w') := by
      rw [← dotProduct_sub, ← hT_sum]
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm (k : Fin n) : μ i * A_R.row i k * (v - w') k =
          μ i * (A_R.row i k * v k - A_R.row i k * w' k) := by
        simp only [Pi.sub_apply]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hterm_nn : ∀ i ∈ T, 0 ≤ μ i * (A_R.row i ⬝ᵥ v - A_R.row i ⬝ᵥ w') := fun i hi ↦ by
      have hi_act : (A_R *ᵥ v) i = b i := (Finset.mem_filter.mp (hT_sub hi)).2
      have hwi : (A_R *ᵥ w') i ≤ b i := mem_polyhedron_iff.mp hw'P i
      have hdiff : 0 ≤ A_R.row i ⬝ᵥ v - A_R.row i ⬝ᵥ w' := by
        change 0 ≤ (A_R *ᵥ v) i - (A_R *ᵥ w') i
        linarith
      exact mul_nonneg (hμ_pos i hi).le hdiff
    have hsingle := Finset.single_le_sum (fun i hi ↦ hterm_nn i hi) hi₀_T
    have hmul_le : μ i₀ * singleWidth (A_R.row i₀) P ≤
        μ i₀ * (A_R.row i₀ ⬝ᵥ v - A_R.row i₀ ⬝ᵥ w') :=
      mul_le_mul_of_nonneg_left hsingle_i0_le (hμ_pos i₀ hi₀_T).le
    exact hmul_le.trans (hsingle.trans (h2 ▸ h1))
  have hfacet_le : facetWidth A b ≤ singleWidth (A_R.row i₀) P := by
    rw [facetWidth_def]
    have hmem : A i₀ ∈ facetNormals A b := mem_facetNormals_iff.mpr ⟨i₀, hfacets i₀, rfl⟩
    have hle := directionalWidth_le_singleWidth (isClosed_polyhedron A_R b) hbdd hne hmem
    have hrow_eq : (fun j ↦ (A i₀ j : ℝ)) = A_R.row i₀ := funext fun j ↦ by
      simp [A_R, Matrix.row_apply]
    rwa [hrow_eq] at hle
  have hfacet_nn : 0 ≤ facetWidth A b := by
    rw [facetWidth_def]
    exact directionalWidth_nonneg (isClosed_polyhedron A_R b) hbdd hne
  have hinv_facet : (A.maxFullColMinor : ℝ)⁻¹ * facetWidth A b ≤ singleWidth aR P := by
    calc (A.maxFullColMinor : ℝ)⁻¹ * facetWidth A b
        ≤ μ i₀ * facetWidth A b := mul_le_mul_of_nonneg_right hinv_le hfacet_nn
      _ ≤ μ i₀ * singleWidth (A_R.row i₀) P :=
          mul_le_mul_of_nonneg_left hfacet_le (hμ_pos i₀ hi₀_T).le
      _ ≤ singleWidth aR P := hwidth_chain
  exact (inv_mul_le_iff₀ hmax_pos).mp hinv_facet

/-- **Proposition 1.8**: for a bounded nonempty polytope
`P = P(A, b)` with full column rank `A` all of whose rows define facets,
`w^F(A, b) ≤ Δ(A) * w(P)`. -/
theorem facetWidth_le_maxFullColMinor_mul_latticeWidth {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hbdd : Bornology.IsBounded (polyhedron (A.map (Int.cast : ℤ → ℝ)) b))
    (hne : (polyhedron (A.map (Int.cast : ℤ → ℝ)) b).Nonempty)
    (hfacets : ∀ i : Fin m, IsFacetRow A b i) :
    facetWidth A b ≤
      (A.maxFullColMinor : ℝ) * latticeWidth (polyhedron (A.map (Int.cast : ℤ → ℝ)) b) := by
  by_cases hn : n = 0
  · subst hn
    have hfn : facetNormals A b = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
      ne_zero_of_mem_facetNormals hz (Subsingleton.elim z 0)
    have hzn : {z : Fin 0 → ℤ | z ≠ 0} = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
      hz (Subsingleton.elim z 0)
    rw [facetWidth_def, latticeWidth_def, directionalWidth_def, directionalWidth_def, hfn, hzn]
    simp
  · have hmax_pos : (0 : ℝ) < A.maxFullColMinor := by
      obtain ⟨hmin_pos, e, he⟩ := Matrix.minInvColMinor_pos_of_rank_eq hr
      have h1 : (1 : ℤ) ≤ |(A.submatrix e id).det| := by
        have hne_det : (A.submatrix e id).det ≠ 0 :=
          Int.natAbs_ne_zero.mp (he ▸ hmin_pos.ne')
        exact Int.one_le_abs hne_det
      exact_mod_cast lt_of_lt_of_le Int.zero_lt_one
        (h1.trans (A.abs_det_submatrix_le_maxFullColMinor e))
    have hS_ne : ((fun z : Fin n → ℤ ↦
        singleWidth (fun i ↦ (z i : ℝ)) (polyhedron (A.map (Int.cast : ℤ → ℝ)) b)) ''
          {z : Fin n → ℤ | z ≠ 0}).Nonempty := by
      let hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      let e0 : Fin n → ℤ := Pi.single ⟨0, hn_pos⟩ 1
      have he0 : e0 ≠ 0 := fun h0 ↦ by have := congrFun h0 ⟨0, hn_pos⟩; simp [e0] at this
      exact ⟨_, ⟨e0, he0, rfl⟩⟩
    rw [← inv_mul_le_iff₀ hmax_pos, latticeWidth_def, directionalWidth_def]
    refine le_csInf hS_ne ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [inv_mul_le_iff₀ hmax_pos]
    exact facetWidth_le_maxFullColMinor_mul_singleWidth hr hbdd hne hfacets ha

/-- **Corollary 1.9**: when `Δ(A) = 1` for a full-column-rank polytope
whose rows all define facets, `w(P) = w^F(A, b)`. -/
theorem latticeWidth_eq_facetWidth_of_maxFullColMinor_eq_one {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ}
    (hmax : A.maxFullColMinor = 1) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hbdd : Bornology.IsBounded (polyhedron (A.map (Int.cast : ℤ → ℝ)) b))
    (hne : (polyhedron (A.map (Int.cast : ℤ → ℝ)) b).Nonempty)
    (hfacets : ∀ i : Fin m, IsFacetRow A b i) :
    latticeWidth (polyhedron (A.map (Int.cast : ℤ → ℝ)) b) = facetWidth A b := by
  by_cases hn : n = 0
  · subst hn
    have hfn : facetNormals A b = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
      ne_zero_of_mem_facetNormals hz (Subsingleton.elim z 0)
    have hzn : {z : Fin 0 → ℤ | z ≠ 0} = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
      hz (Subsingleton.elim z 0)
    rw [facetWidth_def, latticeWidth_def, directionalWidth_def, directionalWidth_def, hfn, hzn]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨_, e, _⟩ := Matrix.minInvColMinor_pos_of_rank_eq hr
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
      subst hm_eq
      exact (e ⟨0, hn_pos⟩).elim0
    have hmem : A ⟨0, hm_pos⟩ ∈ facetNormals A b :=
      mem_facetNormals_iff.mpr ⟨⟨0, hm_pos⟩, hfacets ⟨0, hm_pos⟩, rfl⟩
    have hle1 : latticeWidth (polyhedron (A.map (Int.cast : ℤ → ℝ)) b) ≤ facetWidth A b :=
      (latticeWidth_le_facetWidth_le_singleWidth hbdd hne hmem).1
    have hle2 : facetWidth A b ≤ latticeWidth (polyhedron (A.map (Int.cast : ℤ → ℝ)) b) := by
      have hprop := facetWidth_le_maxFullColMinor_mul_latticeWidth hr hbdd hne hfacets
      simpa [hmax] using hprop
    exact le_antisymm hle1 hle2

end WidthRelation

end Papers.arxiv_2110_02893


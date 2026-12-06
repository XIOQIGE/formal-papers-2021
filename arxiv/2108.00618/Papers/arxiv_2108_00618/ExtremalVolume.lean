module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip D. Jevtić, Rade T. Živaljević, "Bier
   spheres of extremal volume and generalized permutohedra", arXiv:2108.00618,
   https://arxiv.org/abs/2108.00618. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00618.Defs
import PaperLib.Geometry.Convex.Polytope.MakaiVolume

/-!
# Starshaped Volume Formula for Bier Spheres

Formalization of Section 2 (Eq. (12)–(14), lines 282–324) of `arXiv:2108.00618v1`
(`bier_fans-3.tex`) under standard Lean axioms:

- **Facet count & directional boundary counts** (Eq. (14)):
  `bierFacetCount_eq_sum_boundaryCount`.
- **Simplex base volume & starshaped body volume formula** (Eq. (12),
  Eq. (13)): `simplexBaseVol_pos`,
  `volumeReal_cone_bierSimplex_eq_simplexBaseVol`, `volumeReal_starBody_eq_mul_bierFacetCount`,
  `volumeReal_starBody_eq`.

## Source correspondence

Source file: `bier_fans-3.tex` (`arXiv:2108.00618v1`).
- Eq. (12), Eq. (13), Eq. (14) (`bier_fans-3.tex:282-324`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2108_00618

open Finset Function MeasureTheory Set
open scoped BigOperators Pointwise RealInnerProductSpace

/-! ### 1. Facet count and starshaped body volume formula -/

section CircuitAndFacetVolume

private lemma sum_eq_zero_of_isCircuit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {b : Fin n → E} (hb : IsCircuit b) : ∑ k : Fin n, b k = 0 := by
  have hker : (fun _ : Fin n ↦ (1 : ℝ)) ∈ LinearMap.ker (circuitCombination b) :=
    (isCircuit_iff.mp hb).2.2 ▸ Submodule.subset_span (Set.mem_singleton _)
  simpa [LinearMap.mem_ker, circuitCombination_apply] using hker

private noncomputable def circuitBasis {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {b : Fin n → E} (hb : IsCircuit b) (i : Fin n) : Module.Basis {k : Fin n // k ≠ i} ℝ E := by
  classical
  refine Module.Basis.mk (v := fun k : {k : Fin n // k ≠ i} ↦ b k.1) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro g hg k
    let g' : Fin n → ℝ := fun j ↦ if hj : j = i then 0 else g ⟨j, hj⟩
    have hsum : circuitCombination b g' = 0 := by
      rw [circuitCombination_apply, ← Finset.add_sum_erase Finset.univ (fun j ↦ g' j • b j)
        (Finset.mem_univ i), show g' i = 0 by simp [g'], zero_smul, zero_add]
      refine (Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun m _ ↦ ⟨m.1, Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩, rfl⟩)
        fun j hj ↦ by simp [g', (Finset.mem_erase.mp hj).1]).trans hg
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      ((isCircuit_iff.mp hb).2.2 ▸ LinearMap.mem_ker.mpr hsum)
    have ha0 : a = 0 := by simpa [g'] using congrFun ha i
    simpa [g', k.2, ha0] using (congrFun ha k.1).symm
  · intro x _; obtain ⟨c, hc⟩ := (isCircuit_iff.mp hb).2.1 x
    have hx : x = ∑ j ∈ Finset.univ.erase i, (c j - c i) • b j := by
      rw [← hc, circuitCombination_apply, ← sub_zero (∑ j, c j • b j), ← smul_zero (c i),
        ← sum_eq_zero_of_isCircuit hb, Finset.smul_sum, ← Finset.sum_sub_distrib]
      simp_rw [← sub_smul]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (c j - c i) • b j) (Finset.mem_univ i),
        sub_self, zero_smul, zero_add]
    rw [hx]; exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, rfl⟩)

private lemma exists_coeffs_of_isCircuit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {b : Fin n → E} (hb : IsCircuit b) {c d : Fin n → ℝ}
    (hcd : ∑ k : Fin n, c k • b k = ∑ k : Fin n, d k • b k) :
    ∃ α : ℝ, ∀ k : Fin n, c k - d k = α := by
  have hker : c - d ∈ LinearMap.ker (circuitCombination b) := by
    rw [LinearMap.mem_ker, circuitCombination_apply]
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hcd, sub_self]
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp ((isCircuit_iff.mp hb).2.2 ▸ hker)
  exact ⟨α, fun k ↦ by simpa using (congrFun hα k).symm⟩

private lemma mem_convexHull_range_iff {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (v : ι → E) {x : E} :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : ι → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k : ι, w k = 1) ∧ x = ∑ k : ι, w k • v k := by
  classical
  let R : Set E := {y | ∃ w : ι → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ y = ∑ k, w k • v k}
  have hR : Convex ℝ R := by
    rintro _ ⟨w₁, h1, h1s, rfl⟩ _ ⟨w₂, h2, h2s, rfl⟩ a b ha hb hab
    exact ⟨fun k ↦ a * w₁ k + b * w₂ k,
      fun k ↦ add_nonneg (mul_nonneg ha (h1 k)) (mul_nonneg hb (h2 k)),
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, h1s, h2s, hab],
      by simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩
  refine ⟨fun hx ↦ convexHull_min (by rintro _ ⟨k, rfl⟩; exact ⟨Pi.single k 1,
    fun j ↦ by by_cases hj : j = k <;> simp [hj], by simp, by simp⟩) hR hx, ?_⟩
  rintro ⟨w, hw0, hw1, rfl⟩
  exact (convex_convexHull ℝ (Set.range v)).sum_mem (fun k _ ↦ hw0 k) hw1
    fun k _ ↦ subset_convexHull ℝ (Set.range v) ⟨k, rfl⟩

private lemma cone_bierSimplex_eq_hull {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) (S T : Finset (Fin n)) :
    convexHull ℝ (insert (0 : E) (bierSimplex b S T)) =
      convexHull ℝ (insert (0 : E) ((b '' (S : Set (Fin n))) ∪ ((-b) '' (T : Set (Fin n))))) :=
  le_antisymm (convexHull_min (fun _ hy ↦ hy.elim
    (fun h ↦ h.symm ▸ subset_convexHull ℝ _ (Set.mem_insert (0 : E) _))
    fun h ↦ convexHull_mono (Set.subset_insert 0 _) (bierSimplex_def b S T ▸ h))
    (convex_convexHull ℝ _))
    (convexHull_mono (Set.insert_subset_insert (bierSimplex_def b S T ▸ subset_convexHull ℝ _)))

private lemma mem_cone_bierSimplex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {b : Fin n → E} {S T : Finset (Fin n)} (hST : Disjoint S T) {x : E} :
    x ∈ convexHull ℝ (insert (0 : E) (bierSimplex b S T)) ↔
      ∃ c : Fin n → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k ∉ S ∪ T, c k = 0) ∧ (∑ k : Fin n, c k ≤ 1) ∧
        x = ∑ k : Fin n, c k • (if k ∈ T then -b k else b k) := by
  classical
  let sgn : Fin n → E := fun k ↦ if k ∈ T then -b k else b k
  let R : Set E := {y | ∃ c : Fin n → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k ∉ S ∪ T, c k = 0) ∧
    (∑ k : Fin n, c k ≤ 1) ∧ y = ∑ k : Fin n, c k • sgn k}
  have hR : Convex ℝ R := by
    rintro _ ⟨c₁, h1, h1s, h1le, rfl⟩ _ ⟨c₂, h2, h2s, h2le, rfl⟩ a b ha hb hab
    refine ⟨fun k ↦ a * c₁ k + b * c₂ k,
      fun k ↦ add_nonneg (mul_nonneg ha (h1 k)) (mul_nonneg hb (h2 k)),
      fun k hk ↦ by simp [h1s k hk, h2s k hk], ?_,
      by simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; nlinarith
  rw [cone_bierSimplex_eq_hull]; constructor
  · exact fun hx ↦ convexHull_min (by
      rintro _ (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, by simp, by simp⟩
      · refine ⟨Pi.single k 1, fun j ↦ by by_cases hj : j = k <;> simp [hj],
          fun j hj ↦ Pi.single_eq_of_ne (fun h ↦ by
            subst h; exact hj (Finset.mem_union_left _ hk)) _,
          by simp, ?_⟩
        rw [Finset.sum_eq_single k (fun x _ hxk ↦ by simp [hxk])
          (fun h ↦ absurd (Finset.mem_univ k) h)]
        simp [sgn, Finset.disjoint_left.mp hST (Finset.mem_coe.mp hk)]
      · refine ⟨Pi.single k 1, fun j ↦ by by_cases hj : j = k <;> simp [hj],
          fun j hj ↦ Pi.single_eq_of_ne (fun h ↦ by
            subst h; exact hj (Finset.mem_union_right _ hk)) _,
          by simp, ?_⟩
        rw [Finset.sum_eq_single k (fun x _ hxk ↦ by simp [hxk])
          (fun h ↦ absurd (Finset.mem_univ k) h)]
        simp [sgn, Finset.mem_coe.mp hk]) hR hx
  · rintro ⟨c, hc0, hcs, hcle, rfl⟩
    let v : Option (Fin n) → E := fun | none => 0 | some k => if k ∈ S ∪ T then sgn k else 0
    have hv : ∀ o : Option (Fin n),
        v o ∈ insert (0 : E) ((b '' (S : Set (Fin n))) ∪ ((-b) '' (T : Set (Fin n)))) := by
      rintro (_ | k); · exact Set.mem_insert 0 _
      dsimp only [v]; split_ifs with hk
      · exact Set.mem_insert_of_mem _ ((Finset.mem_union.mp hk).elim
          (fun h ↦ Or.inl ⟨k, h, by simp [sgn, Finset.disjoint_left.mp hST h]⟩)
          fun h ↦ Or.inr ⟨k, h, by simp [sgn, h]⟩)
      · exact Set.mem_insert 0 _
    let w : Option (Fin n) → ℝ := fun | none => 1 - ∑ k : Fin n, c k | some k => c k
    have hsum := (convex_convexHull ℝ _).sum_mem (t := Finset.univ) (w := w) (z := v)
      (fun o _ ↦ match o with | none => sub_nonneg.mpr hcle | some k => hc0 k)
      (by simp [w, Fintype.sum_option]) fun o _ ↦ subset_convexHull ℝ _ (hv o)
    rw [Fintype.sum_option, show w none • v none = 0 by simp [v], zero_add,
      Finset.sum_congr rfl fun k _ ↦ show w (some k) • v (some k) = c k • sgn k by
        dsimp only [w, v]; split_ifs with hk
        · rfl
        · simp [hcs k hk]] at hsum
    exact hsum

private lemma volumeReal_linearMap_involutive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : E →ₗ[ℝ] E) (hLL : L.comp L = LinearMap.id) (s : Set E) :
    volume.real (L '' s) = volume.real s := by
  have hsq : (LinearMap.det L) ^ 2 = 1 := by rw [sq, ← LinearMap.det_comp, hLL, LinearMap.det_id]
  have hdet : |LinearMap.det L| = 1 := by rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  simp [Measure.real_def, Measure.addHaar_image_linearMap, hdet]

private lemma finrank_of_isCircuit {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {b : Fin n → E} (hb : IsCircuit b) :
    Module.finrank ℝ E = n - 1 := by
  rw [Module.finrank_eq_card_basis (circuitBasis hb ⟨0, (isCircuit_iff.mp hb).1⟩),
    Fintype.card_subtype_compl, Fintype.card_fin]; simp

theorem simplexBaseVol_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} (hn : 1 ≤ n)
    {b : Fin n → E} (hb : IsCircuit b) : 0 < simplexBaseVol b := by
  rw [simplexBaseVol_def]; refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) ?_
  set d := n - 1; have hdn : d + 1 = n := by omega
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (finrank_of_isCircuit hb)))
  let p : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦ e (b (finCongr hdn k))
  have himg : volume.real (convexHull ℝ (Set.range b)) =
      volume.real (convexHull ℝ (Set.range p)) := by
    have heq : e '' convexHull ℝ (Set.range b) = convexHull ℝ (Set.range p) := by
      rw [show e '' convexHull ℝ (Set.range b) =
        e.toLinearEquiv.toLinearMap '' convexHull ℝ (Set.range b) from rfl,
        LinearMap.image_convexHull]
      congr 1; ext y; exact ⟨fun ⟨_, ⟨k, rfl⟩, hy⟩ ↦ ⟨(finCongr hdn).symm k, by simpa [p]⟩,
        fun ⟨k, hy⟩ ↦ ⟨b (finCongr hdn k), ⟨_, rfl⟩, by simpa [p]⟩⟩
    have hm := e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding
      (e '' convexHull ℝ (Set.range b))
    rw [Set.preimage_image_eq _ e.injective] at hm
    rw [← heq, Measure.real_def, Measure.real_def, hm]
  rw [himg, Convex.volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap p]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos d))) (abs_pos.mpr ?_)
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']; intro t ht
  have hdiff : ∀ k : Fin d, ⟪t, p k.castSucc⟫ = ⟪t, p k.succ⟫ := fun k ↦ by
    simpa [Convex.vertexDiffLinearMap_apply, inner_sub_right, sub_eq_zero] using
      congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) ht
  have hconst : ∀ k : ℕ, (hk : k < d + 1) → ⟪t, p ⟨k, hk⟩⟫ = ⟪t, p 0⟫ := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (hdiff ⟨k, by omega⟩).symm.trans (ih (by omega))
  have hp0 : ⟪t, p 0⟫ = 0 := by
    have hsum_p : ∑ k : Fin (d + 1), p k = 0 := by
      simp only [p, ← map_sum]
      rw [Fintype.sum_equiv (finCongr hdn) _ b (fun _ ↦ rfl), sum_eq_zero_of_isCircuit hb,
        map_zero]
    have hs : ∑ k : Fin (d + 1), ⟪t, p k⟫ = 0 := by rw [← inner_sum, hsum_p, inner_zero_right]
    rw [Finset.sum_congr rfl fun k _ ↦ hconst k.1 k.2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
  obtain ⟨c, hc⟩ := (isCircuit_iff.mp hb).2.1 (e.symm t)
  have ht_eq : t = ∑ k : Fin (d + 1), c (finCongr hdn k) • p k := by
    have hbij : ∑ k : Fin (d + 1), c (finCongr hdn k) • p k = e (∑ m : Fin n, c m • b m) := by
      rw [map_sum]; exact Fintype.sum_equiv (finCongr hdn) _ _ fun k ↦ by simp [p]
    rw [hbij, ← circuitCombination_apply, hc, e.apply_symm_apply]
  exact inner_self_eq_zero.mp (by
    nth_rw 2 [ht_eq]; rw [@inner_sum ℝ]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [inner_smul_right, (hconst k.1 k.2).trans hp0, mul_zero])

private lemma volume_span_erase_two_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b) {i j : Fin n} (hij : i ≠ j) :
    volume (Submodule.span ℝ
      (b '' (((Finset.univ.erase i).erase j : Finset (Fin n)) : Set (Fin n))) : Set E) = 0 := by
  refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
  classical
  let S : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hcard : S.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
  have hfin : Module.finrank ℝ (Submodule.span ℝ ((S.image b : Finset E) : Set E)) ≤ n - 2 :=
    (finrank_span_finset_le_card (R := ℝ) (S.image b)).trans (Finset.card_image_le.trans hcard.le)
  rw [show (S.image b : Set E) = b '' (S : Set (Fin n)) by simp, htop, finrank_top,
    finrank_of_isCircuit hb] at hfin
  omega

theorem volumeReal_cone_bierSimplex_eq_simplexBaseVol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b) {S T : Finset (Fin n)}
    (hST : Disjoint S T) (i : Fin n) (huni : S ∪ T = Finset.univ.erase i) :
    volume.real (convexHull ℝ (insert (0 : E) (bierSimplex b S T))) = simplexBaseVol b := by
  let posC (k : Fin n) : Set E :=
    convexHull ℝ (insert (0 : E) (bierSimplex b (Finset.univ.erase k) ∅))
  have hsum0 := sum_eq_zero_of_isCircuit hb
  have hB : ∀ {k : Fin n} (m : {m : Fin n // m ≠ k}), circuitBasis hb k m = b m.1 := by
    intro k m; classical exact Module.Basis.mk_apply _ _ m
  have hposVol : volume.real (posC i) = simplexBaseVol b := by
    have hconst : ∀ j : Fin n, volume.real (posC j) = volume.real (posC i) := fun j ↦ by
      by_cases hij : i = j; · rw [hij]
      let L : E →ₗ[ℝ] E := (circuitBasis hb i).constr ℝ fun k ↦ b (Equiv.swap i j k.1)
      have hLk : ∀ k : Fin n, k ≠ i → L (b k) = b (Equiv.swap i j k) := fun k hki ↦ by
        conv_lhs => rw [← hB ⟨k, hki⟩]; rw [Module.Basis.constr_basis]
      have hL_apply : ∀ m : Fin n, L (b m) = b (Equiv.swap i j m) := fun m ↦ by
        by_cases hmi : m = i
        · have hbi : b i = -∑ k ∈ Finset.univ.erase i, b k :=
            eq_neg_of_add_eq_zero_left (by simpa [Finset.add_sum_erase] using hsum0)
          have hbj : b j = -∑ k ∈ Finset.univ.erase j, b k :=
            eq_neg_of_add_eq_zero_left (by simpa [Finset.add_sum_erase] using hsum0)
          rw [hmi, hbi, map_neg, map_sum, Finset.sum_congr rfl fun k hk ↦
            hLk k (Finset.mem_erase.mp hk).1, Equiv.swap_apply_left, hbj]; congr 1
          refine Finset.sum_bij (fun k _ ↦ Equiv.swap i j k)
            (fun k hk ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hk).1
                ((Equiv.swap i j).injective (by simpa using h)), Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ (Equiv.swap i j).injective h)
            (fun m hm ↦ ⟨Equiv.swap i j m, Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hm).1 (by
                simpa using congrArg (Equiv.swap i j) h), Finset.mem_univ _⟩, by simp⟩)
            (fun _ _ ↦ rfl)
        · exact hLk m hmi
      have hLL : L.comp L = LinearMap.id :=
        (circuitBasis hb i).ext fun k ↦ by simp [LinearMap.comp_apply, hB, hL_apply]
      have himg : L '' posC i = posC j := by
        simp only [posC, cone_bierSimplex_eq_hull, LinearMap.image_convexHull,
          Set.image_insert_eq, map_zero, Finset.coe_empty, Set.image_empty, Set.union_empty]
        congr 2; ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase,
          Finset.mem_univ, and_true]
        constructor
        · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          exact ⟨Equiv.swap i j k, fun h ↦ hk (by simpa [Equiv.swap_apply_eq_iff] using h),
            (hL_apply k).symm⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨b (Equiv.swap i j k), ⟨Equiv.swap i j k,
            fun h ↦ hk (by simpa [Equiv.swap_apply_eq_iff] using h), rfl⟩,
            by rw [hL_apply, Equiv.swap_apply_self]⟩
      rw [← himg, volumeReal_linearMap_involutive L hLL]
    have hrange : convexHull ℝ (Set.range b) = ⋃ k : Fin n, posC k := by
      ext x; simp only [Set.mem_iUnion, posC]; constructor
      · intro hx; rw [mem_convexHull_range_iff] at hx; obtain ⟨w, hw0, hw1, rfl⟩ := hx
        have : Nonempty (Fin n) := ⟨⟨0, (isCircuit_iff.mp hb).1⟩⟩
        obtain ⟨k, _, hk⟩ := Finset.univ.exists_min_image w Finset.univ_nonempty
        refine ⟨k, (mem_cone_bierSimplex_iff (Finset.disjoint_empty_right _)).mpr
          ⟨fun m ↦ w m - w k, fun m ↦ sub_nonneg.mpr (hk m (Finset.mem_univ m)),
            fun m hm ↦ by simp only [Finset.union_empty, Finset.mem_erase, Finset.mem_univ,
              and_true, not_not] at hm; subst hm; exact sub_self _, ?_, ?_⟩⟩
        · rw [Finset.sum_sub_distrib, hw1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) (hw0 k))
        · simp [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum0]
      · rintro ⟨k, hx⟩; rw [mem_cone_bierSimplex_iff (Finset.disjoint_empty_right _)] at hx
        obtain ⟨c, hc0, _, hcle, rfl⟩ := hx; rw [mem_convexHull_range_iff]
        set s : ℝ := ∑ m : Fin n, c m; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        refine ⟨fun m ↦ c m + (1 - s) / n, fun m ↦ add_nonneg (hc0 m)
          (div_nonneg (sub_nonneg.mpr hcle) (Nat.cast_nonneg n)), ?_, ?_⟩
        · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; change s + (n : ℝ) * ((1 - s) / n) = 1; field_simp [hn0]; ring
        · simp [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hsum0]
    have hpair : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
        (Function.onFun (AEDisjoint volume) posC) := fun j₁ _ j₂ _ hne ↦
      measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ by
        rw [mem_cone_bierSimplex_iff (Finset.disjoint_empty_right _)] at hx1 hx2
        obtain ⟨c, hc0, hcs, _, rfl⟩ := hx1; obtain ⟨d, hd0, hds, _, hcd⟩ := hx2
        simp only [Finset.notMem_empty, ↓reduceIte] at hcd ⊢
        obtain ⟨α, hα⟩ := exists_coeffs_of_isCircuit hb hcd
        have hci : c j₁ = 0 := hcs j₁ (by simp); have hdj : d j₂ = 0 := hds j₂ (by simp)
        have hα0 : α = 0 :=
          le_antisymm (by linarith [hα j₁, hd0 j₁]) (by linarith [hα j₂, hc0 j₂])
        have hcj2 : c j₂ = 0 := by linarith [hα j₂]
        refine Submodule.sum_mem _ fun k _ ↦ ?_
        by_cases hk : c k = 0; · simp [hk]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, by
          simp [show k ≠ j₁ from fun h ↦ hk (h ▸ hci), show k ≠ j₂ from fun h ↦ hk (h ▸ hcj2)],
          rfl⟩))
        (volume_span_erase_two_eq_zero hn hb hne)
    have hcomp : ∀ k : Fin n, IsCompact (posC k) := fun k ↦ by
      dsimp only [posC]; rw [cone_bierSimplex_eq_hull]
      exact ((((Finset.finite_toSet _).image b).union ((Finset.finite_toSet ∅).image (-b))).insert
        0).isCompact_convexHull ℝ
    have hunion : volume.real (convexHull ℝ (Set.range b)) = ∑ j : Fin n, volume.real (posC j) :=
      by
        rw [hrange, show (⋃ j : Fin n, posC j) = ⋃ j ∈ (Finset.univ : Finset (Fin n)), posC j by
          simp]
        exact measureReal_biUnion_finset₀ hpair
          (fun j _ ↦ (hcomp j).measurableSet.nullMeasurableSet)
          (fun j _ ↦ (hcomp j).measure_lt_top.ne)
    rw [Finset.sum_congr rfl fun j _ ↦ hconst j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hunion
    rw [simplexBaseVol_def, hunion, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]
  let sgn : Fin n → E := fun k ↦ if k ∈ T then -b k else b k
  let M : E →ₗ[ℝ] E := (circuitBasis hb i).constr ℝ fun k ↦ sgn k.1
  have hM : ∀ k : Fin n, k ≠ i → M (b k) = sgn k := fun k hki ↦ by
    conv_lhs => rw [← hB ⟨k, hki⟩]; rw [Module.Basis.constr_basis]
  have hMM : M.comp M = LinearMap.id := (circuitBasis hb i).ext fun k ↦ by
    rw [LinearMap.comp_apply, LinearMap.id_apply, hB, hM k.1 k.2]
    by_cases hk : k.1 ∈ T <;> simp [sgn, hk, hM k.1 k.2]
  have himg : M '' posC i = convexHull ℝ (insert (0 : E) (bierSimplex b S T)) := by
    simp only [posC, cone_bierSimplex_eq_hull, LinearMap.image_convexHull,
      Set.image_insert_eq, map_zero, Finset.coe_empty, Set.image_empty, Set.union_empty]
    congr 2; ext y; simp only [Set.mem_image, Set.mem_union, Finset.mem_coe, Finset.mem_erase,
      Finset.mem_univ, and_true, Pi.neg_apply]
    constructor
    · rintro ⟨_, ⟨k, hki, rfl⟩, rfl⟩
      exact (Finset.mem_union.mp (huni ▸ Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)).elim
        (fun h ↦ Or.inl ⟨k, h, by simp [hM k hki, sgn, Finset.disjoint_left.mp hST h]⟩)
        fun h ↦ Or.inr ⟨k, h, by simp [hM k hki, sgn, h]⟩
    · rintro (⟨k, hkS, rfl⟩ | ⟨k, hkT, rfl⟩)
      · have hki : k ≠ i := fun h ↦ by
          subst h; have := Finset.ext_iff.mp huni k; simp [hkS] at this
        exact ⟨b k, ⟨k, hki, rfl⟩, by simp [hM k hki, sgn, Finset.disjoint_left.mp hST hkS]⟩
      · have hki : k ≠ i := fun h ↦ by
          subst h; have := Finset.ext_iff.mp huni k; simp [hkT] at this
        exact ⟨b k, ⟨k, hki, rfl⟩, by simp [hM k hki, sgn, hkT]⟩
  rw [← himg, volumeReal_linearMap_involutive M hMM, hposVol]

private lemma coe_mem_alexanderDual_faceIdeal_iff {n : ℕ} (hn : 1 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : (Finset.univ : Finset (Fin n)) ∉ K)
    {T : Finset (Fin n)} :
    (T : Set (Fin n)) ∈ K.alexanderDual.faceIdeal ↔
      ((Tᶜ : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [PreAbstractSimplicialComplex.faceIdeal_alexanderDual hK, LowerSet.mem_alexanderDual_iff]
  simp

private lemma maximal_mem_bierSphere_iff {n : ℕ} (hn : 2 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {σ : Finset (Fin n ⊕ Fin n)} :
    Maximal (· ∈ bierSphere K) σ ↔
      ∃ i : Fin n, σ.toLeft ∪ σ.toRight = Finset.univ.erase i ∧ Disjoint σ.toLeft σ.toRight ∧
        (σ.toLeft : Set (Fin n)) ∈ K.faceIdeal ∧
        (σ.toRight : Set (Fin n)) ∈ K.alexanderDual.faceIdeal := by
  obtain ⟨hn1, huniv⟩ := isProperComplex_iff.mp hK
  have hrest : ∀ {S T : Finset (Fin n)}, Disjoint S T → (S : Set (Fin n)) ∈ K.faceIdeal →
      (T : Set (Fin n)) ∈ K.alexanderDual.faceIdeal → (S ∪ T)ᶜ.Nonempty := by
    intro S T hdisj hLf hRf; by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
    refine (coe_mem_alexanderDual_faceIdeal_iff hn1 huniv).mp hRf (K.faceIdeal.lower ?_ hLf)
    intro k hk
    exact ((Finset.mem_union.mp (h ▸ Finset.mem_univ k)).resolve_right
      (by simpa using hk))
  constructor
  · rintro ⟨hσ, hmax⟩; change σ ∈ bierSphere K at hσ; rw [mem_bierSphere_iff] at hσ
    obtain ⟨_, hL, hR, hdisj⟩ := hσ
    have hLf := PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr hL
    have hRf := PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr hR
    obtain ⟨i, hi⟩ := hrest hdisj hLf hRf
    refine ⟨i, Finset.ext fun k ↦ ⟨fun hk ↦ Finset.mem_erase.mpr ⟨fun hki ↦
      (Finset.mem_compl.mp (hki ▸ hi)) hk, Finset.mem_univ k⟩, fun hki ↦ ?_⟩, hdisj, hLf, hRf⟩
    by_contra hk; have hkj : k ≠ i := (Finset.mem_erase.mp hki).1
    have hnotL : ((insert i σ.toLeft : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := fun hm ↦ by
      have hmem : (insert i σ.toLeft).disjSum σ.toRight ∈ bierSphere K := by
        rw [bierSphere_def, disjSum_mem_deletedJoin_iff]
        exact ⟨Or.inl (Finset.insert_nonempty _ _),
          PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hm,
          PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hRf,
          Finset.disjoint_insert_left.mpr ⟨fun h ↦ (Finset.mem_compl.mp hi)
            (Finset.mem_union_right _ h), hdisj⟩⟩
      have hsub : σ ⊆ (insert i σ.toLeft).disjSum σ.toRight := fun v hv ↦ by
        rcases v with a | a <;> simp [Finset.mem_toLeft, Finset.mem_toRight, hv]
      exact (Finset.mem_compl.mp hi) (Finset.mem_union_left _ (Finset.mem_toLeft.mpr
        (hmax hmem hsub (Finset.inl_mem_disjSum.mpr (Finset.mem_insert_self _ _)))))
    have hnotR : ((insert k σ.toRight : Finset (Fin n)) : Set (Fin n)) ∉
        K.alexanderDual.faceIdeal := fun hm ↦ by
      have hmem : σ.toLeft.disjSum (insert k σ.toRight) ∈ bierSphere K := by
        rw [bierSphere_def, disjSum_mem_deletedJoin_iff]
        exact ⟨Or.inr (Finset.insert_nonempty _ _),
          PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hLf,
          PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hm,
          Finset.disjoint_insert_right.mpr ⟨fun h ↦ hk (Finset.mem_union_left _ h), hdisj⟩⟩
      have hsub : σ ⊆ σ.toLeft.disjSum (insert k σ.toRight) := fun v hv ↦ by
        rcases v with a | a <;> simp [Finset.mem_toLeft, Finset.mem_toRight, hv]
      exact hk (Finset.mem_union_right _ (Finset.mem_toRight.mpr
        (hmax hmem hsub (Finset.inr_mem_disjSum.mpr (Finset.mem_insert_self _ _)))))
    rw [coe_mem_alexanderDual_faceIdeal_iff hn1 huniv, not_not] at hnotR
    exact hnotL (K.faceIdeal.lower (fun a ha ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_compl] at ha ⊢
      rcases ha with rfl | haL
      · rintro (rfl | haR)
        exacts [hkj rfl, (Finset.mem_compl.mp hi) (Finset.mem_union_right _ haR)]
      · rintro (rfl | haR); exacts [hk (Finset.mem_union_left _ haL),
          Finset.disjoint_left.mp hdisj haL haR]) hnotR)
  · rintro ⟨i, huni, hdisj, hLf, hRf⟩
    have hne : σ.Nonempty := by
      have hk : (Finset.univ.erase i : Finset (Fin n)).Nonempty :=
        Finset.card_pos.mp <| by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
      obtain ⟨k, hk⟩ := hk; rw [← huni] at hk
      exact (Finset.mem_union.mp hk).elim (fun h ↦ ⟨Sum.inl k, Finset.mem_toLeft.mp h⟩)
        (fun h ↦ ⟨Sum.inr k, Finset.mem_toRight.mp h⟩)
    refine ⟨by change σ ∈ bierSphere K; rw [mem_bierSphere_iff]; exact ⟨hne,
      PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hLf,
      PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hRf, hdisj⟩, fun τ hτ hsub ↦ ?_⟩
    change τ ∈ bierSphere K at hτ; rw [mem_bierSphere_iff] at hτ
    obtain ⟨_, hτL, hτR, hτdisj⟩ := hτ
    have hi_not : i ∉ τ.toLeft ∪ τ.toRight := fun hi ↦ by
      have hne' := hrest hτdisj (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr hτL)
        (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr hτR)
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff] at hne'
      apply hne'; refine Finset.eq_univ_iff_forall.mpr fun k ↦ ?_
      by_cases hki : k = i; · exact hki ▸ hi
      exact (Finset.mem_union.mp (huni ▸ Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.toLeft_subset_toLeft hsub h))
        (fun h ↦ Finset.mem_union_right _ (Finset.toRight_subset_toRight hsub h))
    intro v hv; rcases v with k | k
    · have hkτ := Finset.mem_toLeft.mpr hv
      have hkσ := Finset.mem_union.mp (huni ▸ Finset.mem_erase.mpr
        ⟨fun h ↦ hi_not (by subst h; exact Finset.mem_union_left _ hkτ), Finset.mem_univ k⟩)
      exact Finset.mem_toLeft.mp (hkσ.elim id fun hkR ↦ False.elim
        (Finset.disjoint_left.mp hτdisj hkτ (Finset.toRight_subset_toRight hsub hkR)))
    · have hkτ := Finset.mem_toRight.mpr hv
      have hkσ := Finset.mem_union.mp (huni ▸ Finset.mem_erase.mpr
        ⟨fun h ↦ hi_not (by subst h; exact Finset.mem_union_right _ hkτ), Finset.mem_univ k⟩)
      exact Finset.mem_toRight.mp (hkσ.elim (fun hkL ↦ False.elim
        (Finset.disjoint_right.mp hτdisj hkτ (Finset.toLeft_subset_toLeft hsub hkL))) id)

private noncomputable def bierFacets {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    Finset (Finset (Fin n ⊕ Fin n)) :=
  @Finset.filter (Finset (Fin n ⊕ Fin n)) (fun σ ↦ Maximal (· ∈ bierSphere K) σ)
    (Classical.decPred _) Finset.univ

private lemma mem_bierFacets_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {σ : Finset (Fin n ⊕ Fin n)} : σ ∈ bierFacets K ↔ Maximal (· ∈ bierSphere K) σ := by
  simp [bierFacets]

private noncomputable def boundaryFinset {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (i : Fin n) : Finset (Finset (Fin n)) :=
  @Finset.filter (Finset (Fin n)) (fun S ↦ (S : Set (Fin n)) ∈ K.faceIdeal ∧
    ((insert i S : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal) (Classical.decPred _) Finset.univ

private lemma mem_boundaryFinset_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {i : Fin n} {S : Finset (Fin n)} :
    S ∈ boundaryFinset K i ↔ (S : Set (Fin n)) ∈ K.faceIdeal ∧
      ((insert i S : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := by
  simp [boundaryFinset]

theorem bierFacetCount_eq_sum_boundaryCount {n : ℕ} (hn : 2 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K) :
    bierFacetCount K = ∑ i : Fin n, boundaryCount K i := by
  classical
  have hn1 : 1 ≤ n := by omega
  have huniv : (Finset.univ : Finset (Fin n)) ∉ K := (isProperComplex_iff.mp hK).2
  have hcard : (Finset.univ.sigma (boundaryFinset K)).card = (bierFacets K).card := by
    refine Finset.card_bij (fun p _ ↦ p.2.disjSum (insert p.1 p.2)ᶜ) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun σ hσ ↦ ?_)
    · obtain ⟨hS, hiS⟩ := mem_boundaryFinset_iff.mp (Finset.mem_sigma.mp hp).2
      have hi_not : p.1 ∉ p.2 := fun h ↦ hiS (by rwa [Finset.insert_eq_of_mem h])
      have huni : p.2 ∪ (insert p.1 p.2)ᶜ = Finset.univ.erase p.1 := by
        ext k; simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_insert,
          Finset.mem_erase, Finset.mem_univ, and_true]
        by_cases h : k = p.1 <;> [simp [h, hi_not]; by_cases hk2 : k ∈ p.2 <;> simp [h, hk2]]
      rw [mem_bierFacets_iff, maximal_mem_bierSphere_iff hn hK]
      refine ⟨p.1, by simpa using huni,
        by simpa using Disjoint.mono_left (Finset.subset_insert p.1 p.2) disjoint_compl_right,
        by simpa using hS, ?_⟩
      rw [toRight_disjSum, coe_mem_alexanderDual_faceIdeal_iff hn1 huniv, compl_compl]; exact hiS
    · obtain ⟨hS1, hiS1⟩ := mem_boundaryFinset_iff.mp (Finset.mem_sigma.mp hp₁).2
      have hS : p₁.2 = p₂.2 := by simpa using congrArg Finset.toLeft heq
      have hI : insert p₁.1 p₁.2 = insert p₂.1 p₂.2 :=
        compl_inj_iff.mp (by simpa using congrArg Finset.toRight heq)
      have hi1 : p₁.1 ∉ p₁.2 := fun h ↦ hiS1 (by rwa [Finset.insert_eq_of_mem h])
      have hi : p₁.1 = p₂.1 := by
        have := Finset.ext_iff.mp hI p₁.1; simp [hS] at this
        exact this.resolve_right (fun h ↦ hi1 (hS ▸ h))
      exact Sigma.ext hi (heq_of_eq hS)
    · rw [mem_bierFacets_iff, maximal_mem_bierSphere_iff hn hK] at hσ
      obtain ⟨i, huni, hdisj, hLf, hRf⟩ := hσ
      have hcompl : (insert i σ.toLeft)ᶜ = σ.toRight := by
        ext k; have hk := Finset.ext_iff.mp huni k
        simp only [Finset.mem_compl, Finset.mem_insert, not_or, Finset.mem_union,
          Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
        exact ⟨fun ⟨hki, hkL⟩ ↦ (hk.mpr hki).resolve_left hkL,
          fun hkR ↦ ⟨fun h ↦ by subst h; simp [hkR] at hk, Finset.disjoint_right.mp hdisj hkR⟩⟩
      rw [coe_mem_alexanderDual_faceIdeal_iff hn1 huniv] at hRf
      refine ⟨⟨i, σ.toLeft⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        mem_boundaryFinset_iff.mpr ⟨hLf, by simpa [← hcompl] using hRf⟩⟩,
        Finset.ext fun v ↦ by rcases v with k | k <;> simp [Finset.mem_toLeft,
          Finset.mem_toRight, hcompl]⟩
  rw [bierFacetCount_def]; change (bierFacets K).card = _
  rw [← hcard, Finset.card_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [boundaryCount_def]; rfl

private lemma bierCone_inter_measure_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {σ₁ σ₂ : Finset (Fin n ⊕ Fin n)} (h1 : σ₁ ∈ bierFacets K) (h2 : σ₂ ∈ bierFacets K)
    (hne : σ₁ ≠ σ₂) :
    volume (convexHull ℝ (insert (0 : E) (bierSimplex b σ₁.toLeft σ₁.toRight)) ∩
      convexHull ℝ (insert (0 : E) (bierSimplex b σ₂.toLeft σ₂.toRight))) = 0 := by
  classical
  rw [mem_bierFacets_iff, maximal_mem_bierSphere_iff hn hK] at h1 h2
  obtain ⟨i₁, huni1, hdisj1, hL1, hR1⟩ := h1; obtain ⟨i₂, huni2, hdisj2, hL2, hR2⟩ := h2
  have hm1 := (maximal_mem_bierSphere_iff hn hK).mpr ⟨i₁, huni1, hdisj1, hL1, hR1⟩
  have hm2 := (maximal_mem_bierSphere_iff hn hK).mpr ⟨i₂, huni2, hdisj2, hL2, hR2⟩
  have hex_j : ∃ j : Fin n, j ≠ i₁ ∧ ((j ∈ σ₁.toRight ↔ j ∉ σ₂.toRight) ∨ j = i₂) := by
    by_cases hi : i₁ = i₂
    · by_contra hall; push Not at hall
      have hT : σ₁.toRight = σ₂.toRight := Finset.ext fun k ↦ by
        by_cases hki : k = i₁
        · have hk1 : i₁ ∉ σ₁.toRight := fun h ↦ by
            have := Finset.ext_iff.mp huni1 i₁; simp [h] at this
          have hk2 : i₁ ∉ σ₂.toRight := fun h ↦ by
            have := Finset.ext_iff.mp huni2 i₁; simp [← hi, h] at this
          exact iff_of_false (hki ▸ hk1) (hki ▸ hk2)
        · have := (hall k hki).1; tauto
      have hS : σ₁.toLeft = σ₂.toLeft := by
        calc σ₁.toLeft = (σ₁.toLeft ∪ σ₁.toRight) \ σ₁.toRight :=
            (Finset.union_sdiff_cancel_right hdisj1).symm
          _ = (σ₂.toLeft ∪ σ₂.toRight) \ σ₂.toRight := by rw [huni1, hi, ← huni2, hT]
          _ = σ₂.toLeft := Finset.union_sdiff_cancel_right hdisj2
      exact hne (Finset.ext fun v ↦ by
        rcases v with k | k <;> simp [← Finset.mem_toLeft, ← Finset.mem_toRight, hS, hT])
    · exact ⟨i₂, Ne.symm hi, Or.inr rfl⟩
  obtain ⟨j, hji, hj_spec⟩ := hex_j
  refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) (volume_span_erase_two_eq_zero hn hb hji.symm)
  rw [mem_cone_bierSimplex_iff hdisj1] at hx1; rw [mem_cone_bierSimplex_iff hdisj2] at hx2
  obtain ⟨c₁, hc1, hcs1, _, rfl⟩ := hx1; obtain ⟨c₂, hc2, hcs2, _, hcd⟩ := hx2
  have hcd' : ∑ k, ((if k ∈ σ₁.toRight then -1 else (1 : ℝ)) * c₁ k) • b k =
      ∑ k, ((if k ∈ σ₂.toRight then -1 else (1 : ℝ)) * c₂ k) • b k := by
    have hsgn (T : Finset (Fin n)) (c : Fin n → ℝ) (k : Fin n) :
        c k • (if k ∈ T then -b k else b k) =
          ((if k ∈ T then -1 else (1 : ℝ)) * c k) • b k := by
      split_ifs <;> simp [mul_comm]
    simpa only [hsgn] using hcd
  obtain ⟨α, hα⟩ := exists_coeffs_of_isCircuit hb hcd'
  have hi1_c1 : c₁ i₁ = 0 := hcs1 i₁ (by simp [huni1])
  have hi2_c2 : c₂ i₂ = 0 := hcs2 i₂ (by simp [huni2])
  have hα_le : ∀ {σa σb : Finset (Fin n ⊕ Fin n)}, Maximal (· ∈ bierSphere K) σa →
      ∀ {ia : Fin n}, σa.toLeft ∪ σa.toRight = Finset.univ.erase ia →
      Disjoint σa.toLeft σa.toRight → (σa.toLeft : Set (Fin n)) ∈ K.faceIdeal →
      (σb.toRight : Set (Fin n)) ∈ K.alexanderDual.faceIdeal →
      ∀ {ca cb : Fin n → ℝ}, (∀ k, 0 ≤ ca k) → (∀ k, 0 ≤ cb k) → ca ia = 0 →
      ∀ {β : ℝ}, (∀ k, (if k ∈ σa.toRight then -1 else (1 : ℝ)) * ca k -
        (if k ∈ σb.toRight then -1 else (1 : ℝ)) * cb k = β) → β ≤ 0 := by
    intro σa σb hma ia hunia hdisja hLa hRb ca cb hca hcb hia β hβ
    by_contra hlt; have hpos : 0 < β := lt_of_not_ge hlt
    have hsub_T : insert ia σa.toRight ⊆ σb.toRight := fun k hk ↦ by
      by_contra hk2; have hk1 := hβ k
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk2, one_mul] at hk1
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · rw [hia, mul_zero, zero_sub] at hk1; linarith [hcb k]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk' h, neg_one_mul] at hk1; linarith [hca k, hcb k]
    have hτ : σa.toLeft.disjSum (insert ia σa.toRight) ∈ bierSphere K := by
      rw [bierSphere_def, disjSum_mem_deletedJoin_iff]
      exact ⟨Or.inr (Finset.insert_nonempty _ _),
        PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hLa,
        PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp
          (K.alexanderDual.faceIdeal.lower (Finset.coe_subset.mpr hsub_T) hRb),
        Finset.disjoint_insert_right.mpr ⟨fun h ↦ by
          have := Finset.ext_iff.mp hunia ia; simp [h] at this, hdisja⟩⟩
    have hsub_σ : σa ⊆ σa.toLeft.disjSum (insert ia σa.toRight) := fun v hv ↦ by
      rcases v with k | k
      · exact Finset.inl_mem_disjSum.mpr (Finset.mem_toLeft.mpr hv)
      · exact Finset.inr_mem_disjSum.mpr (Finset.mem_insert_of_mem (Finset.mem_toRight.mpr hv))
    exact (fun h ↦ by have := Finset.ext_iff.mp hunia ia; simp [h] at this)
      (Finset.mem_toRight.mpr (hma.2 hτ hsub_σ (Finset.inr_mem_disjSum.mpr
        (Finset.mem_insert_self _ _))))
  have hα0 : α = 0 := le_antisymm (hα_le hm1 huni1 hdisj1 hL1 hR2 hc1 hc2 hi1_c1 hα)
    (neg_nonpos.mp (hα_le hm2 huni2 hdisj2 hL2 hR1 hc2 hc1 hi2_c2 (β := -α) fun k ↦ by
      linarith [hα k]))
  have hj_c1 : c₁ j = 0 := by
    have hk := hα j; rw [hα0, sub_eq_zero] at hk
    rcases hj_spec with hopp | hj_eq
    · by_cases hj1 : j ∈ σ₁.toRight
      · have hj2 : j ∉ σ₂.toRight := hopp.mp hj1
        simp only [hj1, hj2, ↓reduceIte, neg_one_mul, one_mul] at hk; linarith [hc1 j, hc2 j]
      · have hj2 : j ∈ σ₂.toRight := by by_contra h; exact hj1 (hopp.mpr h)
        simp only [hj1, hj2, ↓reduceIte, neg_one_mul, one_mul] at hk; linarith [hc1 j, hc2 j]
    · rw [hj_eq] at hk ⊢; rw [hi2_c2, mul_zero] at hk; split_ifs at hk <;> linarith
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  by_cases hk : c₁ k = 0; · simp [hk]
  have hspan : b k ∈ Submodule.span ℝ (b '' (((Finset.univ.erase i₁).erase j : Finset (Fin n)) :
      Set (Fin n))) := Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun h ↦ hk (h ▸ hj_c1), Finset.mem_erase.mpr
          ⟨fun h ↦ hk (h ▸ hi1_c1), Finset.mem_univ k⟩⟩), rfl⟩
  split_ifs
  · exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hspan)
  · exact Submodule.smul_mem _ _ hspan

theorem volumeReal_starBody_eq_mul_bierFacetCount {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K) :
    volume.real (starBody b K) = simplexBaseVol b * (bierFacetCount K : ℝ) := by
  classical
  have hne : (bierFacets K).Nonempty := by
    let F := Finset.univ.filter fun S : Finset (Fin n) ↦ (S : Set (Fin n)) ∈ K.faceIdeal
    obtain ⟨S, hSF, hSmax⟩ := Finset.exists_max_image F Finset.card
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    have hS : (S : Set (Fin n)) ∈ K.faceIdeal := (Finset.mem_filter.mp hSF).2
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hSu : S ≠ Finset.univ := fun h ↦ by
      have huniv := (isProperComplex_iff.mp hK).2; rw [← h] at huniv
      rcases PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hS with h0 | h0
      · exact Finset.univ_nonempty.ne_empty (h ▸ h0)
      · exact huniv h0
    obtain ⟨i, hi⟩ :=
      Finset.nonempty_iff_ne_empty.mpr fun h ↦ hSu ((Finset.compl_eq_empty_iff S).mp h)
    have hiS : ((insert i S : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := fun hm ↦ by
      have hle := hSmax (insert i S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)] at hle; omega
    have hpos : 0 < ∑ j : Fin n, boundaryCount K j :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, by
        rw [boundaryCount_def]; change 0 < (boundaryFinset K i).card
        exact Finset.card_pos.mpr ⟨S, mem_boundaryFinset_iff.mpr ⟨hS, hiS⟩⟩⟩
    rw [← bierFacetCount_eq_sum_boundaryCount hn hK, bierFacetCount_def] at hpos
    exact Finset.card_pos.mp hpos
  have hstar : starBody b K = ⋃ σ ∈ bierFacets K,
      convexHull ℝ (insert (0 : E) (bierSimplex b σ.toLeft σ.toRight)) := by
    rw [starBody_def]; ext x; simp only [Set.mem_insert_iff, Set.mem_iUnion]; constructor
    · rintro (rfl | ⟨τ, hτ, hx⟩)
      · obtain ⟨σ, hσ⟩ := hne; exact ⟨σ, hσ, subset_convexHull ℝ _ (Set.mem_insert 0 _)⟩
      · let F := Finset.univ.filter fun σ : Finset (Fin n ⊕ Fin n) ↦ σ ∈ bierSphere K ∧ τ ⊆ σ
        obtain ⟨σ, hσF, hσmax⟩ := Finset.exists_max_image F Finset.card
          ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ, Finset.Subset.rfl⟩⟩
        obtain ⟨hσ, hτσ⟩ := (Finset.mem_filter.mp hσF).2
        have hmax : Maximal (· ∈ bierSphere K) σ := ⟨hσ, fun ρ hρ hσρ ↦
          (Finset.eq_of_subset_of_card_le hσρ
            (hσmax ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ, hτσ.trans hσρ⟩))).ge⟩
        refine ⟨σ, mem_bierFacets_iff.mpr hmax, convexHull_mono (Set.insert_subset_insert ?_) hx⟩
        rw [bierSimplex_def, bierSimplex_def]
        exact convexHull_mono (Set.union_subset_union
          (Set.image_mono (Finset.coe_subset.mpr (Finset.toLeft_subset_toLeft hτσ)))
          (Set.image_mono (Finset.coe_subset.mpr (Finset.toRight_subset_toRight hτσ))))
    · rintro ⟨σ, hσ, hx⟩; rw [mem_bierFacets_iff] at hσ; exact Or.inr ⟨σ, hσ.1, hx⟩
  have hcomp : ∀ σ : Finset (Fin n ⊕ Fin n),
      IsCompact (convexHull ℝ (insert (0 : E) (bierSimplex b σ.toLeft σ.toRight))) := fun σ ↦ by
    rw [cone_bierSimplex_eq_hull]
    exact ((((Finset.finite_toSet _).image b).union
      ((Finset.finite_toSet _).image (-b))).insert 0).isCompact_convexHull ℝ
  rw [hstar, measureReal_biUnion_finset₀
    (fun σ₁ h1 σ₂ h2 hne' ↦ bierCone_inter_measure_zero hn hb hK h1 h2 hne')
    (fun σ _ ↦ (hcomp σ).measurableSet.nullMeasurableSet)
    (fun σ _ ↦ (hcomp σ).measure_lt_top.ne)]
  have hvol : ∀ σ ∈ bierFacets K,
      volume.real (convexHull ℝ (insert (0 : E) (bierSimplex b σ.toLeft σ.toRight))) =
        simplexBaseVol b := fun σ hσ ↦ by
    rw [mem_bierFacets_iff, maximal_mem_bierSphere_iff hn hK] at hσ
    obtain ⟨i, huni, hdisj, _, _⟩ := hσ
    exact volumeReal_cone_bierSimplex_eq_simplexBaseVol hn hb hdisj i huni
  rw [Finset.sum_congr rfl hvol, Finset.sum_const, nsmul_eq_mul, mul_comm, bierFacetCount_def]
  rfl

theorem volumeReal_starBody_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → E} (hb : IsCircuit b) {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) :
    volume.real (starBody b K) = simplexBaseVol b * (∑ i : Fin n, boundaryCount K i : ℝ) := by
  rw [volumeReal_starBody_eq_mul_bierFacetCount hn hb hK,
    bierFacetCount_eq_sum_boundaryCount hn hK]
  push_cast; rfl

end CircuitAndFacetVolume

end Papers.arxiv_2108_00618

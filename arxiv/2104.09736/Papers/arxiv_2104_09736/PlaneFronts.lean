module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Shang, Hisao Ishibuchi, Weiyu Chen, Yang
   Nan, Weiduo Liao, "Hypervolume-Optimal $\mu$-Distributions on Line/Plane-based Pareto Fronts
   in Three Dimensions", arXiv:2104.09736 (v1), https://arxiv.org/abs/2104.09736, DOI:
   https://doi.org/10.1109/TEVC.2021.3093114. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09736.Basic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane-Based Pareto Fronts (Types VII and VIII)

Formalizes equal hypervolume contribution (`1 / H ^ 3`), local optimality under $(\mu + 1)$
selection (Theorems 6.2 and 6.4), and reference-point sensitivity (Remarks 4 and 5) on the
3D Type VII and Type VIII plane-based Pareto fronts from Shang et al. (`arXiv:2104.09736v1`,
`journal_version.tex:241-248, 624, 663-781`). Source discrepancies: none in this module.
-/

public section

namespace Papers.arxiv_2104_09736
section ScalingAndTriangular
open MeasureTheory
private noncomputable def scaleH (H : ℕ) (z : Fin 3 → ℝ) : Fin 3 → ℝ := fun i ↦ (H : ℝ) * z i
private abbrev natVec (n : Fin 3 → ℕ) : Fin 3 → ℝ := fun i ↦ (n i : ℝ)
private lemma vec3_const (c : ℝ) (i : Fin 3) : ![c, c, c] i = c := by fin_cases i <;> rfl
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2]
private lemma castH_ne {H : ℕ} (hH : 0 < H) : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
private lemma scaleH_inj {H : ℕ} (hH : 0 < H) : Function.Injective (scaleH H) := fun _ _ h ↦
  funext fun i ↦ mul_left_cancel₀ (castH_ne hH) (congrFun h i)
private lemma scaleH_diag (H : ℕ) (s : ℝ) :
    scaleH H ![s, s, s] = ![(H : ℝ) * s, (H : ℝ) * s, (H : ℝ) * s] := by ext i; fin_cases i <;> rfl
private lemma scaleH_div_nat {H : ℕ} (hH : 0 < H) (n : Fin 3 → ℕ) :
    scaleH H ![(n 0 : ℝ) / H, (n 1 : ℝ) / H, (n 2 : ℝ) / H] = natVec n := by
  ext i; fin_cases i <;> simp [scaleH, natVec, mul_div_cancel₀ _ (castH_ne hH)]
private lemma hvMax_scaleH [DecidableEq (Fin 3 → ℝ)] {H : ℕ} (hH : 0 < H)
    (A : Finset (Fin 3 → ℝ)) (r : Fin 3 → ℝ) :
    hvMax (A.image (scaleH H)) (scaleH H r) = (H : ℝ) ^ 3 * hvMax A r := by
  change hvMax (A.image fun z i ↦ (H : ℝ) * z i) (fun i ↦ (H : ℝ) * r i) = _
  simpa [Fin.prod_univ_three, show (H : ℝ) * H * H = H ^ 3 by ring] using
    hvMax_affine_pos A r (fun _ ↦ (H : ℝ)) 0 (fun _ ↦ Nat.cast_pos.mpr hH)
private lemma hvcMax_scaleH [DecidableEq (Fin 3 → ℝ)] {H : ℕ} (hH : 0 < H)
    (x : Fin 3 → ℝ) (A : Finset (Fin 3 → ℝ)) (r : Fin 3 → ℝ) :
    hvcMax (scaleH H x) (A.image (scaleH H)) (scaleH H r) = (H : ℝ) ^ 3 * hvcMax x A r := by
  rw [hvcMax_eq_sub, hvcMax_eq_sub, ← Finset.image_erase (scaleH_inj hH),
    hvMax_scaleH hH A r, hvMax_scaleH hH (A.erase x) r]; ring
private lemma hvcMax_lt_of_scaleH [DecidableEq (Fin 3 → ℝ)] {H : ℕ} (hH : 0 < H)
    {A : Finset (Fin 3 → ℝ)} {p q : Fin 3 → ℝ} (r_val : ℝ)
    (h : hvcMax (scaleH H p) (insert (scaleH H p) (A.image (scaleH H)))
        ![(H : ℝ) * r_val, (H : ℝ) * r_val, (H : ℝ) * r_val] <
      hvcMax (scaleH H q) (insert (scaleH H p) (A.image (scaleH H)))
        ![(H : ℝ) * r_val, (H : ℝ) * r_val, (H : ℝ) * r_val]) :
    hvcMax p (insert p A) ![r_val, r_val, r_val] <
      hvcMax q (insert p A) ![r_val, r_val, r_val] := by
  rw [← mul_lt_mul_iff_right₀ (pow_pos (Nat.cast_pos.mpr hH) 3), ← hvcMax_scaleH hH,
    ← hvcMax_scaleH hH, Finset.image_insert, scaleH_diag]; exact h
private lemma scaleH_ref_bounds {H : ℕ} (hH : 0 < H) {r_val : ℝ} (h1 : -1 / (H : ℝ) < r_val)
    (h2 : r_val ≤ 0) : -1 < (H : ℝ) * r_val ∧ (H : ℝ) * r_val ≤ 0 :=
  have hp : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  ⟨by have hs := mul_lt_mul_of_pos_left h1 hp; rwa [mul_div_cancel₀ _ hp.ne'] at hs,
    mul_nonpos_of_nonneg_of_nonpos hp.le h2⟩
private noncomputable def scaledDasSet [DecidableEq (Fin 3 → ℝ)] (H : ℕ) :=
  (dasSet H).image (scaleH H)
private noncomputable def scaledInvDasSet [DecidableEq (Fin 3 → ℝ)] (H : ℕ) :=
  (invDasSet H).image (scaleH H)
private def IsLattice (L : Finset (Fin 3 → ℝ)) (N M : ℕ) : Prop := ∀ w, w ∈ L ↔
  ∃ n : Fin 3 → ℕ, (∀ i, n i ≤ M) ∧ n 0 + n 1 + n 2 = N ∧ w = natVec n
private lemma mem_scaledDasSet_iff [DecidableEq (Fin 3 → ℝ)] {H : ℕ} (hH : 0 < H) {v : Fin 3 → ℝ} :
    v ∈ scaledDasSet H ↔ ∃ n : Fin 3 → ℕ, n 0 + n 1 + n 2 = H ∧ v = natVec n := by
  simp only [scaledDasSet, Finset.mem_image, mem_dasSet_iff]
  exact ⟨fun ⟨_, ⟨a, b, c, h, rfl⟩, hv⟩ ↦ ⟨![a, b, c], h, hv ▸ scaleH_div_nat hH ![a, b, c]⟩,
    fun ⟨n, h, hv⟩ ↦ ⟨_, ⟨n 0, n 1, n 2, h, rfl⟩, hv.symm ▸ scaleH_div_nat hH n⟩⟩
private lemma mem_scaledInvDasSet_iff [DecidableEq (Fin 3 → ℝ)] {H : ℕ} (hH : 0 < H)
    {v : Fin 3 → ℝ} : v ∈ scaledInvDasSet H ↔
      ∃ n : Fin 3 → ℕ, (∀ i, n i ≤ H) ∧ n 0 + n 1 + n 2 = 2 * H ∧ v = natVec n := by
  simp only [scaledInvDasSet, Finset.mem_image, mem_invDasSet_iff hH]
  exact ⟨fun ⟨_, ⟨a, b, c, ha, hb, hc, h, rfl⟩, hv⟩ ↦ ⟨![a, b, c], forall_fin3 ha hb hc, h,
      hv ▸ scaleH_div_nat hH ![a, b, c]⟩, fun ⟨n, hn, h, hv⟩ ↦
    ⟨_, ⟨n 0, n 1, n 2, hn 0, hn 1, hn 2, h, rfl⟩, hv.symm ▸ scaleH_div_nat hH n⟩⟩
private lemma isLattice_scaledDasSet [DecidableEq (Fin 3 → ℝ)] {H : ℕ} (hH : 0 < H) :
    IsLattice (scaledDasSet H) H H := fun _ ↦ (mem_scaledDasSet_iff hH).trans
  ⟨fun ⟨n, h, e⟩ ↦ ⟨n, forall_fin3 (by omega) (by omega) (by omega), h, e⟩,
    fun ⟨n, _, h, e⟩ ↦ ⟨n, h, e⟩⟩
private lemma nat_le_of_sub_one_lt {a b : ℕ} (h : (a : ℝ) - 1 < b) : a ≤ b :=
  Nat.lt_succ_iff.mp (by exact_mod_cast (by push_cast; linarith : (a : ℝ) < ((b + 1 : ℕ) : ℝ)))
private lemma nat_add_one_le_of_lt {a b : ℕ} (h : (a : ℝ) < b) : a + 1 ≤ b := by exact_mod_cast h
private lemma floor_split_3 {N : ℕ} {ps : Fin 3 → ℝ} (hge : ∀ i, 0 ≤ ps i)
    (hsum : ps 0 + ps 1 + ps 2 = N)
    (hnot : ¬ ∃ n : Fin 3 → ℕ, n 0 + n 1 + n 2 = N ∧ ps = natVec n) : let n i := Nat.floor (ps i);
    (∀ i, (n i : ℝ) ≤ ps i ∧ ps i < n i + 1) ∧
      (n 0 + n 1 + n 2 + 1 = N ∨ n 0 + n 1 + n 2 + 2 = N) := by
  intro n; have hfl i := Nat.floor_le (hge i); have hlt i := Nat.lt_floor_add_one (ps i)
  have hle : n 0 + n 1 + n 2 ≤ N := by exact_mod_cast
    (by push_cast; linarith [hfl 0, hfl 1, hfl 2] : ((n 0 + n 1 + n 2 : ℕ) : ℝ) ≤ N)
  have h3 : N < n 0 + n 1 + n 2 + 3 := by exact_mod_cast
    (by push_cast; linarith [hlt 0, hlt 1, hlt 2] : (N : ℝ) < ((n 0 + n 1 + n 2 + 3 : ℕ) : ℝ))
  have hne : n 0 + n 1 + n 2 ≠ N := fun heq ↦ hnot ⟨n, heq, funext fun i ↦ by
    have : (n 0 : ℝ) + n 1 + n 2 = N := by exact_mod_cast heq
    fin_cases i <;> dsimp [natVec] <;> linarith [hfl 0, hfl 1, hfl 2]⟩
  exact ⟨fun i ↦ ⟨hfl i, hlt i⟩, by omega⟩
private def box3 (lo hi : Fin 3 → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioc (lo i) (hi i)
private lemma mem_box3_iff {lo hi z : Fin 3 → ℝ} :
    z ∈ box3 lo hi ↔ ∀ i : Fin 3, lo i < z i ∧ z i ≤ hi i := by simp [box3]
private lemma volume_box3_ne_top (lo hi : Fin 3 → ℝ) : volume (box3 lo hi) ≠ ⊤ := by
  rw [box3, Real.volume_pi_Ioc]; exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne
private lemma volume_real_box3 {lo hi : Fin 3 → ℝ} (hle : ∀ i, lo i ≤ hi i) :
    volume.real (box3 lo hi) = (hi 0 - lo 0) * (hi 1 - lo 1) * (hi 2 - lo 2) := by
  rw [box3, measureReal_def, Real.volume_pi_Ioc_toReal hle, Fin.prod_univ_three]
private lemma disjoint_box3 {loA hiA loB hiB : Fin 3 → ℝ} (i : Fin 3) (h : hiA i ≤ loB i) :
    Disjoint (box3 loA hiA) (box3 loB hiB) := Set.disjoint_left.mpr fun _ hA hB ↦ by
  linarith [(mem_box3_iff.mp hA i).2, (mem_box3_iff.mp hB i).1]
private lemma box3_subset_sdiff {B : Finset (Fin 3 → ℝ)} {lo hi r q : Fin 3 → ℝ}
    (hr : ∀ i, r i ≤ lo i) (hhi : ∀ i, hi i ≤ q i) (hdisj : ∀ w ∈ B, ¬ ∀ i, lo i < w i) :
    box3 lo hi ⊆ Set.Icc r q \ dominatedRegionMaxBox B r := fun z hz ↦ by
  rw [mem_box3_iff] at hz; exact ⟨⟨fun i ↦ (hr i).trans (hz i).1.le, fun i ↦ (hz i).2.trans
    (hhi i)⟩, fun hm ↦ let ⟨w, hw, _, hzw⟩ := mem_dominatedRegionMaxBox_iff.mp hm
    hdisj w hw fun i ↦ (hz i).1.trans_le (hzw i)⟩
private lemma hvMax_replace_lt_of_boxes [DecidableEq (Fin 3 → ℝ)] {H : ℕ} (hH : 0 < H)
    (r_val s : ℝ) (hs : (H : ℝ) * r_val = s) {A : Finset (Fin 3 → ℝ)} {p q : Fin 3 → ℝ}
    (qs ps loQ loP : Fin 3 → ℝ) (hq : q ∈ A) (hqs : scaleH H q = qs) (hps : scaleH H p = ps)
    (hbnd : ∀ i, loQ i ≤ qs i ∧ s ≤ loP i ∧ loP i ≤ ps i)
    (hlt : (qs 0 - loQ 0) * (qs 1 - loQ 1) * (qs 2 - loQ 2) <
      (ps 0 - loP 0) * (ps 1 - loP 1) * (ps 2 - loP 2)) (hsubQ : Set.Icc ![s, s, s] qs \
      dominatedRegionMaxBox ((A.image (scaleH H)).erase qs) ![s, s, s] ⊆ Set.Icc loQ qs)
    (hdisjP : ∀ w ∈ (A.image (scaleH H)).erase qs, ¬ ∀ i, loP i < w i) :
    hvMax A ![r_val, r_val, r_val] < hvMax (insert p (A.erase q)) ![r_val, r_val, r_val] := by
  let sr := scaleH H ![r_val, r_val, r_val]
  have hsr : ![s, s, s] = sr := by dsimp [sr]; rw [scaleH_diag, hs]
  have nt (a b : Fin 3 → ℝ) : volume (Set.Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc_pi]; exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  have hmQ := measureReal_mono (hsr ▸ hsubQ) (nt loQ qs)
  rw [← hvcMax_eq_volume_sdiff (hqs ▸ Finset.mem_image_of_mem _ hq) sr, hvcMax_eq_sub,
    measureReal_def, Real.volume_Icc_pi_toReal fun i ↦ (hbnd i).1, Fin.prod_univ_three] at hmQ
  have hmP := measureReal_mono (box3_subset_sdiff
    (fun i ↦ by rw [← hsr, vec3_const]; exact (hbnd i).2.1) (fun _ ↦ le_rfl) hdisjP)
    (ne_top_of_le_ne_top (nt sr ps) (measure_mono Set.sdiff_subset))
  rw [volume_real_box3 fun i ↦ (hbnd i).2.2, ← hvMax_insert_sub_eq_volume_sdiff] at hmP
  rw [← mul_lt_mul_iff_right₀ (pow_pos (Nat.cast_pos.mpr hH) 3), ← hvMax_scaleH hH,
    ← hvMax_scaleH hH, Finset.image_insert, Finset.image_erase (scaleH_inj hH), hqs, hps]; linarith
private def nullPlanes (c : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := ⋃ i : Fin 3, {z | z i = c i}
private lemma volume_real_eq_of_subset_nullPlanes {S T : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ}
    (hTS : T ⊆ S) (hST : S ⊆ T ∪ nullPlanes c) : volume.real S = volume.real T := by
  have hnull : volume (nullPlanes c) = 0 := measure_iUnion_null fun i ↦ by
    rw [show {z : Fin 3 → ℝ | z i = c i} = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i)
        ⁻¹' ({c i} ×ˢ Set.univ) by ext z; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv],
      (volume_preserving_piFinSuccAbove _ i).measure_preimage
        ((MeasurableSet.singleton _).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  simp [measureReal_def, le_antisymm ((measure_mono hST).trans
    ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))) (measure_mono hTS)]
private noncomputable def boxIccInterVol (lo hi q : Fin 3 → ℝ) : ℝ := if ∀ i, lo i ≤ q i then
  (min (hi 0) (q 0) - lo 0) * (min (hi 1) (q 1) - lo 1) * (min (hi 2) (q 2) - lo 2) else 0
private lemma hvcMax_of_box3_eq [DecidableEq (Fin 3 → ℝ)] {B : Finset (Fin 3 → ℝ)}
    {v q lo r : Fin 3 → ℝ} (hv : v ∈ B) (hq : q ∉ B) (hle : ∀ i, lo i ≤ v i)
    (hr : ∀ i, r i ≤ lo i) (hsub : box3 lo v ⊆ Set.Icc r v \ dominatedRegionMaxBox (B.erase v) r)
    (hsup : Set.Icc r v \ dominatedRegionMaxBox (B.erase v) r ⊆ box3 lo v ∪ nullPlanes r) :
    hvcMax v (insert q B) r =
      (v 0 - lo 0) * (v 1 - lo 1) * (v 2 - lo 2) - boxIccInterVol lo v q := by
  have hsdiff : Set.Icc r v \ dominatedRegionMaxBox ((insert q B).erase v) r =
      (Set.Icc r v \ dominatedRegionMaxBox (B.erase v) r) \ Set.Icc r q := by
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hv hq).symm, dominatedRegionMaxBox_insert]
    ext z; simp only [Set.mem_sdiff, Set.mem_union]; tauto
  rw [hvcMax_eq_volume_sdiff (Finset.mem_insert_of_mem hv) r, hsdiff,
    volume_real_eq_of_subset_nullPlanes (Set.sdiff_subset_sdiff_left hsub)
      (fun z hz ↦ (hsup hz.1).elim (fun h1 ↦ Or.inl ⟨h1, hz.2⟩) Or.inr)]
  have hIcc : MeasurableSet (Set.Icc r q) := by
    rw [← Set.pi_univ_Icc]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hsub' := measureReal_sdiff_add_inter hIcc (volume_box3_ne_top lo v)
  rw [volume_real_box3 hle] at hsub'; by_cases hq' : ∀ i, lo i ≤ q i
  · have heq : box3 lo v ∩ Set.Icc r q = box3 lo (fun i ↦ min (v i) (q i)) := by
      ext z; simp only [Set.mem_inter_iff, mem_box3_iff, Set.mem_Icc, Pi.le_def, le_min_iff]
      exact ⟨fun ⟨a, _, b⟩ i ↦ ⟨(a i).1, (a i).2, b i⟩, fun a ↦ ⟨fun i ↦ ⟨(a i).1, (a i).2.1⟩,
        fun i ↦ (hr i).trans (a i).1.le, fun i ↦ (a i).2.2⟩⟩
    rw [heq, volume_real_box3 fun i ↦ le_min (hle i) (hq' i)] at hsub'
    simp only [boxIccInterVol, hq', forall_const, ↓reduceIte]; linarith
  · have hem : box3 lo v ∩ Set.Icc r q = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦ by
      push Not at hq'; obtain ⟨i, _⟩ := hq'; linarith [(mem_box3_iff.mp hz.1 i).1, hz.2.2 i]
    rw [hem, measureReal_empty] at hsub'; simp only [boxIccInterVol, hq', ↓reduceIte]; linarith
private lemma lattice_not_all_gt {L : Finset (Fin 3 → ℝ)} {N M : ℕ} (hL : IsLattice L N M)
    {n : Fin 3 → ℕ} (hN : N < n 0 + n 1 + n 2 + 3) : ∀ w ∈ L, ¬ ∀ i, (n i : ℝ) < w i := by
  intro w hw hlt; obtain ⟨n', _, _, rfl⟩ := (hL w).mp hw; have := nat_add_one_le_of_lt (hlt 0)
  have := nat_add_one_le_of_lt (hlt 1); have := nat_add_one_le_of_lt (hlt 2); omega
private lemma lattice_not_mem_of_Ico {L : Finset (Fin 3 → ℝ)} {N M : ℕ} (hL : IsLattice L N M)
    {n : Fin 3 → ℕ} {q : Fin 3 → ℝ} (hsum : n 0 + n 1 + n 2 ≠ N)
    (hfl : ∀ i, (n i : ℝ) ≤ q i ∧ q i < n i + 1) : q ∉ L := fun hm ↦ by
  obtain ⟨m, _, _, hqe⟩ := (hL q).mp hm
  have h i : n i ≤ m i ∧ m i < n i + 1 := ⟨by exact_mod_cast congrFun hqe i ▸ (hfl i).1,
    by exact_mod_cast congrFun hqe i ▸ (hfl i).2⟩; have := h 0; have := h 1; have := h 2; omega
private lemma hvcMax_neg_inv_eq_of_box [DecidableEq (Fin 3 → ℝ)] {H : ℕ} (hH : 0 < H)
    {A : Finset (Fin 3 → ℝ)} {v : Fin 3 → ℝ} (hv : v ∈ A) {n : Fin 3 → ℕ}
    (hv_eq : scaleH H v = natVec n) (hsub : box3 (fun i ↦ natVec n i - 1) (natVec n) ⊆ Set.Icc
      ![-1, -1, -1] (natVec n) \ dominatedRegionMaxBox ((A.image (scaleH H)).erase (natVec n))
      ![-1, -1, -1]) (hsup : Set.Icc ![-1, -1, -1] (natVec n) \ dominatedRegionMaxBox
      ((A.image (scaleH H)).erase (natVec n)) ![-1, -1, -1] ⊆ box3 (fun i ↦ natVec n i - 1)
      (natVec n) ∪ nullPlanes ![-1, -1, -1]) :
    hvcMax v A ![-1 / (H : ℝ), -1 / (H : ℝ), -1 / (H : ℝ)] = 1 / (H : ℝ) ^ 3 := by
  have hsc := hvcMax_scaleH hH v A ![-1 / (H : ℝ), -1 / (H : ℝ), -1 / (H : ℝ)]
  have hsn : scaleH H ![-1 / (H : ℝ), -1 / (H : ℝ), -1 / (H : ℝ)] = ![-1, -1, -1] := by
    ext i; fin_cases i <;> simp [scaleH, mul_div_cancel₀ _ (castH_ne hH)]
  rw [hsn, hv_eq, hvcMax_eq_volume_sdiff (hv_eq ▸ Finset.mem_image_of_mem _ hv) ![-1, -1, -1],
    volume_real_eq_of_subset_nullPlanes hsub hsup, volume_real_box3 (fun _ ↦ by linarith)] at hsc
  rw [eq_div_iff (pow_ne_zero 3 (castH_ne hH))]; linarith
private lemma fin3_or_add {a b : Fin 3} (h : a ≠ b) : a = b + 1 ∨ a = b + 2 := by
  revert a b h; decide
private lemma fin3_add1_ne (i : Fin 3) : i + 1 ≠ i := by revert i; decide
private lemma fin3_add2_ne (i : Fin 3) : i + 2 ≠ i := by revert i; decide
private lemma fin3_sum_perm (n : Fin 3 → ℕ) (i : Fin 3) :
    n 0 + n 1 + n 2 = n i + n (i + 1) + n (i + 2) := by fin_cases i <;> simp <;> omega
private lemma fin3_sum_upd2 (n : Fin 3 → ℕ) {i j : Fin 3} (hji : j ≠ i) (a b : ℕ) :
    (if (0 : Fin 3) = i then a else if (0 : Fin 3) = j then b else n 0) +
      (if (1 : Fin 3) = i then a else if (1 : Fin 3) = j then b else n 1) +
      (if (2 : Fin 3) = i then a else if (2 : Fin 3) = j then b else n 2) + n i + n j =
    n 0 + n 1 + n 2 + a + b := by fin_cases i <;> fin_cases j <;> simp_all <;> omega
private lemma fin3_sum_upd_compl (n : Fin 3 → ℕ) (i : Fin 3) (a : ℕ) :
    (if (0 : Fin 3) = i then a else n 0 + 1) + (if (1 : Fin 3) = i then a else n 1 + 1) +
      (if (2 : Fin 3) = i then a else n 2 + 1) + n i = n 0 + n 1 + n 2 + a + 2 := by
  fin_cases i <;> simp <;> omega
private lemma fin3_sum_perm_real (f : Fin 3 → ℝ) (i : Fin 3) :
    f 0 + f 1 + f 2 = f i + f (i + 1) + f (i + 2) := by fin_cases i <;> simp <;> ring
private lemma fin3_mul_perm (f : Fin 3 → ℝ) (i : Fin 3) :
    f 0 * f 1 * f 2 = f i * f (i + 1) * f (i + 2) := by fin_cases i <;> simp <;> ring
private noncomputable def latticeLo (n : Fin 3 → ℕ) (s : ℝ) : Fin 3 → ℝ :=
  fun k ↦ if n k = 0 then s else (n k : ℝ) - 1
private lemma latticeLo_neg_one (n : Fin 3 → ℕ) :
    latticeLo n (-1) = fun i ↦ natVec n i - 1 := funext fun i ↦ by
  by_cases h0 : n i = 0 <;> simp [latticeLo, natVec, h0]
private lemma lattice_box_bounds [DecidableEq (Fin 3 → ℝ)] {L : Finset (Fin 3 → ℝ)}
    {N M : ℕ} {n : Fin 3 → ℕ} {s : ℝ} (hs : s ≤ -1) (hL : IsLattice L N M) (hnM : ∀ i, n i ≤ M)
    (habc : n 0 + n 1 + n 2 = N) (hstep : ∀ i : Fin 3, 1 ≤ n i → ∃ j : Fin 3, j ≠ i ∧ n j < M) :
    let v := natVec n; let lo := latticeLo n s
    box3 lo v ⊆ Set.Icc ![s, s, s] v \ dominatedRegionMaxBox (L.erase v) ![s, s, s] ∧
    Set.Icc ![s, s, s] v \ dominatedRegionMaxBox (L.erase v) ![s, s, s] ⊆
      box3 lo v ∪ nullPlanes ![s, s, s] := by
  intro v lo; have hrl i : ![s, s, s] i ≤ lo i := by
    rw [vec3_const]; dsimp [lo, latticeLo]; split_ifs with h0; · exact le_rfl
    · linarith [show (1 : ℝ) ≤ n i by exact_mod_cast Nat.pos_of_ne_zero h0]
  refine ⟨box3_subset_sdiff hrl (fun _ ↦ le_rfl) fun w hw hlt ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨m, _, hmsum, rfl⟩ := (hL w).mp (Finset.mem_erase.mp hw).2
    have hk k : n k ≤ m k := if h0 : n k = 0 then by omega
      else nat_le_of_sub_one_lt (by simpa [lo, latticeLo, h0] using hlt k)
    have := hk 0; have := hk 1; have := hk 2
    exact (Finset.mem_erase.mp hw).1
      (congrArg natVec (funext (forall_fin3 (by omega) (by omega) (by omega))))
  · by_cases hnull : z ∈ nullPlanes ![s, s, s]; · exact Or.inr hnull
    refine Or.inl (mem_box3_iff.mpr fun i ↦ ⟨?_, (Set.mem_Icc.mp hz.1).2 i⟩)
    by_contra! hle; obtain ⟨hrz, hzv⟩ := Set.mem_Icc.mp hz.1
    have hi : 1 ≤ n i := Nat.pos_of_ne_zero fun h0 ↦ hnull (Set.mem_iUnion.mpr ⟨i, by
      simpa [vec3_const] using
        le_antisymm (by simpa [lo, latticeLo, h0] using hle) (vec3_const s i ▸ hrz i)⟩)
    obtain ⟨j, hji, hjM⟩ := hstep i hi
    let wnat k := if k = i then n i - 1 else if k = j then n j + 1 else n k
    have := fin3_sum_upd2 n hji (n i - 1) (n j + 1)
    refine hz.2 (mem_dominatedRegionMaxBox_iff.mpr ⟨natVec wnat, Finset.mem_erase.mpr ⟨fun h ↦ by
      have := congrFun h i; simp [wnat, Nat.cast_sub hi, v, natVec] at this, (hL _).mpr ⟨wnat,
      fun k ↦ by dsimp [wnat]; split_ifs; exacts [by have := hnM i; omega, hjM, hnM k],
      by dsimp only [wnat]; omega, rfl⟩⟩, hrz, fun k ↦ ?_⟩)
    change z k ≤ (wnat k : ℝ); dsimp [wnat]; split_ifs with hki hkj
    · rw [hki, Nat.cast_sub hi]; push_cast; simpa [lo, latticeLo, Nat.ne_of_gt hi] using hle
    · subst hkj; push_cast; linarith [hzv k]
    · exact hzv k
private lemma tri_case1_asym {u v w : ℝ} (hu1 : u < 1) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    (hsum : u + v + w = 1) : u * v * w + u * v + u * w + v * w < 1 - u := by
  have hd : (1 - u) - (u * v * w + u * v + u * w + v * w) =
      v ^ 2 * (1 + w) + w ^ 2 * (1 + v) := by rw [show u = 1 - v - w by linarith]; ring
  rcases eq_or_lt_of_le hv0 with rfl | hv
  · linarith [mul_pos (sq_pos_of_pos (by linarith : 0 < w)) (by linarith : 0 < 1 + (0 : ℝ))]
  · nlinarith [sq_pos_of_pos hv, sq_nonneg w]
private lemma unitCube_inter3 {n' n : Fin 3 → ℕ} {f : Fin 3 → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hf1 : ∀ i, f i < 1) (hc : ∀ i, (n' i : ℝ) - 1 ≤ n i + f i) : (∀ i, n' i ≤ n i + 1) ∧
    (min (n' 0 : ℝ) (n 0 + f 0) - (n' 0 - 1)) * (min (n' 1 : ℝ) (n 1 + f 1) - (n' 1 - 1)) *
      (min (n' 2 : ℝ) (n 2 + f 2) - (n' 2 - 1)) = (if n' 0 ≤ n 0 then 1 else f 0) *
        (if n' 1 ≤ n 1 then 1 else f 1) * (if n' 2 ≤ n 2 then 1 else f 2) := by
  have h1 i : n' i ≤ n i + 1 ∧
      min (n' i : ℝ) (n i + f i) - (n' i - 1) = if n' i ≤ n i then 1 else f i := by
    have : n' i < n i + 2 := by
      exact_mod_cast (by push_cast; linarith [hc i, hf1 i] : (n' i : ℝ) < ((n i + 2 : ℕ) : ℝ))
    refine ⟨by omega, ?_⟩; split_ifs with hle'
    · rw [min_eq_left (by linarith [hf0 i, show (n' i : ℝ) ≤ n i by exact_mod_cast hle'])]; ring
    · rw [show n' i = n i + 1 by omega]; push_cast; rw [min_eq_right (by linarith [hf1 i])]; ring
  exact ⟨fun i ↦ (h1 i).1, by rw [(h1 0).2, (h1 1).2, (h1 2).2]⟩
private lemma unitCube_sdiff_gt_case1 {n n' : Fin 3 → ℕ} {f : Fin 3 → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i < 1) (hsum : f 0 + f 1 + f 2 = 1)
    (hnat : n' 0 + n' 1 + n' 2 = n 0 + n 1 + n 2 + 1) :
    f 0 * f 1 * f 2 + f 0 * f 1 + f 0 * f 2 + f 1 * f 2 <
      1 - boxIccInterVol (fun i ↦ natVec n' i - 1) (natVec n') (fun i ↦ natVec n i + f i) := by
  rw [boxIccInterVol]; split_ifs with hc
  · rw [(unitCube_inter3 hf0 hf1 hc).2]; let g k := if n' k ≤ n k then 1 else f k
    have hg k : 0 ≤ g k ∧ g k ≤ 1 := by
      dsimp [g]; split_ifs; exacts [⟨zero_le_one, le_rfl⟩, ⟨hf0 k, (hf1 k).le⟩]
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, ¬ n' i ≤ n i := by
      by_contra! h; have := h 0; have := h 1; have := h 2; omega
    have hle : g 0 * g 1 * g 2 ≤ f i := by
      rw [fin3_mul_perm g i, show g i = f i by dsimp [g]; simp [hi], mul_assoc]
      exact mul_le_of_le_one_right (hf0 i)
        ((mul_le_of_le_one_right (hg (i + 1)).1 (hg (i + 2)).2).trans (hg (i + 1)).2)
    have htri := tri_case1_asym (hf1 i) (hf0 (i + 1)) (hf0 (i + 2))
      (by linarith [fin3_sum_perm_real f i]); fin_cases i <;> simp at htri hle <;> linarith
  · linarith [tri_case1_asym (hf1 0) (hf0 1) (hf0 2) hsum, hf0 0]
private lemma unitCube_sdiff_gt_case2 {n n' : Fin 3 → ℕ} {f : Fin 3 → ℝ}
    (hf0 : ∀ i, 0 < f i) (hf1 : ∀ i, f i < 1) (hsum : f 0 + f 1 + f 2 = 2)
    (hnat : n' 0 + n' 1 + n' 2 = n 0 + n 1 + n 2 + 2) : f 0 * f 1 * f 2 <
      1 - boxIccInterVol (fun i ↦ natVec n' i - 1) (natVec n') (fun i ↦ natVec n i + f i) := by
  rw [boxIccInterVol]; split_ifs with hc
  · obtain ⟨hup, hprod⟩ := unitCube_inter3 (fun i ↦ (hf0 i).le) hf1 hc; rw [hprod]
    let g k := if n' k ≤ n k then 1 else f k; have hg k : 0 ≤ g k ∧ g k ≤ 1 := by
      dsimp [g]; split_ifs; exacts [⟨zero_le_one, le_rfl⟩, ⟨(hf0 k).le, (hf1 k).le⟩]
    have := hup 0; have := hup 1; have := hup 2
    obtain ⟨i, hi1, hi2⟩ : ∃ i : Fin 3, ¬ n' (i + 1) ≤ n (i + 1) ∧ ¬ n' (i + 2) ≤ n (i + 2) := by
      by_cases h0 : n' 0 ≤ n 0; · exact ⟨0, by simp; omega, by simp; omega⟩
      by_cases h1 : n' 1 ≤ n 1; · exact ⟨1, by simp; omega, by simp; omega⟩
      exact ⟨2, by simpa using h0, by simpa using h1⟩
    have hle : g 0 * g 1 * g 2 ≤ f (i + 1) * f (i + 2) := by
      rw [fin3_mul_perm g i, show g (i + 1) = f (i + 1) by dsimp [g]; simp [hi1],
        show g (i + 2) = f (i + 2) by dsimp [g]; simp [hi2]]
      nlinarith [(hg i).1, (hg i).2, mul_pos (hf0 (i + 1)) (hf0 (i + 2))]
    have hd : (1 - f (i + 1) * f (i + 2)) - f (i + 1) * f (i + 2) * f i = (1 - f (i + 1)) ^ 2 *
        f (i + 2) + (1 - f (i + 2)) ^ 2 * f (i + 1) + (1 - f (i + 1)) * (1 - f (i + 2)) := by
      rw [show f i = 2 - f (i + 1) - f (i + 2) by linarith [fin3_sum_perm_real f i]]; ring
    have h1 := sub_pos.mpr (hf1 (i + 1)); have h2 := sub_pos.mpr (hf1 (i + 2))
    nlinarith [fin3_mul_perm f i, (hf0 (i + 1)).le, (hf0 (i + 2)).le, sq_nonneg (1 - f (i + 1)),
      sq_nonneg (1 - f (i + 2))]
  · nlinarith [show f 0 * f 1 < 1 by nlinarith [hf0 0, hf1 0, hf0 1, hf1 1], hf0 2, hf1 2]
private lemma lattice_pair_dom {N M : ℕ} {n : Fin 3 → ℕ} {z : Fin 3 → ℝ} (i : Fin 3)
    (hNM : N = M ∨ N = 2 * M) (hsum : n 0 + n 1 + n 2 + 1 = N) (hnM : ∀ k, n k ≤ M)
    (hzi : z i ≤ n i) (hzi1 : z (i + 1) ≤ n (i + 1)) (hzi2 : z (i + 2) < n (i + 2) + 1)
    (hzM : z (i + 2) ≤ M) (hdom : ∀ n' : Fin 3 → ℕ, (∀ k, n' k ≤ M) →
      n' 0 + n' 1 + n' 2 = N → (∀ k, z k ≤ n' k) → False) : False := by
  by_cases h2lt : n (i + 2) < M
  · refine hdom (fun k ↦ if k = i + 2 then n (i + 2) + 1 else n k)
      (fun k ↦ by split_ifs <;> [exact h2lt; exact hnM k]) (by fin_cases i <;> simp <;> omega)
      fun k ↦ by
        split_ifs with hki; · push_cast; exact hki ▸ hzi2.le
        · rcases fin3_or_add hki with rfl | rfl <;> fin_cases i <;> first | exact hzi | exact hzi1
  · have h2eq : n (i + 2) = M := by have := hnM (i + 2); omega
    have := fin3_sum_perm n i; have := hnM i; have := hnM (i + 1)
    have hi_lt : n i < M := by rcases hNM with rfl | rfl <;> omega
    refine hdom (fun k ↦ if k = i then n i + 1 else n k)
      (fun k ↦ by split_ifs <;> [exact hi_lt; exact hnM k]) (by fin_cases i <;> simp <;> omega)
      fun k ↦ by
        split_ifs with hki; · rw [hki]; push_cast; linarith
        · rcases fin3_or_add hki with rfl | rfl <;>
            [exact hzi1; exact hzM.trans_eq (by exact_mod_cast h2eq.symm)]
private lemma lattice_q_hvc_case1 [DecidableEq (Fin 3 → ℝ)] {L : Finset (Fin 3 → ℝ)}
    {N M : ℕ} {n : Fin 3 → ℕ} {s : ℝ} (hL : IsLattice L N M) (hs : s ≤ -1)
    (hNM : N = M ∨ N = 2 * M) (hsum : n 0 + n 1 + n 2 + 1 = N) (hnM : ∀ i, n i ≤ M)
    {q : Fin 3 → ℝ} (hq_le : ∀ i, q i ≤ M) (hq_fl : ∀ i, (n i : ℝ) ≤ q i ∧ q i < n i + 1)
    (hpos_lb : ∀ z ∈ Set.Icc ![s, s, s] q \ dominatedRegionMaxBox L ![s, s, s],
      z ∉ nullPlanes ![s, s, s] → ∀ i : Fin 3, -1 < z i) :
    let fx := q 0 - n 0; let fy := q 1 - n 1; let fz := q 2 - n 2
    hvcMax q (insert q L) ![s, s, s] = fx * fy * fz + fx * fy + fx * fz + fy * fz := by
  have hq_not : q ∉ L := lattice_not_mem_of_Ico hL (by omega) hq_fl
  let lo (i j : Fin 3) : ℝ := if j = i then (n j : ℝ) - 1 else n j
  let hi (i j : Fin 3) : ℝ := if j = i then n j else q j
  let S := Set.Icc ![s, s, s] q \ dominatedRegionMaxBox L ![s, s, s]
  have hbox0 : box3 (natVec n) q ⊆ S := box3_subset_sdiff
    (fun i ↦ (vec3_const s i ▸ hs).trans (by linarith [show (0 : ℝ) ≤ n i by positivity]))
    (fun _ ↦ le_rfl) (lattice_not_all_gt hL (by omega))
  have hboxi (i : Fin 3) : box3 (lo i) (hi i) ⊆ S := box3_subset_sdiff
    (fun j ↦ (vec3_const s j ▸ hs).trans
      (by dsimp [lo]; split_ifs <;> linarith [show (0 : ℝ) ≤ n j by positivity]))
    (fun j ↦ by dsimp [hi]; split_ifs <;> [exact (hq_fl _).1; exact le_rfl]) fun w hw hlt ↦ by
      obtain ⟨n', _, _, rfl⟩ := (hL w).mp hw
      have := nat_le_of_sub_one_lt (by simpa [lo] using hlt i)
      have := nat_add_one_le_of_lt (by simpa [lo, fin3_add1_ne i] using hlt (i + 1))
      have := nat_add_one_le_of_lt (by simpa [lo, fin3_add2_ne i] using hlt (i + 2))
      have := fin3_sum_perm n i; have := fin3_sum_perm n' i; omega
  have hsup : S ⊆ box3 (natVec n) q ∪ box3 (lo 0) (hi 0) ∪ box3 (lo 1) (hi 1) ∪
      box3 (lo 2) (hi 2) ∪ nullPlanes ![s, s, s] := fun z hz ↦ by
    by_cases hnull : z ∈ nullPlanes ![s, s, s]; · exact Or.inr hnull
    refine Or.inl ?_; have hgt := hpos_lb z hz hnull; obtain ⟨hrz, hzq⟩ := Set.mem_Icc.mp hz.1
    have hld n' hn' hs' hz' : False := hz.2
      (mem_dominatedRegionMaxBox_iff.mpr ⟨_, (hL _).mpr ⟨n', hn', hs', rfl⟩, hrz, hz'⟩)
    have hp (i : Fin 3) : ¬ (z i ≤ n i ∧ z (i + 1) ≤ n (i + 1)) := fun ⟨h0, h1⟩ ↦ lattice_pair_dom
      i hNM hsum hnM h0 h1 ((hzq _).trans_lt (hq_fl _).2) ((hzq _).trans (hq_le _)) hld
    have hadj (i : Fin 3) (hzi : z i ≤ n i) : (n (i + 1) : ℝ) < z (i + 1) ∧
        (n (i + 2) : ℝ) < z (i + 2) := ⟨not_le.mp fun h ↦ hp i ⟨hzi, h⟩,
      not_le.mp fun h ↦ hp (i + 2) ⟨h, by fin_cases i <;> exact hzi⟩⟩
    have hl (i : Fin 3) : (n i : ℝ) - 1 < z i := by
      by_contra! hle; have hni : 1 ≤ n i := by exact_mod_cast (by linarith [hgt i] : (0 : ℝ) < n i)
      obtain ⟨h1, h2⟩ := hadj i (by linarith)
      let n' k := if k = i then n i - 1 else n k + 1; have := fin3_sum_upd_compl n i (n i - 1)
      refine hld n' (fun k ↦ by
        dsimp [n']; split_ifs with hk; exacts [by have := hnM i; omega, by
          rcases fin3_or_add hk with rfl | rfl <;> exact nat_add_one_le_of_lt
            ((by assumption : (n _ : ℝ) < z _).trans_le ((hzq _).trans (hq_le _)))])
        (by dsimp only [n']; omega) fun k ↦ by
          change z k ≤ (n' k : ℝ); dsimp [n']; split_ifs with hk
          exacts [by rw [hk, Nat.cast_sub hni]; push_cast; exact hle,
            by push_cast; exact (hzq k).trans (hq_fl k).2.le]
    by_cases hgtq : ∀ j, (n j : ℝ) < z j
    · exact Or.inl <| Or.inl <| Or.inl <| mem_box3_iff.mpr fun j ↦ ⟨hgtq j, hzq j⟩
    · push Not at hgtq; obtain ⟨i, hzi⟩ := hgtq; obtain ⟨h1, h2⟩ := hadj i hzi
      have hmem : z ∈ box3 (lo i) (hi i) := mem_box3_iff.mpr fun j ↦ by
        rcases eq_or_ne j i with rfl | hji; · simp [lo, hi, hl j, hzi]
        · rcases fin3_or_add hji with rfl | rfl <;> simp [lo, hi, hji, h1, h2, hzq _]
      fin_cases i; exacts [Or.inl (Or.inl (Or.inr hmem)), Or.inl (Or.inr hmem), Or.inr hmem]
  rw [hvcMax_insert_of_notMem hq_not, hvMax_insert_sub_eq_volume_sdiff]
  have m l h : MeasurableSet (box3 l h) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have nt := volume_box3_ne_top
  have t01 := (measure_union_lt_top (nt (natVec n) q).lt_top (nt (lo 0) (hi 0)).lt_top).ne
  have t012 := (measure_union_lt_top t01.lt_top (nt (lo 1) (hi 1)).lt_top).ne
  rw [volume_real_eq_of_subset_nullPlanes (S := S) (Set.union_subset
      (Set.union_subset (Set.union_subset hbox0 (hboxi 0)) (hboxi 1)) (hboxi 2)) hsup,
    measureReal_union (((disjoint_box3 2 (by simp [hi])).symm.union_left
      (disjoint_box3 0 (by simp [lo, hi]))).union_left (disjoint_box3 1 (by simp [lo, hi])))
      (m _ _) t012 (nt _ _), measureReal_union ((disjoint_box3 1 (by simp [hi])).symm.union_left
      (disjoint_box3 0 (by simp [lo, hi]))) (m _ _) t01 (nt _ _),
    measureReal_union (disjoint_box3 0 (by simp [hi])).symm (m _ _) (nt _ _) (nt _ _),
    volume_real_box3 (fun j ↦ (hq_fl j).1)]
  iterate 3 rw [volume_real_box3
    (fun j ↦ by dsimp only [lo, hi]; split_ifs <;> linarith [(hq_fl j).1])]
  dsimp only [lo, hi]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
private lemma lattice_q_hvc_case2 [DecidableEq (Fin 3 → ℝ)] {L : Finset (Fin 3 → ℝ)}
    {N M : ℕ} {n : Fin 3 → ℕ} {s : ℝ} (hL : IsLattice L N M) (hs : s ≤ -1)
    (hsum : n 0 + n 1 + n 2 + 2 = N) (hnM : ∀ i, n i < M) {q : Fin 3 → ℝ}
    (hq_gt : ∀ i, (n i : ℝ) < q i) (hq_lt : ∀ i, q i < n i + 1) :
    hvcMax q (insert q L) ![s, s, s] = (q 0 - n 0) * (q 1 - n 1) * (q 2 - n 2) := by
  have heq : Set.Icc ![s, s, s] q \ dominatedRegionMaxBox L ![s, s, s] = box3 (natVec n) q := by
    refine Set.Subset.antisymm (fun z hz ↦ ?_) (box3_subset_sdiff
      (fun i ↦ (vec3_const s i ▸ hs).trans (by linarith [show (0 : ℝ) ≤ n i by positivity]))
      (fun _ ↦ le_rfl) (lattice_not_all_gt hL (by omega)))
    obtain ⟨hrz, hzq⟩ := Set.mem_Icc.mp hz.1; refine mem_box3_iff.mpr fun j ↦ ⟨?_, hzq j⟩
    by_contra! hle; apply hz.2; let n' k := if k = j then n j else n k + 1
    have := fin3_sum_upd_compl n j (n j)
    refine mem_dominatedRegionMaxBox_iff.mpr ⟨natVec n', (hL _).mpr ⟨n', fun k ↦ by
      dsimp [n']; split_ifs; exacts [(hnM j).le, hnM k], by dsimp only [n']; omega, rfl⟩, hrz,
      fun k ↦ by
        change z k ≤ (n' k : ℝ); dsimp [n']; split_ifs with hkj
        exacts [hkj ▸ hle, by push_cast; linarith [hzq k, hq_lt k]]⟩
  rw [hvcMax_insert_of_notMem (lattice_not_mem_of_Ico hL (by omega)
    fun i ↦ ⟨(hq_gt i).le, hq_lt i⟩), hvMax_insert_sub_eq_volume_sdiff, heq,
    volume_real_box3 (fun i ↦ (hq_gt i).le)]
end ScalingAndTriangular
section TypeVIIAndVIII
private noncomputable def cornerHi (i : Fin 3) (H : ℕ) (j : Fin 3) : ℝ := if j = i then 0 else H
private lemma invDas_split_corner {H : ℕ} {n : Fin 3 → ℕ} (hnH : ∀ i, n i ≤ H)
    (hsum : n 0 + n 1 + n 2 = 2 * H) :
    (∀ i, 0 < n i) ∨ ∃ i : Fin 3, n = fun k ↦ if k = i then 0 else H := by
  by_cases hpos : ∀ i, 0 < n i; · exact Or.inl hpos
  push Not at hpos; obtain ⟨i, hi0⟩ := hpos; refine Or.inr ⟨i, funext fun j ↦ ?_⟩
  have := fin3_sum_perm n i; have := hnH (i + 1); have := hnH (i + 2)
  rcases eq_or_ne j i with rfl | hji <;> [simp [Nat.eq_zero_of_le_zero hi0];
    (rcases fin3_or_add hji with rfl | rfl <;> simp <;> omega)]
private lemma scaledInvDasSet_box_bounds [DecidableEq (Fin 3 → ℝ)] {H : ℕ} (hH : 0 < H)
    {s : ℝ} (hs : s ≤ -1) {n : Fin 3 → ℕ} (hnH : ∀ i, n i ≤ H) (hsum : n 0 + n 1 + n 2 = 2 * H) :
    let v := natVec n; let lo := latticeLo n s; box3 lo v ⊆ Set.Icc ![s, s, s] v \
      dominatedRegionMaxBox ((scaledInvDasSet H).erase v) ![s, s, s] ∧
    Set.Icc ![s, s, s] v \ dominatedRegionMaxBox ((scaledInvDasSet H).erase v) ![s, s, s] ⊆
      box3 lo v ∪ nullPlanes ![s, s, s] :=
  lattice_box_bounds hs (fun _ ↦ mem_scaledInvDasSet_iff hH) hnH hsum fun i _ ↦
    (Nat.lt_or_ge (n (i + 1)) H).elim (⟨i + 1, fin3_add1_ne i, ·⟩) fun h ↦
      ⟨i + 2, fin3_add2_ne i, by have := fin3_sum_perm n i; have := hnH i; omega⟩
private lemma scaledInvDasSet_q_pos [DecidableEq (Fin 3 → ℝ)] {H : ℕ} (hH : 0 < H) {s : ℝ}
    {q z : Fin 3 → ℝ} (hq_le : ∀ i, q i ≤ H)
    (hz : z ∈ Set.Icc ![s, s, s] q \ dominatedRegionMaxBox (scaledInvDasSet H) ![s, s, s]) :
    ∀ i : Fin 3, 0 < z i := fun i ↦ by
  obtain ⟨hrz, hzq⟩ := Set.mem_Icc.mp hz.1; by_contra! hle
  refine hz.2 (mem_dominatedRegionMaxBox_iff.mpr ⟨cornerHi i H, (mem_scaledInvDasSet_iff hH).mpr
    ⟨fun j ↦ if j = i then 0 else H, fun j ↦ by dsimp; split_ifs <;> omega,
      by fin_cases i <;> simp <;> omega, funext fun j ↦ by simp [cornerHi]⟩, hrz, fun j ↦ ?_⟩)
  by_cases hj : j = i; · rw [hj]; simpa [cornerHi] using hle
  · simpa [cornerHi, hj] using (hzq j).trans (hq_le j)
private lemma invDas_corner_le [DecidableEq (Fin 3 → ℝ)] {H : ℕ} (hH : 0 < H) {s : ℝ}
    (hs : s ≤ -1) {ps : Fin 3 → ℝ} (hps_not : ps ∉ scaledInvDasSet H) (hps_ge : ∀ j, 0 ≤ ps j)
    (hps_le : ∀ j, ps j ≤ H) (i : Fin 3) : let n' : Fin 3 → ℕ := fun k ↦ if k = i then 0 else H;
    1 - boxIccInterVol (fun k ↦ natVec n' k - 1) (natVec n') ps ≤
      hvcMax (natVec n') (insert ps (scaledInvDasSet H)) ![s, s, s] := by
  intro n'; have h1H : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn'H k : n' k ≤ H := by dsimp [n']; split_ifs <;> omega
  have hn'sum : n' 0 + n' 1 + n' 2 = 2 * H := by fin_cases i <;> simp [n'] <;> omega
  obtain ⟨hsub, hsup⟩ := scaledInvDasSet_box_bounds hH hs hn'H hn'sum
  have hlhs : (natVec n' 0 - latticeLo n' s 0) * (natVec n' 1 - latticeLo n' s 1) *
      (natVec n' 2 - latticeLo n' s 2) = -s := by
    rw [fin3_mul_perm (fun j ↦ natVec n' j - latticeLo n' s j) i]
    simp [latticeLo, natVec, n', fin3_add1_ne i, fin3_add2_ne i, hH.ne']
  rw [hvcMax_of_box3_eq ((mem_scaledInvDasSet_iff hH).mpr ⟨n', hn'H, hn'sum, rfl⟩) hps_not
    (fun j ↦ by dsimp [latticeLo, natVec, n']; split_ifs <;> linarith) (fun j ↦ by
      rw [vec3_const]; dsimp [latticeLo, natVec, n']; split_ifs <;> linarith) hsub hsup, hlhs]
  have heqv : (∀ j, latticeLo n' s j ≤ ps j) ↔ (∀ j, natVec n' j - 1 ≤ ps j) :=
    forall_congr' fun j ↦ if hj : j = i then by
      simp only [latticeLo, natVec, n', hj, ↓reduceIte, Nat.cast_zero, zero_sub]
      exact iff_of_true (by linarith [hps_ge i]) (by linarith [hps_ge i])
    else by simp [latticeLo, natVec, n', hj, hH.ne']
  by_cases hcond : ∀ j, natVec n' j - 1 ≤ ps j
  · simp only [boxIccInterVol, heqv.mpr hcond, hcond, forall_const, ↓reduceIte]
    rw [fin3_mul_perm (fun k ↦ min (natVec n' k) (ps k) - latticeLo n' s k) i,
      fin3_mul_perm (fun k ↦ min (natVec n' k) (ps k) - (natVec n' k - 1)) i]
    simp only [latticeLo, natVec, n', ↓reduceIte, fin3_add1_ne i, fin3_add2_ne i, hH.ne',
      Nat.cast_zero, min_eq_left (hps_ge i), min_eq_right (hps_le (i + 1)),
      min_eq_right (hps_le (i + 2)), zero_sub, sub_neg_eq_add, zero_add, one_mul]
    have : (H : ℝ) - 1 ≤ ps (i + 1) := by simpa [n', fin3_add1_ne i] using hcond (i + 1)
    have : (H : ℝ) - 1 ≤ ps (i + 2) := by simpa [n', fin3_add2_ne i] using hcond (i + 2)
    nlinarith [mul_nonneg (show 0 ≤ -s - 1 by linarith) (show 0 ≤ 1 - (ps (i + 1) - (H - 1)) *
      (ps (i + 2) - (H - 1)) by nlinarith [hps_le (i + 1), hps_le (i + 2)])]
  · simp only [boxIccInterVol, mt heqv.mp hcond, hcond, ↓reduceIte]; linarith
private lemma lattice_least_hvc [DecidableEq (Fin 3 → ℝ)] {H N : ℕ} (hH : 0 < H) {s : ℝ}
    (hs : s ≤ -1) (hNM : N = H ∨ N = 2 * H) (hmode : N = H → s = -1)
    {L : Finset (Fin 3 → ℝ)} (hL : IsLattice L N H) (hL8 : N = 2 * H → L = scaledInvDasSet H)
    (hstep : ∀ n' : Fin 3 → ℕ, (∀ i, n' i ≤ H) → n' 0 + n' 1 + n' 2 = N →
      ∀ i, 1 ≤ n' i → ∃ j, j ≠ i ∧ n' j < H)
    {ps qs : Fin 3 → ℝ} (hqs_mem : qs ∈ L) (hps_not : ps ∉ L) (hps_ge : ∀ i, 0 ≤ ps i)
    (hps_le : ∀ i, ps i ≤ H) (hps_sum : ps 0 + ps 1 + ps 2 = N)
    (hpos_lb : ∀ z ∈ Set.Icc ![s, s, s] ps \ dominatedRegionMaxBox L ![s, s, s],
      z ∉ nullPlanes ![s, s, s] → ∀ i : Fin 3, -1 < z i) :
    hvcMax ps (insert ps L) ![s, s, s] < hvcMax qs (insert ps L) ![s, s, s] := by
  have hsp := floor_split_3 hps_ge hps_sum fun ⟨n, hsum, hpe⟩ ↦ hps_not <|
    hpe.symm ▸ (hL _).mpr ⟨n, fun i ↦ by exact_mod_cast (hpe ▸ hps_le i), hsum, rfl⟩
  let n i := Nat.floor (ps i); let f i := ps i - n i
  have hf0 i : 0 ≤ f i := sub_nonneg.mpr (hsp.1 i).1
  have hf1 i : f i < 1 := sub_lt_iff_lt_add'.mpr (hsp.1 i).2
  have hnH i : n i ≤ H := by exact_mod_cast (hsp.1 i).1.trans (hps_le i)
  have hps_vec : ps = fun i ↦ natVec n i + f i := funext fun i ↦ by simp [f]
  obtain ⟨n', hn'H, hn'sum, hqse⟩ := (hL qs).mp hqs_mem
  have hqs_ge : 1 - boxIccInterVol (fun i ↦ natVec n' i - 1) (natVec n') ps ≤
      hvcMax qs (insert ps L) ![s, s, s] := by
    by_cases hok : s = -1 ∨ ∀ i, 0 < n' i
    · obtain ⟨hsub_q, hsup_q⟩ := lattice_box_bounds hs hL hn'H hn'sum (hstep n' hn'H hn'sum)
      have hlo : latticeLo n' s = fun i ↦ natVec n' i - 1 := hok.elim (· ▸ latticeLo_neg_one n')
        fun hp ↦ funext fun i ↦ by simp [latticeLo, (hp i).ne']
      rw [hlo] at hsub_q hsup_q; rw [hqse, hvcMax_of_box3_eq (lo := fun i ↦ natVec n' i - 1)
        (r := ![s, s, s]) (hqse ▸ hqs_mem) hps_not (fun _ ↦ by linarith) (fun i ↦ by
          rw [vec3_const]; rcases hok with rfl | hpos
          · linarith [show (0 : ℝ) ≤ n' i by positivity]
          · linarith [show (1 : ℝ) ≤ n' i by exact_mod_cast hpos i])
        (hqse ▸ hsub_q) (hqse ▸ hsup_q)]; ring_nf; rfl
    · have h2N : N = 2 * H := hNM.elim (fun h ↦ absurd (hmode h) fun hh ↦ hok (Or.inl hh)) id
      rcases invDas_split_corner hn'H (hn'sum.trans h2N) with hpos | ⟨i, rfl⟩
      · exact absurd hpos fun hp ↦ hok (Or.inr hp)
      · rw [hqse, hL8 h2N]; exact invDas_corner_le hH hs (hL8 h2N ▸ hps_not) hps_ge hps_le i
  rcases hsp.2 with hk1 | hk2
  · have hsum1 : f 0 + f 1 + f 2 = 1 := by
      have : (n 0 : ℝ) + n 1 + n 2 + 1 = N := (by exact_mod_cast hk1); dsimp [f]; linarith
    have hlt := unitCube_sdiff_gt_case1 (n := n) hf0 hf1 hsum1 (hn'sum.trans hk1.symm)
    rw [← hps_vec] at hlt; rw [lattice_q_hvc_case1 hL hs hNM hk1 hnH hps_le hsp.1 hpos_lb]
    exact hlt.trans_le hqs_ge
  · have hsum2 : f 0 + f 1 + f 2 = 2 := by
      have : (n 0 : ℝ) + n 1 + n 2 + 2 = N := (by exact_mod_cast hk2); dsimp [f]; linarith
    have hf_pos i : 0 < f i := by fin_cases i <;> dsimp [f] <;> linarith [hf1 0, hf1 1, hf1 2]
    have hlt := unitCube_sdiff_gt_case2 (n := n) hf_pos hf1 hsum2 (hn'sum.trans hk2.symm)
    rw [← hps_vec] at hlt
    rw [lattice_q_hvc_case2 hL hs hk2 (fun i ↦ by exact_mod_cast (by linarith [hf_pos i, hps_le i] :
      (n i : ℝ) < H)) (fun i ↦ sub_pos.mp (hf_pos i)) (fun i ↦ (hsp.1 i).2)]
    exact hlt.trans_le hqs_ge

/-- Equal hypervolume contribution `1 / H ^ 3` on `dasSet H` for `r = -1 / H`
(`journal_version.tex:241-248, 624`). -/
theorem hvcMax_dasSet_eq (H : ℕ) (hH : 0 < H) :
    ∀ v ∈ dasSet H,
      hvcMax v (dasSet H) ![-1 / (H : ℝ), -1 / (H : ℝ), -1 / (H : ℝ)] = 1 / (H : ℝ) ^ 3 := by
  let := Classical.decEq (Fin 3 → ℝ); intro v hv
  obtain ⟨n, hsum, hv_eq⟩ := (mem_scaledDasSet_iff hH).mp (Finset.mem_image_of_mem _ hv)
  obtain ⟨hsub, hsup⟩ := lattice_box_bounds le_rfl (isLattice_scaledDasSet hH)
    (forall_fin3 (by omega) (by omega) (by omega)) hsum
    fun i _ ↦ ⟨i + 1, fin3_add1_ne i, by have := fin3_sum_perm n i; omega⟩
  rw [latticeLo_neg_one] at hsub hsup; exact hvcMax_neg_inv_eq_of_box hH hv hv_eq hsub hsup

/-- Theorem 6.2: `dasSet H` on `typeVIIParetoFront` is locally optimal for hypervolume
maximization at `r = (-1 / H, -1 / H, -1 / H)`, with strict decrease for every non-member
replacement (`journal_version.tex:663-732`). -/
theorem theorem_6_2_das_locally_optimal (H : ℕ) (hH : 0 < H) :
    let := Classical.decEq (Fin 3 → ℝ)
    let r : Fin 3 → ℝ := ![-1 / (H : ℝ), -1 / (H : ℝ), -1 / (H : ℝ)]
    IsLocallyHvOptimal typeVIIParetoFront r (dasSet H) ∧
      ∀ p ∈ typeVIIParetoFront, p ∉ dasSet H → ∀ q ∈ dasSet H,
        hvMax (insert p ((dasSet H).erase q)) r < hvMax (dasSet H) r := by
  dsimp only; let := Classical.decEq (Fin 3 → ℝ)
  refine isLocallyHvOptimal_of_least_hvcMax (dasSet_subset_typeVII hH) fun p hp hp_not q hq ↦ ?_
  have hps_ge i : 0 ≤ scaleH H p i := mul_nonneg (Nat.cast_pos.mpr hH).le (hp.1 i)
  have hsum : scaleH H p 0 + scaleH H p 1 + scaleH H p 2 = H := by
    dsimp [scaleH]; rw [← mul_add, ← mul_add, hp.2, mul_one]
  refine hvcMax_lt_of_scaleH hH (-1 / H) ?_; rw [show (H : ℝ) * (-1 / H) = -1 by field_simp]
  exact lattice_least_hvc hH le_rfl (Or.inl rfl) (fun _ ↦ rfl) (isLattice_scaledDasSet hH)
    (fun h ↦ by omega) (fun n' _ _ i _ ↦ ⟨i + 1, fin3_add1_ne i,
      by have := fin3_sum_perm n' i; omega⟩) (Finset.mem_image_of_mem _ hq)
    (fun h ↦ let ⟨w, hw, he⟩ := Finset.mem_image.mp h; hp_not (scaleH_inj hH he ▸ hw))
    hps_ge (fun i ↦ by fin_cases i <;> dsimp <;> linarith [hps_ge 0, hps_ge 1, hps_ge 2, hsum])
    hsum fun z hz hnull j ↦ lt_of_le_of_ne (vec3_const (-1) j ▸ (Set.mem_Icc.mp hz.1).1 j)
      (Ne.symm fun h ↦ hnull (Set.mem_iUnion.mpr ⟨j, by simpa [vec3_const] using h⟩))

/-- Remark 4: reference-point sensitivity on `typeVIIParetoFront`; `dasSet 3` fails local
optimality for `r_val < -4 / 3`, and for all `H ≥ 1` and `-1 / H < r_val ≤ 0`, `dasSet H` fails
local optimality (`journal_version.tex:734-736`). -/
theorem remark_4_typeVII_ref_sensitivity :
    let := Classical.decEq (Fin 3 → ℝ)
    (∀ r_val : ℝ, r_val < -4 / 3 →
      let q : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
      let p : Fin 3 → ℝ := ![1 / 6, 5 / 6, 0]
      let r : Fin 3 → ℝ := ![r_val, r_val, r_val]
      q ∈ dasSet 3 ∧ p ∈ typeVIIParetoFront ∧
        hvMax (dasSet 3) r < hvMax (insert p ((dasSet 3).erase q)) r ∧
        ¬ IsLocallyHvOptimal typeVIIParetoFront r (dasSet 3)) ∧
    (∀ (H : ℕ), 0 < H → ∀ r_val : ℝ, -1 / (H : ℝ) < r_val → r_val ≤ 0 →
      let r : Fin 3 → ℝ := ![r_val, r_val, r_val]
      (∃ p ∈ typeVIIParetoFront, ∃ q ∈ dasSet H,
        hvMax (dasSet H) r < hvMax (insert p ((dasSet H).erase q)) r) ∧
        ¬ IsLocallyHvOptimal typeVIIParetoFront r (dasSet H)) := by
  dsimp only; let := Classical.decEq (Fin 3 → ℝ); constructor
  · intro r_val hr_lt; let q : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let p : Fin 3 → ℝ := ![1 / 6, 5 / 6, 0]
    have hq : q ∈ dasSet 3 := mem_dasSet_iff.mpr
      ⟨1, 1, 1, rfl, by ext i; fin_cases i <;> norm_num [q]⟩
    have hp : p ∈ typeVIIParetoFront := ⟨fun i ↦ by fin_cases i <;> norm_num [p], by norm_num [p]⟩
    have hhv : hvMax (dasSet 3) ![r_val, r_val, r_val] <
        hvMax (insert p ((dasSet 3).erase q)) ![r_val, r_val, r_val] := by
      refine hvMax_replace_lt_of_boxes (by decide : 0 < 3) r_val (3 * r_val) (by norm_num)
        ![1, 1, 1] ![1 / 2, 5 / 2, 0] ![0, 0, 0] ![0, 2, 3 * r_val] hq
        (by ext i; fin_cases i <;> norm_num [scaleH, q])
        (by ext i; fin_cases i <;> norm_num [scaleH, p])
        (fun i ↦ by fin_cases i <;> dsimp <;> exact ⟨by norm_num, by linarith, by linarith⟩)
        (by dsimp; linarith) (fun z hz ↦ ?_) fun w hw hlt ↦ by
          obtain ⟨n, _, rfl⟩ := (mem_scaledDasSet_iff (by decide)).mp (Finset.mem_of_mem_erase hw)
          have := nat_add_one_le_of_lt (by simpa using hlt 0)
          have := nat_add_one_le_of_lt (a := 2) (by simpa using hlt 1); omega
      obtain ⟨hrz, hzq⟩ := Set.mem_Icc.mp hz.1; have hz1 k : z k ≤ 1 := vec3_const 1 k ▸ hzq k
      refine ⟨fun i ↦ ?_, hzq⟩; by_contra! hlt; apply hz.2
      let n' k := if k = i then 0 else if k = i + 1 then 2 else 1
      refine mem_dominatedRegionMaxBox_iff.mpr ⟨natVec n', Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrFun h i; fin_cases i <;> simp [n'] at this, (mem_scaledDasSet_iff
          (by decide)).mpr ⟨n', by dsimp [n']; fin_cases i <;> rfl, rfl⟩⟩, hrz, fun k ↦ ?_⟩
      change z k ≤ (n' k : ℝ); dsimp [n']; split_ifs with h0
      · simpa [h0] using (vec3_const 0 i ▸ hlt.le)
      all_goals (push_cast; linarith [hz1 k])
    exact ⟨hq, hp, hhv, fun h ↦ hhv.not_ge ((isLocallyHvOptimal_iff.mp h).2 p hp q hq)⟩
  · intro H hH r_val hr_gt hr_le
    have h1H : (1 : ℝ) ≤ H := (by exact_mod_cast hH); have hH_pos : (0 : ℝ) < H := by linarith
    obtain ⟨hs_gt, hs_le⟩ := scaleH_ref_bounds hH hr_gt hr_le; have hH_ne := hH_pos.ne'
    let s := (H : ℝ) * r_val; let δ := (1 + s) / 4; let q : Fin 3 → ℝ := ![1, 0, 0]
    let p : Fin 3 → ℝ := ![1 - 2 * δ / H, δ / H, δ / H]
    have hδ0 : 0 < δ := (by dsimp [δ]; linarith); have hδ1 : 2 * δ ≤ 1 := (by dsimp [δ]; linarith)
    have hq : q ∈ dasSet H := mem_dasSet_iff.mpr ⟨H, 0, 0, by omega,
      by ext i; fin_cases i <;> simp [q, div_self hH_ne]⟩
    have hp : p ∈ typeVIIParetoFront := ⟨forall_fin3
      (by dsimp [p]; rw [sub_nonneg, div_le_one hH_pos]; exact hδ1.trans h1H)
      (div_nonneg hδ0.le hH_pos.le) (div_nonneg hδ0.le hH_pos.le), by dsimp [p]; ring⟩
    have hlt : hvMax (dasSet H) ![r_val, r_val, r_val] <
        hvMax (insert p ((dasSet H).erase q)) ![r_val, r_val, r_val] := by
      refine hvMax_replace_lt_of_boxes hH r_val s rfl ![(H : ℝ), 0, 0] ![(H : ℝ) - 2 * δ, δ, δ]
        ![(H : ℝ) - 1, s, s] ![(H : ℝ) - 1, s, s] hq (by ext i; fin_cases i <;> simp [scaleH, q])
        (by ext i; fin_cases i <;> dsimp [scaleH, p] <;> field_simp [hH_ne]) (fun i ↦ by
          fin_cases i <;> dsimp [δ] <;> exact ⟨by linarith, by linarith, by linarith⟩)
        (by have hd : ((H : ℝ) - 2 * δ - (H - 1)) * (δ - s) * (δ - s) - ((H : ℝ) - (H - 1)) *
              (0 - s) * (0 - s) = (1 + s) ^ 2 * (1 - 9 * s) / 32 := by dsimp [δ]; ring
            have := sq_pos_of_pos (by linarith : 0 < 1 + s); dsimp; nlinarith)
        (fun z hz ↦ ?_) fun w hw hlt ↦ by
          obtain ⟨n, _, rfl⟩ := (mem_scaledDasSet_iff hH).mp (Finset.mem_of_mem_erase hw)
          have := nat_le_of_sub_one_lt (by simpa using hlt 0)
          exact (Finset.mem_erase.mp hw).1 (funext fun k ↦ by fin_cases k <;> simp <;> omega)
      obtain ⟨hrz, hzq⟩ := Set.mem_Icc.mp hz.1
      refine ⟨forall_fin3 ?_ (vec3_const s 1 ▸ hrz 1) (vec3_const s 2 ▸ hrz 2), hzq⟩
      by_contra! hlt; exact hz.2 (mem_dominatedRegionMaxBox_iff.mpr ⟨natVec ![H - 1, 1, 0],
        Finset.mem_erase.mpr ⟨fun h ↦ by have := congrFun h 1; norm_num at this,
          (mem_scaledDasSet_iff hH).mpr ⟨![H - 1, 1, 0], by dsimp; omega, rfl⟩⟩,
        fun j ↦ vec3_const s j ▸ hrz j, forall_fin3
        (by change z 0 ≤ ((H - 1 : ℕ) : ℝ); rw [Nat.cast_sub hH]; push_cast; simpa using hlt.le)
        (by change z 1 ≤ (1 : ℕ); push_cast; linarith [show z 1 ≤ 0 by simpa using hzq 1])
        (by change z 2 ≤ (0 : ℕ); push_cast; simpa using hzq 2)⟩)
    exact ⟨⟨p, hp, q, hq, hlt⟩, fun h ↦ hlt.not_ge ((isLocallyHvOptimal_iff.mp h).2 p hp q hq)⟩

/-- Equal hypervolume contribution `1 / H ^ 3` on `invDasSet H` for `r = -1 / H`
(`journal_version.tex:740`). -/
theorem hvcMax_invDasSet_eq (H : ℕ) (hH : 0 < H) :
    ∀ v ∈ invDasSet H,
      hvcMax v (invDasSet H) ![-1 / (H : ℝ), -1 / (H : ℝ), -1 / (H : ℝ)] = 1 / (H : ℝ) ^ 3 := by
  let := Classical.decEq (Fin 3 → ℝ); intro v hv
  obtain ⟨n, hnH, hsum, hv_eq⟩ := (mem_scaledInvDasSet_iff hH).mp (Finset.mem_image_of_mem _ hv)
  obtain ⟨hsub, hsup⟩ := scaledInvDasSet_box_bounds hH le_rfl hnH hsum
  rw [latticeLo_neg_one] at hsub hsup; exact hvcMax_neg_inv_eq_of_box hH hv hv_eq hsub hsup

/-- Remark 5 (optimality regime): local optimality of `invDasSet H` on `typeVIIIParetoFront`
for all `r = (r_val, r_val, r_val)` with `r_val ≤ -1 / H`, with strict decrease for every
non-member replacement (`journal_version.tex:770-781`). -/
theorem remark_5_typeVIII_ref_le (H : ℕ) (hH : 0 < H) (r_val : ℝ) (hr_le : r_val ≤ -1 / (H : ℝ)) :
    let := Classical.decEq (Fin 3 → ℝ)
    let r : Fin 3 → ℝ := ![r_val, r_val, r_val]
    IsLocallyHvOptimal typeVIIIParetoFront r (invDasSet H) ∧
      ∀ p ∈ typeVIIIParetoFront, p ∉ invDasSet H → ∀ q ∈ invDasSet H,
        hvMax (insert p ((invDasSet H).erase q)) r < hvMax (invDasSet H) r := by
  dsimp only; let := Classical.decEq (Fin 3 → ℝ)
  refine isLocallyHvOptimal_of_least_hvcMax (invDasSet_subset_typeVIII hH) fun p hp hp_not q hq ↦ ?_
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hs : (H : ℝ) * r_val ≤ -1 := by
    have := mul_le_mul_of_nonneg_left hr_le hH_pos.le; rwa [mul_div_cancel₀ _ hH_pos.ne'] at this
  have hps_le i : scaleH H p i ≤ H := by
    have := mul_le_mul_of_nonneg_left (hp.1 i).2 hH_pos.le; simpa [scaleH] using this
  have hsum : scaleH H p 0 + scaleH H p 1 + scaleH H p 2 = ((2 * H : ℕ) : ℝ) := by
    push_cast; dsimp [scaleH]; rw [← mul_add, ← mul_add, hp.2]; ring
  refine hvcMax_lt_of_scaleH hH r_val (lattice_least_hvc hH hs (Or.inr rfl) (fun h ↦ by omega)
    (fun _ ↦ mem_scaledInvDasSet_iff hH) (fun _ ↦ rfl) (fun n' hn' _ i _ ↦ (Nat.lt_or_ge
      (n' (i + 1)) H).elim (⟨i + 1, fin3_add1_ne i, ·⟩) fun h ↦ ⟨i + 2, fin3_add2_ne i, by
        have := fin3_sum_perm n' i; have := hn' i; omega⟩) (Finset.mem_image_of_mem _ hq)
    (fun h ↦ let ⟨w, hw, he⟩ := Finset.mem_image.mp h; hp_not (scaleH_inj hH he ▸ hw))
    (fun i ↦ mul_nonneg hH_pos.le (hp.1 i).1) hps_le hsum
    fun z hz _ i ↦ by have := scaledInvDasSet_q_pos hH hps_le hz i; linarith)

/-- Theorem 6.4: `invDasSet H` on `typeVIIIParetoFront` is locally optimal at
`r = (-1 / H, -1 / H, -1 / H)`, with strict decrease for every non-member replacement
(`journal_version.tex:770-776`). -/
theorem theorem_6_4_invDas_locally_optimal (H : ℕ) (hH : 0 < H) :
    let := Classical.decEq (Fin 3 → ℝ)
    let r : Fin 3 → ℝ := ![-1 / (H : ℝ), -1 / (H : ℝ), -1 / (H : ℝ)]
    IsLocallyHvOptimal typeVIIIParetoFront r (invDasSet H) ∧
      ∀ p ∈ typeVIIIParetoFront, p ∉ invDasSet H → ∀ q ∈ invDasSet H,
        hvMax (insert p ((invDasSet H).erase q)) r < hvMax (invDasSet H) r :=
  remark_5_typeVIII_ref_le H hH (-1 / (H : ℝ)) le_rfl

/-- Remark 5 (failure regime): for all `H ≥ 1` and `-1 / H < r_val ≤ 0`, replacing
`![0, 1, 1] ∈ invDasSet H` strictly increases `hvMax`, so `invDasSet H` is not locally optimal
(`journal_version.tex:779-781`). -/
theorem remark_5_typeVIII_ref_gt (H : ℕ) (hH : 0 < H) (r_val : ℝ)
    (hr_gt : -1 / (H : ℝ) < r_val) (hr_le : r_val ≤ 0) :
    let := Classical.decEq (Fin 3 → ℝ)
    let r : Fin 3 → ℝ := ![r_val, r_val, r_val]
    (∃ p ∈ typeVIIIParetoFront, ∃ q ∈ invDasSet H,
      hvMax (invDasSet H) r < hvMax (insert p ((invDasSet H).erase q)) r) ∧
      ¬ IsLocallyHvOptimal typeVIIIParetoFront r (invDasSet H) := by
  dsimp only; let := Classical.decEq (Fin 3 → ℝ)
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH; have hH_ne := hH_pos.ne'
  have h1H : (1 : ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨hs_gt, hs_le⟩ := scaleH_ref_bounds hH hr_gt hr_le
  let s := (H : ℝ) * r_val; let ε := (1 + s) / 2; let q : Fin 3 → ℝ := ![0, 1, 1]
  let p : Fin 3 → ℝ := ![ε / H, 1 - ε / (2 * H), 1 - ε / (2 * H)]
  have hε0 : 0 < ε := (by dsimp [ε]; linarith); have hε1 : ε ≤ 1 / 2 := (by dsimp [ε]; linarith)
  have hq : q ∈ invDasSet H := (mem_invDasSet_iff hH).mpr ⟨0, H, H, Nat.zero_le _, le_rfl,
    le_rfl, by omega, by ext i; fin_cases i <;> simp [q, div_self hH_ne]⟩
  have hp : p ∈ typeVIIIParetoFront := ⟨fun i ↦ by
    have : ε / (2 * (H : ℝ)) ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have : ε / (H : ℝ) ≤ 1 / 2 := (div_le_iff₀ hH_pos).mpr (by nlinarith)
    fin_cases i <;> dsimp [p] <;> constructor <;> linarith [div_nonneg hε0.le hH_pos.le,
      div_nonneg hε0.le (mul_nonneg zero_le_two hH_pos.le)], by dsimp [p]; ring⟩
  have hlt : hvMax (invDasSet H) ![r_val, r_val, r_val] <
      hvMax (insert p ((invDasSet H).erase q)) ![r_val, r_val, r_val] := by
    refine hvMax_replace_lt_of_boxes hH r_val s rfl ![0, (H : ℝ), (H : ℝ)]
      ![ε, (H : ℝ) - ε / 2, (H : ℝ) - ε / 2] ![s, (H : ℝ) - 1, (H : ℝ) - 1]
      ![s, (H : ℝ) - 1, (H : ℝ) - 1] hq (by ext i; fin_cases i <;> simp [scaleH, q])
      (by ext i; fin_cases i <;> dsimp [scaleH, p] <;> field_simp [hH_ne])
      (fun i ↦ by fin_cases i <;> dsimp <;> exact ⟨by linarith, by linarith, by linarith⟩)
      (by have hd : (ε - s) * ((H : ℝ) - ε / 2 - (H - 1)) * (H - ε / 2 - (H - 1)) -
              (0 - s) * ((H : ℝ) - (H - 1)) * (H - (H - 1)) = ε ^ 2 * (5 - ε) / 4 := by
            rw [show s = 2 * ε - 1 by dsimp [ε]; ring]; ring
          have := sq_pos_of_pos hε0; dsimp; nlinarith) (fun z hz ↦ ?_) fun w hw hlt ↦ by
        obtain ⟨n, hnH, _, rfl⟩ := (mem_scaledInvDasSet_iff hH).mp (Finset.mem_of_mem_erase hw)
        have := nat_le_of_sub_one_lt (by simpa using hlt 1)
        have := nat_le_of_sub_one_lt (by simpa using hlt 2); have := hnH 1; have := hnH 2
        exact (Finset.mem_erase.mp hw).1 (funext fun k ↦ by fin_cases k <;> simp <;> omega)
    obtain ⟨hrz, hzq⟩ := Set.mem_Icc.mp hz.1
    have hdom (k : Fin 3) (hk0 : k ≠ 0) (hk : z k < (H : ℝ) - 1) : False := by
      let n' j := if j = 0 then 1 else if j = k then H - 1 else H
      refine hz.2 (mem_dominatedRegionMaxBox_iff.mpr ⟨natVec n', Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrFun h 0; simp [n'] at this, (mem_scaledInvDasSet_iff hH).mpr ⟨n', fun m ↦ by
          dsimp [n']; split_ifs <;> omega, by dsimp [n']; fin_cases k <;> simp_all <;> omega,
          rfl⟩⟩, fun j ↦ vec3_const s j ▸ hrz j, fun j ↦ ?_⟩)
      change z j ≤ (n' j : ℝ); dsimp [n']; split_ifs with h0 hjk
      · rw [h0]; push_cast; linarith [show z 0 ≤ 0 by simpa using hzq 0]
      · rw [hjk, Nat.cast_sub hH]; push_cast; exact hk.le
      · exact (hzq j).trans_eq (by fin_cases j <;> simp_all)
    exact ⟨forall_fin3 (vec3_const s 0 ▸ hrz 0) (by_contra fun h ↦ hdom 1 (by decide)
      (by simpa using not_le.mp h)) (by_contra fun h ↦ hdom 2 (by decide)
      (by simpa using not_le.mp h)), hzq⟩
  exact ⟨⟨p, hp, q, hq, hlt⟩, fun h ↦ hlt.not_ge ((isLocallyHvOptimal_iff.mp h).2 p hp q hq)⟩
end TypeVIIAndVIII
end Papers.arxiv_2104_09736

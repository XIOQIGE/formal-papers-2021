module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schulze, Cameron Millar, Arek
   Mazurek, William Baker, "States of self-stress in symmetric frameworks and applications",
   arXiv:2108.06620 (v1), https://arxiv.org/abs/2108.06620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06620.DihedralC3vC4v
public import Papers.arxiv_2108_06620.DihedralC2v
public import Papers.arxiv_2108_06620.ReflectionSymmetry

/-!
# Examples 3 and 4: Concrete $\mathcal{C}_{4v}$ Planar Frameworks and Affine Symmetry Breaking

Formalizes Example 3 (``, Figure 7(a) and 7(b)) and Example 4 (``,
Figure 8(a) and 8(b), plus the line 1802 erratum witness) of Schulze, Millar, Mazurek, and Baker
(`arXiv:2108.06620v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
Figure 7(a) ($28$ joints, $56$ bars), Figure 7(b) ($48$ joints, $104$ bars), and Figure 8(a)--(b)
($33$ joints, $72$ bars deduplicated from TikZ, with `fig8Stretch` breaking $\mathcal{C}_{4v}$
to $\mathcal{C}_{2v}$ while preserving `selfStressDim` and `mechanismDim`).

Erratum: line 1802 of `arXiv:2108.06620v1` writes `-5A_1 + 2A_2 - 2B_1 - 2B_2 - 2E` for Figure
8(a); the true decomposition is `-5A_1 + 2A_2 - B_1 - B_2 - 2E`
(`fig8a_line1802_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry DihedralGroup

/-! ### Fast list-based integer planar verifier and $\mathcal{C}_{4v}$ generator helpers -/

section FastCertHelpers

private def scaledRatInt (d : ℕ) (xy : ℤ × ℤ) : ℚ × ℚ := ((xy.1 : ℚ) / d, (xy.2 : ℚ) / d)
private def symAdjOfEdges {n : ℕ} (edges : List (Fin n × Fin n)) (i j : Fin n) : Bool :=
  edges.any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)
private theorem symAdj_iff {n : ℕ} {edges : List (Fin n × Fin n)} {i j : Fin n} :
    symAdjOfEdges edges i j = true ↔ ∃ e ∈ edges, e.1 = i ∧ e.2 = j ∨ e.1 = j ∧ e.2 = i := by
  simp [symAdjOfEdges]
private def validEdgeList {n : ℕ} : List (Fin n × Fin n) → Bool
  | [] => true
  | e :: es => decide (e.1 < e.2) && es.all (fun x ↦ decide (e ≠ x)) && validEdgeList es
private theorem validEdgeList_spec {n : ℕ} (edges : List (Fin n × Fin n))
    (h : validEdgeList edges = true) : (∀ e ∈ edges, e.1 < e.2) ∧ edges.Nodup := by
  induction edges with | nil => simp | cons e es ih =>
    simp only [validEdgeList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ h.1.1) ((ih h.2).1 x),
      List.nodup_cons.mpr ⟨fun he ↦ h.1.2 e he rfl, (ih h.2).2⟩⟩
private def mkGraphOfEdges {n : ℕ} (edges : List (Fin n × Fin n))
    (hv : validEdgeList edges = true) : SimpleGraph (Fin n) where
  Adj i j := symAdjOfEdges edges i j = true
  symm := ⟨fun _ _ h ↦ symAdj_iff.mpr <| by
    obtain ⟨p, hp, h1 | h2⟩ := symAdj_iff.mp h <;>
      [exact ⟨p, hp, Or.inr h1⟩; exact ⟨p, hp, Or.inl h2⟩]⟩
  loopless := ⟨fun i h ↦ by
    obtain ⟨e, he, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ := symAdj_iff.mp h <;>
      exact (validEdgeList_spec edges hv).1 e he |>.ne h2.symm⟩
private def allPairsCheck {α : Type*} (P : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (P a) && allPairsCheck P l
private theorem allPairsCheck_spec {α : Type*} {P : α → α → Bool} {l : List α}
    (h : allPairsCheck P l = true) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    P x y = true ∨ P y x = true := by
  induction l with | nil => cases hx | cons a rest ih =>
    simp only [allPairsCheck, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    exacts [(hne rfl).elim, Or.inl (h.1 y hy'), Or.inr (h.1 x hx'), ih h.2 hx' hy']
private def crossZ (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
private def dotZ (a b c d : ℤ × ℤ) : ℤ := (a.1 - b.1) * (c.1 - d.1) + (a.2 - b.2) * (c.2 - d.2)
private def sepZ (a b c d : ℤ × ℤ) : Bool :=
  let s1 := crossZ a b c; let s2 := crossZ a b d; decide (0 ≤ s1 * s2 ∧ (s1 ≠ 0 ∨ s2 ≠ 0))
private def disjSegZ (a b c d : ℤ × ℤ) : Bool :=
  sepZ a b c d || sepZ c d a b || decide (crossZ a b c = 0 ∧ crossZ a b d = 0 ∧
    ((dotZ c a b a ≤ 0 ∧ dotZ d a b a ≤ 0) ∨ (0 ≤ dotZ c b b a ∧ 0 ≤ dotZ d b b a)))
private def fastPlanarIntCheck {n : ℕ} (edges : List (Fin n × Fin n)) (z : Fin n → ℤ × ℤ)
    (i₀ i₁ i₂ : Fin n) : Bool :=
  allPairsCheck (fun i j ↦ decide (z i ≠ z j)) (List.finRange n) &&
  decide (crossZ (z i₀) (z i₁) (z i₂) ≠ 0) &&
  (edges.all fun e ↦ (List.finRange n).all fun k ↦
    decide (crossZ (z e.1) (z e.2) (z k) ≠ 0 ∨ 0 ≤ dotZ (z k) (z e.1) (z k) (z e.2))) &&
  allPairsCheck (fun e₁ e₂ ↦ disjSegZ (z e₁.1) (z e₁.2) (z e₂.1) (z e₂.2)) edges

private noncomputable def intPoint (a : ℤ × ℤ) : Plane := ratPoint (a.1, a.2)
private theorem mem_openSeg_intPoint {a b : ℤ × ℤ} {x : Plane}
    (hx : x ∈ openSegment ℝ (intPoint a) (intPoint b)) : ∃ t : ℝ,
    0 < t ∧ t < 1 ∧ x 0 = (1 - t) * a.1 + t * b.1 ∧ x 1 = (1 - t) * a.2 + t * b.2 := by
  rw [openSegment_eq_image_lineMap, Set.mem_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  exact ⟨t, ht0, ht1, by simp [intPoint, AffineMap.lineMap_apply_module],
    by simp [intPoint, AffineMap.lineMap_apply_module]⟩
private theorem sq_sum_pos_of_neZ {a b : ℤ × ℤ} (hab : a ≠ b) :
    0 < ((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h ↦ ?_
  have ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h.symm
  exact hab (Prod.ext (Int.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp h1))).symm
    (Int.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))).symm)
private theorem not_sepZ_of_inter {a b c d : ℤ × ℤ} {x : Plane}
    (hab : x ∈ openSegment ℝ (intPoint a) (intPoint b))
    (hcd : x ∈ openSegment ℝ (intPoint c) (intPoint d)) : sepZ a b c d = false := by
  by_contra htr; have hs := Bool.eq_true_of_not_eq_false htr
  simp only [sepZ, decide_eq_true_eq] at hs
  obtain ⟨t, _, _, htx0, htx1⟩ := mem_openSeg_intPoint hab
  obtain ⟨s, hs0, hs1, hsx0, hsx1⟩ := mem_openSeg_intPoint hcd
  set u : ℝ := (crossZ a b c : ℝ); set v : ℝ := (crossZ a b d : ℝ)
  have hz : (1 - s) * u + s * v = 0 := by
    simp only [u, v, crossZ, Int.cast_sub, Int.cast_mul]
    linear_combination ((b.1 : ℝ) - a.1) * (hsx1.symm.trans htx1) -
      ((b.2 : ℝ) - a.2) * (hsx0.symm.trans htx0)
  have hm : (0 : ℝ) ≤ (crossZ a b c : ℝ) * crossZ a b d := by exact_mod_cast hs.1
  change 0 ≤ u * v at hm
  have h1 : (1 - s) * u ^ 2 + s * (u * v) = 0 := by linear_combination u * hz
  have h2 : (1 - s) * (u * v) + s * v ^ 2 = 0 := by linear_combination v * hz
  have hc : u ^ 2 = 0 := by nlinarith [mul_nonneg hs0.le hm, sq_nonneg u, sub_pos.mpr hs1]
  have hd : v ^ 2 = 0 := by nlinarith [mul_nonneg (sub_pos.mpr hs1).le hm, sq_nonneg v]
  exact hs.2.elim (fun h ↦ h (Int.cast_eq_zero.mp (sq_eq_zero_iff.mp hc)))
    (fun h ↦ h (Int.cast_eq_zero.mp (sq_eq_zero_iff.mp hd)))
private theorem disj_of_disjSegZ {a b c d : ℤ × ℤ} (hab : a ≠ b) (hd : disjSegZ a b c d = true) :
    Disjoint (openSegment ℝ (intPoint a) (intPoint b))
      (openSegment ℝ (intPoint c) (intPoint d)) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  simp only [disjSegZ, not_sepZ_of_inter hx1 hx2, not_sepZ_of_inter hx2 hx1, Bool.false_or,
    decide_eq_true_eq] at hd
  obtain ⟨t, ht0, ht1, htx0, htx1⟩ := mem_openSeg_intPoint hx1
  obtain ⟨s, hs0, hs1, hsx0, hsx1⟩ := mem_openSeg_intPoint hx2
  set L : ℝ := ((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2
  have hsq : 0 < L := sq_sum_pos_of_neZ hab
  rcases hd.2.2 with ⟨hc, hd'⟩ | ⟨hc, hd'⟩
  · have : (1 - s) * (dotZ c a b a : ℝ) + s * (dotZ d a b a : ℝ) = t * L := by
      simp only [L, dotZ, Int.cast_add, Int.cast_mul, Int.cast_sub]
      linear_combination ((b.1 : ℝ) - a.1) * (hsx0.symm.trans htx0) +
        ((b.2 : ℝ) - a.2) * (hsx1.symm.trans htx1)
    nlinarith [mul_pos ht0 hsq, (by exact_mod_cast hc : (dotZ c a b a : ℝ) ≤ 0),
      (by exact_mod_cast hd' : (dotZ d a b a : ℝ) ≤ 0)]
  · have : (1 - s) * (dotZ c b b a : ℝ) + s * (dotZ d b b a : ℝ) = -(1 - t) * L := by
      simp only [L, dotZ, Int.cast_add, Int.cast_mul, Int.cast_sub]
      linear_combination ((b.1 : ℝ) - a.1) * (hsx0.symm.trans htx0) +
        ((b.2 : ℝ) - a.2) * (hsx1.symm.trans htx1)
    nlinarith [mul_pos (sub_pos.mpr ht1) hsq, (by exact_mod_cast hc : (0 : ℝ) ≤ dotZ c b b a),
      (by exact_mod_cast hd' : (0 : ℝ) ≤ dotZ d b b a)]

private theorem isPlanar_of_fastPlanarIntCheck {n : ℕ} (edges : List (Fin n × Fin n))
    (hv : validEdgeList edges = true) {d : ℕ} (hd : 0 < d) (z : Fin n → ℤ × ℤ)
    {i₀ i₁ i₂ : Fin n} (hchk : fastPlanarIntCheck edges z i₀ i₁ i₂ = true) :
    IsPlanarFramework (mkGraphOfEdges edges hv) (fun i ↦ ratPoint (scaledRatInt d (z i))) := by
  simp only [fastPlanarIntCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hinj_raw, hcross⟩, hvtx⟩, hedge⟩
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  set p : Fin n → Plane := fun i ↦ ratPoint (scaledRatInt d (z i))
  set p₀ : Fin n → Plane := fun i ↦ intPoint (z i)
  have hp_smul : ∀ i : Fin n, p i = (d : ℝ)⁻¹ • p₀ i := fun i ↦ by
    ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [p, p₀, intPoint, scaledRatInt, div_eq_inv_mul]
  have hinjZ : ∀ i j : Fin n, i ≠ j → z i ≠ z j := fun i j hne ↦ by
    rcases allPairsCheck_spec hinj_raw (List.mem_finRange i) (List.mem_finRange j) hne with
      h | h <;> simp only [decide_eq_true_eq] at h <;> [exact h; exact h.symm]
  have hinj : Function.Injective p := fun i j hij ↦ by
    by_contra hne
    have hq := ratPoint_injective (smul_right_injective Plane (inv_ne_zero hdR)
      (by simpa only [← hp_smul] using hij : (d : ℝ)⁻¹ • p₀ i = (d : ℝ)⁻¹ • p₀ j))
    exact hinjZ i j hne (Prod.ext (Int.cast_injective (congr_arg Prod.fst hq))
      (Int.cast_injective (congr_arg Prod.snd hq)))
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := by
    rw [eq_top_iff]; intro w _; set D : ℝ := (crossZ (z i₀) (z i₁) (z i₂) : ℝ)
    have hdet : D ≠ 0 := Int.cast_ne_zero.mpr hcross
    let w' : Plane := (d : ℝ) • w
    set α : ℝ := ((w' 0 - (z i₀).1) * ((z i₂).2 - (z i₀).2) -
      (w' 1 - (z i₀).2) * ((z i₂).1 - (z i₀).1)) / D
    set β : ℝ := (((z i₁).1 - (z i₀).1) * (w' 1 - (z i₀).2) -
      ((z i₁).2 - (z i₀).2) * (w' 0 - (z i₀).1)) / D
    let idx : Fin 3 → Fin n := ![i₀, i₁, i₂]; let wts : Fin 3 → ℝ := ![1 - α - β, α, β]
    have hw_sum : ∑ k : Fin 3, wts k = 1 := by simp [wts, Fin.sum_univ_three]; ring
    have hw_eq : Finset.univ.affineCombination ℝ (p ∘ idx) wts = w := by
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum (p i₀)]
      ext c; simp only [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, Function.comp_apply,
        vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change ((1 - α - β) * (p i₀ c - p i₀ c) + α * (p i₁ c - p i₀ c) +
        β * (p i₂ c - p i₀ c)) + p i₀ c = w c
      rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
        (simp only [p, scaledRatInt, ratPoint_apply_zero, ratPoint_apply_one, Rat.cast_div,
          Rat.cast_intCast, Rat.cast_natCast, α, β, w', PiLp.smul_apply, smul_eq_mul];
         field_simp [hdet, hdR]; simp only [D, crossZ, Int.cast_sub, Int.cast_mul]; ring)
    exact hw_eq ▸ affineSpan_mono ℝ (Set.range_comp_subset_range idx p)
      (affineCombination_mem_affineSpan hw_sum (p ∘ idx))
  have hmem_seg : ∀ {i j : Fin n} {x : Plane},
      x ∈ openSegment ℝ (p i) (p j) → (d : ℝ) • x ∈ openSegment ℝ (p₀ i) (p₀ j) := by
    intro i j x hx; rw [hp_smul i, hp_smul j] at hx
    simp only [openSegment_eq_image_lineMap, Set.mem_image, AffineMap.lineMap_apply_module] at hx ⊢
    obtain ⟨t, ht, htx⟩ := hx; refine ⟨t, ht, ?_⟩
    rw [← htx, smul_add, smul_comm (d : ℝ) (1 - t), smul_comm (d : ℝ) t,
      smul_inv_smul₀ hdR, smul_inv_smul₀ hdR]
  have edge_mem : ∀ {u v : Fin n}, (mkGraphOfEdges edges hv).Adj u v →
      ∃ e ∈ edges, e.1 < e.2 ∧ (s(u, v) : Sym2 (Fin n)) = s(e.1, e.2) ∧
        openSegment ℝ (p₀ u) (p₀ v) = openSegment ℝ (p₀ e.1) (p₀ e.2) := fun huv ↦ by
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := symAdj_iff.mp huv
    exacts [⟨e, he, (validEdgeList_spec edges hv).1 e he, rfl, rfl⟩,
      ⟨e, he, (validEdgeList_spec edges hv).1 e he, Sym2.eq_swap, openSegment_symm ℝ _ _⟩]
  rw [isPlanarFramework_iff]; refine ⟨hinj, hspan, isNonCrossingBars_iff.mpr ⟨?_, ?_⟩⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne_sym
    obtain ⟨e₁, he₁, hlt₁, hs₁, hseg₁⟩ := edge_mem h₁
    obtain ⟨e₂, he₂, hlt₂, hs₂, hseg₂⟩ := edge_mem h₂
    have hne_e : e₁ ≠ e₂ := fun heq ↦ hne_sym (hs₁.trans ((heq ▸ rfl :
      (s(e₁.1, e₁.2) : Sym2 (Fin n)) = s(e₂.1, e₂.2)).trans hs₂.symm))
    rw [Set.disjoint_left]; intro y hy1 hy2
    refine Set.disjoint_left.mp ?_ (hmem_seg hy1) (hmem_seg hy2); rw [hseg₁, hseg₂]
    rcases allPairsCheck_spec hedge he₁ he₂ hne_e with hd1 | hd2
    exacts [disj_of_disjSegZ (hinjZ e₁.1 e₁.2 hlt₁.ne) hd1,
      (disj_of_disjSegZ (hinjZ e₂.1 e₂.2 hlt₂.ne) hd2).symm]
  · intro u v k huv hmem; obtain ⟨e, he, hlt_e, _, hseg⟩ := edge_mem huv
    have hmem₀ : p₀ k ∈ openSegment ℝ (p₀ e.1) (p₀ e.2) := by
      have := hseg ▸ hmem_seg hmem; rwa [hp_smul k, smul_inv_smul₀ hdR] at this
    obtain ⟨t, ht0, ht1, hx0, hx1⟩ := mem_openSeg_intPoint hmem₀
    simp only [p₀, intPoint, ratPoint_apply_zero, ratPoint_apply_one, Rat.cast_intCast] at hx0 hx1
    have hcr0 : crossZ (z e.1) (z e.2) (z k) = 0 := (Int.cast_eq_zero (α := ℝ)).mp (by
      simp only [crossZ, Int.cast_sub, Int.cast_mul]; rw [hx0, hx1]; ring)
    have hdot_neg : ((dotZ (z k) (z e.1) (z k) (z e.2) : ℤ) : ℝ) < 0 := by
      have heq : ((dotZ (z k) (z e.1) (z k) (z e.2) : ℤ) : ℝ) =
          -t * (1 - t) * (((z e.2).1 - (z e.1).1) ^ 2 + ((z e.2).2 - (z e.1).2) ^ 2) := by
        simp only [dotZ, Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [hx0, hx1]; ring
      rw [heq]; nlinarith [mul_pos (mul_pos ht0 (sub_pos.mpr ht1))
        (sq_sum_pos_of_neZ (hinjZ e.1 e.2 hlt_e.ne))]
    exact (hvtx e he k (List.mem_finRange k)).elim (· hcr0)
      fun hge ↦ not_lt_of_ge (by exact_mod_cast hge) hdot_neg

private theorem card_filter_fin_length_eq_countP {α : Type*} (l : List α) (q : α → Bool) :
    (Finset.univ.filter fun k : Fin l.length ↦ q l[k] = true).card = l.countP q := by
  induction l with | nil => simp | cons a t ih =>
    dsimp only [List.length_cons]; rw [Finset.card_filter, Fin.sum_univ_succ, List.countP_cons]
    have htail : (∑ i : Fin t.length, if q (a :: t)[i.succ] = true then 1 else 0) =
        t.countP q := by rw [← ih, Finset.card_filter]; rfl
    rw [htail]; change (if q a = true then 1 else 0) + t.countP q = _; split_ifs <;> omega
private theorem countP_split {α : Type*} (q : α → Bool) (l : List α) (m : ℕ) :
    l.countP q = (l.take m).countP q + (l.drop m).countP q := by
  rw [← List.countP_append, List.take_append_drop]
private def edgeFixBool {n : ℕ} (f : Fin n → Fin n) (p : Fin n × Fin n) : Bool :=
  (f p.1 == p.1 && f p.2 == p.2) || (f p.1 == p.2 && f p.2 == p.1)
private theorem card_and_fixed_of_edges {n : ℕ} (edges : List (Fin n × Fin n))
    (hv : validEdgeList edges = true) {Γ : Type*} [Group Γ] [MulAction Γ (Fin n)]
    (hG : IsGraphSymmetry Γ (mkGraphOfEdges edges hv)) :
    Nat.card (mkGraphOfEdges edges hv).edgeSet = edges.length ∧
      freedomNumber (mkGraphOfEdges edges hv) = 2 * (n : ℤ) - (edges.length : ℤ) - 3 ∧
      ∀ (g : Γ) (f : Fin n → Fin n), (∀ i, g • i = f i) →
        fixedEdgeCount hG g = edges.countP (edgeFixBool f) := by
  let G := mkGraphOfEdges edges hv; let _ := Fintype.ofFinite G.edgeSet
  let _ := Classical.decEq G.edgeSet; obtain ⟨hlt, hnd⟩ := validEdgeList_spec edges hv
  let toEdge : Fin edges.length → G.edgeSet := fun k ↦ ⟨s(edges[k].1, edges[k].2),
    G.mem_edgeSet.mpr <| symAdj_iff.mpr ⟨edges[k], List.getElem_mem k.isLt, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hbij : Function.Bijective toEdge := ⟨fun k₁ k₂ heq ↦ by
    rcases Sym2.eq_iff.mp (congr_arg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact List.nodup_iff_injective_getElem.mp hnd (Prod.ext h1 h2)
    · exact False.elim (lt_asymm (hlt _ (List.getElem_mem k₁.isLt))
        (h1 ▸ h2 ▸ hlt _ (List.getElem_mem k₂.isLt))), fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := symAdj_iff.mp (G.mem_edgeSet.mp he) <;>
      obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.mp hp
    · exact ⟨⟨k, hk⟩, Subtype.ext (by simp [toEdge, hkp])⟩
    · exact ⟨⟨k, hk⟩, Subtype.ext (by simp [toEdge, hkp, Sym2.eq_swap])⟩⟩
  have hcard : Nat.card G.edgeSet = edges.length := by
    rw [Nat.card_congr (Equiv.ofBijective toEdge hbij).symm, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  refine ⟨hcard, ?_, fun g f hf ↦ ?_⟩
  · rw [freedomNumber_def, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [fixedEdgeCount_eq_card_filter, ← card_filter_fin_length_eq_countP, eq_comm]
    have hiff : ∀ k : Fin edges.length,
        smulEdge hG g (toEdge k) = toEdge k ↔ edgeFixBool f edges[k] = true := fun k ↦ by
      change smulEdge hG g ⟨s(edges[k].1, edges[k].2), _⟩ = ⟨s(edges[k].1, edges[k].2), _⟩ ↔ _
      simp only [smulEdge_mk, Subtype.mk.injEq, Sym2.eq_iff, hf, edgeFixBool,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    refine Finset.card_bij (fun k _ ↦ toEdge k) (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hiff k).mpr (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ heq ↦ hbij.1 heq) fun e he ↦ ?_
    obtain ⟨k, rfl⟩ := hbij.2 e
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff k).mp (Finset.mem_filter.mp he).2⟩,
      rfl⟩

private def dihedralAct4OfGens {n : ℕ} (rot refl : Fin n → Fin n) :
    DihedralGroup 4 → Fin n → Fin n
  | .r a, i => rot^[a.val] i | .sr a, i => refl (rot^[a.val] i)
private theorem rot_iter_mod4 {n : ℕ} (rot : Fin n → Fin n) (hrot4 : ∀ i, rot^[4] i = i)
    (k : ℕ) (i : Fin n) : rot^[k] i = rot^[k % 4] i := by
  have h4 : ∀ q i, rot^[4 * q] i = i := fun q ↦ by
    induction q with | zero => simp | succ q ih =>
      intro i; rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hrot4, ih]
  conv_lhs => rw [← Nat.div_add_mod k 4, Function.iterate_add_apply, h4 (k / 4)]
private theorem rot_iter_refl {n : ℕ} (rot refl : Fin n → Fin n)
    (hconj : ∀ i, rot (refl i) = refl (rot^[3] i)) (k : ℕ) (i : Fin n) :
    rot^[k] (refl i) = refl (rot^[3 * k] i) := by
  induction k generalizing i with | zero => simp | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hconj, Nat.mul_succ, add_comm, Function.iterate_add_apply]
@[instance_reducible]
private def mulAction_dihedralAct4OfGens {n : ℕ} (rot refl : Fin n → Fin n)
    (hrot4 : ∀ i, rot^[4] i = i) (hrefl2 : ∀ i, refl (refl i) = i)
    (hconj : ∀ i, rot (refl i) = refl (rot^[3] i)) : MulAction (DihedralGroup 4) (Fin n) where
  smul := dihedralAct4OfGens rot refl
  one_smul _ := rfl
  mul_smul g₁ g₂ i := by
    have hmod : ∀ a b : ZMod 4, (b - a).val = (3 * a.val + b.val) % 4 := by clear * -; decide
    cases g₁ with
    | r a => cases g₂ with
      | r b => change rot^[(a + b).val] i = rot^[a.val] (rot^[b.val] i); rw [←
          Function.iterate_add_apply, rot_iter_mod4 rot hrot4 (a.val + b.val), ZMod.val_add]
      | sr b => change refl (rot^[(b - a).val] i) = rot^[a.val] (refl (rot^[b.val] i)); rw [
          rot_iter_refl rot refl hconj, ← Function.iterate_add_apply,
          rot_iter_mod4 rot hrot4 (3 * a.val + b.val), hmod]
    | sr a => cases g₂ with
      | r b => change refl (rot^[(a + b).val] i) = refl (rot^[a.val] (rot^[b.val] i)); rw [←
          Function.iterate_add_apply, rot_iter_mod4 rot hrot4 (a.val + b.val), ZMod.val_add]
      | sr b => change rot^[(b - a).val] i = refl (rot^[a.val] (refl (rot^[b.val] i))); rw [
          rot_iter_refl rot refl hconj, hrefl2, ← Function.iterate_add_apply,
          rot_iter_mod4 rot hrot4 (3 * a.val + b.val), hmod]
private theorem isGraphSymmetry_dihedral4_of_gens {n : ℕ} (edges : List (Fin n × Fin n))
    (hv : validEdgeList edges = true) (rot refl : Fin n → Fin n) (hrot4 : ∀ i, rot^[4] i = i)
    (hrefl2 : ∀ i, refl (refl i) = i) (hconj : ∀ i, rot (refl i) = refl (rot^[3] i))
    (hrotE : (edges.all fun e ↦ symAdjOfEdges edges (rot e.1) (rot e.2)) = true)
    (hreflE : (edges.all fun e ↦ symAdjOfEdges edges (refl e.1) (refl e.2)) = true) :
    let _ := mulAction_dihedralAct4OfGens rot refl hrot4 hrefl2 hconj
    IsGraphSymmetry (DihedralGroup 4) (mkGraphOfEdges edges hv) := by
  let _ := mulAction_dihedralAct4OfGens rot refl hrot4 hrefl2 hconj
  let G := mkGraphOfEdges edges hv
  have ofAll : ∀ f : Fin n → Fin n,
      (edges.all fun e ↦ symAdjOfEdges edges (f e.1) (f e.2)) = true →
      ∀ u v, G.Adj u v → G.Adj (f u) (f v) := fun f hf u v huv ↦ by
    simp only [List.all_eq_true] at hf
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := symAdj_iff.mp huv
    exacts [hf e he, SimpleGraph.Adj.symm (hf e he)]
  have hrotG := ofAll rot hrotE; have hreflG := ofAll refl hreflE
  have hiter : ∀ k u v, G.Adj u v → G.Adj (rot^[k] u) (rot^[k] v) := fun k ↦ by
    induction k with | zero => intro _ _ h; exact h | succ k ih =>
      intro u v h; simpa only [Function.iterate_succ_apply'] using hrotG _ _ (ih u v h)
  rw [isGraphSymmetry_iff]; intro g u v huv
  cases g with | r a => exact hiter a.val u v huv | sr a => exact hreflG _ _ (hiter a.val u v huv)
private theorem isEquivariant_dihedral4_of_gens {n : ℕ} (d : ℕ) (z : Fin n → ℤ × ℤ)
    (rot refl : Fin n → Fin n) (hrot4 : ∀ i, rot^[4] i = i) (hrefl2 : ∀ i, refl (refl i) = i)
    (hconj : ∀ i, rot (refl i) = refl (rot^[3] i))
    (hrotZ : ((List.finRange n).all fun i ↦ decide (z (rot i) = (-(z i).2, (z i).1))) = true)
    (hreflZ : ((List.finRange n).all fun i ↦ decide (z (refl i) = (-(z i).1, (z i).2))) = true) :
    let _ := mulAction_dihedralAct4OfGens rot refl hrot4 hrefl2 hconj
    IsEquivariantConfig (dihedralPlaneRep 4) (fun i ↦ ratPoint (scaledRatInt d (z i))) := by
  let _ := mulAction_dihedralAct4OfGens rot refl hrot4 hrefl2 hconj
  simp only [List.all_eq_true, decide_eq_true_eq] at hrotZ hreflZ
  let p : Fin n → Plane := fun i ↦ ratPoint (scaledRatInt d (z i))
  have hr1 : ∀ i, p (rot i) = dihedralPlaneRep 4 (r 1) (p i) := fun i ↦ by
    have ha : dihedralAngle 4 1 = Real.pi / 2 := by
      rw [dihedralAngle_def, show (1 : ZMod 4).val = 1 from rfl]; push_cast; ring
    rw [dihedralPlaneRep_r, ha]; ext c
    rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [p, scaledRatInt, hrotZ i (List.mem_finRange i), neg_div]
  have hs0 : ∀ i, p (refl i) = dihedralPlaneRep 4 (sr 0) (p i) := fun i ↦ by
    have ha : dihedralAngle 4 0 = 0 := by rw [dihedralAngle_def, ZMod.val_zero]; simp
    rw [dihedralPlaneRep_sr, ha]; ext c
    rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [p, scaledRatInt, hreflZ i (List.mem_finRange i), neg_div]
  have hiter : ∀ k i, p (rot^[k] i) = dihedralPlaneRep 4 (r 1 ^ k) (p i) := fun k ↦ by
    induction k with | zero => intro i; simp | succ k ih =>
      intro i; rw [Function.iterate_succ_apply', hr1, ih, pow_succ', map_mul, mul_apply_eq_comp]
  have hp1 : ∀ a : ZMod 4, r (1 : ZMod 4) ^ a.val = r a := by clear * -; decide
  have hp2 : ∀ a : ZMod 4, sr (0 : ZMod 4) * r 1 ^ a.val = sr a := by clear * -; decide
  rw [isEquivariantConfig_iff]; intro g i; cases g with
  | r a => change p (rot^[a.val] i) = _; rw [hiter, hp1]
  | sr a =>
    change p (refl (rot^[a.val] i)) = _; rw [hs0, hiter, ← mul_apply_eq_comp, ← map_mul, hp2]
private theorem fixedEdgeCount_compHom {Γ' Γ V : Type*} [Group Γ'] [Group Γ] [Finite V]
    [MulAction Γ V] (φ : Γ' →* Γ) {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) :
    let _ := MulAction.compHom V φ
    ∀ (hG' : IsGraphSymmetry Γ' G) (g' : Γ'), fixedEdgeCount hG' g' = fixedEdgeCount hG (φ g') := by
  classical
  intro _ hG' g'; let _ := Fintype.ofFinite G.edgeSet
  rw [fixedEdgeCount_eq_card_filter, fixedEdgeCount_eq_card_filter]; congr 1; ext ⟨e, he⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; revert he
  refine Sym2.ind (fun u v _ ↦ ?_) e; simp only [smulEdge_mk, Subtype.mk.injEq]; rfl
private theorem c4v_restrict_c2v {V : Type*} [Finite V] [MulAction (DihedralGroup 4) V]
    {G : SimpleGraph V} (hG : IsGraphSymmetry (DihedralGroup 4) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 4) p) :
    let _ := MulAction.compHom V c2vToC4vHom
    ∃ hG2 : IsGraphSymmetry (DihedralGroup 2) G, IsEquivariantConfig (dihedralPlaneRep 2) p ∧
      fixedVertexCount V c2vHalfTurn = fixedVertexCount V (r (1 : ZMod 4)) ∧
      fixedEdgeCount hG2 c2vHalfTurn = 0 ∧ fixedEdgeCount hG2 c2vReflV = fixedEdgeCount hG (sr 0) ∧
      fixedEdgeCount hG2 c2vReflH = fixedEdgeCount hG (sr 0) := by
  classical
  let _ := Fintype.ofFinite V; let _ := MulAction.compHom V c2vToC4vHom
  have hG2 : IsGraphSymmetry (DihedralGroup 2) G :=
    isGraphSymmetry_iff.mpr fun g _ _ huv ↦ hG (c2vToC4vHom g) huv
  have hp2 : IsEquivariantConfig (dihedralPlaneRep 2) p := isEquivariantConfig_iff.mpr fun g i ↦ by
    rw [← dihedralPlaneRep_comp_c2vToC4vHom]; exact hp (c2vToC4vHom g) i
  have h2 : c2vToC4vHom c2vHalfTurn = r (2 : ZMod 4) := by
    rw [c2vHalfTurn_def, c2vToC4vHom_r, show (2 * ((1 : ZMod 2).val : ZMod 4)) = 2 by decide]
  have hv : c2vToC4vHom c2vReflV = sr (0 : ZMod 4) := by rw [c2vReflV_def, c2vToC4vHom_sr]; rfl
  have hh : c2vToC4vHom c2vReflH = sr (2 : ZMod 4) := by
    rw [c2vReflH_def, c2vToC4vHom_sr, show (2 * ((1 : ZMod 2).val : ZMod 4)) = 2 by decide]
  have hvc : fixedVertexCount V c2vHalfTurn = fixedVertexCount V (r (1 : ZMod 4)) := by
    rw [← fixedVertexCount_c4v_r_eq hpl.injective hp (by decide : (2 : ZMod 4) ≠ 0),
      fixedVertexCount_eq_card_filter, fixedVertexCount_eq_card_filter]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change c2vToC4vHom c2vHalfTurn • i = i ↔ _; rw [h2]
  have hfix := fixedEdgeCount_compHom c2vToC4vHom hG hG2
  refine ⟨hG2, hp2, hvc,
    (hfix c2vHalfTurn).trans (h2 ▸ fixedEdgeCount_c4v_r_eq_zero hG hpl hp (by decide)),
    (hfix c2vReflV).trans (hv ▸ rfl), (hfix c2vReflH).trans (hh ▸ fixedEdgeCount_c4v_sr_two hG)⟩
private theorem c4v_restrict_cs {V : Type*} [Finite V] [MulAction (DihedralGroup 4) V]
    {G : SimpleGraph V} (hG : IsGraphSymmetry (DihedralGroup 4) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 4) p) :
    let _ := MulAction.compHom V (reflSubgroupHom 4 0)
    ∃ hG1 : IsGraphSymmetry (DihedralGroup 1) G, IsEquivariantConfig (dihedralPlaneRep 1) p ∧
      fixedEdgeCount hG1 csMirror = fixedEdgeCount hG (sr 0) := by
  let _ := MulAction.compHom V (reflSubgroupHom 4 0)
  have hG1 : IsGraphSymmetry (DihedralGroup 1) G :=
    isGraphSymmetry_iff.mpr fun g _ _ huv ↦ hG (reflSubgroupHom 4 0 g) huv
  refine ⟨hG1, isEquivariantConfig_iff.mpr fun g i ↦ ?_,
    (fixedEdgeCount_compHom (reflSubgroupHom 4 0) hG hG1 csMirror).trans ?_⟩
  · rw [← dihedralPlaneRep_comp_reflSubgroupHom_zero 4]; exact hp (reflSubgroupHom 4 0 g) i
  · rw [csMirror_def, reflSubgroupHom_sr]
private theorem c2v_det_rw {V : Type*} [Fintype V] [MulAction (DihedralGroup 2) V]
    {G : SimpleGraph V} (hG : IsGraphSymmetry (DihedralGroup 2) G) {k : ℤ} {vc ev : ℕ}
    (hk : freedomNumber G = k) (hvc : fixedVertexCount V c2vHalfTurn = vc)
    (he2 : fixedEdgeCount hG c2vHalfTurn = 0)
    (hev : fixedEdgeCount hG c2vReflV = ev) (heh : fixedEdgeCount hG c2vReflH = ev) :
    c2vDetectedSelfStresses hG = max 0 (-((k - 2 * (vc : ℤ) - 2 * (ev : ℤ) + 3) / 4)) +
      max 0 (-((k - 2 * (vc : ℤ) + 2 * (ev : ℤ) - 1) / 4)) +
      2 * max 0 (-((k + 2 * (vc : ℤ) - 1) / 4)) ∧
    csDetectedSelfStressesReflV hG =
      max 0 (-((k - 2 * (vc : ℤ) - 2 * (ev : ℤ) + 3) / 4 + (k + 2 * (vc : ℤ) - 1) / 4)) +
      max 0 (-((k - 2 * (vc : ℤ) + 2 * (ev : ℤ) - 1) / 4 + (k + 2 * (vc : ℤ) - 1) / 4)) := by
  simp only [c2vDetectedSelfStresses_def, csDetectedSelfStressesReflV_def, c2vAlpha1_def,
    c2vAlpha2_def, c2vBeta1_def, c2vBeta2_def, hk, hvc, he2, heh, hev]; omega

end FastCertHelpers

/-! ### Example 3, Figure 7(a) -/

private def fig7aInt : Fin 28 → ℤ × ℤ := ![(-2, 2), (-2, 6), (-2, 10), (2, 2), (2, 6), (2, 10),
    (-2, -2), (-2, -6), (-2, -10), (2, -2), (2, -6), (2, -10), (-6, 6), (-6, 2), (-6, -2),
    (-6, -6), (6, 6), (6, 2), (6, -2), (6, -6), (-9, 9), (-10, 2), (-10, -2), (-9, -9), (9, 9),
    (10, 2), (10, -2), (9, -9)]
private def fig7aEdges : List (Fin 28 × Fin 28) := [(0, 1), (0, 3), (0, 6), (0, 13), (1, 2),
    (1, 4), (1, 12), (2, 5), (2, 12), (2, 20), (3, 4), (3, 9), (3, 17), (4, 5), (4, 16),
    (5, 16), (5, 24), (6, 7), (6, 9), (6, 14), (7, 8), (7, 10), (7, 15), (8, 11), (8, 15),
    (8, 23), (9, 10), (9, 18), (10, 11), (10, 19), (11, 19), (11, 27), (12, 13), (12, 20),
    (12, 21), (13, 14), (13, 21), (14, 15), (14, 22), (15, 22), (15, 23), (16, 17), (16, 24),
    (16, 25), (17, 18), (17, 25), (18, 19), (18, 26), (19, 26), (19, 27), (20, 21), (21, 22),
    (22, 23), (24, 25), (25, 26), (26, 27)]
private def fig7aRot : Fin 28 → Fin 28 := ![6, 14, 22, 0, 13, 21, 9, 18, 26, 3, 17, 25, 15, 7,
    10, 19, 12, 1, 4, 16, 23, 8, 11, 27, 20, 2, 5, 24]
private def fig7aRefl : Fin 28 → Fin 28 := ![3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8, 16, 17, 18,
    19, 12, 13, 14, 15, 24, 25, 26, 27, 20, 21, 22, 23]

/-- Underlying 28-vertex, 56-bar graph of Figure 7(a). -/
def fig7aGraph : SimpleGraph (Fin 28) := mkGraphOfEdges fig7aEdges (by decide)
/-- Exact rational joint coordinates of Figure 7(a). -/
def fig7aCoords (i : Fin 28) : ℚ × ℚ := scaledRatInt 5 (fig7aInt i)
/-- Planar joint configuration of Figure 7(a) in $\mathbb{R}^2$. -/
noncomputable def fig7aConfig (i : Fin 28) : Plane := ratPoint (fig7aCoords i)
/-- $\mathcal{C}_{4v}$ vertex action on Figure 7(a). -/
@[instance_reducible]
def fig7aMulAction : MulAction (DihedralGroup 4) (Fin 28) :=
  mulAction_dihedralAct4OfGens fig7aRot fig7aRefl (by decide) (by decide) (by decide)

section Example3Fig7a
attribute [local instance] fig7aMulAction

/-- Figure 7(a) is a valid non-crossing planar bar-joint framework. -/
theorem fig7a_isPlanarFramework : IsPlanarFramework fig7aGraph fig7aConfig :=
  isPlanar_of_fastPlanarIntCheck fig7aEdges (by decide) (by decide : 0 < 5) fig7aInt
    (i₀ := 0) (i₁ := 1) (i₂ := 3) (by decide)
/-- Figure 7(a) has $\mathcal{C}_{4v}$ graph symmetry. -/
theorem fig7a_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 4) fig7aGraph :=
  isGraphSymmetry_dihedral4_of_gens fig7aEdges (by decide) fig7aRot fig7aRefl
    (by decide) (by decide) (by decide) (by decide) (by decide)
/-- Figure 7(a) is $\mathcal{C}_{4v}$-equivariant under `dihedralPlaneRep 4`. -/
theorem fig7a_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 4) fig7aConfig :=
  isEquivariant_dihedral4_of_gens 5 fig7aInt fig7aRot fig7aRefl
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Example 3, Figure 7(a)**: $e = 56, k = -3, v_c = 0, e_{\sigma_v} = 6, e_{\sigma_d} = 2$,
$\Gamma(m) - \Gamma(s) = -2A_1 + A_2 - B_1 + B_2 - E$, at least $5$ self-stresses and $1$
$A_2$-mechanism, vs. $\mathcal{C}_{2v}$ ($5$) and $\mathcal{C}_s(\sigma_v)$ ($4$). -/
theorem fig7a_example3_summary :
    Nat.card fig7aGraph.edgeSet = 56 ∧ freedomNumber fig7aGraph = -3 ∧
    fixedVertexCount (Fin 28) (r (1 : ZMod 4)) = 0 ∧
    fixedEdgeCount fig7a_isGraphSymmetry (sr 0) = 6 ∧
    fixedEdgeCount fig7a_isGraphSymmetry (sr 1) = 2 ∧
    (∀ g : DihedralGroup 4, c4vCharDiff fig7a_isGraphSymmetry fig7a_isEquivariantConfig g =
      -2 * c4vCharA1 g + c4vCharA2 g - c4vCharB1 g + c4vCharB2 g - c4vCharE g) ∧
    2 ≤ selfStressBlockDim fig7a_isGraphSymmetry fig7aConfig 1 c4vCharA1 ∧
    1 ≤ selfStressBlockDim fig7a_isGraphSymmetry fig7aConfig 1 c4vCharB1 ∧
    2 ≤ selfStressBlockDim fig7a_isGraphSymmetry fig7aConfig 2 c4vCharE ∧
    1 ≤ dihedralMechBlockDim fig7a_isGraphSymmetry fig7a_isEquivariantConfig 1 c4vCharA2 ∧
    5 ≤ selfStressDim fig7aGraph fig7aConfig ∧ c4vDetectedSelfStress (-3) 6 2 0 = 5 ∧
    (let _ := MulAction.compHom (Fin 28) c2vToC4vHom
     ∃ hG2 : IsGraphSymmetry (DihedralGroup 2) fig7aGraph,
       ∃ hp2 : IsEquivariantConfig (dihedralPlaneRep 2) fig7aConfig,
         (∀ g, c2vCharDiff hG2 hp2 g =
           -3 * c2vCharA1 g + 2 * c2vCharA2 g - c2vCharB1 g - c2vCharB2 g) ∧
         c2vDetectedSelfStresses hG2 = 5 ∧ csDetectedSelfStressesReflV hG2 = 4) ∧
    (let _ := MulAction.compHom (Fin 28) (reflSubgroupHom 4 0)
     ∃ hG1 : IsGraphSymmetry (DihedralGroup 1) fig7aGraph,
       ∃ hp1 : IsEquivariantConfig (dihedralPlaneRep 1) fig7aConfig,
         (∀ g, (mechanismRep hG1 (isOrthogonalRepresentation_dihedralPlaneRep 1) hp1).character g -
           (selfStressRep hG1 (isOrthogonalRepresentation_dihedralPlaneRep 1) hp1).character g =
             -4 * csCharAp g + csCharApp g) ∧
         4 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig7aGraph fig7aConfig ⊓
           isotypicSubmodule (edgePermRep hG1) 1 csCharAp)) := by
  obtain ⟨hc, hfr, hfx⟩ := card_and_fixed_of_edges fig7aEdges (by decide) fig7a_isGraphSymmetry
  have hedge : Nat.card fig7aGraph.edgeSet = 56 := hc.trans (by decide)
  have hk : freedomNumber fig7aGraph = -3 := hfr.trans (by decide)
  have hvc : fixedVertexCount (Fin 28) (r (1 : ZMod 4)) = 0 := by
    rw [fixedVertexCount_eq_card_filter]; decide
  have hev : fixedEdgeCount fig7a_isGraphSymmetry (sr 0) = 6 :=
    (hfx (sr 0) fig7aRefl fun _ ↦ rfl).trans (by decide)
  have hed : fixedEdgeCount fig7a_isGraphSymmetry (sr 1) = 2 :=
    (hfx (sr 1) (fun i ↦ fig7aRefl (fig7aRot i)) fun _ ↦ rfl).trans (by decide)
  have hsub := c4v_finrank_sub_isotypic fig7a_isGraphSymmetry fig7a_isPlanarFramework
    fig7a_isEquivariantConfig
  have h0 := hsub 0; have h1 := hsub 1; have h2 := hsub 2; have h4 := hsub 4
  dsimp at h0 h1 h2 h4; rw [hk, hvc, hev, hed] at h0 h1 h2; rw [hk, hvc] at h4
  have hss := c4vDetectedSelfStress_le_selfStressDim fig7a_isGraphSymmetry fig7a_isPlanarFramework
    fig7a_isEquivariantConfig; rw [hk, hvc, hev, hed, c4vDetectedSelfStress_def] at hss
  have hdet : c4vDetectedSelfStress (-3) 6 2 0 = 5 := by rw [c4vDetectedSelfStress_def]; decide
  refine ⟨hedge, hk, hvc, hev, hed, fun g ↦ ?_, by omega, by omega, by omega, by omega,
    by omega, hdet, ?_, ?_⟩
  · rw [c4v_character_decomp_vc_zero fig7a_isGraphSymmetry fig7a_isPlanarFramework
      fig7a_isEquivariantConfig hvc g, hk, hev, hed]; push_cast; ring
  · dsimp only; let _ := MulAction.compHom (Fin 28) c2vToC4vHom
    obtain ⟨hG2, hp2, hvc2, he2, hev2, heh2⟩ := c4v_restrict_c2v fig7a_isGraphSymmetry
      fig7a_isPlanarFramework fig7a_isEquivariantConfig
    rw [hvc] at hvc2; rw [hev] at hev2 heh2
    obtain ⟨hd2, hdr⟩ := c2v_det_rw hG2 hk hvc2 he2 hev2 heh2
    refine ⟨hG2, hp2, fun g ↦ ?_, hd2.trans (by decide), hdr.trans (by decide)⟩
    rw [c2v_eq10_charDiff hG2 hp2 fig7a_isPlanarFramework.affineSpan_eq_top hvc2 he2 g,
      hk, heh2, hev2]; push_cast; ring
  · dsimp only; let _ := MulAction.compHom (Fin 28) (reflSubgroupHom 4 0)
    obtain ⟨hG1, hp1, he1⟩ := c4v_restrict_cs fig7a_isGraphSymmetry fig7a_isEquivariantConfig
    rw [hev] at he1
    have hobs := cs_obs_two_ge_three hG1 hp1 fig7a_isPlanarFramework.affineSpan_eq_top
      (by rw [hk]; decide) (by rw [hk, he1]; decide)
    rw [hk, he1] at hobs; refine ⟨hG1, hp1, fun g ↦ ?_, le_trans (by decide) hobs.2.2.2.1⟩
    rw [cs_character_sub_eq hG1 hp1 fig7a_isPlanarFramework.affineSpan_eq_top g, hk, he1]
    push_cast; ring

end Example3Fig7a

/-! ### Example 3, Figure 7(b) -/

private def fig7bInt : Fin 48 → ℤ × ℤ := ![(-4, 8), (-4, 14), (-4, 20), (0, 26), (4, 8),
    (4, 14), (4, 20), (-4, -8), (-4, -14), (-4, -20), (4, -8), (4, -14), (4, -20), (0, -26),
    (-8, 4), (-14, 4), (-20, 4), (-26, 0), (-8, -4), (-14, -4), (-20, -4), (8, 4), (14, 4),
    (20, 4), (26, 0), (8, -4), (14, -4), (20, -4), (-9, 19), (-21, 21), (-19, 9), (-9, 25),
    (-25, 9), (9, 19), (21, 21), (19, 9), (9, 25), (25, 9), (-9, -19), (-21, -21), (-19, -9),
    (-9, -25), (-25, -9), (9, -19), (21, -21), (19, -9), (9, -25), (25, -9)]
private def fig7bEdges : List (Fin 48 × Fin 48) := [(0, 1), (0, 4), (0, 14), (1, 2), (1, 5),
    (1, 15), (1, 28), (2, 3), (2, 6), (2, 28), (2, 31), (3, 6), (3, 31), (3, 36), (4, 5),
    (4, 21), (5, 6), (5, 22), (5, 33), (6, 33), (6, 36), (7, 8), (7, 10), (7, 18), (8, 9),
    (8, 11), (8, 19), (8, 38), (9, 12), (9, 13), (9, 38), (9, 41), (10, 11), (10, 25), (11, 12),
    (11, 26), (11, 43), (12, 13), (12, 43), (12, 46), (13, 41), (13, 46), (14, 15), (14, 18),
    (15, 16), (15, 19), (15, 30), (16, 17), (16, 20), (16, 30), (16, 32), (17, 20), (17, 32),
    (17, 42), (18, 19), (19, 20), (19, 40), (20, 40), (20, 42), (21, 22), (21, 25), (22, 23),
    (22, 26), (22, 35), (23, 24), (23, 27), (23, 35), (23, 37), (24, 27), (24, 37), (24, 47),
    (25, 26), (26, 27), (26, 45), (27, 45), (27, 47), (28, 29), (28, 30), (28, 31), (29, 30),
    (29, 31), (29, 32), (30, 32), (33, 34), (33, 35), (33, 36), (34, 35), (34, 36), (34, 37),
    (35, 37), (38, 39), (38, 40), (38, 41), (39, 40), (39, 41), (39, 42), (40, 42), (43, 44),
    (43, 45), (43, 46), (44, 45), (44, 46), (44, 47), (45, 47)]
private def fig7bRot : Fin 48 → Fin 48 := ![18, 19, 20, 17, 14, 15, 16, 25, 26, 27, 21, 22, 23,
    24, 7, 8, 9, 13, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 40, 39, 38, 42, 41, 30, 29, 28, 32, 31,
    45, 44, 43, 47, 46, 35, 34, 33, 37, 36]
private def fig7bRefl : Fin 48 → Fin 48 := ![4, 5, 6, 3, 0, 1, 2, 10, 11, 12, 7, 8, 9, 13, 21,
    22, 23, 24, 25, 26, 27, 14, 15, 16, 17, 18, 19, 20, 33, 34, 35, 36, 37, 28, 29, 30, 31, 32,
    43, 44, 45, 46, 47, 38, 39, 40, 41, 42]

/-- Underlying 48-vertex, 104-bar graph of Figure 7(b). -/
def fig7bGraph : SimpleGraph (Fin 48) := mkGraphOfEdges fig7bEdges (by decide)
/-- Exact rational joint coordinates of Figure 7(b). -/
def fig7bCoords (i : Fin 48) : ℚ × ℚ := scaledRatInt 10 (fig7bInt i)
/-- Planar joint configuration of Figure 7(b) in $\mathbb{R}^2$. -/
noncomputable def fig7bConfig (i : Fin 48) : Plane := ratPoint (fig7bCoords i)
/-- $\mathcal{C}_{4v}$ vertex action on Figure 7(b). -/
@[instance_reducible]
def fig7bMulAction : MulAction (DihedralGroup 4) (Fin 48) :=
  mulAction_dihedralAct4OfGens fig7bRot fig7bRefl (by decide) (by decide) (by decide)

section Example3Fig7b
attribute [local instance] fig7bMulAction

/-- Figure 7(b) is a valid non-crossing planar bar-joint framework. -/
theorem fig7b_isPlanarFramework : IsPlanarFramework fig7bGraph fig7bConfig :=
  isPlanar_of_fastPlanarIntCheck fig7bEdges (by decide) (by decide : 0 < 10) fig7bInt
    (i₀ := 0) (i₁ := 1) (i₂ := 4) (by decide)
/-- Figure 7(b) has $\mathcal{C}_{4v}$ graph symmetry. -/
theorem fig7b_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 4) fig7bGraph :=
  isGraphSymmetry_dihedral4_of_gens fig7bEdges (by decide) fig7bRot fig7bRefl
    (by decide) (by decide) (by decide) (by decide) (by decide)
/-- Figure 7(b) is $\mathcal{C}_{4v}$-equivariant under `dihedralPlaneRep 4`. -/
theorem fig7b_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 4) fig7bConfig :=
  isEquivariant_dihedral4_of_gens 10 fig7bInt fig7bRot fig7bRefl
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Example 3, Figure 7(b)**: $e = 104, k = -11, v_c = 0, e_{\sigma_v} = e_{\sigma_d} = 6$,
$\Gamma(m) - \Gamma(s) = -4A_1 + A_2 - B_1 - B_2 - 3E$, detecting $12$ self-stresses and $1$
$A_2$-mechanism, strictly exceeding the $11$ self-stresses detected by $\mathcal{C}_{2v}$. -/
theorem fig7b_example3_summary :
    Nat.card fig7bGraph.edgeSet = 104 ∧ freedomNumber fig7bGraph = -11 ∧
    fixedVertexCount (Fin 48) (r (1 : ZMod 4)) = 0 ∧
    fixedEdgeCount fig7b_isGraphSymmetry (sr 0) = 6 ∧
    fixedEdgeCount fig7b_isGraphSymmetry (sr 1) = 6 ∧
    (∀ g : DihedralGroup 4, c4vCharDiff fig7b_isGraphSymmetry fig7b_isEquivariantConfig g =
      -4 * c4vCharA1 g + c4vCharA2 g - c4vCharB1 g - c4vCharB2 g - 3 * c4vCharE g) ∧
    4 ≤ selfStressBlockDim fig7b_isGraphSymmetry fig7bConfig 1 c4vCharA1 ∧
    1 ≤ selfStressBlockDim fig7b_isGraphSymmetry fig7bConfig 1 c4vCharB1 ∧
    1 ≤ selfStressBlockDim fig7b_isGraphSymmetry fig7bConfig 1 c4vCharB2 ∧
    6 ≤ selfStressBlockDim fig7b_isGraphSymmetry fig7bConfig 2 c4vCharE ∧
    1 ≤ dihedralMechBlockDim fig7b_isGraphSymmetry fig7b_isEquivariantConfig 1 c4vCharA2 ∧
    12 ≤ selfStressDim fig7bGraph fig7bConfig ∧ c4vDetectedSelfStress (-11) 6 6 0 = 12 ∧
    (let _ := MulAction.compHom (Fin 48) c2vToC4vHom
     ∃ hG2 : IsGraphSymmetry (DihedralGroup 2) fig7bGraph,
       ∃ hp2 : IsEquivariantConfig (dihedralPlaneRep 2) fig7bConfig,
         (∀ g, c2vCharDiff hG2 hp2 g = -5 * c2vCharA1 g - 3 * c2vCharB1 g - 3 * c2vCharB2 g) ∧
         c2vDetectedSelfStresses hG2 = 11 ∧
         c2vDetectedSelfStresses hG2 < c4vDetectedSelfStress (-11) 6 6 0) := by
  obtain ⟨hc, hfr, hfx⟩ := card_and_fixed_of_edges fig7bEdges (by decide) fig7b_isGraphSymmetry
  have hedge : Nat.card fig7bGraph.edgeSet = 104 := hc.trans (by decide)
  have hk : freedomNumber fig7bGraph = -11 := hfr.trans (by decide)
  have hvc : fixedVertexCount (Fin 48) (r (1 : ZMod 4)) = 0 := by
    rw [fixedVertexCount_eq_card_filter]; decide
  have hev : fixedEdgeCount fig7b_isGraphSymmetry (sr 0) = 6 :=
    (hfx (sr 0) fig7bRefl fun _ ↦ rfl).trans (by
      rw [countP_split _ _ 52, show (fig7bEdges.take 52).countP (edgeFixBool fig7bRefl) = 6 by
        decide, show (fig7bEdges.drop 52).countP (edgeFixBool fig7bRefl) = 0 by decide])
  have hed : fixedEdgeCount fig7b_isGraphSymmetry (sr 1) = 6 :=
    (hfx (sr 1) (fun i ↦ fig7bRefl (fig7bRot i)) fun _ ↦ rfl).trans (by
      rw [countP_split _ _ 52, show (fig7bEdges.take 52).countP
        (edgeFixBool fun i ↦ fig7bRefl (fig7bRot i)) = 4 by decide, show (fig7bEdges.drop 52).countP
        (edgeFixBool fun i ↦ fig7bRefl (fig7bRot i)) = 2 by decide])
  have hsub := c4v_finrank_sub_isotypic fig7b_isGraphSymmetry fig7b_isPlanarFramework
    fig7b_isEquivariantConfig
  have h0 := hsub 0; have h1 := hsub 1; have h2 := hsub 2; have h3 := hsub 3; have h4 := hsub 4
  dsimp at h0 h1 h2 h3 h4; rw [hk, hvc, hev, hed] at h0 h1 h2 h3; rw [hk, hvc] at h4
  have hss := c4vDetectedSelfStress_le_selfStressDim fig7b_isGraphSymmetry fig7b_isPlanarFramework
    fig7b_isEquivariantConfig; rw [hk, hvc, hev, hed, c4vDetectedSelfStress_def] at hss
  have hdet : c4vDetectedSelfStress (-11) 6 6 0 = 12 := by rw [c4vDetectedSelfStress_def]; decide
  refine ⟨hedge, hk, hvc, hev, hed, fun g ↦ ?_, by omega, by omega, by omega, by omega, by omega,
    by omega, hdet, ?_⟩
  · rw [c4v_character_decomp_vc_zero fig7b_isGraphSymmetry fig7b_isPlanarFramework
      fig7b_isEquivariantConfig hvc g, hk, hev, hed]; push_cast; ring
  · dsimp only; let _ := MulAction.compHom (Fin 48) c2vToC4vHom
    obtain ⟨hG2, hp2, hvc2, he2, hev2, heh2⟩ := c4v_restrict_c2v fig7b_isGraphSymmetry
      fig7b_isPlanarFramework fig7b_isEquivariantConfig
    rw [hvc] at hvc2; rw [hev] at hev2 heh2
    have hd11 : c2vDetectedSelfStresses hG2 = 11 :=
      (c2v_det_rw hG2 hk hvc2 he2 hev2 heh2).1.trans (by decide)
    refine ⟨hG2, hp2, fun g ↦ ?_, hd11, by omega⟩
    rw [c2v_eq10_charDiff hG2 hp2 fig7b_isPlanarFramework.affineSpan_eq_top hvc2 he2 g,
      hk, heh2, hev2]; push_cast; ring

end Example3Fig7b

/-! ### Example 4, Figure 8(a) and 8(b), and line 1802 erratum witness -/

private def fig8aInt : Fin 33 → ℤ × ℤ := ![(0, 0), (0, 6), (0, 12), (0, 18), (0, 24), (0, -6),
    (0, -12), (0, -18), (0, -24), (6, 0), (12, 0), (18, 0), (24, 0), (-6, 0), (-12, 0),
    (-18, 0), (-24, 0), (5, 5), (9, 9), (13, 13), (17, 17), (-5, 5), (-9, 9), (-13, 13),
    (-17, 17), (-5, -5), (-9, -9), (-13, -13), (-17, -17), (5, -5), (9, -9), (13, -13),
    (17, -17)]
private def fig8aEdges : List (Fin 33 × Fin 33) := [(0, 1), (0, 5), (0, 9), (0, 13), (0, 17),
    (0, 21), (0, 25), (0, 29), (1, 2), (1, 17), (1, 21), (2, 3), (2, 18), (2, 22), (3, 4),
    (3, 19), (3, 23), (4, 19), (4, 20), (4, 23), (4, 24), (5, 6), (5, 25), (5, 29), (6, 7),
    (6, 26), (6, 30), (7, 8), (7, 27), (7, 31), (8, 27), (8, 28), (8, 31), (8, 32), (9, 10),
    (9, 17), (9, 29), (10, 11), (10, 18), (10, 30), (11, 12), (11, 19), (11, 31), (12, 19),
    (12, 20), (12, 31), (12, 32), (13, 14), (13, 21), (13, 25), (14, 15), (14, 22), (14, 26),
    (15, 16), (15, 23), (15, 27), (16, 23), (16, 24), (16, 27), (16, 28), (17, 18), (18, 19),
    (19, 20), (21, 22), (22, 23), (23, 24), (25, 26), (26, 27), (27, 28), (29, 30), (30, 31),
    (31, 32)]
private def fig8aRot : Fin 33 → Fin 33 := ![0, 13, 14, 15, 16, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6,
    7, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 17, 18, 19, 20]
private def fig8aRefl : Fin 33 → Fin 33 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 9, 10,
    11, 12, 21, 22, 23, 24, 17, 18, 19, 20, 29, 30, 31, 32, 25, 26, 27, 28]

/-- Underlying 33-vertex, 72-bar simple graph of Figure 8(a) and 8(b) (deduplicating the eight
inner ring bars drawn twice in TikZ). -/
def fig8aGraph : SimpleGraph (Fin 33) := mkGraphOfEdges fig8aEdges (by decide)
/-- Exact rational joint coordinates of Figure 8(a). -/
def fig8aCoords (i : Fin 33) : ℚ × ℚ := scaledRatInt 10 (fig8aInt i)
/-- Planar joint configuration of Figure 8(a) in $\mathbb{R}^2$. -/
noncomputable def fig8aConfig (i : Fin 33) : Plane := ratPoint (fig8aCoords i)
/-- $\mathcal{C}_{4v}$ vertex action on Figure 8(a) fixing vertex `0`. -/
@[instance_reducible]
def fig8aMulAction : MulAction (DihedralGroup 4) (Fin 33) :=
  mulAction_dihedralAct4OfGens fig8aRot fig8aRefl (by decide) (by decide) (by decide)

/-- Horizontal affine stretch $(x, y) \mapsto ((3/2) x, y)$ relating Figure 8(a) to 8(b). -/
noncomputable def fig8Stretch : Plane ≃ₗ[ℝ] Plane where
  toFun v := !₂[(3 / 2 : ℝ) * v 0, v 1]
  map_add' x y := by ext c; fin_cases c <;> simp [mul_add]
  map_smul' r x := by ext c; fin_cases c <;> simp [mul_left_comm]
  invFun v := !₂[(2 / 3 : ℝ) * v 0, v 1]
  left_inv x := by ext c; fin_cases c <;> simp; ring
  right_inv x := by ext c; fin_cases c <;> simp; ring

/-- Planar joint configuration of Figure 8(b) obtained by applying `fig8Stretch` to `fig8aConfig`.
-/
noncomputable def fig8bConfig (i : Fin 33) : Plane := fig8Stretch (fig8aConfig i)

/-- Restricted $\mathcal{C}_{2v}$ vertex action on Figure 8(b) via `c2vToC4vHom`. -/
@[instance_reducible]
def fig8bMulAction : MulAction (DihedralGroup 2) (Fin 33) :=
  let _ := fig8aMulAction; MulAction.compHom (Fin 33) c2vToC4vHom

section Example4
attribute [local instance] fig8aMulAction

/-- Figure 8(a) is a valid non-crossing planar bar-joint framework. -/
theorem fig8a_isPlanarFramework : IsPlanarFramework fig8aGraph fig8aConfig :=
  isPlanar_of_fastPlanarIntCheck fig8aEdges (by decide) (by decide : 0 < 10) fig8aInt
    (i₀ := 0) (i₁ := 1) (i₂ := 9) (by decide)
/-- Figure 8(a) has $\mathcal{C}_{4v}$ graph symmetry. -/
theorem fig8a_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 4) fig8aGraph :=
  isGraphSymmetry_dihedral4_of_gens fig8aEdges (by decide) fig8aRot fig8aRefl
    (by decide) (by decide) (by decide) (by decide) (by decide)
/-- Figure 8(a) is $\mathcal{C}_{4v}$-equivariant under `dihedralPlaneRep 4`. -/
theorem fig8a_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 4) fig8aConfig :=
  isEquivariant_dihedral4_of_gens 10 fig8aInt fig8aRot fig8aRefl
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Example 4, Figure 8(a)**: $e = 72, k = -9, v_c = 1, e_{\sigma_v} = e_{\sigma_d} = 8$,
$\Gamma(m) - \Gamma(s) = -5A_1 + 2A_2 - B_1 - B_2 - 2E$, at least $11$ self-stresses, $2$
$A_2$-mechanisms, and strict hierarchy $9 < 10 < 11$. -/
theorem fig8a_example4_summary :
    Nat.card fig8aGraph.edgeSet = 72 ∧ freedomNumber fig8aGraph = -9 ∧
    fixedVertexCount (Fin 33) (r (1 : ZMod 4)) = 1 ∧
    fixedEdgeCount fig8a_isGraphSymmetry (sr 0) = 8 ∧
    fixedEdgeCount fig8a_isGraphSymmetry (sr 1) = 8 ∧
    (∀ g : DihedralGroup 4, c4vCharDiff fig8a_isGraphSymmetry fig8a_isEquivariantConfig g =
      -5 * c4vCharA1 g + 2 * c4vCharA2 g - c4vCharB1 g - c4vCharB2 g - 2 * c4vCharE g) ∧
    5 ≤ selfStressBlockDim fig8a_isGraphSymmetry fig8aConfig 1 c4vCharA1 ∧
    1 ≤ selfStressBlockDim fig8a_isGraphSymmetry fig8aConfig 1 c4vCharB1 ∧
    1 ≤ selfStressBlockDim fig8a_isGraphSymmetry fig8aConfig 1 c4vCharB2 ∧
    4 ≤ selfStressBlockDim fig8a_isGraphSymmetry fig8aConfig 2 c4vCharE ∧
    2 ≤ dihedralMechBlockDim fig8a_isGraphSymmetry fig8a_isEquivariantConfig 1 c4vCharA2 ∧
    11 ≤ selfStressDim fig8aGraph fig8aConfig ∧ 2 ≤ mechanismDim fig8aGraph fig8aConfig ∧
    c4vDetectedSelfStress (-9) 8 8 1 = 11 ∧
    (let _ := MulAction.compHom (Fin 33) c2vToC4vHom
     ∃ hG2 : IsGraphSymmetry (DihedralGroup 2) fig8aGraph,
       ∃ hp2 : IsEquivariantConfig (dihedralPlaneRep 2) fig8aConfig,
         (∀ g, c2vCharDiff hG2 hp2 g =
           -6 * c2vCharA1 g + c2vCharA2 g - 2 * c2vCharB1 g - 2 * c2vCharB2 g) ∧
         c2vDetectedSelfStresses hG2 = 10 ∧ csDetectedSelfStressesReflV hG2 = 9 ∧
         csDetectedSelfStressesReflV hG2 < c2vDetectedSelfStresses hG2 ∧
         c2vDetectedSelfStresses hG2 < c4vDetectedSelfStress (-9) 8 8 1) ∧
    (let _ := MulAction.compHom (Fin 33) (reflSubgroupHom 4 0)
     ∃ hG1 : IsGraphSymmetry (DihedralGroup 1) fig8aGraph,
       ∃ hp1 : IsEquivariantConfig (dihedralPlaneRep 1) fig8aConfig,
         (∀ g, (mechanismRep hG1 (isOrthogonalRepresentation_dihedralPlaneRep 1) hp1).character g -
           (selfStressRep hG1 (isOrthogonalRepresentation_dihedralPlaneRep 1) hp1).character g =
             -8 * csCharAp g - csCharApp g) ∧
         8 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig8aGraph fig8aConfig ⊓
           isotypicSubmodule (edgePermRep hG1) 1 csCharAp) ∧
         1 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig8aGraph fig8aConfig ⊓
           isotypicSubmodule (edgePermRep hG1) 1 csCharApp)) := by
  obtain ⟨hc, hfr, hfx⟩ := card_and_fixed_of_edges fig8aEdges (by decide) fig8a_isGraphSymmetry
  have hedge : Nat.card fig8aGraph.edgeSet = 72 := hc.trans (by decide)
  have hk : freedomNumber fig8aGraph = -9 := hfr.trans (by decide)
  have hvc : fixedVertexCount (Fin 33) (r (1 : ZMod 4)) = 1 := by
    rw [fixedVertexCount_eq_card_filter]; decide
  have hev : fixedEdgeCount fig8a_isGraphSymmetry (sr 0) = 8 :=
    (hfx (sr 0) fig8aRefl fun _ ↦ rfl).trans (by decide)
  have hed : fixedEdgeCount fig8a_isGraphSymmetry (sr 1) = 8 :=
    (hfx (sr 1) (fun i ↦ fig8aRefl (fig8aRot i)) fun _ ↦ rfl).trans (by decide)
  have hsub := c4v_finrank_sub_isotypic fig8a_isGraphSymmetry fig8a_isPlanarFramework
    fig8a_isEquivariantConfig
  have h0 := hsub 0; have h1 := hsub 1; have h2 := hsub 2; have h3 := hsub 3; have h4 := hsub 4
  dsimp at h0 h1 h2 h3 h4; rw [hk, hvc, hev, hed] at h0 h1 h2 h3; rw [hk, hvc] at h4
  have hss := c4vDetectedSelfStress_le_selfStressDim fig8a_isGraphSymmetry fig8a_isPlanarFramework
    fig8a_isEquivariantConfig; rw [hk, hvc, hev, hed, c4vDetectedSelfStress_def] at hss
  have hm_le : dihedralMechBlockDim fig8a_isGraphSymmetry fig8a_isEquivariantConfig 1 c4vCharA2 ≤
      mechanismDim fig8aGraph fig8aConfig := by rw [mechanismDim_def]; exact Submodule.finrank_le _
  have hdet : c4vDetectedSelfStress (-9) 8 8 1 = 11 := by rw [c4vDetectedSelfStress_def]; decide
  refine ⟨hedge, hk, hvc, hev, hed, fun g ↦ ?_, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, hdet, ?_, ?_⟩
  · rw [c4v_character_decomp_vc_one fig8a_isGraphSymmetry fig8a_isPlanarFramework
      fig8a_isEquivariantConfig hvc g, hk, hev, hed]; push_cast; ring
  · dsimp only; let _ := MulAction.compHom (Fin 33) c2vToC4vHom
    obtain ⟨hG2, hp2, hvc2, he2, hev2, heh2⟩ := c4v_restrict_c2v fig8a_isGraphSymmetry
      fig8a_isPlanarFramework fig8a_isEquivariantConfig
    rw [hvc] at hvc2; rw [hev] at hev2 heh2
    obtain ⟨hd2, hdr⟩ := c2v_det_rw hG2 hk hvc2 he2 hev2 heh2
    have h10 : c2vDetectedSelfStresses hG2 = 10 := hd2.trans (by decide)
    have h9 : csDetectedSelfStressesReflV hG2 = 9 := hdr.trans (by decide)
    refine ⟨hG2, hp2, fun g ↦ ?_, h10, h9, by omega, by omega⟩
    rw [c2v_eq12_charDiff hG2 fig8a_isPlanarFramework hp2 hvc2 g, hk, heh2, hev2]; push_cast; ring
  · dsimp only; let _ := MulAction.compHom (Fin 33) (reflSubgroupHom 4 0)
    obtain ⟨hG1, hp1, he1⟩ := c4v_restrict_cs fig8a_isGraphSymmetry fig8a_isEquivariantConfig
    rw [hev] at he1
    have hobs := cs_obs_one hG1 hp1 fig8a_isPlanarFramework.affineSpan_eq_top (by omega) (by omega)
    rw [hk, he1] at hobs; refine ⟨hG1, hp1, fun g ↦ ?_, by omega, by omega⟩
    rw [cs_character_sub_eq hG1 hp1 fig8a_isPlanarFramework.affineSpan_eq_top g, hk, he1]
    push_cast; ring

/-- **Erratum witness (Example 4, Figure 8(a))**: `-5A_1 + 2A_2 - 2B_1 - 2B_2 - 2E` fails at `1`,
`r 1`, and `r 2` and mismatches the true $B_1, B_2$ coefficients `-1` in
`c4vRealCoeff (-9) 8 8 1`. -/
theorem fig8a_line1802_erratum_counterexample :
    let claimed : DihedralGroup 4 → ℝ := fun g ↦
      -5 * c4vCharA1 g + 2 * c4vCharA2 g - 2 * c4vCharB1 g - 2 * c4vCharB2 g - 2 * c4vCharE g
    claimed 1 ≠ (freedomNumber fig8aGraph : ℝ) ∧
      claimed 1 ≠ c4vCharDiff fig8a_isGraphSymmetry fig8a_isEquivariantConfig 1 ∧
      claimed (r 1) ≠ c4vCharDiff fig8a_isGraphSymmetry fig8a_isEquivariantConfig (r 1) ∧
      claimed (r 2) ≠ c4vCharDiff fig8a_isGraphSymmetry fig8a_isEquivariantConfig (r 2) ∧
      c4vRealCoeff (-9 : ℝ) 8 8 1 = ![-5, 2, -1, -1, -2] ∧
      c4vRealCoeff (-9 : ℝ) 8 8 1 ≠ ![-5, 2, -2, -2, -2] := by
  intro claimed; have hdiff := fig8a_example4_summary.2.2.2.2.2.1
  have hk := fig8a_example4_summary.2.1
  have hcoeff : c4vRealCoeff (-9 : ℝ) 8 8 1 = ![-5, 2, -1, -1, -2] := by
    ext i; fin_cases i <;> (simp only [c4vRealCoeff_def]; norm_num)
  refine ⟨?_, ?_, ?_, ?_, hcoeff, fun h ↦ by
      have := congr_fun h 2; rw [hcoeff] at this; norm_num at this⟩
  · dsimp [claimed]; rw [hk]; norm_num
  · dsimp [claimed]; rw [hdiff 1]; norm_num
  · dsimp [claimed]; rw [hdiff (r 1)]
    simp only [c4vCharA1_r, c4vCharA2_r, c4vCharB1_r, c4vCharB2_r, c4vCharE_r,
      (by decide : (1 : ZMod 4) ≠ 0), (by decide : (1 : ZMod 4) ≠ 2), or_self, ↓reduceIte]; norm_num
  · dsimp [claimed]; rw [hdiff (r 2)]
    simp only [c4vCharA1_r, c4vCharA2_r, c4vCharB1_r, c4vCharB2_r, c4vCharE_r,
      (by decide : (2 : ZMod 4) ≠ 0), ↓reduceIte, or_true]; norm_num

section Fig8b
attribute [local instance] fig8bMulAction

private theorem fig8Stretch_comm_c2v (g : DihedralGroup 2) (v : Plane) :
    fig8Stretch (dihedralPlaneRep 4 (c2vToC4vHom g) v) = dihedralPlaneRep 2 g (fig8Stretch v) := by
  change fig8Stretch (((dihedralPlaneRep 4).comp c2vToC4vHom) g v) = _
  rw [dihedralPlaneRep_comp_c2vToC4vHom]; cases g with
  | r i =>
    rcases (by clear * -; decide +revert : i = 0 ∨ i = 1) with rfl | rfl
    · rw [← c2vE_def, dihedralPlaneRep_c2vE]; rfl
    · rw [← c2vHalfTurn_def, dihedralPlaneRep_c2vHalfTurn]
      ext c; fin_cases c <;> simp [fig8Stretch, mul_neg]
  | sr i =>
    rcases (by clear * -; decide +revert : i = 0 ∨ i = 1) with rfl | rfl
    · rw [← c2vReflV_def, dihedralPlaneRep_c2vReflV]
      ext c; fin_cases c <;> simp [fig8Stretch, mul_neg]
    · rw [← c2vReflH_def, dihedralPlaneRep_c2vReflH]; ext c; fin_cases c <;> simp [fig8Stretch]

/-- Figure 8(b) agrees with the exact TikZ stretched rational coordinates `(3/2 * x, y)`. -/
theorem fig8bConfig_eq_ratPoint (i : Fin 33) :
    fig8bConfig i = ratPoint ((3 / 2 : ℚ) * (fig8aCoords i).1, (fig8aCoords i).2) := by
  ext c; fin_cases c
  · change fig8bConfig i 0 = ratPoint ((3 / 2 : ℚ) * (fig8aCoords i).1, (fig8aCoords i).2) 0
    simp only [fig8bConfig, fig8Stretch, fig8aConfig, ratPoint_apply_zero, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero]; push_cast; ring
  · change fig8bConfig i 1 = ratPoint ((3 / 2 : ℚ) * (fig8aCoords i).1, (fig8aCoords i).2) 1
    simp only [fig8bConfig, fig8Stretch, fig8aConfig, ratPoint_apply_one, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_one]; rfl

private theorem fig8bConfig_affine : (fun i ↦ fig8Stretch (fig8aConfig i) + 0) = fig8bConfig := by
  ext i; simp [fig8bConfig]

/-- Figure 8(b) is a valid non-crossing planar framework by affine invariance. -/
theorem fig8b_isPlanarFramework : IsPlanarFramework fig8aGraph fig8bConfig := by
  rw [← fig8bConfig_affine, isPlanarFramework_affine_iff]; exact fig8a_isPlanarFramework
/-- Figure 8(b) has $\mathcal{C}_{2v}$ graph symmetry via `c2vToC4vHom`. -/
theorem fig8b_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 2) fig8aGraph := by
  rw [isGraphSymmetry_iff]; intro g u v huv; exact fig8a_isGraphSymmetry (c2vToC4vHom g) huv
/-- Figure 8(b) is $\mathcal{C}_{2v}$-equivariant under `dihedralPlaneRep 2`. -/
theorem fig8b_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 2) fig8bConfig := by
  rw [isEquivariantConfig_iff]; intro g i
  change fig8Stretch (fig8aConfig (c2vToC4vHom g • i)) =
    dihedralPlaneRep 2 g (fig8Stretch (fig8aConfig i))
  rw [fig8a_isEquivariantConfig (c2vToC4vHom g) i, fig8Stretch_comm_c2v]

/-- **Example 4, Figure 8(b)**: affine stretch preserves `selfStressDim` and `mechanismDim`
($\ge 11$ and $\ge 2$), while direct $\mathcal{C}_{2v}$ analysis detects only $10 < 11$. -/
theorem fig8b_example4_summary :
    selfStressDim fig8aGraph fig8bConfig = selfStressDim fig8aGraph fig8aConfig ∧
    mechanismDim fig8aGraph fig8bConfig = mechanismDim fig8aGraph fig8aConfig ∧
    11 ≤ selfStressDim fig8aGraph fig8bConfig ∧ 2 ≤ mechanismDim fig8aGraph fig8bConfig ∧
    fixedVertexCount (Fin 33) c2vHalfTurn = 1 ∧
    fixedEdgeCount fig8b_isGraphSymmetry c2vHalfTurn = 0 ∧
    fixedEdgeCount fig8b_isGraphSymmetry c2vReflV = 8 ∧
    fixedEdgeCount fig8b_isGraphSymmetry c2vReflH = 8 ∧
    (∀ g : DihedralGroup 2, c2vCharDiff fig8b_isGraphSymmetry fig8b_isEquivariantConfig g =
      -6 * c2vCharA1 g + c2vCharA2 g - 2 * c2vCharB1 g - 2 * c2vCharB2 g) ∧
    c2vDetectedSelfStresses fig8b_isGraphSymmetry = 10 ∧
    c2vDetectedSelfStresses fig8b_isGraphSymmetry < (selfStressDim fig8aGraph fig8bConfig : ℤ) := by
  have hss_eq : selfStressDim fig8aGraph fig8bConfig = selfStressDim fig8aGraph fig8aConfig := by
    rw [← fig8bConfig_affine, selfStressDim_affine_eq]
  have hm_eq : mechanismDim fig8aGraph fig8bConfig = mechanismDim fig8aGraph fig8aConfig := by
    rw [← fig8bConfig_affine,
      mechanismDim_affine_eq fig8aGraph fig8a_isPlanarFramework.affineSpan_eq_top]
  have hss11 := fig8a_example4_summary.2.2.2.2.2.2.2.2.2.2.2.1
  have hm2 := fig8a_example4_summary.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hG2, _, hvc2, he2, hev2, heh2⟩ := c4v_restrict_c2v fig8a_isGraphSymmetry
    fig8a_isPlanarFramework fig8a_isEquivariantConfig
  have hG2_eq : fig8b_isGraphSymmetry = hG2 := Subsingleton.elim _ _
  have hk := fig8a_example4_summary.2.1
  have hvc := fig8a_example4_summary.2.2.1; have hev := fig8a_example4_summary.2.2.2.1
  rw [hvc] at hvc2; rw [hev] at hev2 heh2; rw [← hG2_eq] at he2 hev2 heh2
  have hdet10 : c2vDetectedSelfStresses fig8b_isGraphSymmetry = 10 :=
    (c2v_det_rw fig8b_isGraphSymmetry hk hvc2 he2 hev2 heh2).1.trans (by decide)
  refine ⟨hss_eq, hm_eq, by omega, by omega, hvc2, he2, hev2, heh2, fun g ↦ ?_, hdet10, by omega⟩
  rw [c2v_eq12_charDiff fig8b_isGraphSymmetry fig8b_isPlanarFramework
    fig8b_isEquivariantConfig hvc2 g, hk, heh2, hev2]; push_cast; ring

end Fig8b

end Example4

end Papers.arxiv_2108_06620

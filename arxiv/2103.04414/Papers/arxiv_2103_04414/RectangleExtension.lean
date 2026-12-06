module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EDUARDO SILVA, "Subshifts and colorings on
   ascending HNN-extensions of finitely generated abelian groups", arXiv:2103.04414v3,
   https://arxiv.org/abs/2103.04414, DOI: https://doi.org/10.1017/etds.2021.95. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04414.Rectangles

/-!
# Rectangle Extension and `3`-Color Nonemptiness in $\mathrm{BS}(1, N)$

This module formalizes the global extensibility of locally admissible `n`-colorings (`3 ≤ n`) on
rectangles $R_m$ in $\mathrm{BS}(1, N)$ (`2 ≤ N`), the step-by-step rectangle extension lemma
$R_m \to R_{m+1}$, and the consequent nonemptiness of `gcsSubshift N n` for all `3 ≤ n` from
Eduardo Silva, *Subshifts and colorings on ascending HNN-extensions of finitely generated abelian
groups* (`arXiv:2103.04414v3`).

## Main declarations

* `Papers.arxiv_2103_04414.globallyAdmissible_bsRectangle_of_three_le`
* `Papers.arxiv_2103_04414.exists_extend_bsRectangle_succ`
* `Papers.arxiv_2103_04414.nonempty_gcsSubshift_of_three_le`

## Source correspondence

* `Subshifts_and_colorings_on_ascending_HNN_extensions.tex` (`arXiv:2103.04414v3`):
  - Lemma 4.3: `exists_extend_bsRectangle_succ`.
  - Proposition 4.4: `globallyAdmissible_bsRectangle_of_three_le`.
  - Proposition 4.1 (`3 ≤ n` part): `nonempty_gcsSubshift_of_three_le`.
-/

public section

namespace Papers.arxiv_2103_04414

open BaumslagSolitar Set SymbolicDynamics.FullShift

private lemma exists_ranked_finset_extend {V : Type*} [DecidableEq V] (G : SimpleGraph V) {d n : ℕ}
    (hn : d + 1 ≤ n) (F T : Finset V) (rank : V → ℤ) (p : V → Fin n)
    (hp : ∀ u ∈ F, ∀ v ∈ F, G.Adj u v → p u ≠ p v)
    (hdeg : ∀ w ∈ T, w ∉ F → ∃ cand : Finset V, cand.card ≤ d ∧
      ∀ v, (v ∈ F ∨ (v ∈ T ∧ v ≠ w ∧ rank v ≤ rank w)) → G.Adj w v → v ∈ cand) :
    ∃ q : V → Fin n, (∀ v ∈ F, q v = p v) ∧
      (∀ u ∈ F ∪ T, ∀ v ∈ F ∪ T, G.Adj u v → q u ≠ q v) := by
  have hstep : ∀ k : ℕ, ∀ S : Finset V, F ⊆ S → S ⊆ F ∪ T → (S \ F).card = k →
      (∀ u ∈ S, u ∉ F → ∀ v ∈ T, v ∉ S → rank u ≤ rank v) →
      ∃ q : V → Fin n, (∀ v ∈ F, q v = p v) ∧ (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → q u ≠ q v) := by
    intro k
    induction k with
    | zero =>
      intro S _ _ hcard _
      have hSF : S ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
      exact ⟨p, fun _ _ ↦ rfl, fun u hu v hv hadj ↦ hp u (hSF hu) v (hSF hv) hadj⟩
    | succ k ih =>
      intro S hFS hSFT hcard hord
      obtain ⟨w, hw, hmax⟩ := (S \ F).exists_max_image rank (Finset.card_pos.mp (by omega))
      rcases Finset.mem_sdiff.mp hw with ⟨hwS, hwF⟩
      have hwT : w ∈ T := (Finset.mem_union.mp (hSFT hwS)).resolve_left hwF
      let S' : Finset V := S.erase w
      have hFS' : F ⊆ S' := fun v hv ↦ Finset.mem_erase.mpr ⟨fun hvw ↦ hwF (hvw ▸ hv), hFS hv⟩
      have hdiff : S' \ F = (S \ F).erase w := by
        ext x
        simp only [S', Finset.mem_sdiff, Finset.mem_erase]
        tauto
      have hord' : ∀ u ∈ S', u ∉ F → ∀ v ∈ T, v ∉ S' → rank u ≤ rank v := by
        intro u huS' huF v hvT hvS'
        rcases Finset.mem_erase.mp huS' with ⟨_, huS⟩
        by_cases hvw : v = w
        · subst hvw
          exact hmax u (Finset.mem_sdiff.mpr ⟨huS, huF⟩)
        · exact hord u huS huF v hvT fun hvS ↦ hvS' (Finset.mem_erase.mpr ⟨hvw, hvS⟩)
      obtain ⟨q', hq'F, hq'S'⟩ := ih S' hFS' ((Finset.erase_subset w S).trans hSFT)
        (by rw [hdiff, Finset.card_erase_of_mem hw, hcard]; omega) hord'
      obtain ⟨cand, hcand_card, hcand⟩ := hdeg w hwT hwF
      let used : Finset (Fin n) := (S'.filter fun v ↦ v ∈ cand).image q'
      have hused_lt : used.card < (Finset.univ : Finset (Fin n)).card := by
        calc used.card ≤ (S'.filter fun v ↦ v ∈ cand).card := Finset.card_image_le
          _ ≤ cand.card := Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2
          _ ≤ d := hcand_card
          _ < n := by omega
          _ = (Finset.univ : Finset (Fin n)).card := by simp
      obtain ⟨c, hc⟩ := Finset.nonempty_of_ne_empty fun hemp ↦
        (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).not_gt hused_lt
      have hc_not : c ∉ used := (Finset.mem_sdiff.mp hc).2
      have hmem_cand : ∀ v ∈ S', G.Adj w v → v ∈ cand := fun v hvS' hadj ↦ by
        by_cases hvF : v ∈ F
        · exact hcand v (Or.inl hvF) hadj
        · rcases Finset.mem_erase.mp hvS' with ⟨hvw, hvS⟩
          exact hcand v (Or.inr ⟨(Finset.mem_union.mp (hSFT hvS)).resolve_left hvF, hvw,
            hmax v (Finset.mem_sdiff.mpr ⟨hvS, hvF⟩)⟩) hadj
      refine ⟨Function.update q' w c, fun v hv ↦ ?_, fun u hu v hv hadj ↦ ?_⟩
      · rw [Function.update_of_ne (show v ≠ w from fun hvw ↦ hwF (hvw ▸ hv)), hq'F v hv]
      · by_cases huw : u = w <;> by_cases hvw : v = w
        · exact (G.irrefl (huw ▸ hvw ▸ hadj)).elim
        · subst huw
          rw [Function.update_self, Function.update_of_ne hvw]
          intro heq
          have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hvw, hv⟩
          exact hc_not (Finset.mem_image.mpr
            ⟨v, Finset.mem_filter.mpr ⟨hvS', hmem_cand v hvS' hadj⟩, heq.symm⟩)
        · subst hvw
          rw [Function.update_of_ne huw, Function.update_self]
          intro heq
          have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨huw, hu⟩
          exact hc_not (Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨huS', hmem_cand u huS' hadj.symm⟩, heq⟩)
        · rw [Function.update_of_ne huw, Function.update_of_ne hvw]
          exact hq'S' u (Finset.mem_erase.mpr ⟨huw, hu⟩) v (Finset.mem_erase.mpr ⟨hvw, hv⟩) hadj
  exact hstep ((F ∪ T) \ F).card (F ∪ T) Finset.subset_union_left Subset.rfl rfl
    fun _ _ _ v hvT hvU ↦ (hvU (Finset.mem_union_right F hvT)).elim

private noncomputable def bsGridPt (N j : ℕ) (k l : ℤ) : BaumslagSolitar 1 (N : ℤ) :=
  (t 1 (N : ℤ) ^ j)⁻¹ * (a 1 (N : ℤ)) ^ k * (t 1 (N : ℤ)) ^ (l + (j : ℤ))

private lemma bsGridPt_injective {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    Function.Injective (fun p : ℤ × ℤ ↦ bsGridPt N j p.1 p.2) := by
  intro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have hlev := congrArg (fun x ↦ Multiplicative.toAdd (exponentHom 1 (N : ℤ) x)) h
  simp only [bsGridPt, map_mul, map_inv, map_pow, map_zpow, exponentHom_t, exponentHom_a,
    one_zpow, mul_one, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul,
    nsmul_eq_mul, Int.cast_id] at hlev
  have hl : l₁ = l₂ := by
    have h' : -(j : ℤ) + (l₁ + (j : ℤ)) = -(j : ℤ) + (l₂ + (j : ℤ)) := by
      simpa only [toAdd_one, add_zero, zero_add, mul_one] using hlev
    omega
  subst hl
  exact Prod.ext (injective_a_zpow hN0 (mul_left_cancel (mul_right_cancel h))) rfl

private lemma bsGridPt_refine (N j : ℕ) (k l : ℤ) :
    bsGridPt N (j + 1) ((N : ℤ) * k) l = bsGridPt N j k l := by
  have hstep : (t 1 (N : ℤ))⁻¹ * (a 1 (N : ℤ)) ^ ((N : ℤ) * k) * t 1 (N : ℤ) =
      (a 1 (N : ℤ)) ^ k := by
    have hc := map_zpow (MulAut.conj (t 1 (N : ℤ))⁻¹).toMonoidHom ((a 1 (N : ℤ)) ^ (N : ℤ)) k
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hc
    have h1 : (t 1 (N : ℤ))⁻¹ * (a 1 (N : ℤ)) ^ (N : ℤ) * t 1 (N : ℤ) = a 1 (N : ℤ) := by
      simpa using conj_t_inv_a_zpow 1 (N : ℤ)
    rwa [h1, ← zpow_mul] at hc
  have hexp : l + ((j + 1 : ℕ) : ℤ) = 1 + (l + (j : ℤ)) := by omega
  calc bsGridPt N (j + 1) ((N : ℤ) * k) l
      = (t 1 (N : ℤ) ^ j)⁻¹ * ((t 1 (N : ℤ))⁻¹ * (a 1 (N : ℤ)) ^ ((N : ℤ) * k) * t 1 (N : ℤ)) *
          (t 1 (N : ℤ)) ^ (l + (j : ℤ)) := by
            simp only [bsGridPt, pow_succ, mul_inv_rev, hexp, zpow_add, zpow_one]
            group
    _ = bsGridPt N j k l := by rw [hstep, bsGridPt]

private lemma bsGridPt_mul_t (N j : ℕ) (k l : ℤ) :
    bsGridPt N j k l * t 1 (N : ℤ) = bsGridPt N j k (l + 1) := by
  simp only [bsGridPt, show l + 1 + (j : ℤ) = (l + (j : ℤ)) + 1 by omega, zpow_add, zpow_one,
    mul_assoc]

private lemma bsGridPt_mul_t_inv (N j : ℕ) (k l : ℤ) :
    bsGridPt N j k l * (t 1 (N : ℤ))⁻¹ = bsGridPt N j k (l - 1) := by
  symm
  apply eq_mul_inv_of_mul_eq
  rw [bsGridPt_mul_t, sub_add_cancel]

private lemma bsGridPt_mul_a (N j : ℕ) (k l : ℤ) (hl : 0 ≤ l + (j : ℤ)) :
    bsGridPt N j k l * a 1 (N : ℤ) = bsGridPt N j (k + (N : ℤ) ^ (l + (j : ℤ)).toNat) l := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hl
  rw [show (l + (j : ℤ)).toNat = m by omega]
  simp only [bsGridPt, hm, zpow_natCast]
  calc (t 1 (N : ℤ) ^ j)⁻¹ * (a 1 (N : ℤ)) ^ k * (t 1 (N : ℤ)) ^ m * a 1 (N : ℤ)
      = (t 1 (N : ℤ) ^ j)⁻¹ * (a 1 (N : ℤ)) ^ k * ((t 1 (N : ℤ)) ^ m * a 1 (N : ℤ)) := by
          simp only [mul_assoc]
    _ = (t 1 (N : ℤ) ^ j)⁻¹ * ((a 1 (N : ℤ)) ^ k * (a 1 (N : ℤ)) ^ ((N : ℤ) ^ m)) *
          (t 1 (N : ℤ)) ^ m := by
          rw [bs_t_pow_mul_a]
          simp only [mul_assoc]
    _ = (t 1 (N : ℤ) ^ j)⁻¹ * (a 1 (N : ℤ)) ^ (k + (N : ℤ) ^ m) * (t 1 (N : ℤ)) ^ m := by
          rw [← zpow_add]

private lemma bsGridPt_mul_a_inv (N j : ℕ) (k l : ℤ) (hl : 0 ≤ l + (j : ℤ)) :
    bsGridPt N j k l * (a 1 (N : ℤ))⁻¹ = bsGridPt N j (k - (N : ℤ) ^ (l + (j : ℤ)).toNat) l := by
  symm
  apply eq_mul_inv_of_mul_eq
  rw [bsGridPt_mul_a N j _ l hl, sub_add_cancel]

private noncomputable def bsGridCoords (N j : ℕ) (g : BaumslagSolitar 1 (N : ℤ)) : ℤ × ℤ := by
  classical
  exact if h : ∃ p : ℤ × ℤ, g = bsGridPt N j p.1 p.2 then h.choose else (0, 0)

private lemma bsGridCoords_apply {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (k l : ℤ) :
    bsGridCoords N j (bsGridPt N j k l) = (k, l) := by
  classical
  have hex : ∃ p : ℤ × ℤ, bsGridPt N j k l = bsGridPt N j p.1 p.2 := ⟨(k, l), rfl⟩
  rw [bsGridCoords, dite_eq_left hex]
  exact (bsGridPt_injective hN j hex.choose_spec).symm

private noncomputable def bsBox (N j : ℕ) (K₁ K₂ I₁ I₂ : ℤ) :
    Finset (BaumslagSolitar 1 (N : ℤ)) := by
  classical
  exact (Finset.Ico K₁ K₂ ×ˢ Finset.Ico I₁ I₂).image (fun p ↦ bsGridPt N j p.1 p.2)

private lemma mem_bsBox_iff {N j : ℕ} {K₁ K₂ I₁ I₂ : ℤ} {g : BaumslagSolitar 1 (N : ℤ)} :
    g ∈ bsBox N j K₁ K₂ I₁ I₂ ↔
      ∃ k, K₁ ≤ k ∧ k < K₂ ∧ ∃ l, I₁ ≤ l ∧ l < I₂ ∧ g = bsGridPt N j k l := by
  classical
  simp only [bsBox, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Prod.exists]
  exact ⟨fun ⟨k, l, ⟨⟨hk1, hk2⟩, ⟨hl1, hl2⟩⟩, h⟩ ↦ ⟨k, hk1, hk2, l, hl1, hl2, h.symm⟩,
    fun ⟨k, hk1, hk2, l, hl1, hl2, h⟩ ↦ ⟨k, l, ⟨⟨hk1, hk2⟩, ⟨hl1, hl2⟩⟩, h.symm⟩⟩

private lemma bsGridPt_mem_bsBox_iff {N j : ℕ} (hN : 1 ≤ N) {K₁ K₂ I₁ I₂ k l : ℤ} :
    bsGridPt N j k l ∈ bsBox N j K₁ K₂ I₁ I₂ ↔ (K₁ ≤ k ∧ k < K₂) ∧ (I₁ ≤ l ∧ l < I₂) := by
  rw [mem_bsBox_iff]
  constructor
  · rintro ⟨k', hk1, hk2, l', hl1, hl2, heq⟩
    have hp := bsGridPt_injective hN j (a₁ := (k, l)) (a₂ := (k', l')) heq
    rcases Prod.mk.injEq k l k' l' |>.mp hp with ⟨rfl, rfl⟩
    exact ⟨⟨hk1, hk2⟩, ⟨hl1, hl2⟩⟩
  · rintro ⟨⟨hk1, hk2⟩, ⟨hl1, hl2⟩⟩
    exact ⟨k, hk1, hk2, l, hl1, hl2, rfl⟩

private lemma bsRectangle_eq_bsBox (N m : ℕ) :
    bsRectangle N m = bsBox N 0 0 ((N : ℤ) ^ m) 0 (m : ℤ) := by
  ext g
  rw [mem_bsRectangle_iff, mem_bsBox_iff]
  simp only [bsGridPt, pow_zero, inv_one, one_mul, Nat.cast_zero, add_zero]
  constructor
  · rintro ⟨k, hk, i, hi, rfl⟩
    exact ⟨(k : ℤ), Nat.cast_nonneg k, by exact_mod_cast hk,
      (i : ℤ), Nat.cast_nonneg i, by exact_mod_cast hi, by simp⟩
  · rintro ⟨k, hk0, hk, l, hl0, hl, rfl⟩
    obtain ⟨kn, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    obtain ⟨ln, rfl⟩ := Int.eq_ofNat_of_zero_le hl0
    exact ⟨kn, by exact_mod_cast hk, ln, by exact_mod_cast hl, by simp⟩

private lemma bsBox_extend_horiz {N n j : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n) (right : Bool)
    {K₁ K₂ I₁ I₂ : ℤ} (d : ℕ) (hinv : 0 ≤ I₁ + (j : ℤ))
    {p : BaumslagSolitar 1 (N : ℤ) → Fin n}
    (hp : ∀ u ∈ bsBox N j K₁ K₂ I₁ I₂, ∀ v ∈ bsBox N j K₁ K₂ I₁ I₂,
      (bsCayley N).Adj u v → p u ≠ p v) :
    ∃ q : BaumslagSolitar 1 (N : ℤ) → Fin n, (∀ v ∈ bsBox N j K₁ K₂ I₁ I₂, q v = p v) ∧
      (∀ u ∈ bsBox N j (if right then K₁ else K₁ - (d : ℤ))
          (if right then K₂ + (d : ℤ) else K₂) I₁ I₂,
       ∀ v ∈ bsBox N j (if right then K₁ else K₁ - (d : ℤ))
          (if right then K₂ + (d : ℤ) else K₂) I₁ I₂, (bsCayley N).Adj u v → q u ≠ q v) := by
  classical
  have hN1 : 1 ≤ N := by omega
  let K₁' : ℤ := if right then K₁ else K₁ - (d : ℤ)
  let K₂' : ℤ := if right then K₂ + (d : ℤ) else K₂
  let F := bsBox N j K₁ K₂ I₁ I₂
  let T := bsBox N j K₁' K₂' I₁ I₂
  have hFT : F ∪ T = T := Finset.union_eq_right.mpr fun g hg ↦ by
    rcases mem_bsBox_iff.mp hg with ⟨k, hk1, hk2, l, hl1, hl2, rfl⟩
    cases right <;> exact mem_bsBox_iff.mpr ⟨k, by dsimp [K₁']; omega,
      by dsimp [K₂']; omega, l, hl1, hl2, rfl⟩
  change ∃ q : BaumslagSolitar 1 (N : ℤ) → Fin n,
    (∀ v ∈ F, q v = p v) ∧ (∀ u ∈ T, ∀ v ∈ T, (bsCayley N).Adj u v → q u ≠ q v)
  rw [← hFT]
  let M : ℤ := max (I₂ - I₁) 0 + 1
  refine exists_ranked_finset_extend (bsCayley N) (d := 2) (by omega) F T
    (fun g ↦ (if right then (bsGridCoords N j g).1 else -(bsGridCoords N j g).1) * M +
      (bsGridCoords N j g).2) p hp fun w hwT hwF ↦ ?_
  rcases mem_bsBox_iff.mp hwT with ⟨kw, hkw1, hkw2, lw, hlw1, hlw2, rfl⟩
  have hhl : 0 ≤ lw + (j : ℤ) := by omega
  let aDir : BaumslagSolitar 1 (N : ℤ) := if right then (a 1 (N : ℤ))⁻¹ else a 1 (N : ℤ)
  refine ⟨{bsGridPt N j kw lw * aDir, bsGridPt N j kw lw * (t 1 (N : ℤ))⁻¹},
    Finset.card_insert_le _ _, fun v hv hadj ↦ ?_⟩
  rcases (bsCayley_adj_iff_signed hN1 _ v).mp hadj with rfl | rfl | rfl | rfl
  · cases right
    · simp [aDir]
    · exfalso
      have hkw : K₂ ≤ kw := by
        by_contra hlt
        exact hwF (mem_bsBox_iff.mpr ⟨kw, hkw1, by omega, lw, hlw1, hlw2, rfl⟩)
      rw [bsGridPt_mul_a N j kw lw hhl] at hv
      have hpow : (0 : ℤ) < (N : ℤ) ^ (lw + (j : ℤ)).toNat := by positivity
      rcases hv with hvF | ⟨hvT, _, hle⟩
      · have hb := (bsGridPt_mem_bsBox_iff hN1).mp hvF
        omega
      · have hb := (bsGridPt_mem_bsBox_iff hN1).mp hvT
        simp only [bsGridCoords_apply hN1, ↓reduceIte] at hle
        have : (0 : ℤ) < (N : ℤ) ^ (lw + (j : ℤ)).toNat * M := mul_pos hpow (by omega)
        linarith
  · cases right
    · exfalso
      have hkw : kw < K₁ := by
        by_contra hge
        exact hwF (mem_bsBox_iff.mpr ⟨kw, by omega, hkw2, lw, hlw1, hlw2, rfl⟩)
      rw [bsGridPt_mul_a_inv N j kw lw hhl] at hv
      have hpow : (0 : ℤ) < (N : ℤ) ^ (lw + (j : ℤ)).toNat := by positivity
      rcases hv with hvF | ⟨hvT, _, hle⟩
      · have hb := (bsGridPt_mem_bsBox_iff hN1).mp hvF
        omega
      · have hb := (bsGridPt_mem_bsBox_iff hN1).mp hvT
        simp only [bsGridCoords_apply hN1, Bool.false_eq_true, ↓reduceIte] at hle
        have : (0 : ℤ) < (N : ℤ) ^ (lw + (j : ℤ)).toNat * M := mul_pos hpow (by omega)
        linarith
    · simp [aDir]
  · exfalso
    rw [bsGridPt_mul_t] at hv
    rcases hv with hvF | ⟨_, _, hle⟩
    · have hb := (bsGridPt_mem_bsBox_iff hN1).mp hvF
      exact hwF (mem_bsBox_iff.mpr ⟨kw, hb.1.1, hb.1.2, lw, hlw1, hlw2, rfl⟩)
    · simp only [bsGridCoords_apply hN1] at hle
      cases right <;> dsimp at hle <;> omega
  · simp

private lemma bsGridPt_refine_pow (N j d : ℕ) (k l : ℤ) :
    bsGridPt N (j + d) ((N : ℤ) ^ d * k) l = bsGridPt N j k l := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', mul_assoc, ← add_assoc, bsGridPt_refine, ih]

private lemma bsBox_extend_up_add {N n j : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n)
    {K₁ K₂ I₁ I₂ : ℤ} (d : ℕ) (hinv : 0 ≤ I₁ + (j : ℤ))
    {p : BaumslagSolitar 1 (N : ℤ) → Fin n}
    (hp : ∀ u ∈ bsBox N j K₁ K₂ I₁ I₂, ∀ v ∈ bsBox N j K₁ K₂ I₁ I₂,
      (bsCayley N).Adj u v → p u ≠ p v) :
    ∃ q : BaumslagSolitar 1 (N : ℤ) → Fin n, (∀ v ∈ bsBox N j K₁ K₂ I₁ I₂, q v = p v) ∧
      (∀ u ∈ bsBox N j K₁ K₂ I₁ (I₂ + (d : ℤ)),
       ∀ v ∈ bsBox N j K₁ K₂ I₁ (I₂ + (d : ℤ)), (bsCayley N).Adj u v → q u ≠ q v) := by
  classical
  have hN1 : 1 ≤ N := by omega
  let F := bsBox N j K₁ K₂ I₁ I₂
  let T := bsBox N j K₁ K₂ I₁ (I₂ + (d : ℤ))
  have hFT : F ∪ T = T := Finset.union_eq_right.mpr fun g hg ↦ by
    rcases mem_bsBox_iff.mp hg with ⟨k, hk1, hk2, l, hl1, hl2, rfl⟩
    exact mem_bsBox_iff.mpr ⟨k, hk1, hk2, l, hl1, by omega, rfl⟩
  change ∃ q : BaumslagSolitar 1 (N : ℤ) → Fin n,
    (∀ v ∈ F, q v = p v) ∧ (∀ u ∈ T, ∀ v ∈ T, (bsCayley N).Adj u v → q u ≠ q v)
  rw [← hFT]
  let W : ℤ := max (K₂ - K₁) 0 + 1
  refine exists_ranked_finset_extend (bsCayley N) (d := 2) (by omega) F T
    (fun g ↦ (bsGridCoords N j g).2 * W + (bsGridCoords N j g).1) p hp fun w hwT hwF ↦ ?_
  rcases mem_bsBox_iff.mp hwT with ⟨kw, hkw1, hkw2, lw, hlw1, hlw2, rfl⟩
  have hlw : I₂ ≤ lw := by
    by_contra hlt
    exact hwF (mem_bsBox_iff.mpr ⟨kw, hkw1, hkw2, lw, hlw1, by omega, rfl⟩)
  have hhl : 0 ≤ lw + (j : ℤ) := by omega
  refine ⟨{bsGridPt N j kw lw * (a 1 (N : ℤ))⁻¹, bsGridPt N j kw lw * (t 1 (N : ℤ))⁻¹},
    Finset.card_insert_le _ _, fun v hv hadj ↦ ?_⟩
  rcases (bsCayley_adj_iff_signed hN1 _ v).mp hadj with rfl | rfl | rfl | rfl
  · exfalso
    rw [bsGridPt_mul_a N j kw lw hhl] at hv
    have hpow : (0 : ℤ) < (N : ℤ) ^ (lw + (j : ℤ)).toNat := by positivity
    rcases hv with hvF | ⟨_, _, hle⟩
    · have hb := (bsGridPt_mem_bsBox_iff hN1).mp hvF
      omega
    · simp only [bsGridCoords_apply hN1] at hle
      omega
  · simp
  · exfalso
    rw [bsGridPt_mul_t] at hv
    rcases hv with hvF | ⟨hvT, _, hle⟩
    · have hb := (bsGridPt_mem_bsBox_iff hN1).mp hvF
      omega
    · have hb := (bsGridPt_mem_bsBox_iff hN1).mp hvT
      simp only [bsGridCoords_apply hN1] at hle
      have : (0 : ℤ) < W := by omega
      linarith
  · simp

private lemma bsBox_refine_and_extend_down {N n j : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n)
    {K₁ K₂ I₁ I₂ : ℤ} (hK : K₁ ≤ K₂) (hinv : 0 ≤ I₁ + (j : ℤ))
    {p : BaumslagSolitar 1 (N : ℤ) → Fin n}
    (hp : ∀ u ∈ bsBox N j K₁ K₂ I₁ I₂, ∀ v ∈ bsBox N j K₁ K₂ I₁ I₂,
      (bsCayley N).Adj u v → p u ≠ p v) :
    ∃ q : BaumslagSolitar 1 (N : ℤ) → Fin n, (∀ v ∈ bsBox N j K₁ K₂ I₁ I₂, q v = p v) ∧
      (∀ u ∈ bsBox N (j + 1) ((N : ℤ) * K₁) ((N : ℤ) * K₂) (I₁ - 1) I₂,
       ∀ v ∈ bsBox N (j + 1) ((N : ℤ) * K₁) ((N : ℤ) * K₂) (I₁ - 1) I₂,
        (bsCayley N).Adj u v → q u ≠ q v) := by
  classical
  have hN1 : 1 ≤ N := by omega
  let F₀ := bsBox N j K₁ K₂ I₁ I₂
  let T₁ := bsBox N (j + 1) ((N : ℤ) * K₁) ((N : ℤ) * K₂) I₁ I₂
  let T₂ := bsBox N (j + 1) ((N : ℤ) * K₁) ((N : ℤ) * K₂) (I₁ - 1) I₂
  have hsub₀₁ : F₀ ⊆ T₁ := fun g hg ↦ by
    rcases mem_bsBox_iff.mp hg with ⟨k, hk1, hk2, l, hl1, hl2, rfl⟩
    rw [← bsGridPt_refine]
    exact (bsGridPt_mem_bsBox_iff hN1).mpr ⟨⟨mul_le_mul_of_nonneg_left hk1 (by positivity),
      mul_lt_mul_of_pos_left hk2 (by positivity)⟩, ⟨hl1, hl2⟩⟩
  have hmem_F₀ : ∀ k l : ℤ, bsGridPt N (j + 1) k l ∈ F₀ ↔
      ((N : ℤ) ∣ k) ∧ ((N : ℤ) * K₁ ≤ k ∧ k < (N : ℤ) * K₂) ∧ (I₁ ≤ l ∧ l < I₂) := by
    intro k l
    rw [mem_bsBox_iff]
    constructor
    · rintro ⟨k', hk1, hk2, l', hl1, hl2, heq⟩
      rw [← bsGridPt_refine N j k' l'] at heq
      have hp' := bsGridPt_injective hN1 (j + 1) (a₁ := (k, l)) (a₂ := ((N : ℤ) * k', l')) heq
      rcases Prod.mk.injEq _ _ _ _ |>.mp hp' with ⟨rfl, rfl⟩
      exact ⟨⟨k', rfl⟩, ⟨mul_le_mul_of_nonneg_left hk1 (by positivity),
        mul_lt_mul_of_pos_left hk2 (by positivity)⟩, ⟨hl1, hl2⟩⟩
    · rintro ⟨⟨k', rfl⟩, ⟨hk1, hk2⟩, ⟨hl1, hl2⟩⟩
      exact ⟨k', le_of_mul_le_mul_left hk1 (by positivity),
        lt_of_mul_lt_mul_left hk2 (by positivity), l, hl1, hl2, bsGridPt_refine N j k' l⟩
  let W : ℤ := (N : ℤ) * (K₂ - K₁) + 1
  have hW_pos : 0 < W := by
    have : 0 ≤ (N : ℤ) * (K₂ - K₁) := mul_nonneg (by positivity) (sub_nonneg.mpr hK)
    omega
  have hFT₁ : F₀ ∪ T₁ = T₁ := Finset.union_eq_right.mpr hsub₀₁
  obtain ⟨q₁, hq₁F, hq₁T₁⟩ : ∃ q₁ : BaumslagSolitar 1 (N : ℤ) → Fin n,
      (∀ v ∈ F₀, q₁ v = p v) ∧ (∀ u ∈ T₁, ∀ v ∈ T₁, (bsCayley N).Adj u v → q₁ u ≠ q₁ v) := by
    rw [← hFT₁]
    refine exists_ranked_finset_extend (bsCayley N) (d := 2) (by omega) F₀ T₁
      (fun g ↦ (bsGridCoords N (j + 1) g).2 * W + (bsGridCoords N (j + 1) g).1) p hp
      fun w hwT₁ hwF₀ ↦ ?_
    rcases mem_bsBox_iff.mp hwT₁ with ⟨kw, hkw1, hkw2, lw, hlw1, hlw2, rfl⟩
    have hndvd : ¬ ((N : ℤ) ∣ kw) := fun hd ↦
      hwF₀ ((hmem_F₀ kw lw).mpr ⟨hd, ⟨hkw1, hkw2⟩, ⟨hlw1, hlw2⟩⟩)
    have hhl0 : 0 ≤ lw + ((j + 1 : ℕ) : ℤ) := by omega
    have hdvd_pow : (N : ℤ) ∣ (N : ℤ) ^ (lw + ((j + 1 : ℕ) : ℤ)).toNat :=
      dvd_pow_self (N : ℤ) (by omega)
    refine ⟨{bsGridPt N (j + 1) kw lw * (a 1 (N : ℤ))⁻¹,
        bsGridPt N (j + 1) kw lw * (t 1 (N : ℤ))⁻¹},
      Finset.card_insert_le _ _, fun v hv hadj ↦ ?_⟩
    rcases (bsCayley_adj_iff_signed hN1 _ v).mp hadj with rfl | rfl | rfl | rfl
    · exfalso
      rw [bsGridPt_mul_a N (j + 1) kw lw hhl0] at hv
      have hpow : (0 : ℤ) < (N : ℤ) ^ (lw + ((j + 1 : ℕ) : ℤ)).toNat := by positivity
      rcases hv with hvF | ⟨_, _, hle⟩
      · exact hndvd ((Int.dvd_add_left hdvd_pow).mp ((hmem_F₀ _ _).mp hvF).1)
      · simp only [bsGridCoords_apply hN1] at hle
        omega
    · simp
    · exfalso
      rw [bsGridPt_mul_t] at hv
      rcases hv with hvF | ⟨hvT, _, hle⟩
      · exact hndvd ((hmem_F₀ _ _).mp hvF).1
      · have hb := (bsGridPt_mem_bsBox_iff hN1).mp hvT
        simp only [bsGridCoords_apply hN1] at hle
        linarith
    · simp
  have hFT₂ : T₁ ∪ T₂ = T₂ := Finset.union_eq_right.mpr fun g hg ↦ by
    rcases mem_bsBox_iff.mp hg with ⟨k, hk1, hk2, l, hl1, hl2, rfl⟩
    exact mem_bsBox_iff.mpr ⟨k, hk1, hk2, l, by omega, hl2, rfl⟩
  obtain ⟨q₂, hq₂T₁, hq₂T₂⟩ : ∃ q₂ : BaumslagSolitar 1 (N : ℤ) → Fin n,
      (∀ v ∈ T₁, q₂ v = q₁ v) ∧ (∀ u ∈ T₂, ∀ v ∈ T₂, (bsCayley N).Adj u v → q₂ u ≠ q₂ v) := by
    rw [← hFT₂]
    refine exists_ranked_finset_extend (bsCayley N) (d := 2) (by omega) T₁ T₂
      (fun g ↦ (bsGridCoords N (j + 1) g).1) q₁ hq₁T₁ fun w hwT₂ hwT₁ ↦ ?_
    rcases mem_bsBox_iff.mp hwT₂ with ⟨kw, hkw1, hkw2, lw, hlw1, hlw2, rfl⟩
    have hlw : lw = I₁ - 1 := by
      by_contra hne
      exact hwT₁ (mem_bsBox_iff.mpr ⟨kw, hkw1, hkw2, lw, by omega, hlw2, rfl⟩)
    rw [hlw]
    have hhl : 0 ≤ lw + ((j + 1 : ℕ) : ℤ) := by omega
    refine ⟨{bsGridPt N (j + 1) kw (I₁ - 1) * (a 1 (N : ℤ))⁻¹,
        bsGridPt N (j + 1) kw (I₁ - 1) * t 1 (N : ℤ)},
      Finset.card_insert_le _ _, fun v hv hadj ↦ ?_⟩
    rcases (bsCayley_adj_iff_signed hN1 _ v).mp hadj with rfl | rfl | rfl | rfl
    · exfalso
      rw [← hlw, bsGridPt_mul_a N (j + 1) kw lw hhl] at hv
      have hpow : (0 : ℤ) < (N : ℤ) ^ (lw + ((j + 1 : ℕ) : ℤ)).toNat := by positivity
      rcases hv with hvF | ⟨_, _, hle⟩
      · have hb := (bsGridPt_mem_bsBox_iff hN1).mp hvF
        omega
      · simp only [bsGridCoords_apply hN1] at hle
        omega
    · simp
    · simp
    · exfalso
      rw [← hlw, bsGridPt_mul_t_inv] at hv
      rcases hv with hvF | ⟨hvT, _⟩
      · have hb := (bsGridPt_mem_bsBox_iff hN1).mp hvF
        omega
      · have hb := (bsGridPt_mem_bsBox_iff hN1).mp hvT
        omega
  exact ⟨q₂, fun v hv ↦ (hq₂T₁ v (hsub₀₁ hv)).trans (hq₁F v hv), hq₂T₂⟩

private lemma bsBox_refine_down_iter {N n m : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n)
    {p : BaumslagSolitar 1 (N : ℤ) → Fin n}
    (hp : ∀ u ∈ bsBox N 0 0 ((N : ℤ) ^ m) 0 (m : ℤ),
      ∀ v ∈ bsBox N 0 0 ((N : ℤ) ^ m) 0 (m : ℤ), (bsCayley N).Adj u v → p u ≠ p v) :
    ∀ j : ℕ, ∃ q : BaumslagSolitar 1 (N : ℤ) → Fin n,
      (∀ v ∈ bsBox N 0 0 ((N : ℤ) ^ m) 0 (m : ℤ), q v = p v) ∧
      (∀ u ∈ bsBox N j 0 ((N : ℤ) ^ (m + j)) (-(j : ℤ)) (m : ℤ),
       ∀ v ∈ bsBox N j 0 ((N : ℤ) ^ (m + j)) (-(j : ℤ)) (m : ℤ),
        (bsCayley N).Adj u v → q u ≠ q v)
  | 0 => ⟨p, fun _ _ ↦ rfl, by rw [add_zero, Nat.cast_zero, neg_zero]; exact hp⟩
  | j + 1 => by
    obtain ⟨q₁, hq₁, hp₁⟩ := bsBox_refine_down_iter hN hn hp j
    obtain ⟨q₂, hq₂, hp₂⟩ := bsBox_refine_and_extend_down hN hn (by positivity) (by omega) hp₁
    have hsub : bsBox N 0 0 ((N : ℤ) ^ m) 0 (m : ℤ) ⊆
        bsBox N j 0 ((N : ℤ) ^ (m + j)) (-(j : ℤ)) (m : ℤ) := fun g hg ↦ by
      rcases mem_bsBox_iff.mp hg with ⟨k, hk1, hk2, l, hl1, hl2, rfl⟩
      rw [← bsGridPt_refine_pow N 0 j k l, zero_add]
      refine (bsGridPt_mem_bsBox_iff (by omega)).mpr ⟨⟨by positivity, ?_⟩, ⟨by omega, hl2⟩⟩
      calc (N : ℤ) ^ j * k < (N : ℤ) ^ j * (N : ℤ) ^ m := mul_lt_mul_of_pos_left hk2 (by positivity)
        _ = (N : ℤ) ^ (m + j) := by rw [add_comm, pow_add]
    refine ⟨q₂, fun v hv ↦ (hq₂ v (hsub hv)).trans (hq₁ v hv), ?_⟩
    have hpow : (N : ℤ) * (N : ℤ) ^ (m + j) = (N : ℤ) ^ (m + (j + 1)) := by
      rw [← add_assoc, pow_succ']
    have hneg : -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) := by omega
    rwa [mul_zero, hpow, hneg] at hp₂

private lemma exists_bsRectangle_extend_finset {N n m : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n)
    (p : BaumslagSolitar 1 (N : ℤ) → Fin n)
    (hp : ∀ u ∈ bsRectangle N m, ∀ v ∈ bsRectangle N m, (bsCayley N).Adj u v → p u ≠ p v)
    (S : Finset (BaumslagSolitar 1 (N : ℤ))) :
    ∃ q : BaumslagSolitar 1 (N : ℤ) → Fin n, (∀ v ∈ bsRectangle N m, q v = p v) ∧
      (∀ u ∈ S, ∀ v ∈ S, (bsCayley N).Adj u v → q u ≠ q v) := by
  have hN0 : (N : ℤ) ≠ 0 := by omega
  let nf (g : BaumslagSolitar 1 (N : ℤ)) : ℕ × ℤ × ℕ := (exists_unique_normalForm hN0 g).choose
  have hnf_eq (g : BaumslagSolitar 1 (N : ℤ)) : g =
      (t 1 (N : ℤ) ^ (nf g).1)⁻¹ * (a 1 (N : ℤ)) ^ (nf g).2.1 * (t 1 (N : ℤ)) ^ (nf g).2.2 :=
    (exists_unique_normalForm hN0 g).choose_spec.1.2
  let J : ℕ := S.sup fun g ↦ (nf g).1
  let U : ℕ := S.sup (fun g ↦ (nf g).2.2) + 1
  let A : ℕ := N ^ J * (S.sup fun g ↦ (nf g).2.1.natAbs) + 1
  have hp_box : ∀ u ∈ bsBox N 0 0 ((N : ℤ) ^ m) 0 (m : ℤ),
      ∀ v ∈ bsBox N 0 0 ((N : ℤ) ^ m) 0 (m : ℤ), (bsCayley N).Adj u v → p u ≠ p v := by
    rwa [← bsRectangle_eq_bsBox]
  obtain ⟨q₁, hq₁, hp₁⟩ := bsBox_refine_down_iter hN hn hp_box J
  obtain ⟨q₂, hq₂, hp₂⟩ := bsBox_extend_horiz hN hn false A (by omega) hp₁
  simp only [Bool.false_eq_true, ↓reduceIte] at hq₂ hp₂
  obtain ⟨q₃, hq₃, hp₃⟩ := bsBox_extend_horiz hN hn true A (by omega) hp₂
  simp only [↓reduceIte] at hq₃ hp₃
  obtain ⟨q₄, hq₄, hp₄⟩ := bsBox_extend_up_add hN hn U (by omega) hp₃
  have hS_sub : S ⊆
      bsBox N J (0 - (A : ℤ)) ((N : ℤ) ^ (m + J) + (A : ℤ)) (-(J : ℤ)) ((m : ℤ) + (U : ℤ)) := by
    intro g hg
    let jg := (nf g).1
    let kg := (nf g).2.1
    let ig := (nf g).2.2
    have hjg : jg ≤ J := Finset.le_sup (f := fun x ↦ (nf x).1) hg
    have hig : ig ≤ S.sup fun x ↦ (nf x).2.2 := Finset.le_sup (f := fun x ↦ (nf x).2.2) hg
    have hkg : kg.natAbs ≤ S.sup fun x ↦ (nf x).2.1.natAbs :=
      Finset.le_sup (f := fun x ↦ (nf x).2.1.natAbs) hg
    let d := J - jg
    have hg_eq : g = bsGridPt N J ((N : ℤ) ^ d * kg) ((ig : ℤ) - (jg : ℤ)) := by
      rw [show J = jg + d by omega, bsGridPt_refine_pow N jg d]
      simp only [bsGridPt, show (ig : ℤ) - (jg : ℤ) + (jg : ℤ) = (ig : ℤ) by omega, zpow_natCast]
      exact hnf_eq g
    rw [hg_eq, bsGridPt_mem_bsBox_iff (by omega)]
    have hpow_le : N ^ d * kg.natAbs ≤ N ^ J * (S.sup fun x ↦ (nf x).2.1.natAbs) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) hkg
    have habs_lt : ((N : ℤ) ^ d * kg).natAbs < A := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.lt_succ_of_le hpow_le
    have habs_z : |(N : ℤ) ^ d * kg| < (A : ℤ) := by
      have : (((N : ℤ) ^ d * kg).natAbs : ℤ) < (A : ℤ) := by exact_mod_cast habs_lt
      simpa [Int.natCast_natAbs] using this
    have hk_bounds := abs_lt.mp habs_z
    have hpow_nonneg : (0 : ℤ) ≤ (N : ℤ) ^ (m + J) := by positivity
    have higU : (ig : ℤ) < (U : ℤ) := by exact_mod_cast (show ig < U by omega)
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  refine ⟨q₄, fun v hv ↦ ?_, fun u hu v hv hadj ↦ hp₄ u (hS_sub hu) v (hS_sub hv) hadj⟩
  rw [bsRectangle_eq_bsBox] at hv
  rcases mem_bsBox_iff.mp hv with ⟨k, hk1, hk2, l, hl1, hl2, rfl⟩
  have hkv : (N : ℤ) ^ J * k < (N : ℤ) ^ (m + J) := by
    calc (N : ℤ) ^ J * k < (N : ℤ) ^ J * (N : ℤ) ^ m := mul_lt_mul_of_pos_left hk2 (by positivity)
      _ = (N : ℤ) ^ (m + J) := by rw [add_comm, pow_add]
  have hnn : (0 : ℤ) ≤ (N : ℤ) ^ J * k := by positivity
  have hpt : bsGridPt N 0 k l = bsGridPt N J ((N : ℤ) ^ J * k) l := by
    rw [← bsGridPt_refine_pow N 0 J k l, zero_add]
  have hbox (lo hi : ℤ) (hlo : lo ≤ (N : ℤ) ^ J * k) (hhi : (N : ℤ) ^ J * k < hi) :
      bsGridPt N 0 k l ∈ bsBox N J lo hi (-(J : ℤ)) (m : ℤ) :=
    hpt ▸ (bsGridPt_mem_bsBox_iff (by omega)).mpr ⟨⟨hlo, hhi⟩, ⟨by omega, hl2⟩⟩
  exact (hq₄ _ (hbox _ _ (by omega) (by omega))).trans <|
    (hq₃ _ (hbox _ _ (by omega) hkv)).trans <| (hq₂ _ (hbox _ _ hnn hkv)).trans (hq₁ _ hv)

/-- For `2 ≤ N` and `3 ≤ n`, every locally admissible pattern for `gcsSubshift N n` on a rectangle
`bsRectangle N m` is globally admissible. -/
theorem globallyAdmissible_bsRectangle_of_three_le {N n : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n)
    (m : ℕ) {p : bsRectangle N m → Fin n}
    (hp : IsLocallyAdmissibleGCS N n (bsRectangle N m) p) :
    p ∈ admissibleBlocks (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n))
      (bsRectangle N m) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let p₀ : BaumslagSolitar 1 (N : ℤ) → Fin n :=
    fun g ↦ if hg : g ∈ bsRectangle N m then p ⟨g, hg⟩ else 0
  have hp₀_apply : ∀ (u : BaumslagSolitar 1 (N : ℤ)) (hu : u ∈ bsRectangle N m),
      p₀ u = p ⟨u, hu⟩ := fun u hu ↦ dite_eq_left hu
  let K : Finset (BaumslagSolitar 1 (N : ℤ)) → Set (BaumslagSolitar 1 (N : ℤ) → Fin n) :=
    fun S ↦ {q | (∀ v ∈ bsRectangle N m, q v = p₀ v) ∧
      ∀ u ∈ S, ∀ v ∈ S, (bsCayley N).Adj u v → q u ≠ q v}
  have hdir : Directed (· ⊇ ·) K := fun S₁ S₂ ↦
    ⟨S₁ ∪ S₂, fun _ ⟨hqF, hqU⟩ ↦ ⟨hqF, fun u hu v hv ↦
        hqU u (Finset.mem_union_left S₂ hu) v (Finset.mem_union_left S₂ hv)⟩,
      fun _ ⟨hqF, hqU⟩ ↦ ⟨hqF, fun u hu v hv ↦
        hqU u (Finset.mem_union_right S₁ hu) v (Finset.mem_union_right S₁ hv)⟩⟩
  have hclosed : ∀ S : Finset (BaumslagSolitar 1 (N : ℤ)), IsClosed (K S) := fun S ↦ by
    have hKeq : K S = (⋂ v ∈ bsRectangle N m, {q | q v = p₀ v}) ∩
        (⋂ u ∈ S, ⋂ v ∈ S, ⋂ (_ : (bsCayley N).Adj u v), {q | q u ≠ q v}) := by
      ext q
      simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hKeq]
    refine IsClosed.inter
      (isClosed_biInter fun v _ ↦ isClosed_eq (continuous_apply v) continuous_const)
      (isClosed_biInter fun u _ ↦ isClosed_biInter fun v _ ↦ isClosed_iInter fun _ ↦ ?_)
    have hpre : {q : BaumslagSolitar 1 (N : ℤ) → Fin n | q u ≠ q v} =
        (fun q : BaumslagSolitar 1 (N : ℤ) → Fin n ↦ (q u, q v)) ⁻¹'
          {x : Fin n × Fin n | x.1 ≠ x.2} := rfl
    rw [hpre]
    exact (isClosed_discrete _).preimage ((continuous_apply u).prodMk (continuous_apply v))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir
    (fun S ↦ exists_bsRectangle_extend_finset hN hn p₀
      (fun u hu v hv huv ↦ by
        rw [hp₀_apply u hu, hp₀_apply v hv]
        exact (isLocallyAdmissibleGCS_iff N n).mp hp ⟨u, hu⟩ ⟨v, hv⟩ huv) S)
    (fun S ↦ (hclosed S).isCompact) hclosed
  rw [Set.mem_iInter] at hx
  refine mem_admissibleBlocks_iff.mpr ⟨x, (mem_gcsSubshift_iff_forall_adj (by omega) n).mpr
    fun u v huv ↦ (hx {u, v}).2 u (Finset.mem_insert_self u {v}) v
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv,
    funext fun u ↦ ((hx ∅).1 u.1 u.2).trans (hp₀_apply u.1 u.2)⟩

/-- For `2 ≤ N` and `3 ≤ n`, every locally admissible `Fin n`-pattern on `bsRectangle N m` extends
to a locally admissible `Fin n`-pattern on `bsRectangle N (m + 1)`. -/
theorem exists_extend_bsRectangle_succ {N n : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n) (m : ℕ)
    {p : bsRectangle N m → Fin n}
    (hp : IsLocallyAdmissibleGCS N n (bsRectangle N m) p) :
    ∃ q : bsRectangle N (m + 1) → Fin n,
      IsLocallyAdmissibleGCS N n (bsRectangle N (m + 1)) q ∧
        ∀ u : bsRectangle N m,
          q ⟨u.1, bsRectangle_mono (by omega) (Nat.le_succ m) u.2⟩ = p u := by
  obtain ⟨x, hx, hxp⟩ := mem_admissibleBlocks_iff.mp
    (globallyAdmissible_bsRectangle_of_three_le hN hn m hp)
  refine ⟨fun u ↦ x u.1, ?_, fun u ↦ congrFun hxp u⟩
  exact isLocallyAdmissibleGCS_of_mem_admissibleBlocks (by omega)
    (mem_admissibleBlocks_iff.mpr ⟨x, hx, rfl⟩)

/-- For every `2 ≤ N` and `3 ≤ n`, `gcsSubshift N n` is nonempty. -/
theorem nonempty_gcsSubshift_of_three_le {N n : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n) :
    (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)).Nonempty := by
  have : NeZero n := ⟨by omega⟩
  let p : bsRectangle N 0 → Fin n := fun _ ↦ 0
  have hp : IsLocallyAdmissibleGCS N n (bsRectangle N 0) p := by
    rw [isLocallyAdmissibleGCS_iff]
    intro u
    rcases (mem_bsRectangle_iff N 0).mp u.2 with ⟨_, _, _, hi, _⟩
    omega
  obtain ⟨x, hx, _⟩ := mem_admissibleBlocks_iff.mp
    (globallyAdmissible_bsRectangle_of_three_le hN hn 0 hp)
  exact ⟨x, hx⟩

end Papers.arxiv_2103_04414

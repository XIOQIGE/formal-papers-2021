module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron M. Adin, Yuval Roichman, "On characters
   of wreath products", arXiv:2107.11899, https://arxiv.org/abs/2107.11899, DOI:
   https://doi.org/10.5070/c62257894. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11899.PeelingAlgorithm
public import Papers.arxiv_2107_11899.RowColorDistance

/-!
# Main Character Identities for Wreath Products and Hyperoctahedral Groups

This module formalizes the single-step peeling sign ratio, Proposition 3.10,
Theorem 3.1, Stembridge's general wreath-product Murnaghan–Nakayama rule
(Theorem 4.1 `\label{thm:MN_G}`), Theorem 4.2 for finite
commutative base groups, Theorem 1.1 (`\label{thm:main}`, Lübeck–Prasad), and a concrete
intended-domain non-vacuity witness at $r = 2, n = 2$ from Sections 1, 3, and 4 of Adin and
Roichman, *On characters of wreath products*.

## Main declarations

- `Papers.arxiv_2107_11899.scaleComposition`:
  scaling a composition $c = (c_1, \dots, c_t) \vDash n$ by $r > 0$ to
  $r c = (r c_1, \dots, r c_t) \vDash r n$.
- `Papers.arxiv_2107_11899.neg_one_pow_countZerosBetween_eq_rSign_mul`,
  `Papers.arxiv_2107_11899.onePeelingSign_eq_rSign_mul_rPeelingSign`:
  single-step sign ratio and Proposition 3.10, relating uncolored
  $1$-peeling signs and modular $r$-peeling signs via $\mathrm{sign}_r(\lambda)$.
- `Papers.arxiv_2107_11899.rSign_mem_pair`,
  `Papers.arxiv_2107_11899.character_spechtKerberFDRepOfSize_cyclic_eq_rSign_mul_spechtCharValue`,
  `Papers.arxiv_2107_11899.character_spechtKerberFDRepOfSize_cyclic_inr_compositionPerm`:
  Theorem 3.1, expressing trivial-color irreducible characters of
  $\mathbb{Z}_r \wr S_n$ at cycle type $c \vDash n$ as
  $\mathrm{sign}_r(\varphi_r(\boldsymbol{\lambda})) \cdot
  \chi^{\varphi_r(\boldsymbol{\lambda})}_{r c}$.
- `Papers.arxiv_2107_11899.stembridge_murnaghan_nakayama_wreath` and
`Papers.arxiv_2107_11899.character_spechtKerberFDRepOfSize_commGroup_eq_rSign_mul_spechtCharValue`
  (Theorem 4.1 `\label{thm:MN_G}` and Theorem 4.2 `\label{thm:main_r_abelian}`):
  extending Theorem 3.1 to any finite commutative group $G$ of order $r$.
- `Papers.arxiv_2107_11899.lubeck_prasad_hyperoctahedral_character_identity`:
  Theorem 1.1 (`\label{thm:main}`, Lübeck–Prasad) for the hyperoctahedral group
  $B_n \cong \mathbb{Z}_2 \wr S_n$ with $\epsilon(\lambda) = (-1)^{\mathrm{odd}(\lambda)/2}$.
- `Papers.arxiv_2107_11899.example_mainIdentity_r2_n2`:
  concrete intended-domain verification for $r = 2, n = 2$, $\boldsymbol{\lambda} = ((1), (1))$,
  $\lambda = (3, 1) \vdash 4$, and $c = (2)$.

## Source correspondence

- `main.tex`:
  - Section 3 (`\label{prop:mainr}` & `\label{thm:main_r}`): `scaleComposition`,
    `neg_one_pow_countZerosBetween_eq_rSign_mul`, `onePeelingSign_eq_rSign_mul_rPeelingSign`,
    `rSign_mem_pair`,
    `character_spechtKerberFDRepOfSize_cyclic_eq_rSign_mul_spechtCharValue`,
    `character_spechtKerberFDRepOfSize_cyclic_inr_compositionPerm`.
  - Section 4 (`\label{thm:MN_G}` & `\label{thm:main_r_abelian}`):
    `stembridge_murnaghan_nakayama_wreath`,
    `character_spechtKerberFDRepOfSize_commGroup_eq_rSign_mul_spechtCharValue`.
  - Section 1: `lubeck_prasad_hyperoctahedral_character_identity`.
  - Intended-domain witness: `example_mainIdentity_r2_n2`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11899

/-! ### 1. Composition Scaling -/

/-- Scale each block of a composition `c : Composition n` by `r` (`0 < r`), producing
`r * c = (r * c₁, …, r * cₜ) : Composition (r * n)`. -/
@[expose] def scaleComposition (r : ℕ) (hr : 0 < r) {n : ℕ} (c : Composition n) :
    Composition (r * n) where
  blocks := c.blocks.map (r * ·)
  blocks_pos := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Nat.mul_pos hr (c.blocks_pos hy)
  blocks_sum := by
    rw [List.sum_map_mul_left]
    simp [c.blocks_sum]

/-- Definitional equation for `scaleComposition`. -/
theorem scaleComposition_def (r : ℕ) (hr : 0 < r) {n : ℕ} (c : Composition n) :
    (scaleComposition r hr c).blocks = c.blocks.map (r * ·) := rfl

@[simp, grind =]
theorem blocks_scaleComposition (r : ℕ) (hr : 0 < r) {n : ℕ} (c : Composition n) :
    (scaleComposition r hr c).blocks = c.blocks.map (r * ·) := rfl

@[simp, grind =]
theorem length_scaleComposition (r : ℕ) (hr : 0 < r) {n : ℕ} (c : Composition n) :
    (scaleComposition r hr c).length = c.length := by
  simp [Composition.length]

@[simp, grind =]
theorem blocksFun_scaleComposition (r : ℕ) (hr : 0 < r) {n : ℕ} (c : Composition n)
    (i : Fin (scaleComposition r hr c).length) :
    (scaleComposition r hr c).blocksFun i =
      r * c.blocksFun ⟨i.1, (length_scaleComposition r hr c) ▸ i.2⟩ := by
  simp only [Composition.blocksFun, List.get_eq_getElem]
  exact List.getElem_map (f := (r * ·))

theorem blocksFun_scaleComposition_cast (r : ℕ) (hr : 0 < r) {n : ℕ} (c : Composition n)
    (i : Fin c.length) :
    (scaleComposition r hr c).blocksFun ⟨i.1, (length_scaleComposition r hr c).symm ▸ i.2⟩ =
      r * c.blocksFun i := by
  simp

/-! ### 2. Single-Step Sign Ratio and Proposition 3.10 -/

/-- Peeling an `(r * m)`-rim hook preserves the empty $r$-core property. -/
theorem hasEmptyCore_of_isPaddedBoundaryPeelingStep {r K m q : ℕ} (hr : 0 < r)
    {lam lam' : YoungDiagram} (hcore : HasEmptyCore r lam)
    (hstep : IsPaddedBoundaryPeelingStep lam lam' K (r * m) q) :
    HasEmptyCore r lam' := by
  obtain ⟨blam, hblam⟩ := exists_phiQuotient_of_hasEmptyCore hr hcore
  obtain ⟨hrim, hcard⟩ := (isPaddedBoundaryPeelingStep_iff_isRimHook hstep.1).mp ⟨q, hstep⟩
  have hm : 0 < m := Nat.pos_of_mul_pos_left hstep.2.1
  let K₀ := quotientCommonHeight blam
  have hK₀ : ∀ j, (blam j).colLen 0 ≤ K₀ := fun j ↦
    Finset.le_sup (f := fun j : Fin r ↦ (blam j).colLen 0) (Finset.mem_univ j)
  have hK_phi : (phiQuotient blam).colLen 0 ≤ r * K₀ :=
    (betaNumber_phiQuotient_image hr blam hK₀).1
  have hrim_phi : (phiQuotient blam).IsRimHook lam' := hblam.symm ▸ hrim
  obtain ⟨q₀, hstep₀⟩ := (isPaddedBoundaryPeelingStep_iff_isRimHook hK_phi).mpr
    ⟨hrim_phi, hblam.symm ▸ hcard⟩
  obtain ⟨j, nu, _, _, _, hlam'⟩ :=
    exists_isPaddedBoundaryPeelingStep_of_phiQuotient hr blam hK₀ hm hstep₀
  exact hlam' ▸ hasEmptyCore_phiQuotient hr (Function.update blam j nu)

private theorem rowColorSeq_peeling_eq_cyclicShiftLeft {r K m q a b : ℕ}
    {lam lam' : YoungDiagram}
    (hab : a ≤ b) (hb : b < K)
    (ha_beta : lam.betaNumber K a = q + r * m)
    (hbb : lam'.betaNumber K b = q)
    (hlt : ∀ i < a, lam'.betaNumber K i = lam.betaNumber K i)
    (hmid : ∀ i, a ≤ i → i < b → lam'.betaNumber K i = lam.betaNumber K (i + 1))
    (hgt : ∀ i, b < i → i < K → lam'.betaNumber K i = lam.betaNumber K i) :
    rowColorSeq r K lam' = cyclicShiftLeft (rowColorSeq r K lam) a b := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [length_rowColorSeq] at hi₁
  simp only [getElem_rowColorSeq, cyclicShiftLeft_def, List.getElem_ofFn, Fin.getElem_fin]
  have hβi : lam'.rowLen i + (K - 1 - i) = lam'.betaNumber K i :=
    (YoungDiagram.betaNumber_def _ _ _).symm
  rw [hβi]
  rcases lt_or_ge i a with hia | hai
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), hlt i hia, YoungDiagram.betaNumber_def]
  · rcases lt_trichotomy i b with hib | rfl | hbi
    · rw [ite_eq_left ⟨hai, hib⟩, List.getD_eq_getElem?_getD,
        getElem?_pos (rowColorSeq r K lam) (i + 1) (by rw [length_rowColorSeq]; omega),
        Option.getD_some, getElem_rowColorSeq, hmid i hai hib, YoungDiagram.betaNumber_def]
    · rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hab⟩, List.getD_eq_getElem?_getD,
        getElem?_pos (rowColorSeq r K lam) a (by rw [length_rowColorSeq]; omega),
        Option.getD_some, getElem_rowColorSeq, hbb, ← YoungDiagram.betaNumber_def, ha_beta,
        Nat.add_mul_mod_self_left]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hgt i hbi hi₁,
        YoungDiagram.betaNumber_def]

/-- **Single-step sign ratio lemma (`rSignK` form)**: for any padded boundary peeling step of
length `r * m` at position `q`, the uncolored and modular intermediate zero counts satisfy
`(-1) ^ countZerosBetween = rSignK r K lam * rSignK r K lam' * (-1) ^ countZerosCongruentMod`. -/
theorem neg_one_pow_countZerosBetween_eq_rSignK_mul {r K m q : ℕ}
    {lam lam' : YoungDiagram}
    (hstep : IsPaddedBoundaryPeelingStep lam lam' K (r * m) q) :
    (-1 : ℤ) ^ countZerosBetween (paddedBoundarySeq lam K) q (q + r * m) =
      rSignK r K lam * rSignK r K lam' *
        (-1 : ℤ) ^ countZerosCongruentMod r (paddedBoundarySeq lam K) q (q + r * m) := by
  obtain ⟨_, _, _, a, b, hab, hb, _, ha_beta, hbb, hqb, hlt, hmid, hgt⟩ :=
    exists_rows_of_isPaddedBoundaryPeelingStep hstep
  let s := paddedBoundarySeq lam K
  let S_all := (Finset.Ioo q (q + r * m)).filter fun p ↦ s.getD p true = false
  let S_cong := S_all.filter fun p ↦ p % r = q % r
  let S_ncong := S_all.filter fun p ↦ ¬ (p % r = q % r)
  have hsplit : countZerosBetween s q (q + r * m) =
      countZerosCongruentMod r s q (q + r * m) + S_ncong.card := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := S_all) (p := fun p ↦ p % r = q % r)
    have hcong_eq : S_cong.card = countZerosCongruentMod r s q (q + r * m) := by
      dsimp only [S_cong, S_all]
      rw [countZerosCongruentMod_def, Finset.filter_filter]
      congr 1; ext p; simp only [Finset.mem_filter]; tauto
    have hall_eq : S_all.card = countZerosBetween s q (q + r * m) := rfl
    change S_cong.card + S_ncong.card = S_all.card at hcard
    omega
  let T_rows := (Finset.Ioc a b).filter fun i ↦
    (rowColorSeq r K lam).getD i 0 ≠ (rowColorSeq r K lam).getD a 0
  have hbij_card : S_ncong.card = T_rows.card := by
    symm
    refine Finset.card_bij (fun i _ ↦ lam.betaNumber K i) (fun i hi ↦ ?_)
      (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun p hp ↦ ?_)
    · simp only [T_rows, Finset.mem_filter, Finset.mem_Ioc] at hi
      obtain ⟨⟨hai, hib⟩, hcol_ne⟩ := hi
      have hik : i < K := by omega
      have hlen_s : lam.betaNumber K i < s.length := by
        rw [length_paddedBoundarySeq hstep.1, YoungDiagram.betaNumber_def]
        have := lam.rowLen_anti 0 i (Nat.zero_le i); omega
      have hget_f : s.getD (lam.betaNumber K i) true = false := by
        rw [List.getD_eq_getElem _ _ hlen_s]
        exact getElem_paddedBoundarySeq_betaNumber hstep.1 hik
      have hlt_qm : lam.betaNumber K i < q + r * m := by
        rw [← ha_beta]
        exact lam.betaNumber_lt_betaNumber hai hik
      have hgt_q : q < lam.betaNumber K i := by
        rcases eq_or_lt_of_le hib with rfl | hlt_b
        · exact hqb
        · exact lt_trans hqb (lam.betaNumber_lt_betaNumber hlt_b hb)
      have hget_i : (rowColorSeq r K lam).getD i 0 = lam.betaNumber K i % r := by
        rw [List.getD_eq_getElem _ _ (by rw [length_rowColorSeq]; exact hik),
          getElem_rowColorSeq, YoungDiagram.betaNumber_def]
      have hget_a : (rowColorSeq r K lam).getD a 0 = q % r := by
        rw [List.getD_eq_getElem _ _ (by rw [length_rowColorSeq]; omega),
          getElem_rowColorSeq, ← YoungDiagram.betaNumber_def, ha_beta, Nat.add_mul_mod_self_left]
      rw [hget_i, hget_a] at hcol_ne
      simp only [S_ncong, S_all, Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨⟨hgt_q, hlt_qm⟩, hget_f⟩, hcol_ne⟩
    · simp only [T_rows, Finset.mem_filter, Finset.mem_Ioc] at hi₁ hi₂
      exact lam.injOn_betaNumber K (hi₁.1.2.trans_lt hb) (hi₂.1.2.trans_lt hb) h
    · simp only [S_ncong, S_all, Finset.mem_filter, Finset.mem_Ioo] at hp
      obtain ⟨⟨⟨hp_gt, hp_lt⟩, hget_f⟩, hmod_ne⟩ := hp
      have hps : p < s.length := by
        by_contra hge
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget_f
        cases hget_f
      rw [List.getD_eq_getElem _ _ hps] at hget_f
      have hmem_fi : p ∈ falseIndices (paddedBoundarySeq lam K) :=
        mem_falseIndices_iff.mpr ⟨hps, hget_f⟩
      rw [falseIndices_paddedBoundarySeq hstep.1, List.mem_map] at hmem_fi
      obtain ⟨k, hk_rng, rfl⟩ := hmem_fi
      have hkk : k < K := List.mem_range.mp hk_rng
      set i := K - 1 - k
      have hik : i < K := by omega
      have hai : a < i := by
        by_contra hle
        rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with rfl | hlt_a
        · omega
        · have := lam.betaNumber_lt_betaNumber hlt_a (hab.trans_lt hb); omega
      have hib : i ≤ b := by
        by_contra hgt_b
        have hbi : b < i := Nat.not_le.mp hgt_b
        have heq_b := hgt i hbi hik
        have hanti := lam'.betaNumber_lt_betaNumber hbi hik
        omega
      have hget_i : (rowColorSeq r K lam).getD i 0 = lam.betaNumber K i % r := by
        rw [List.getD_eq_getElem _ _ (by rw [length_rowColorSeq]; exact hik),
          getElem_rowColorSeq, YoungDiagram.betaNumber_def]
      have hget_a : (rowColorSeq r K lam).getD a 0 = q % r := by
        rw [List.getD_eq_getElem _ _ (by rw [length_rowColorSeq]; omega),
          getElem_rowColorSeq, ← YoungDiagram.betaNumber_def, ha_beta, Nat.add_mul_mod_self_left]
      refine ⟨i, ?_, rfl⟩
      simp only [T_rows, Finset.mem_filter, Finset.mem_Ioc, hget_i, hget_a]
      exact ⟨⟨hai, hib⟩, hmod_ne⟩
  have hshift := rowColorSeq_peeling_eq_cyclicShiftLeft hab hb ha_beta hbb hlt hmid hgt
  have hpar := even_listInvCount_add_cyclicShiftLeft_iff (l := rowColorSeq r K lam) hab
    (by rw [length_rowColorSeq]; exact hb)
  rw [← hshift] at hpar
  change Even (rInvNum r K lam + rInvNum r K lam') ↔ Even T_rows.card at hpar
  have hsign_prod : rSignK r K lam * rSignK r K lam' = (-1 : ℤ) ^ T_rows.card := by
    rw [rSignK_def, rSignK_def]
    split_ifs with h1 h2 h2
    · obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
      have hev : Even T_rows.card := hpar.mp ⟨x + y - rInvNum r K ⊥, by omega⟩
      rw [hev.neg_one_pow]; ring
    · have hodd : Odd T_rows.card := Nat.not_even_iff_odd.mp fun hev ↦ by
        obtain ⟨x, hx⟩ := h1; obtain ⟨z, hz⟩ := hpar.mpr hev
        exact h2 ⟨z + rInvNum r K ⊥ - x, by omega⟩
      rw [hodd.neg_one_pow]; ring
    · have hodd : Odd T_rows.card := Nat.not_even_iff_odd.mp fun hev ↦ by
        obtain ⟨y, hy⟩ := h2; obtain ⟨z, hz⟩ := hpar.mpr hev
        exact h1 ⟨z + rInvNum r K ⊥ - y, by omega⟩
      rw [hodd.neg_one_pow]; ring
    · obtain ⟨x, hx⟩ := Nat.not_even_iff_odd.mp h1
      obtain ⟨y, hy⟩ := Nat.not_even_iff_odd.mp h2
      have hev : Even T_rows.card := hpar.mp ⟨x + y + 1 - rInvNum r K ⊥, by omega⟩
      rw [hev.neg_one_pow]; ring
  rw [hsplit, hbij_card, pow_add, mul_comm, hsign_prod]

/-- **Single-step sign ratio lemma (`rSign` form)**: for any padded boundary peeling step
`IsPaddedBoundaryPeelingStep lam lam' K (r * m) q` with `0 < r` and `HasEmptyCore r lam`,
`(-1) ^ countZerosBetween = rSign r lam * rSign r lam' * (-1) ^ countZerosCongruentMod`. -/
theorem neg_one_pow_countZerosBetween_eq_rSign_mul {r K m q : ℕ} (hr : 0 < r)
    {lam lam' : YoungDiagram} (hcore : HasEmptyCore r lam)
    (hstep : IsPaddedBoundaryPeelingStep lam lam' K (r * m) q) :
    (-1 : ℤ) ^ countZerosBetween (paddedBoundarySeq lam K) q (q + r * m) =
      rSign r lam * rSign r lam' *
        (-1 : ℤ) ^ countZerosCongruentMod r (paddedBoundarySeq lam K) q (q + r * m) := by
  have hcore' : HasEmptyCore r lam' := hasEmptyCore_of_isPaddedBoundaryPeelingStep hr hcore hstep
  have hcol' : lam'.colLen 0 ≤ K := (exists_rows_of_isPaddedBoundaryPeelingStep hstep).1
  rw [← rSignK_eq_rSign hcore hstep.1, ← rSignK_eq_rSign hcore' hcol']
  exact neg_one_pow_countZerosBetween_eq_rSignK_mul hstep

/-- Every $r$-sign value `rSign r lam` lies in `{1, -1}`. -/
theorem rSign_mem_pair (r : ℕ) (lam : YoungDiagram) : rSign r lam ∈ ({1, -1} : Set ℤ) := by
  rw [rSign_def, rSignK_def]
  split_ifs <;> simp

private theorem rSign_mul_self (r : ℕ) (lam : YoungDiagram) :
    rSign r lam * rSign r lam = 1 := by
  rcases rSign_mem_pair r lam with h | h
  · rw [h]; decide
  · simp only [Set.mem_singleton_iff] at h; rw [h]; decide

/-- **Proposition 3.10**: for any `0 < r`, `blam : MultiPartition r`,
`∀ j, (blam j).colLen 0 ≤ K`, `μ : Fin t → ℕ`, and boundary peeling
`P : BoundaryPeeling r t (r * K) (phiQuotient blam) μ`, the uncolored $1$-peeling sign and the
modular $r$-peeling sign are related by
`onePeelingSign P = rSign r (phiQuotient blam) * rPeelingSign P`. -/
theorem onePeelingSign_eq_rSign_mul_rPeelingSign {r t K : ℕ} (hr : 0 < r)
    {blam : MultiPartition r} (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K)
    {μ : Fin t → ℕ} (P : BoundaryPeeling r t (r * K) (phiQuotient blam) μ) :
    onePeelingSign P = rSign r (phiQuotient blam) * rPeelingSign P := by
  induction t generalizing blam with
  | zero =>
    have hbot : phiQuotient blam = ⊥ := P.chain_last.symm.trans P.chain_zero
    simp [onePeelingSign_def, rPeelingSign_def, hbot]
  | succ t ih =>
    rw [onePeelingSign_def, rPeelingSign_def, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hstep := P.isStep (Fin.last t)
    rw [Fin.succ_last, P.chain_last] at hstep
    have hm : 0 < μ (Fin.last t) := Nat.pos_of_mul_pos_left hstep.2.1
    have hex := exists_isPaddedBoundaryPeelingStep_of_phiQuotient hr blam hK hm hstep
    set j := hex.choose
    set nu := hex.choose_spec.choose
    obtain ⟨_, hstep₀, hmu_eq⟩ := hex.choose_spec.choose_spec.choose_spec
    have hK' : ∀ j', (Function.update blam j nu j').colLen 0 ≤ K := by
      intro j'
      rcases eq_or_ne j' j with rfl | hne
      · simp only [Function.update_self]
        exact (exists_rows_of_isPaddedBoundaryPeelingStep hstep₀).1
      · rw [Function.update_of_ne hne]; exact hK j'
    let P' : BoundaryPeeling r t (r * K) (phiQuotient (Function.update blam j nu))
        (fun i ↦ μ i.castSucc) :=
      { chain := fun k ↦ P.chain k.castSucc
        chain_zero := P.chain_zero
        chain_last := hmu_eq
        pos := fun i ↦ P.pos i.castSucc
        isStep := fun i ↦ P.isStep i.castSucc }
    have hih : (∏ i : Fin t, P.oneStepSign i.castSucc) =
        rSign r (phiQuotient (Function.update blam j nu)) * (∏ i : Fin t, P.stepSign i.castSucc) :=
      ih hK' P'
    have hlast : P.oneStepSign (Fin.last t) =
        rSign r (phiQuotient blam) * rSign r (phiQuotient (Function.update blam j nu)) *
          P.stepSign (Fin.last t) := by
      rw [BoundaryPeeling.oneStepSign_def, BoundaryPeeling.stepSign_def, Fin.succ_last,
        P.chain_last]
      rw [hmu_eq] at hstep
      exact neg_one_pow_countZerosBetween_eq_rSign_mul hr (hasEmptyCore_phiQuotient hr blam) hstep
    rw [hih, hlast]
    calc
      (rSign r (phiQuotient (Function.update blam j nu)) * (∏ i : Fin t, P.stepSign i.castSucc)) *
          (rSign r (phiQuotient blam) * rSign r (phiQuotient (Function.update blam j nu)) *
            P.stepSign (Fin.last t))
        = rSign r (phiQuotient blam) *
            (rSign r (phiQuotient (Function.update blam j nu)) *
              rSign r (phiQuotient (Function.update blam j nu))) *
            ((∏ i : Fin t, P.stepSign i.castSucc) * P.stepSign (Fin.last t)) := by ring
      _ = rSign r (phiQuotient blam) *
            ((∏ i : Fin t, P.stepSign i.castSucc) * P.stepSign (Fin.last t)) := by
          rw [rSign_mul_self, mul_one]

/-! ### 3. Theorem 3.1, Theorem 4.1,
Theorem 4.2, and Theorem 1.1 -/

private theorem phiQuotient_finOne (lam : YoungDiagram) :
    phiQuotient (fun _ : Fin 1 ↦ lam) = lam := by
  let blam1 : MultiPartition 1 := fun _ ↦ lam
  let K := lam.colLen 0
  obtain ⟨hcol, himg⟩ := betaNumber_phiQuotient_image Nat.one_pos blam1 (fun _ ↦ le_refl K)
  have hcol' : (phiQuotient blam1).colLen 0 ≤ K := by simpa [K] using hcol
  have himg' :
      ((Finset.univ : Finset (Fin K)).image fun i : Fin K ↦ (phiQuotient blam1).betaNumber K i.1) =
        (Finset.univ : Finset (Fin K)).image fun i : Fin K ↦ lam.betaNumber K i.1 := by
    ext x
    have hx := Finset.ext_iff.mp himg x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Fin.exists_fin_one,
      Fin.val_zero, add_zero, one_mul, blam1] at hx ⊢
    constructor
    · rintro ⟨a, ha⟩; exact hx.mp ⟨⟨a.1, by omega⟩, ha⟩
    · rintro ⟨a, ha⟩; obtain ⟨b, hb⟩ := hx.mpr ⟨a, ha⟩; exact ⟨⟨b.1, by omega⟩, hb⟩
  have hbeta_eq : ∀ i < K, (phiQuotient blam1).betaNumber K i = lam.betaNumber K i := by
    intro i hik
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hmem1 : (phiQuotient blam1).betaNumber K i ∈
          (Finset.univ : Finset (Fin K)).image fun j : Fin K ↦ lam.betaNumber K j.1 := by
        rw [← himg']; exact Finset.mem_image.mpr ⟨⟨i, hik⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨j1, _, hj1⟩ := Finset.mem_image.mp hmem1
      have hmem2 : lam.betaNumber K i ∈
          (Finset.univ : Finset (Fin K)).image
            fun j : Fin K ↦ (phiQuotient blam1).betaNumber K j.1 := by
        rw [himg']; exact Finset.mem_image.mpr ⟨⟨i, hik⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨j2, _, hj2⟩ := Finset.mem_image.mp hmem2
      have hij1 : i ≤ j1.1 := by
        by_contra hlt
        have hlt' : j1.1 < i := Nat.not_le.mp hlt
        have h1 := lam.betaNumber_lt_betaNumber hlt' hik
        have h2 := (phiQuotient blam1).betaNumber_lt_betaNumber hlt' hik
        rw [ih j1.1 hlt' j1.2, hj1] at h2
        omega
      have hij2 : i ≤ j2.1 := by
        by_contra hlt
        have hlt' : j2.1 < i := Nat.not_le.mp hlt
        have h1 := (phiQuotient blam1).betaNumber_lt_betaNumber hlt' hik
        have h2 := lam.betaNumber_lt_betaNumber hlt' hik
        rw [← ih j2.1 hlt' j2.2, hj2] at h2
        omega
      rcases eq_or_lt_of_le hij1 with rfl | hgt1
      · exact hj1.symm
      · rcases eq_or_lt_of_le hij2 with rfl | hgt2
        · exact hj2
        · have h1 := lam.betaNumber_lt_betaNumber hgt1 j1.2
          have h2 := (phiQuotient blam1).betaNumber_lt_betaNumber hgt2 j2.2
          omega
  exact YoungDiagram.eq_of_betaNumber_eq hcol' le_rfl hbeta_eq

private theorem parts_cast_partition {a b : ℕ} (h : a = b) (p : a.Partition) :
    (Equiv.cast (congrArg Nat.Partition h) p).parts = p.parts := by
  subst h; rfl

private theorem spechtCharValue_cast_left {a b : ℕ} (h : a = b) (p : a.Partition)
    (q : b.Partition) :
    TauCeti.spechtCharValue (Equiv.cast (congrArg Nat.Partition h) p) q =
      TauCeti.spechtCharValue p (Equiv.cast (congrArg Nat.Partition h.symm) q) := by
  subst h; rfl

private theorem sum_rPeelingSign_eq_spechtCharValue {r n K : ℕ} (hr : 0 < r)
    (blam : MultiPartition r) (hblam : MultiPartition.size blam = n)
    (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K) (c : Composition n) :
    (∑ P : BoundaryPeeling r c.length (r * K) (phiQuotient blam) c.blocksFun,
        (rPeelingSign P : ℂ)) =
      (rSign r (phiQuotient blam) : ℂ) *
        (TauCeti.spechtCharValue
          (Equiv.cast (congrArg Nat.Partition ((card_phiQuotient blam).trans (by rw [hblam])))
            (TauCeti.shapePartition (phiQuotient blam)))
          (Nat.Partition.ofComposition (r * n) (scaleComposition r hr c)) : ℂ) := by
  have hsign_flip : ∀ P : BoundaryPeeling r c.length (r * K) (phiQuotient blam) c.blocksFun,
      rPeelingSign P = rSign r (phiQuotient blam) * onePeelingSign P := by
    intro P
    rw [onePeelingSign_eq_rSign_mul_rPeelingSign hr hK P, ← mul_assoc, rSign_mul_self, one_mul]
  have hsum_one :
      (∑ P : BoundaryPeeling r c.length (r * K) (phiQuotient blam) c.blocksFun,
        (rPeelingSign P : ℂ)) =
      (rSign r (phiQuotient blam) : ℂ) *
        ((∑ P : BoundaryPeeling r c.length (r * K) (phiQuotient blam) c.blocksFun,
          onePeelingSign P : ℤ) : ℂ) := by
    simp_rw [hsign_flip]
    push_cast
    rw [Finset.mul_sum]
  rw [hsum_one]
  congr 2
  set lam := phiQuotient blam
  have hcard : lam.card = r * n := (card_phiQuotient blam).trans (by rw [hblam])
  set rc := scaleComposition r hr c
  have hlen_rc : rc.length = c.length := length_scaleComposition r hr c
  have hlen_rc_succ : rc.length + 1 = c.length + 1 := congrArg (· + 1) hlen_rc
  let e1 : BoundaryPeeling r c.length (r * K) lam c.blocksFun ≃
      BoundaryPeeling 1 rc.length (1 * (r * K)) lam rc.blocksFun :=
    { toFun := fun P ↦
        { chain := fun k ↦ P.chain (Fin.cast hlen_rc_succ k)
          chain_zero := P.chain_zero
          chain_last := by
            have hl : Fin.cast hlen_rc_succ (Fin.last rc.length) = Fin.last c.length := by
              ext; exact hlen_rc
            rw [hl]; exact P.chain_last
          pos := fun i ↦ P.pos (Fin.cast hlen_rc i)
          isStep := fun i ↦ by
            have hs := P.isStep (Fin.cast hlen_rc i)
            have h1 : (Fin.cast hlen_rc_succ i.succ : Fin (c.length + 1)) =
                (Fin.cast hlen_rc i).succ := by ext; rfl
            have h2 : (Fin.cast hlen_rc_succ i.castSucc : Fin (c.length + 1)) =
                (Fin.cast hlen_rc i).castSucc := by ext; rfl
            have h3 : 1 * (r * K) = r * K := one_mul _
            have h4 : 1 * rc.blocksFun i = r * c.blocksFun (Fin.cast hlen_rc i) := by
              rw [one_mul]; exact blocksFun_scaleComposition r hr c i
            have htup : (⟨P.chain (Fin.cast hlen_rc_succ i.succ),
                P.chain (Fin.cast hlen_rc_succ i.castSucc), 1 * (r * K),
                1 * rc.blocksFun i, P.pos (Fin.cast hlen_rc i)⟩ :
                YoungDiagram × YoungDiagram × ℕ × ℕ × ℕ) =
              ⟨P.chain (Fin.cast hlen_rc i).succ,
                P.chain (Fin.cast hlen_rc i).castSucc, r * K,
                r * c.blocksFun (Fin.cast hlen_rc i), P.pos (Fin.cast hlen_rc i)⟩ := by
              simp only [h1, h2, h3, h4]
            exact (congrArg (fun x : YoungDiagram × YoungDiagram × ℕ × ℕ × ℕ ↦
              IsPaddedBoundaryPeelingStep x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) htup).mpr hs }
      invFun := fun P ↦
        { chain := fun k ↦ P.chain (Fin.cast hlen_rc_succ.symm k)
          chain_zero := P.chain_zero
          chain_last := by
            have hl : Fin.cast hlen_rc_succ.symm (Fin.last c.length) = Fin.last rc.length := by
              ext; exact hlen_rc.symm
            rw [hl]; exact P.chain_last
          pos := fun i ↦ P.pos (Fin.cast hlen_rc.symm i)
          isStep := fun i ↦ by
            have hs := P.isStep (Fin.cast hlen_rc.symm i)
            have h1 : (Fin.cast hlen_rc_succ.symm i.succ : Fin (rc.length + 1)) =
                (Fin.cast hlen_rc.symm i).succ := by ext; rfl
            have h2 : (Fin.cast hlen_rc_succ.symm i.castSucc : Fin (rc.length + 1)) =
                (Fin.cast hlen_rc.symm i).castSucc := by ext; rfl
            have h3 : 1 * (r * K) = r * K := one_mul _
            have h4 : 1 * rc.blocksFun (Fin.cast hlen_rc.symm i) = r * c.blocksFun i := by
              rw [one_mul]; exact blocksFun_scaleComposition_cast r hr c i
            have htup : (⟨P.chain (Fin.cast hlen_rc_succ.symm i.succ),
                P.chain (Fin.cast hlen_rc_succ.symm i.castSucc), r * K,
                r * c.blocksFun i, P.pos (Fin.cast hlen_rc.symm i)⟩ :
                YoungDiagram × YoungDiagram × ℕ × ℕ × ℕ) =
              ⟨P.chain (Fin.cast hlen_rc.symm i).succ,
                P.chain (Fin.cast hlen_rc.symm i).castSucc, 1 * (r * K),
                1 * rc.blocksFun (Fin.cast hlen_rc.symm i), P.pos (Fin.cast hlen_rc.symm i)⟩ := by
              simp only [h1, h2, h3, h4]
            exact (congrArg (fun x : YoungDiagram × YoungDiagram × ℕ × ℕ × ℕ ↦
              IsPaddedBoundaryPeelingStep x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) htup).mpr hs }
      left_inv := fun P ↦ BoundaryPeeling.ext rfl rfl
      right_inv := fun P ↦ BoundaryPeeling.ext rfl rfl }
  have hsum_e1 :
      (∑ P : BoundaryPeeling r c.length (r * K) lam c.blocksFun, onePeelingSign P) =
      ∑ P : BoundaryPeeling 1 rc.length (1 * (r * K)) lam rc.blocksFun, rPeelingSign P := by
    refine Fintype.sum_equiv e1 _ _ fun P ↦ ?_
    rw [onePeelingSign_def, rPeelingSign_def]
    refine Fintype.prod_equiv (finCongr hlen_rc.symm) _ _ fun i ↦ ?_
    have hsucc : Fin.cast hlen_rc_succ (Fin.cast hlen_rc.symm i).succ = i.succ := Fin.ext rfl
    have hcast : Fin.cast hlen_rc (Fin.cast hlen_rc.symm i) = i := Fin.ext rfl
    have hblk : rc.blocksFun (Fin.cast hlen_rc.symm i) = r * c.blocksFun i :=
      blocksFun_scaleComposition_cast r hr c i
    simp only [e1, Equiv.coe_fn_mk, BoundaryPeeling.oneStepSign_def, BoundaryPeeling.stepSign_def,
      finCongr_apply, one_mul, countZerosCongruentMod_one, hsucc, hcast, hblk]
  rw [hsum_e1]
  let blam1 : MultiPartition 1 := fun _ ↦ lam
  have hphi1 : phiQuotient blam1 = lam := phiQuotient_finOne lam
  have hK1 : ∀ j : Fin 1, (blam1 j).colLen 0 ≤ r * K := fun _ ↦
    (betaNumber_phiQuotient_image hr blam hK).1
  let eCast : BoundaryPeeling 1 rc.length (1 * (r * K)) lam rc.blocksFun ≃
      BoundaryPeeling 1 rc.length (1 * (r * K)) (phiQuotient blam1) rc.blocksFun :=
    { toFun := fun P ↦ P.castShape hphi1.symm
      invFun := fun P ↦ P.castShape hphi1
      left_inv := fun P ↦ BoundaryPeeling.ext
        ((BoundaryPeeling.chain_castShape hphi1 _).trans
          (BoundaryPeeling.chain_castShape hphi1.symm P))
        ((BoundaryPeeling.pos_castShape hphi1 _).trans
          (BoundaryPeeling.pos_castShape hphi1.symm P))
      right_inv := fun P ↦ BoundaryPeeling.ext
        ((BoundaryPeeling.chain_castShape hphi1.symm _).trans
          (BoundaryPeeling.chain_castShape hphi1 P))
        ((BoundaryPeeling.pos_castShape hphi1.symm _).trans
          (BoundaryPeeling.pos_castShape hphi1 P)) }
  let eTab : {T : MultiPartition.RibbonTableau blam1 rc.length // T.stepLen = rc.blocksFun} ≃
      {T : lam.RibbonTableau rc.length // T.stepLen = rc.blocksFun} :=
    { toFun := fun T ↦
        ⟨MultiPartition.ribbonTableauFinOneEquiv lam rc.length T.1,
         funext fun i ↦
           (MultiPartition.stepLen_ribbonTableauFinOneEquiv lam rc.length T.1 i).trans
             (congrFun T.2 i)⟩
      invFun := fun T ↦
        ⟨(MultiPartition.ribbonTableauFinOneEquiv lam rc.length).symm T.1,
         funext fun i ↦
           (MultiPartition.stepLen_ribbonTableauFinOneEquiv_symm lam rc.length T.1 i).trans
             (congrFun T.2 i)⟩
      left_inv := fun T ↦ Subtype.ext
        ((MultiPartition.ribbonTableauFinOneEquiv lam rc.length).symm_apply_apply T.1)
      right_inv := fun T ↦ Subtype.ext
        ((MultiPartition.ribbonTableauFinOneEquiv lam rc.length).apply_symm_apply T.1) }
  have hsum_tab :
      (∑ P : BoundaryPeeling 1 rc.length (1 * (r * K)) lam rc.blocksFun, rPeelingSign P) =
      ∑ T : {T : lam.RibbonTableau rc.length // T.stepLen = rc.blocksFun},
        ∏ i : Fin rc.length, (-1 : ℤ) ^ T.1.stepHeight i := by
    let eTotal :=
      eCast.trans ((boundaryPeelingEquivMultiRibbonTableau Nat.one_pos hK1 rc.blocksFun).trans eTab)
    rw [← Fintype.sum_equiv eTotal _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hs := rPeelingSign_eq_prod_stepHeight Nat.one_pos hK1 rc.blocksFun (eCast P)
    refine hs.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
    dsimp only [eTotal, Equiv.trans_apply, eTab, eCast, Equiv.coe_fn_mk, Subtype.coe_mk]
    rw [MultiPartition.stepHeight_ribbonTableauFinOneEquiv]
  rw [hsum_tab]
  have hparts : Multiset.ofList (List.ofFn rc.blocksFun) =
      (Nat.Partition.ofComposition (r * n) rc).parts := by
    simp [rc.ofFn_blocksFun]
  have hcard_phi : (phiQuotient blam).card = r * n :=
    (card_phiQuotient blam).trans (by rw [hblam])
  have hspecht :=
    YoungDiagram.spechtCharValue_shapePartition_eq_sum_ribbonTableau (phiQuotient blam)
      (Equiv.cast (congrArg Nat.Partition hcard_phi.symm) (Nat.Partition.ofComposition (r * n) rc))
    rc.blocksFun (by
      rw [parts_cast_partition hcard_phi.symm]
      exact hparts)
  rw [spechtCharValue_cast_left hcard_phi]
  exact hspecht.symm

private theorem character_spechtKerberFDRepOfSize_inr_eq_of_partition_eq
    {G : Type*} [Group G] {r n : ℕ} (E : Fin r → FDRep ℂ G)
    (blam : MultiPartition r) (hblam : MultiPartition.size blam = n)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hpart : σ₁.partition = σ₂.partition) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize E n ⟨blam, hblam⟩).character
      (SemidirectProduct.inr σ₁ : TauCeti.WreathProduct G (Fin n)) =
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize E n ⟨blam, hblam⟩).character
      (SemidirectProduct.inr σ₂ : TauCeti.WreathProduct G (Fin n)) := by
  have hconj_perm : IsConj σ₁ σ₂ := by
    have hmk : ConjClasses.mk σ₁ = ConjClasses.mk σ₂ :=
      (TauCeti.partitionEquivConjClasses n).symm.injective
        (Nat.Partition.ext (by
          rw [TauCeti.parts_partitionEquivConjClasses_symm_mk,
            TauCeti.parts_partitionEquivConjClasses_symm_mk, hpart]))
    exact ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  obtain ⟨τ, hτ⟩ := hconj_perm
  let inrHom : Equiv.Perm (Fin n) →* TauCeti.WreathProduct G (Fin n) := SemidirectProduct.inr
  have hconj_eq : inrHom (↑τ) * inrHom σ₁ * (inrHom (↑τ))⁻¹ = inrHom σ₂ := by
    rw [← map_mul, hτ.eq, map_mul, mul_inv_cancel_right]
  rw [← hconj_eq]
  exact (FDRep.char_conj
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize E n ⟨blam, hblam⟩)
    (inrHom σ₁) (inrHom (↑τ))).symm

/-- **Theorem 3.1 (`\label{thm:main_r}`, canonical `compositionPerm` form)**: for every `0 < r`,
every `r`-multipartition `blam` of size `n`, and every composition `c` of `n`,
`(spechtKerberFDRepOfSize (cyclicSimpleFamily r) n ⟨blam, hblam⟩).character` evaluated at
`SemidirectProduct.inr (compositionPerm c)` equals `(rSign r (phiQuotient blam) : ℂ)` times the
symmetric-group Specht character value at `shapePartition (phiQuotient blam)` and
`scaleComposition r hr c`. -/
theorem character_spechtKerberFDRepOfSize_cyclic_inr_compositionPerm {r n : ℕ} (hr : 0 < r)
    (blam : MultiPartition r) (hblam : MultiPartition.size blam = n) (c : Composition n) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize
      (TauCeti.WreathProduct.cyclicSimpleFamily r) n ⟨blam, hblam⟩).character
      (SemidirectProduct.inr (RepresentationTheory.WreathProduct.compositionPerm c)) =
      (rSign r (phiQuotient blam) : ℂ) *
        (TauCeti.spechtCharValue
          (Equiv.cast (congrArg Nat.Partition ((card_phiQuotient blam).trans (by rw [hblam])))
            (TauCeti.shapePartition (phiQuotient blam)))
          (Nat.Partition.ofComposition (r * n) (scaleComposition r hr c)) : ℂ) := by
  let K := quotientCommonHeight blam
  have hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K := fun j ↦
    Finset.le_sup (f := fun j : Fin r ↦ (blam j).colLen 0) (Finset.mem_univ j)
  rw [character_spechtKerberFDRepOfSize_cyclic_inr_compositionPerm_eq_sum_boundaryPeeling
    hr blam hblam hK c, sum_rPeelingSign_eq_spechtCharValue hr blam hblam hK c]

/-- **Theorem 3.1 (`\label{thm:main_r}`, general cycle-type `σ` form)**: for every `0 < r`,
every `r`-multipartition `blam` of size `n`, every composition `c` of `n`, and every permutation
`σ : Equiv.Perm (Fin n)` of cycle type `Nat.Partition.ofComposition n c`,
`(spechtKerberFDRepOfSize (cyclicSimpleFamily r) n ⟨blam, hblam⟩).character` evaluated at
`SemidirectProduct.inr σ` equals `(rSign r (phiQuotient blam) : ℂ)` times the symmetric-group
Specht character value at `shapePartition (phiQuotient blam)` and `scaleComposition r hr c`. -/
theorem character_spechtKerberFDRepOfSize_cyclic_eq_rSign_mul_spechtCharValue {r n : ℕ}
    (hr : 0 < r) (blam : MultiPartition r) (hblam : MultiPartition.size blam = n)
    (c : Composition n) (σ : Equiv.Perm (Fin n))
    (hσ : σ.partition =
      Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n).symm)
        (Nat.Partition.ofComposition n c)) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize
      (TauCeti.WreathProduct.cyclicSimpleFamily r) n ⟨blam, hblam⟩).character
      (SemidirectProduct.inr σ) =
      (rSign r (phiQuotient blam) : ℂ) *
        (TauCeti.spechtCharValue
          (Equiv.cast (congrArg Nat.Partition ((card_phiQuotient blam).trans (by rw [hblam])))
            (TauCeti.shapePartition (phiQuotient blam)))
          (Nat.Partition.ofComposition (r * n) (scaleComposition r hr c)) : ℂ) := by
  have : NeZero r := ⟨hr.ne'⟩
  have hpart_c : (RepresentationTheory.WreathProduct.compositionPerm c).partition =
      Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n).symm)
        (Nat.Partition.ofComposition n c) := by
    refine Nat.Partition.ext ?_
    rw [parts_cast_partition (Fintype.card_fin n).symm,
      RepresentationTheory.WreathProduct.parts_partition_compositionPerm]
    rfl
  rw [character_spechtKerberFDRepOfSize_inr_eq_of_partition_eq
    (TauCeti.WreathProduct.cyclicSimpleFamily r) blam hblam (hσ.trans hpart_c.symm)]
  exact character_spechtKerberFDRepOfSize_cyclic_inr_compositionPerm hr blam hblam c

/-- **Theorem 4.1 (`\label{thm:MN_G}`, Stembridge [Theorem 4.3])**: general Murnaghan–Nakayama
character formula for the finite permutation wreath product `TauCeti.WreathProduct G (Fin n)`
over an arbitrary finite group `G`. -/
theorem stembridge_murnaghan_nakayama_wreath {G : Type*} [Group G] [Finite G] {r n t : ℕ}
    (E : Fin r → FDRep ℂ G) (blam : MultiPartition r) (hblam : MultiPartition.size blam = n)
    (π : TauCeti.WreathProduct G (Fin n)) {π_c : Fin t → Finset (Fin n)}
    (hc : RepresentationTheory.WreathProduct.IsCycleOrdering π π_c) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize E n ⟨blam, hblam⟩).character π =
      ∑ T : {T : MultiPartition.RibbonTableau blam t // T.stepLen = fun i ↦ (π_c i).card},
        (∏ i : Fin t, (-1 : ℂ) ^ T.1.stepHeight i) *
          ∏ i : Fin t, RepresentationTheory.WreathProduct.classCharacter (E (T.1.stepIndex i))
            (RepresentationTheory.WreathProduct.orderedCycleClass π hc i) :=
  RepresentationTheory.WreathProduct.character_spechtKerberFDRepOfSize E blam hblam π hc

/-- **Theorem 4.2**: for every `0 < r`, every finite commutative
group `G` (`[CommGroup G] [Finite G]`), every family of linear characters `ψ : Fin r → (G →* ℂˣ)`,
every `r`-multipartition `blam` of size `n`, every composition `c` of `n`, and every permutation
`σ : Equiv.Perm (Fin n)` of cycle type `Nat.Partition.ofComposition n c`,
`(spechtKerberFDRepOfSize (fun j ↦ linearCharFDRep (ψ j)) n ⟨blam, hblam⟩).character` at
`SemidirectProduct.inr σ` equals `(rSign r (phiQuotient blam) : ℂ)` times the symmetric-group
Specht character value at `shapePartition (phiQuotient blam)` and `scaleComposition r hr c`. -/
theorem character_spechtKerberFDRepOfSize_commGroup_eq_rSign_mul_spechtCharValue
    {G : Type*} [CommGroup G] [Finite G] {r n : ℕ} (hr : 0 < r)
    (ψ : Fin r → (G →* ℂˣ)) (blam : MultiPartition r) (hblam : MultiPartition.size blam = n)
    (c : Composition n) (σ : Equiv.Perm (Fin n))
    (hσ : σ.partition =
      Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n).symm)
        (Nat.Partition.ofComposition n c)) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize
      (fun j ↦ TauCeti.WreathProduct.linearCharFDRep (ψ j)) n ⟨blam, hblam⟩).character
      (SemidirectProduct.inr σ) =
      (rSign r (phiQuotient blam) : ℂ) *
        (TauCeti.spechtCharValue
          (Equiv.cast (congrArg Nat.Partition ((card_phiQuotient blam).trans (by rw [hblam])))
            (TauCeti.shapePartition (phiQuotient blam)))
          (Nat.Partition.ofComposition (r * n) (scaleComposition r hr c)) : ℂ) := by
  have hpart_c : (RepresentationTheory.WreathProduct.compositionPerm c).partition =
      Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n).symm)
        (Nat.Partition.ofComposition n c) := by
    refine Nat.Partition.ext ?_
    rw [parts_cast_partition (Fintype.card_fin n).symm,
      RepresentationTheory.WreathProduct.parts_partition_compositionPerm]
    rfl
  rw [character_spechtKerberFDRepOfSize_inr_eq_of_partition_eq
    (fun j ↦ TauCeti.WreathProduct.linearCharFDRep (ψ j)) blam hblam (hσ.trans hpart_c.symm)]
  let K := quotientCommonHeight blam
  have hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K := fun j ↦
    Finset.le_sup (f := fun j : Fin r ↦ (blam j).colLen 0) (Finset.mem_univ j)
  rw [character_spechtKerberFDRepOfSize_commGroup_inr_eq_sum_boundaryPeeling hr ψ blam hblam hK c
    _ (RepresentationTheory.WreathProduct.isCycleOrdering_compositionCycles c _ rfl)
    (RepresentationTheory.WreathProduct.card_compositionCycles c),
    sum_rPeelingSign_eq_spechtCharValue hr blam hblam hK c]

/-- **Theorem 1.1 (`\label{thm:main}`, Lübeck–Prasad [Theorem 6.1])**: for every `n : ℕ`, there
exists a sign function `ε : YoungDiagram → ℤ` taking values in `{1, -1}` and satisfying
`ε lam = (-1) ^ (oddPartsCount lam / 2)` whenever `HasEmptyCore 2 lam`, such that for every
$2$-multipartition `blam` of size `n` (with `lam := phiQuotient blam` having empty $2$-core and
cardinality `2 * n`) and every composition `c` of `n`,
`(spechtKerberFDRepOfSize (cyclicSimpleFamily 2) n ⟨blam, hblam⟩).character` evaluated at
`SemidirectProduct.inr (compositionPerm c)` equals `(ε lam : ℂ)` times the $S_{2n}$-Specht
character value at `lam` and `2 * c`. -/
theorem lubeck_prasad_hyperoctahedral_character_identity (n : ℕ) :
    ∃ ε : YoungDiagram → ℤ,
      (∀ lam : YoungDiagram, ε lam ∈ ({1, -1} : Set ℤ)) ∧
      (∀ lam : YoungDiagram, HasEmptyCore 2 lam → ε lam = (-1 : ℤ) ^ (oddPartsCount lam / 2)) ∧
      ∀ (blam : MultiPartition 2) (hblam : MultiPartition.size blam = n) (c : Composition n),
        let lam := phiQuotient blam
        HasEmptyCore 2 lam ∧
          lam.card = 2 * n ∧
          (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize
            (TauCeti.WreathProduct.cyclicSimpleFamily 2) n ⟨blam, hblam⟩).character
            (SemidirectProduct.inr (RepresentationTheory.WreathProduct.compositionPerm c)) =
            (ε lam : ℂ) *
              (TauCeti.spechtCharValue
                (Equiv.cast (congrArg Nat.Partition ((card_phiQuotient blam).trans (by rw [hblam])))
                  (TauCeti.shapePartition lam))
                (Nat.Partition.ofComposition (2 * n)
                  (scaleComposition 2 (by decide) c)) : ℂ) := by
  refine ⟨rSign 2, rSign_mem_pair 2,
    fun _ hcore ↦ rSign_two_eq_neg_one_pow_oddPartsCount_div_two hcore,
    fun blam hblam c ↦ ?_⟩
  refine ⟨hasEmptyCore_phiQuotient (by decide) blam,
    (card_phiQuotient blam).trans (by rw [hblam]), ?_⟩
  exact character_spechtKerberFDRepOfSize_cyclic_inr_compositionPerm (by decide) blam hblam c

/-! ### 4. Intended-Domain Non-Vacuity Witness ($r = 2, n = 2$) -/

/-- **Concrete intended-domain non-vacuity witness**: for $r = 2$, $n = 2$,
$\boldsymbol{\lambda} = ((2), \varnothing)$ of size $2$,
$\lambda = \varphi_2(\boldsymbol{\lambda}) = (3, 1) \vdash 4$, and the $1$-block composition
$c = (2)$ of $2$:
1. $\lambda = (3, 1) \vdash 4$ has empty $2$-core;
2. $\mathrm{sign}_2(\lambda) = -1$;
3. $\chi^{(3, 1)}_{(4)} = -1$;
4. $\psi^{((2), \varnothing)}_{((2), \varnothing)} = 1 = (-1) \cdot (-1)$. -/
theorem example_mainIdentity_r2_n2 :
    let blam : MultiPartition 2 := ![YoungDiagram.horizontal 2, ⊥]
    have hblam : MultiPartition.size blam = 2 := by
      simp [blam, MultiPartition.size_def, Fin.sum_univ_two]
    let lam := phiQuotient blam
    let target := YoungDiagram.ofRowLensFin ![3, 1] (by decide)
    let c : Composition 2 := ⟨[2], by simp, by simp⟩
    lam = target ∧
      target.card = 4 ∧
      HasEmptyCore 2 lam ∧
      rSign 2 lam = -1 ∧
      TauCeti.spechtCharValue
        (Equiv.cast (congrArg Nat.Partition ((card_phiQuotient blam).trans (by rw [hblam])))
          (TauCeti.shapePartition lam))
        (Nat.Partition.ofComposition (2 * 2) (scaleComposition 2 (by decide) c)) = -1 ∧
      (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize
        (TauCeti.WreathProduct.cyclicSimpleFamily 2) 2 ⟨blam, hblam⟩).character
        (SemidirectProduct.inr (RepresentationTheory.WreathProduct.compositionPerm c)) = 1 := by
  intro blam hblam lam target c
  have hrow_t : ∀ i : ℕ, target.rowLen i =
      if hi : i < 2 then (![3, 1] : Fin 2 → ℕ) ⟨i, hi⟩ else 0 := by
    intro i; by_cases hi : i < 2
    · rw [dite_eq_left hi]; exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
    · rw [dite_eq_right hi]; exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
  have hcol_t : target.colLen 0 = 2 := by
    refine le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le _ _) ?_
    exact YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow_t]; decide))
  have hK : ∀ j : Fin 2, (blam j).colLen 0 ≤ 1 := by
    intro j; fin_cases j <;> simp [blam]
  have hlam_eq : lam = target := by
    obtain ⟨hcol_lam, himg⟩ := betaNumber_phiQuotient_image (by decide : 0 < 2) blam hK
    have hset : ({lam.betaNumber 2 0, lam.betaNumber 2 1} : Finset ℕ) = {4, 1} := by
      have h1 : ((Finset.univ : Finset (Fin (2 * 1))).image
          (fun idx : Fin (2 * 1) ↦ lam.betaNumber (2 * 1) idx.1)) =
          {lam.betaNumber 2 0, lam.betaNumber 2 1} := by
        ext x; simp [Fin.exists_fin_two]; tauto
      have h2 : ((Finset.univ : Finset (Fin 2 × Fin 1)).image
          (fun p : Fin 2 × Fin 1 ↦ 2 * (blam p.1).betaNumber 1 p.2.1 + p.1.1)) = {4, 1} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.exists, Fin.exists_fin_two, Fin.exists_fin_one]
        simp [blam, YoungDiagram.betaNumber_def]
        omega
      rw [← h1, ← h2]
      exact himg
    have hlt_lam : lam.betaNumber 2 1 < lam.betaNumber 2 0 :=
      lam.betaNumber_lt_betaNumber (by decide : 0 < 1) (by decide : 1 < 2)
    have hb0_mem : lam.betaNumber 2 0 ∈ ({4, 1} : Finset ℕ) := by rw [← hset]; simp
    have hb1_mem : lam.betaNumber 2 1 ∈ ({4, 1} : Finset ℕ) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb0_mem hb1_mem
    have hb0 : lam.betaNumber 2 0 = 4 := by omega
    have hb1 : lam.betaNumber 2 1 = 1 := by omega
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rcases i with _ | _ | i
    · rw [YoungDiagram.betaNumber_def] at hb0; rw [hrow_t]; simp; omega
    · rw [YoungDiagram.betaNumber_def] at hb1; rw [hrow_t]; simp; omega
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol_lam.trans (by omega)), hrow_t,
        dite_eq_right (by omega)]
  have hcard_t : target.card = 4 := by
    simp [target, Fin.sum_univ_two]
  have hcore : HasEmptyCore 2 lam := hasEmptyCore_phiQuotient (by decide) blam
  have hsign : rSign 2 lam = -1 := by
    rw [hlam_eq, rSign_def, hcol_t, rSignK_def, rInvNum_def, rInvNum_def]
    have hs1 : rowColorSeq 2 2 target = [0, 1] := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      rw [length_rowColorSeq] at hi₁
      rcases i with _ | _ | i <;> simp [hrow_t] at hi₁ ⊢
    have hs0 : rowColorSeq 2 2 ⊥ = [1, 0] := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      rw [length_rowColorSeq] at hi₁
      rcases i with _ | _ | i <;> simp at hi₁ ⊢
    rw [hs1, hs0]; decide
  have hpad_t : paddedBoundarySeq target 2 = [true, false, true, true, false] := by
    have hcnt : ([true, false, true, true, false] : List Bool).count false = 2 := by decide
    have hcol_of : (ofBoundarySeq [true, false, true, true, false]).colLen 0 ≤ 2 := by
      have h := colLen_zero_ofBoundarySeq_le [true, false, true, true, false]; omega
    have heq_of : ofBoundarySeq [true, false, true, true, false] = target := by
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      rcases i with _ | _ | i
      · rw [rowLen_ofBoundarySeq_eq (by decide), hrow_t]; decide
      · rw [rowLen_ofBoundarySeq_eq (by decide), hrow_t]; decide
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol_of.trans (by omega)), hrow_t,
          dite_eq_right (by omega)]
    rw [← heq_of, ← hcnt]
    refine eq_of_falseIndices_eq_of_length_eq ?_ (falseIndices_paddedBoundarySeq_ofBoundarySeq _)
    rw [hcnt, length_paddedBoundarySeq hcol_of, rowLen_ofBoundarySeq_eq (by decide)]
    decide
  have hspecht :
      TauCeti.spechtCharValue
        (Equiv.cast (congrArg Nat.Partition ((card_phiQuotient blam).trans (by rw [hblam])))
          (TauCeti.shapePartition lam))
        (Nat.Partition.ofComposition (2 * 2) (scaleComposition 2 (by decide) c)) = -1 := by
    let rc := scaleComposition 2 (by decide) c
    have hparts_rc : Multiset.ofList (List.ofFn rc.blocksFun) =
        (Nat.Partition.ofComposition (2 * 2) rc).parts := by
      simp [rc.ofFn_blocksFun]
    have hcard_eq : (2 * 2 : ℕ) = lam.card := by rw [hlam_eq, hcard_t]
    rw [spechtCharValue_cast_left ((card_phiQuotient blam).trans (by rw [hblam])),
      YoungDiagram.spechtCharValue_shapePartition_eq_sum_ribbonTableau lam _ rc.blocksFun (by
        rw [parts_cast_partition hcard_eq]
        exact hparts_rc)]
    have hpad0 : (paddedBoundarySeq target 2)[0]'(by rw [hpad_t]; decide) = true := by
      have h := congrArg (fun l : List Bool ↦ l.getD 0 false) hpad_t
      rw [List.getD_eq_getElem _ _ (by rw [hpad_t]; decide)] at h
      exact h
    have hpad4 : (paddedBoundarySeq target 2)[0 + 4]'(by rw [hpad_t]; decide) = false := by
      have h := congrArg (fun l : List Bool ↦ l.getD 4 false) hpad_t
      rw [List.getD_eq_getElem _ _ (by rw [hpad_t]; decide)] at h
      exact h
    have hstep_t : IsPaddedBoundaryPeelingStep target ⊥ 2 4 0 := by
      refine ⟨by omega, by decide, by rw [hpad_t]; decide, by rw [hpad_t]; decide,
        hpad0, hpad4, ?_⟩
      have hbot2 : paddedBoundarySeq ⊥ 2 = [false, false] := by
        rw [paddedBoundarySeq_eq_replicate_append_boundarySeq (by simp), boundarySeq_bot]; simp
      rw [hpad_t, ← ofBoundarySeq_paddedBoundarySeq (by simp : (⊥ : YoungDiagram).colLen 0 ≤ 2),
        hbot2]
      exact ofBoundarySeq_eq_of_falseIndices_eq (by decide)
    have hlen1 : rc.length = 1 := rfl
    let i0 : Fin rc.length := ⟨0, by omega⟩
    let chain0 : Fin (rc.length + 1) → YoungDiagram := fun k ↦ if k.1 = 0 then ⊥ else lam
    have hc0 : chain0 i0.castSucc = ⊥ := rfl
    have hc1 : chain0 i0.succ = lam := ite_eq_right (by simp [i0])
    let T₀ : {T : lam.RibbonTableau rc.length // T.stepLen = rc.blocksFun} :=
      ⟨{ chain := chain0
         chain_zero := rfl
         chain_last := ite_eq_right (by simp [hlen1])
         isRimHook_step := fun i ↦ by
           have hi0 : i = i0 := Fin.ext (by omega)
           subst hi0
           change (chain0 i0.succ).IsRimHook (chain0 i0.castSucc)
           rw [hc1, hc0, hlam_eq]
           exact (exists_rows_of_isPaddedBoundaryPeelingStep hstep_t).2.1 },
       funext fun i ↦ by
         have hi0 : i = i0 := Fin.ext (by omega)
         subst hi0
         rw [YoungDiagram.RibbonTableau.stepLen_def]
         change (chain0 i0.succ).card - (chain0 i0.castSucc).card = rc.blocksFun i0
         rw [hc1, hc0, hlam_eq]
         have hcard4 : target.card - (⊥ : YoungDiagram).card = 4 :=
           (exists_rows_of_isPaddedBoundaryPeelingStep hstep_t).2.2.1
         have hblk4 : rc.blocksFun i0 = 4 := rfl
         omega⟩
    have huniq : ∀ T : {T : lam.RibbonTableau rc.length // T.stepLen = rc.blocksFun}, T = T₀ := by
      intro T
      apply Subtype.ext; apply YoungDiagram.RibbonTableau.ext; funext k
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · have hk_eq : k = 0 := Fin.ext hk0
        subst hk_eq
        exact T.1.chain_zero
      · have hk_eq : k = Fin.last rc.length := Fin.ext (by dsimp [Fin.last]; omega)
        subst hk_eq
        exact T.1.chain_last
    rw [Finset.sum_eq_single T₀ (fun T _ hne ↦ absurd (huniq T) hne)
      (fun h ↦ absurd (Finset.mem_univ T₀) h)]
    rw [Finset.prod_eq_single i0
      (fun i _ hne ↦ absurd (Fin.ext (by omega)) hne)
      (fun h ↦ absurd (Finset.mem_univ i0) h)]
    have hht : target.rimHookHeight ⊥ = 1 := by
      have hr := rimHookHeight_eq_count_false_between hstep_t
      rw [hpad_t] at hr; exact hr.trans (by decide)
    have hht_T0 : T₀.1.stepHeight i0 = 1 := by
      rw [YoungDiagram.RibbonTableau.stepHeight_def]
      change (chain0 i0.succ).rimHookHeight (chain0 i0.castSucc) = 1
      rw [hc1, hc0, hlam_eq]; exact hht
    rw [hht_T0]; decide
  have hchar :
      (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize
        (TauCeti.WreathProduct.cyclicSimpleFamily 2) 2 ⟨blam, hblam⟩).character
        (SemidirectProduct.inr (RepresentationTheory.WreathProduct.compositionPerm c)) = 1 := by
    rw [character_spechtKerberFDRepOfSize_cyclic_inr_compositionPerm (by decide) blam hblam c,
      hsign, hspecht]
    norm_num
  exact ⟨hlam_eq, hcard_t, hcore, hsign, hspecht, hchar⟩

end Papers.arxiv_2107_11899

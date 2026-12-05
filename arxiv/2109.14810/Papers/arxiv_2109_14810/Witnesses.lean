module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Ikuta, Akihiro Munemasa, "Extended
   double covers of non-symmetric association schemes of class $2$", arXiv:2109.14810v2,
   https://arxiv.org/abs/2109.14810v2. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2109_14810.Doubling
public import Papers.arxiv_2109_14810.FissionAndSelfDuality

import Mathlib.Tactic.FinCases

/-!
# Concrete Paley Witnesses, Hanaki Schemes, and Doubling Digraph Non-Isomorphism

Concrete non-symmetric class-2 association schemes and realizations of extended double covers in
Section 4 (`\label{main sec}`, lines 422--425 and 494--496) of Ikuta and Munemasa, *Extended
double covers of non-symmetric association schemes of class $2$*, `arXiv:2109.14810v2` (manuscript
dated February 18, 2022).

## Main declarations

* `Papers.«arxiv-2109.14810».paleySevenAdj`, `Papers.«arxiv-2109.14810».paleyElevenAdj`:
  the Paley non-symmetric class-2 association schemes on $\mathbb{Z}/7\mathbb{Z}$ and
  $\mathbb{Z}/11\mathbb{Z}$.
* `Papers.«arxiv-2109.14810».iso_paleySevenAdj_one_two`,
  `Papers.«arxiv-2109.14810».not_iso_doubling_paleySeven`: Section 4 observation
  (`main.tex:494-496`) that for `paleySevenAdj`, the digraphs defined by $A_1$ and $A_2$ are
  isomorphic, whereas their Pasechnik doublings $\tilde{A}_1$ and $\tilde{A}_2$ define
  non-isomorphic digraphs.
* `Papers.«arxiv-2109.14810».exists_edc_hanaki_as08`,
  `Papers.«arxiv-2109.14810».exists_edc_hanaki_as16`,
  `Papers.«arxiv-2109.14810».exists_edc_hanaki_as24`: explicit `[Nontrivial]` realizations of
  Theorem `\ref{thm:0514-1}` on $8$, $16$, and $24$ vertices corresponding to `as08[6]`,
  `as16[11]`, and `as24[14]` (`main.tex:422-425`).

## Source correspondence

* Section 4 Remark (`main.tex:422-425`, Hanaki database `as08[6]`, `as16[11]`, `as24[14]`):
  `exists_edc_hanaki_as08`, `exists_edc_hanaki_as16`, `exists_edc_hanaki_as24`.
* Section 4 (`main.tex:494-496`, non-isomorphic digraphs after doubling):
  `paleySevenAdj`, `iso_paleySevenAdj_one_two`, `not_iso_doubling_paleySeven`.
-/

public section

namespace Papers.arxiv_2109_14810

open scoped Matrix
open AssociationScheme

/-! ### Translation Scheme Helper on `ZMod n` -/

section TranslationSchemeHelper

private lemma isCommAssociationScheme_of_translationClass {n : ℕ} [NeZero n]
    (c : ZMod n → Fin 3)
    (hne : ∀ i : Fin 3, ∃ d : ZMod n, c d = i)
    (hdiag : ∀ d : ZMod n, c d = 0 ↔ d = 0)
    (hconv : ∀ i : Fin 3, ∃ i' : Fin 3, ∀ d : ZMod n, c (-d) = i ↔ c d = i')
    (hint : ∀ i j k : Fin 3, ∃ p : ℕ, ∀ d : ZMod n, c d = k →
      (Finset.univ.filter fun u : ZMod n ↦ c u = i ∧ c (d - u) = j).card = p) :
    IsCommAssociationScheme (0 : Fin 3)
      (fun i : Fin 3 ↦ relAdjMatrix ℂ {p : ZMod n × ZMod n | c (p.2 - p.1) = i}) := by
  let R : Fin 3 → Set (ZMod n × ZMod n) := fun i ↦ {p | c (p.2 - p.1) = i}
  have hrel : IsRelAssociationScheme (0 : Fin 3) R := by
    refine ⟨fun i ↦ let ⟨d, hd⟩ := hne i; ⟨(0, d), by simpa [R] using hd⟩,
      fun x y ↦ ⟨c (y - x), rfl, fun _ hj ↦ hj.symm⟩,
      Set.ext fun ⟨x, y⟩ ↦ ?_,
      fun i ↦ let ⟨i', hi'⟩ := hconv i; ⟨i', Set.ext fun ⟨x, y⟩ ↦ ?_⟩,
      fun i j k ↦ let ⟨p, hp⟩ := hint i j k; ⟨p, fun x y hxy ↦ ?_⟩⟩
    · simp only [R, Set.mem_ofPred_eq, hdiag, sub_eq_zero]
      exact eq_comm
    · change c (x - y) = i ↔ c (y - x) = i'
      rw [show x - y = -(y - x) by ring, hi']
    · have hfin : (Set.toFinite {z : ZMod n | (x, z) ∈ R i ∧ (z, y) ∈ R j}).toFinset =
          Finset.univ.filter fun z : ZMod n ↦ c (z - x) = i ∧ c (y - z) = j := by
        ext z; simp [R]
      rw [hfin, ← hp (y - x) hxy]
      refine Finset.card_bij (fun z _ ↦ z - x) (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ ?_)
        (fun u hu ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        refine ⟨hz.1, ?_⟩
        rw [show y - x - (z - x) = y - z by ring]
        exact hz.2
      · linear_combination h
      · refine ⟨x + u, ?_, by ring⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        refine ⟨by simpa using hu.1, ?_⟩
        rw [show y - (x + u) = y - x - u by ring]
        exact hu.2
  exact isCommAssociationScheme_fin_three (isAssociationScheme_relAdjMatrix_iff.mpr hrel)

end TranslationSchemeHelper

/-! ### Paley Schemes on `ZMod 7` and `ZMod 11` -/

section PaleySchemes

/-- Quadratic-character partition of `ZMod 7` into `{0}`, `{1, 2, 4}`, and `{3, 5, 6}`. -/
@[expose] def paleySevenClass (d : ZMod 7) : Fin 3 :=
  if d = 0 then 0 else if d = 1 ∨ d = 2 ∨ d = 4 then 1 else 2

/-- Adjacency matrices of the Paley non-symmetric class-2 association scheme on `ZMod 7`. -/
@[expose] noncomputable def paleySevenAdj (i : Fin 3) : Matrix (ZMod 7) (ZMod 7) ℂ :=
  relAdjMatrix ℂ {p : ZMod 7 × ZMod 7 | paleySevenClass (p.2 - p.1) = i}

lemma paleySevenAdj_def (i : Fin 3) :
    paleySevenAdj i = relAdjMatrix ℂ {p : ZMod 7 × ZMod 7 | paleySevenClass (p.2 - p.1) = i} :=
  rfl

private lemma paleySevenAdj_one_iff (x y : ZMod 7) :
    paleySevenAdj 1 x y = 1 ↔ paleySevenClass (y - x) = 1 := by
  by_cases h : paleySevenClass (y - x) = 1
  · simp [paleySevenAdj, h]
  · simp [paleySevenAdj, h]

private lemma paleySevenAdj_two_iff (x y : ZMod 7) :
    paleySevenAdj 2 x y = 1 ↔ paleySevenClass (y - x) = 2 := by
  by_cases h : paleySevenClass (y - x) = 2
  · simp [paleySevenAdj, h]
  · simp [paleySevenAdj, h]

private lemma paleySevenAdj_two_add_one_iff (x y : ZMod 7) :
    (paleySevenAdj 2 + 1) x y = 1 ↔ paleySevenClass (y - x) = 2 ∨ x = y := by
  by_cases hxy : x = y
  · subst hxy
    have hnot : (x, x) ∉ {p : ZMod 7 × ZMod 7 | paleySevenClass (p.2 - p.1) = 2} := by
      simp only [Set.mem_ofPred_eq, sub_self]; decide
    have hdiag : paleySevenAdj 2 x x = 0 := by
      rw [paleySevenAdj_def, relAdjMatrix_apply_of_notMem hnot]
    simp [Matrix.add_apply, hdiag]
  · rw [Matrix.add_apply, Matrix.one_apply_ne hxy, add_zero, paleySevenAdj_two_iff]
    simp [hxy]

private lemma paleySevenAdj_one_add_one_iff (x y : ZMod 7) :
    (paleySevenAdj 1 + 1) x y = 1 ↔ paleySevenClass (y - x) = 1 ∨ x = y := by
  by_cases hxy : x = y
  · subst hxy
    have hnot : (x, x) ∉ {p : ZMod 7 × ZMod 7 | paleySevenClass (p.2 - p.1) = 1} := by
      simp only [Set.mem_ofPred_eq, sub_self]; decide
    have hdiag : paleySevenAdj 1 x x = 0 := by
      rw [paleySevenAdj_def, relAdjMatrix_apply_of_notMem hnot]
    simp [Matrix.add_apply, hdiag]
  · rw [Matrix.add_apply, Matrix.one_apply_ne hxy, add_zero, paleySevenAdj_one_iff]
    simp [hxy]

private def paleyCoeff (m : ℕ) (i j k : Fin 3) : ℕ :=
  match i, j, k with
  | 0, j, k => if j = k then 1 else 0
  | i, 0, k => if i = k then 1 else 0
  | 1, 1, 0 => 0
  | 1, 1, 1 => (m - 3) / 4
  | 1, 1, 2 => (m + 1) / 4
  | 1, 2, 0 => (m - 1) / 2
  | 1, 2, 1 => (m - 3) / 4
  | 1, 2, 2 => (m - 3) / 4
  | 2, 1, 0 => (m - 1) / 2
  | 2, 1, 1 => (m - 3) / 4
  | 2, 1, 2 => (m - 3) / 4
  | 2, 2, 0 => 0
  | 2, 2, 1 => (m + 1) / 4
  | 2, 2, 2 => (m - 3) / 4
  | _, _, _ => 0

/-- `paleySevenAdj` is a commutative class-2 association scheme on `7` vertices. -/
theorem isCommAssociationScheme_paleySevenAdj :
    IsCommAssociationScheme (0 : Fin 3) paleySevenAdj := by
  have hint : ∀ i j k : Fin 3, ∀ d : ZMod 7, paleySevenClass d = k →
      (Finset.univ.filter fun u : ZMod 7 ↦
        paleySevenClass u = i ∧ paleySevenClass (d - u) = j).card = paleyCoeff 7 i j k := by
    decide
  exact isCommAssociationScheme_of_translationClass paleySevenClass
    (by decide) (by decide) (by decide) fun i j k ↦ ⟨paleyCoeff 7 i j k, hint i j k⟩

/-- `paleySevenAdj` is non-symmetric. -/
theorem not_isSymmAssociationScheme_paleySevenAdj :
    ¬ IsSymmAssociationScheme (0 : Fin 3) paleySevenAdj := fun hsym ↦ by
  have h01 := (hsym.isSymm 1).apply 0 1
  have h1 : paleySevenAdj 1 0 1 = 1 := (paleySevenAdj_one_iff 0 1).mpr (by decide)
  have h0 : paleySevenAdj 1 1 0 = 0 := by
    rw [paleySevenAdj_def, relAdjMatrix_apply_of_notMem (by decide)]
  exact one_ne_zero (h1.symm.trans (h01.symm.trans h0))

/-- For `paleySevenAdj`, $A_1$ and $A_2$ define isomorphic digraphs (`x ↦ -x`). -/
theorem iso_paleySevenAdj_one_two :
    Nonempty ((matrixDigraph (paleySevenAdj 1)).Iso (matrixDigraph (paleySevenAdj 2))) := by
  have hneg : ∀ d : ZMod 7, paleySevenClass (-d) = 2 ↔ paleySevenClass d = 1 := by decide
  refine ⟨{
    toFun := fun x ↦ -x
    invFun := fun x ↦ -x
    left_inv := neg_neg
    right_inv := neg_neg
    map_rel_iff' := fun {x y} ↦ ?_
  }⟩
  simp only [matrixDigraph_adj, paleySevenAdj_one_iff, paleySevenAdj_two_iff, Equiv.coe_fn_mk]
  rw [show -y - -x = -(y - x) by ring, hneg]

/-- Quadratic-character partition of `ZMod 11` into `{0}`, `{1, 3, 4, 5, 9}`, and its
complement. -/
@[expose] def paleyElevenClass (d : ZMod 11) : Fin 3 :=
  if d = 0 then 0 else if d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 9 then 1 else 2

/-- Adjacency matrices of the Paley non-symmetric class-2 association scheme on `ZMod 11`. -/
@[expose] noncomputable def paleyElevenAdj (i : Fin 3) : Matrix (ZMod 11) (ZMod 11) ℂ :=
  relAdjMatrix ℂ {p : ZMod 11 × ZMod 11 | paleyElevenClass (p.2 - p.1) = i}

lemma paleyElevenAdj_def (i : Fin 3) :
    paleyElevenAdj i =
      relAdjMatrix ℂ {p : ZMod 11 × ZMod 11 | paleyElevenClass (p.2 - p.1) = i} := rfl

/-- `paleyElevenAdj` is a commutative class-2 association scheme on `11` vertices. -/
theorem isCommAssociationScheme_paleyElevenAdj :
    IsCommAssociationScheme (0 : Fin 3) paleyElevenAdj := by
  have hint : ∀ i j k : Fin 3, ∀ d : ZMod 11, paleyElevenClass d = k →
      (Finset.univ.filter fun u : ZMod 11 ↦
        paleyElevenClass u = i ∧ paleyElevenClass (d - u) = j).card = paleyCoeff 11 i j k := by
    decide
  exact isCommAssociationScheme_of_translationClass paleyElevenClass
    (by decide) (by decide) (by decide) fun i j k ↦ ⟨paleyCoeff 11 i j k, hint i j k⟩

/-- `paleyElevenAdj` is non-symmetric. -/
theorem not_isSymmAssociationScheme_paleyElevenAdj :
    ¬ IsSymmAssociationScheme (0 : Fin 3) paleyElevenAdj := fun hsym ↦ by
  have h01 := (hsym.isSymm 1).apply 0 1
  have h1 : paleyElevenAdj 1 0 1 = 1 :=
    relAdjMatrix_apply_of_mem (show ((0 : ZMod 11), (1 : ZMod 11)) ∈ _ from by decide)
  have h0 : paleyElevenAdj 1 1 0 = 0 :=
    relAdjMatrix_apply_of_notMem (show ((1 : ZMod 11), (0 : ZMod 11)) ∉ _ from by decide)
  exact one_ne_zero (h1.symm.trans (h01.symm.trans h0))

end PaleySchemes

/-! ### Non-Isomorphic Digraphs After Pasechnik Doubling (`main.tex:494-496`) -/

section DoublingNonIsoWitness

private def HasOutDiamond {V : Type*} (D : Digraph V) (v : V) : Prop :=
  ∃ a b c d : V, c ≠ d ∧
    D.Adj v a ∧ D.Adj v b ∧ D.Adj v c ∧ D.Adj v d ∧
    D.Adj a b ∧ D.Adj a c ∧ D.Adj a d ∧ D.Adj b c ∧ D.Adj b d

private lemma HasOutDiamond.map {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (φ : D₁.Iso D₂) {v : V} : HasOutDiamond D₁ v ↔ HasOutDiamond D₂ (φ v) := by
  constructor
  · rintro ⟨a, b, c, d, hcd, hva, hvb, hvc, hvd, hab, hac, had, hbc, hbd⟩
    exact ⟨φ a, φ b, φ c, φ d, φ.injective.ne hcd,
      φ.map_rel_iff.mpr hva, φ.map_rel_iff.mpr hvb, φ.map_rel_iff.mpr hvc, φ.map_rel_iff.mpr hvd,
      φ.map_rel_iff.mpr hab, φ.map_rel_iff.mpr hac, φ.map_rel_iff.mpr had, φ.map_rel_iff.mpr hbc,
      φ.map_rel_iff.mpr hbd⟩
  · rintro ⟨a, b, c, d, hcd, hva, hvb, hvc, hvd, hab, hac, had, hbc, hbd⟩
    refine ⟨φ.symm a, φ.symm b, φ.symm c, φ.symm d, φ.symm.injective.ne hcd,
      ?_, ?_, ?_, ?_, φ.symm.map_rel_iff.mpr hab, φ.symm.map_rel_iff.mpr hac,
      φ.symm.map_rel_iff.mpr had, φ.symm.map_rel_iff.mpr hbc, φ.symm.map_rel_iff.mpr hbd⟩
    · simpa using φ.symm.map_rel_iff.mpr hva
    · simpa using φ.symm.map_rel_iff.mpr hvb
    · simpa using φ.symm.map_rel_iff.mpr hvc
    · simpa using φ.symm.map_rel_iff.mpr hvd

private def IsOutDiamondWitnessPair {V : Type*} (D : Digraph V) (v : V) : Prop :=
  ¬ HasOutDiamond D v ∧ ∀ w : V, D.Adj v w → HasOutDiamond D w

private lemma IsOutDiamondWitnessPair.map {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (φ : D₁.Iso D₂) {v : V} (hv : IsOutDiamondWitnessPair D₁ v) :
    IsOutDiamondWitnessPair D₂ (φ v) := by
  refine ⟨fun h ↦ hv.1 ((HasOutDiamond.map φ).mpr h), fun w hw ↦ ?_⟩
  have hw' : D₁.Adj v (φ.symm w) := by simpa using φ.symm.map_rel_iff.mpr hw
  simpa using (HasOutDiamond.map φ).mp (hv.2 (φ.symm w) hw')

private lemma not_hasOutDiamond_d1_top :
    ¬ HasOutDiamond (matrixDigraph (doublingAdj paleySevenAdj 1)) (.inl ()) := by
  let D₁ := matrixDigraph (doublingAdj paleySevenAdj 1)
  have htop : ∀ u : DoublingVertex (ZMod 7), D₁.Adj (.inl ()) u ↔ ∃ x : ZMod 7, u = .inr (.inl x) :=
    fun u ↦ by
      rcases u with ⟨⟩ | (x | x) <;>
        simp [D₁, matrixDigraph_adj, doublingAdj_one, fromBlocks3_def, Matrix.of_apply]
  have hmid : ∀ x y : ZMod 7,
      D₁.Adj (.inr (.inl x)) (.inr (.inl y)) ↔ paleySevenClass (y - x) = 1 := fun x y ↦ by
    simp [D₁, matrixDigraph_adj, doublingAdj_one, fromBlocks3_def, Matrix.of_apply,
      paleySevenAdj_one_iff]
  have hno : ∀ d₁ d₂ d₃ : ZMod 7,
      ¬ (d₂ ≠ d₃ ∧ paleySevenClass d₁ = 1 ∧ paleySevenClass d₂ = 1 ∧ paleySevenClass d₃ = 1 ∧
        paleySevenClass (d₂ - d₁) = 1 ∧ paleySevenClass (d₃ - d₁) = 1) := by
    decide
  rintro ⟨a, b, c, d, hcd, hva, hvb, hvc, hvd, hab, hac, had, hbc, hbd⟩
  obtain ⟨xa, rfl⟩ := (htop a).mp hva
  obtain ⟨xb, rfl⟩ := (htop b).mp hvb
  obtain ⟨xc, rfl⟩ := (htop c).mp hvc
  obtain ⟨xd, rfl⟩ := (htop d).mp hvd
  refine hno (xb - xa) (xc - xa) (xd - xa) ⟨fun h ↦ hcd ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h' : xc = xd := by linear_combination h
    rw [h']
  · exact (hmid xa xb).mp hab
  · exact (hmid xa xc).mp hac
  · exact (hmid xa xd).mp had
  · rw [show xc - xa - (xb - xa) = xc - xb by ring]; exact (hmid xb xc).mp hbc
  · rw [show xd - xa - (xb - xa) = xd - xb by ring]; exact (hmid xb xd).mp hbd

private lemma hasOutDiamond_d1_mid (x : ZMod 7) :
    HasOutDiamond (matrixDigraph (doublingAdj paleySevenAdj 1)) (.inr (.inl x)) := by
  refine ⟨.inr (.inr (x + 3)), .inr (.inl (x + 1)), .inr (.inl (x + 2)), .inr (.inr (x + 6)),
    by simp, ?_⟩
  simp only [matrixDigraph_adj, doublingAdj_one, fromBlocks3_def, Matrix.of_apply,
    paleySevenAdj_one_iff, paleySevenAdj_two_iff, paleySevenAdj_two_add_one_iff]
  have hc1 : paleySevenClass ((x + 1) - x) = 1 := by
    rw [show (x + 1) - x = 1 by ring]; decide
  have hc2 : paleySevenClass ((x + 2) - x) = 1 := by
    rw [show (x + 2) - x = 2 by ring]; decide
  have hc3 : paleySevenClass ((x + 3) - x) = 2 := by
    rw [show (x + 3) - x = 3 by ring]; decide
  have hc6 : paleySevenClass ((x + 6) - x) = 2 := by
    rw [show (x + 6) - x = 6 by ring]; decide
  have ha1 : paleySevenClass ((x + 1) - (x + 3)) = 2 := by
    rw [show (x + 1) - (x + 3) = -2 by ring]; decide
  have ha2 : paleySevenClass ((x + 2) - (x + 3)) = 2 := by
    rw [show (x + 2) - (x + 3) = -1 by ring]; decide
  have ha6 : paleySevenClass ((x + 6) - (x + 3)) = 2 := by
    rw [show (x + 6) - (x + 3) = 3 by ring]; decide
  have hb2 : paleySevenClass ((x + 2) - (x + 1)) = 1 := by
    rw [show (x + 2) - (x + 1) = 1 by ring]; decide
  have hb6 : paleySevenClass ((x + 6) - (x + 1)) = 2 := by
    rw [show (x + 6) - (x + 1) = 5 by ring]; decide
  exact ⟨Or.inl hc3, hc1, hc2, Or.inl hc6, ha1, ha2, ha6, hb2, Or.inl hb6⟩

private lemma hasOutDiamond_d2_mid (x : ZMod 7) :
    HasOutDiamond (matrixDigraph (doublingAdj paleySevenAdj 2)) (.inr (.inl x)) := by
  refine ⟨.inr (.inr (x + 1)), .inr (.inl (x + 5)), .inr (.inl (x + 3)), .inr (.inr (x + 2)),
    by simp, ?_⟩
  simp only [matrixDigraph_adj, doublingAdj_two, fromBlocks3_def, Matrix.of_apply,
    paleySevenAdj_one_iff, paleySevenAdj_two_iff, paleySevenAdj_one_add_one_iff]
  have h1 : paleySevenClass ((x + 1) - x) = 1 := by
    rw [show (x + 1) - x = 1 by ring]; decide
  have h5 : paleySevenClass ((x + 5) - x) = 2 := by
    rw [show (x + 5) - x = 5 by ring]; decide
  have h3 : paleySevenClass ((x + 3) - x) = 2 := by
    rw [show (x + 3) - x = 3 by ring]; decide
  have h2 : paleySevenClass ((x + 2) - x) = 1 := by
    rw [show (x + 2) - x = 2 by ring]; decide
  have ha5 : paleySevenClass ((x + 5) - (x + 1)) = 1 := by
    rw [show (x + 5) - (x + 1) = 4 by ring]; decide
  have ha3 : paleySevenClass ((x + 3) - (x + 1)) = 1 := by
    rw [show (x + 3) - (x + 1) = 2 by ring]; decide
  have ha2 : paleySevenClass ((x + 2) - (x + 1)) = 1 := by
    rw [show (x + 2) - (x + 1) = 1 by ring]; decide
  have hb3 : paleySevenClass ((x + 3) - (x + 5)) = 2 := by
    rw [show (x + 3) - (x + 5) = -2 by ring]; decide
  have hb2 : paleySevenClass ((x + 2) - (x + 5)) = 1 := by
    rw [show (x + 2) - (x + 5) = -3 by ring]; decide
  exact ⟨h1, h5, h3, h2, Or.inl ha5, Or.inl ha3, ha2, hb3, hb2⟩

private def doublingShiftEquiv {n : ℕ} (t : ZMod n) :
    DoublingVertex (ZMod n) ≃ DoublingVertex (ZMod n) where
  toFun
    | .inl u => .inl u
    | .inr (.inl x) => .inr (.inl (x + t))
    | .inr (.inr x) => .inr (.inr (x + t))
  invFun
    | .inl u => .inl u
    | .inr (.inl x) => .inr (.inl (x - t))
    | .inr (.inr x) => .inr (.inr (x - t))
  left_inv u := by rcases u with ⟨⟩ | (x | x) <;> simp
  right_inv u := by rcases u with ⟨⟩ | (x | x) <;> simp

private def doublingTwoShiftAut (t : ZMod 7) :
    (matrixDigraph (doublingAdj paleySevenAdj 2)).Iso
      (matrixDigraph (doublingAdj paleySevenAdj 2)) where
  toEquiv := doublingShiftEquiv t
  map_rel_iff' {u v} := by
    rcases u with ⟨⟩ | (x | x) <;> rcases v with ⟨⟩ | (y | y) <;>
      simp only [doublingShiftEquiv, Equiv.coe_fn_mk, matrixDigraph_adj, doublingAdj_two,
        fromBlocks3_def, Matrix.of_apply, paleySevenAdj_one_iff, paleySevenAdj_two_iff,
        paleySevenAdj_one_add_one_iff, add_sub_add_right_eq_sub, add_right_cancel_iff,
        Matrix.zero_apply, rectAllOnes_apply]

private def d2ZeroTag (k : Fin 7) : Bool × ZMod 7 :=
  match k with
  | 0 => (false, 0)
  | 1 => (false, 1)
  | 2 => (false, 2)
  | 3 => (false, 4)
  | 4 => (true, 1)
  | 5 => (true, 2)
  | 6 => (true, 4)

private def d2ZeroOut (k : Fin 7) : DoublingVertex (ZMod 7) :=
  if (d2ZeroTag k).1 then .inr (.inr (d2ZeroTag k).2) else .inr (.inl (d2ZeroTag k).2)

private def d2ZeroAdjBool (k₁ k₂ : Fin 7) : Bool :=
  let p₁ := d2ZeroTag k₁
  let p₂ := d2ZeroTag k₂
  if !p₁.1 && !p₂.1 then decide (paleySevenClass (p₂.2 - p₁.2) = 2)
  else if p₁.1 && !p₂.1 then decide (paleySevenClass (p₂.2 - p₁.2) = 1 ∨ p₁.2 = p₂.2)
  else decide (paleySevenClass (p₂.2 - p₁.2) = 1)

private lemma d2Zero_adj_iff_bool (k₁ k₂ : Fin 7) :
    (matrixDigraph (doublingAdj paleySevenAdj 2)).Adj (d2ZeroOut k₁) (d2ZeroOut k₂) ↔
      d2ZeroAdjBool k₁ k₂ = true := by
  have h : ∀ u v : Bool × ZMod 7,
      (matrixDigraph (doublingAdj paleySevenAdj 2)).Adj
        (if u.1 then .inr (.inr u.2) else .inr (.inl u.2))
        (if v.1 then .inr (.inr v.2) else .inr (.inl v.2)) ↔
      (if !u.1 && !v.1 then decide (paleySevenClass (v.2 - u.2) = 2)
       else if u.1 && !v.1 then decide (paleySevenClass (v.2 - u.2) = 1 ∨ u.2 = v.2)
       else decide (paleySevenClass (v.2 - u.2) = 1)) = true := by
    rintro ⟨bu, xu⟩ ⟨bv, xv⟩
    cases bu <;> cases bv <;>
      simp only [matrixDigraph_adj, doublingAdj_two, fromBlocks3_def, Matrix.of_apply,
        Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_self,
        Bool.and_false, Bool.false_and, decide_eq_true_eq]
    · exact paleySevenAdj_two_iff xu xv
    · exact paleySevenAdj_one_iff xu xv
    · exact paleySevenAdj_one_add_one_iff xu xv
    · exact paleySevenAdj_one_iff xu xv
  exact h (d2ZeroTag k₁) (d2ZeroTag k₂)

private lemma not_hasOutDiamond_d2_bot (x : ZMod 7) :
    ¬ HasOutDiamond (matrixDigraph (doublingAdj paleySevenAdj 2)) (.inr (.inr x)) := by
  intro hx
  have h0 : HasOutDiamond (matrixDigraph (doublingAdj paleySevenAdj 2)) (.inr (.inr 0)) := by
    have heq : doublingTwoShiftAut (-x) (.inr (.inr x)) = .inr (.inr 0) := by
      simp [doublingTwoShiftAut, doublingShiftEquiv]
    rw [← heq]
    exact (HasOutDiamond.map (doublingTwoShiftAut (-x))).mp hx
  have hmem : ∀ u : DoublingVertex (ZMod 7),
      (matrixDigraph (doublingAdj paleySevenAdj 2)).Adj (.inr (.inr 0)) u →
      ∃ k : Fin 7, u = d2ZeroOut k := fun u hu ↦ by
    rcases u with ⟨⟩ | (y | y)
    · simp [matrixDigraph_adj, doublingAdj_two, fromBlocks3_def, Matrix.of_apply] at hu
    · simp only [matrixDigraph_adj, doublingAdj_two, fromBlocks3_def, Matrix.of_apply,
        paleySevenAdj_one_add_one_iff] at hu
      have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 4 :=
        (by decide : ∀ y : ZMod 7,
          paleySevenClass (y - 0) = 1 ∨ 0 = y → y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 4) y hu
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · simp only [matrixDigraph_adj, doublingAdj_two, fromBlocks3_def, Matrix.of_apply,
        paleySevenAdj_one_iff] at hu
      have hy : y = 1 ∨ y = 2 ∨ y = 4 :=
        (by decide : ∀ y : ZMod 7,
          paleySevenClass (y - 0) = 1 → y = 1 ∨ y = 2 ∨ y = 4) y hu
      rcases hy with rfl | rfl | rfl
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
  have hno : ∀ a b c d : Fin 7,
      ¬ (c ≠ d ∧ d2ZeroAdjBool a b = true ∧ d2ZeroAdjBool a c = true ∧
        d2ZeroAdjBool a d = true ∧ d2ZeroAdjBool b c = true ∧ d2ZeroAdjBool b d = true) := by
    decide
  obtain ⟨a, b, c, d, hcd, hva, hvb, hvc, hvd, hab, hac, had, hbc, hbd⟩ := h0
  obtain ⟨ka, rfl⟩ := hmem a hva
  obtain ⟨kb, rfl⟩ := hmem b hvb
  obtain ⟨kc, rfl⟩ := hmem c hvc
  obtain ⟨kd, rfl⟩ := hmem d hvd
  refine hno ka kb kc kd ⟨fun h ↦ hcd (congrArg d2ZeroOut h), ?_, ?_, ?_, ?_, ?_⟩
  · exact (d2Zero_adj_iff_bool ka kb).mp hab
  · exact (d2Zero_adj_iff_bool ka kc).mp hac
  · exact (d2Zero_adj_iff_bool ka kd).mp had
  · exact (d2Zero_adj_iff_bool kb kc).mp hbc
  · exact (d2Zero_adj_iff_bool kb kd).mp hbd

/-- **Section 4 observation (`main.tex:494-496`)**: for `paleySevenAdj`, even though $A_1$ and
$A_2$ define isomorphic digraphs (`iso_paleySevenAdj_one_two`), the Pasechnik doubling matrices
$\tilde{A}_1 = \mathrm{doublingAdj}\;\mathrm{paleySevenAdj}\;1$ and
$\tilde{A}_2 = \mathrm{doublingAdj}\;\mathrm{paleySevenAdj}\;2$ define non-isomorphic digraphs.
-/
theorem not_iso_doubling_paleySeven :
    ¬ Nonempty ((matrixDigraph (doublingAdj paleySevenAdj 1)).Iso
      (matrixDigraph (doublingAdj paleySevenAdj 2))) := by
  let D₁ := matrixDigraph (doublingAdj paleySevenAdj 1)
  let D₂ := matrixDigraph (doublingAdj paleySevenAdj 2)
  have hw₁ : IsOutDiamondWitnessPair D₁ (.inl ()) := by
    refine ⟨not_hasOutDiamond_d1_top, fun w hw ↦ ?_⟩
    rcases w with ⟨⟩ | (x | x)
    · simp [D₁, matrixDigraph_adj, doublingAdj_one, fromBlocks3_def, Matrix.of_apply] at hw
    · exact hasOutDiamond_d1_mid x
    · simp [D₁, matrixDigraph_adj, doublingAdj_one, fromBlocks3_def, Matrix.of_apply] at hw
  rintro ⟨φ⟩
  have hw₂ : IsOutDiamondWitnessPair D₂ (φ (.inl ())) := IsOutDiamondWitnessPair.map φ hw₁
  rcases hφ : φ (.inl ()) with ⟨⟩ | (x | x) <;> rw [hφ] at hw₂
  · have hadj : D₂.Adj (.inl ()) (.inr (.inr 0)) := by
      simp [D₂, matrixDigraph_adj, doublingAdj_two, fromBlocks3_def, Matrix.of_apply]
    exact not_hasOutDiamond_d2_bot 0 (hw₂.2 _ hadj)
  · exact hw₂.1 (hasOutDiamond_d2_mid x)
  · have hadj : D₂.Adj (.inr (.inr x)) (.inr (.inr (x + 1))) := by
      simp only [D₂, matrixDigraph_adj, doublingAdj_two, fromBlocks3_def, Matrix.of_apply,
        paleySevenAdj_one_iff]
      rw [show (x + 1) - x = 1 by ring]; decide
    exact not_hasOutDiamond_d2_bot (x + 1) (hw₂.2 _ hadj)

end DoublingNonIsoWitness

/-! ### Hanaki Database Realizations (`as08[6]`, `as16[11]`, `as24[14]`) -/

section HanakiRealizations

/-- Joint positive realization of Theorem `\ref{thm:0514-1}` on $8$ vertices (`as08[6]` in
Hanaki's database, `main.tex:422-425`) from the directed $3$-cycle on $\mathbb{Z}/3\mathbb{Z}$,
showing all hypotheses of the extended double cover, eigenmatrix, cocktail-party fission, and
non-self-duality theorems hold jointly on a `[Nontrivial]` carrier. -/
theorem exists_edc_hanaki_as08 :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (A : Fin 3 → Matrix X X ℂ),
      Fintype.card (EDCVertex X) = 8 ∧
      IsCommAssociationScheme (0 : Fin 4) (edcAdj A) ∧
      ¬ IsSymmAssociationScheme (0 : Fin 4) (edcAdj A) ∧
      firstEigenmatrix (edcAdj A) (edcIdempotent A) = edcEigenmatrix (Fintype.card X) ∧
      ¬ (isPrimitiveIdempotentBasis_edcIdempotent
          (isCommAssociationScheme_directedThreeCycleAdj.1)
          not_isSymmAssociationScheme_directedThreeCycleAdj).IsFormallySelfDual := by
  refine ⟨ZMod 3, inferInstance, inferInstance, inferInstance, directedThreeCycleAdj, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp
  · exact isCommAssociationScheme_edcAdj isCommAssociationScheme_directedThreeCycleAdj.1
      not_isSymmAssociationScheme_directedThreeCycleAdj
  · exact not_isSymmAssociationScheme_edcAdj isCommAssociationScheme_directedThreeCycleAdj.1
      not_isSymmAssociationScheme_directedThreeCycleAdj
  · exact firstEigenmatrix_edcAdj isCommAssociationScheme_directedThreeCycleAdj.1
      not_isSymmAssociationScheme_directedThreeCycleAdj
  · exact not_isFormallySelfDual_edcIdempotent isCommAssociationScheme_directedThreeCycleAdj.1
      not_isSymmAssociationScheme_directedThreeCycleAdj

/-- Joint positive realization of Theorem `\ref{thm:0514-1}` on $16$ vertices (`as16[11]` in
Hanaki's database, `main.tex:422-425`), instantiated via `paleySevenAdj` on $\mathbb{Z}/7\mathbb{Z}$
and also via `doublingAdj directedThreeCycleAdj` on $7$ vertices. -/
theorem exists_edc_hanaki_as16 :
    (Fintype.card (EDCVertex (ZMod 7)) = 16 ∧
      IsCommAssociationScheme (0 : Fin 4) (edcAdj paleySevenAdj) ∧
      ¬ IsSymmAssociationScheme (0 : Fin 4) (edcAdj paleySevenAdj) ∧
      firstEigenmatrix (edcAdj paleySevenAdj) (edcIdempotent paleySevenAdj) =
        edcEigenmatrix 7) ∧
    (Fintype.card (EDCVertex (DoublingVertex (ZMod 3))) = 16 ∧
      IsCommAssociationScheme (0 : Fin 4) (edcAdj (doublingAdj directedThreeCycleAdj)) ∧
      ¬ IsSymmAssociationScheme (0 : Fin 4) (edcAdj (doublingAdj directedThreeCycleAdj)) ∧
      firstEigenmatrix (edcAdj (doublingAdj directedThreeCycleAdj))
        (edcIdempotent (doublingAdj directedThreeCycleAdj)) = edcEigenmatrix 7) := by
  have h3 := isCommAssociationScheme_directedThreeCycleAdj.1
  have hns3 := not_isSymmAssociationScheme_directedThreeCycleAdj
  have h7 := isCommAssociationScheme_paleySevenAdj.1
  have hns7 := not_isSymmAssociationScheme_paleySevenAdj
  have hd3 := isAssociationScheme_doublingAdj h3 hns3
  have hdns3 := not_isSymmAssociationScheme_doublingAdj h3 hns3
  refine ⟨⟨by simp, isCommAssociationScheme_edcAdj h7 hns7,
    not_isSymmAssociationScheme_edcAdj h7 hns7, ?_⟩,
    ⟨by simp, isCommAssociationScheme_edcAdj hd3 hdns3,
      not_isSymmAssociationScheme_edcAdj hd3 hdns3, ?_⟩⟩
  · simpa using firstEigenmatrix_edcAdj h7 hns7
  · simpa [card_doublingVertex] using firstEigenmatrix_edcAdj hd3 hdns3

/-- Joint positive realization of Theorem `\ref{thm:0514-1}` on $24$ vertices (`as24[14]` in
Hanaki's database, `main.tex:422-425`) from `paleyElevenAdj` on $\mathbb{Z}/11\mathbb{Z}$. -/
theorem exists_edc_hanaki_as24 :
    Fintype.card (EDCVertex (ZMod 11)) = 24 ∧
    IsCommAssociationScheme (0 : Fin 4) (edcAdj paleyElevenAdj) ∧
    ¬ IsSymmAssociationScheme (0 : Fin 4) (edcAdj paleyElevenAdj) ∧
    firstEigenmatrix (edcAdj paleyElevenAdj) (edcIdempotent paleyElevenAdj) =
      edcEigenmatrix 11 := by
  have h11 := isCommAssociationScheme_paleyElevenAdj.1
  have hns11 := not_isSymmAssociationScheme_paleyElevenAdj
  refine ⟨by simp, isCommAssociationScheme_edcAdj h11 hns11,
    not_isSymmAssociationScheme_edcAdj h11 hns11, ?_⟩
  simpa using firstEigenmatrix_edcAdj h11 hns11

end HanakiRealizations

end Papers.arxiv_2109_14810

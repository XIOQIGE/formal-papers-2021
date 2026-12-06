module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Arocha, Jorge Fernández-Hidalgo,
   "Reconstructing triangulations of 3-manifolds from their intersection matrix",
   arXiv:2102.13230, https://arxiv.org/abs/2102.13230. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13230.Defs
public import Papers.arxiv_2102_13230.Shells2D

import Papers.arxiv_2102_13230.ShellsLift

/-!
# Classification of 3-Lineal and 3-Cyclic Shells

Formalizes Section 3.1–3.7 of Arocha and Fernández-Hidalgo (`arXiv:2102.13230`, `shells.tex`,
lines 130–286):
- **Truncation Lemma 3.7**: any $3$-lineal shell with $k$ facets containing
  $3LW_5$ (as a $5$-facet subshell or subcomplex, or an initial $3LW_m$ prefix with $m \ge 5$) is
  isomorphic to $3LW_k$ (`spansShell_threeLW_of_contains_threeLW5`,
  `spansShell_threeLW_of_subcomplex_threeLW5`, `realizesModel_threeLW_of_init`,
  `spansShell_threeLW_of_realizesModel_init`, `spansShell_threeLW_of_spansShell_init`).
- **Theorem 3.8 (`classification_threeLinealShell`)**: inductive facet-by-facet classification of
  all $3$-lineal shells into $3LW_k$ ($k \ge 2$), $3LE_4$, $3LE_5$, $3LE_6$, $LS_5$, $LF_6$, $LF_7$,
  and $LF_8$.
- **Theorem 3.9 (`classification_threeCyclicShell`, `classification_threeCyclicShell_of_four_le`)**:
  classification of all $3$-cyclic shells (with $k \ge 4$, or without a $3$-page book triangle
  when $k = 3$) into $3CW_k$ ($k \ge 3$), $3CE_5$, $3CE_6$, $CS_6$, and $CF_8$.

## Source correspondence & errata

- `shells.tex` (Section 3, lines 130–286, Lemma 3.7,
  Theorems 3.8–3.9).
- Source discrepancies: None for Lemma 3.7 and Theorem 3.8; see `README.md#formalization-notes` for
  the Theorem 3.9 $k = 3$ $3$-page book erratum.
-/

public section

namespace Papers.arxiv_2102_13230

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex

/-! ### 1. Model extension helpers and Fin-indexed lifted shell models -/

section ModelExtensions

/-- Extend a `k`-facet model `M` on `Fin m` by adding a new apex `Fin.last m` joined to `A`. -/
@[expose] def liftExtend {k m : ℕ} (M : Fin k → Finset (Fin m)) (A : Finset (Fin m)) :
    Fin (k + 1) → Finset (Fin (m + 1)) :=
  Fin.lastCases (insert (Fin.last m) (A.image Fin.castSucc))
    (fun i ↦ (M i).image Fin.castSucc)

/-- Transporting a `RealizesModel` witness along an equivalence `Fin m₁ ≃ Fin m₂`. -/
theorem realizesModel_map_equiv {V : Type*} [DecidableEq V] {k m₁ m₂ : ℕ}
    {H : Fin k → Finset V} {M₁ : Fin k → Finset (Fin m₁)} {M₂ : Fin k → Finset (Fin m₂)}
    (hreal : RealizesModel H M₁) (e : Fin m₁ ≃ Fin m₂)
    (he : ∀ i : Fin k, (M₁ i).image e = M₂ i) : RealizesModel H M₂ := by
  obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp hreal
  refine realizesModel_iff.mpr ⟨f ∘ e.symm, hfinj.comp e.symm.injective, fun i ↦ ?_⟩
  rw [← he i, Finset.image_image, hfeq i]
  congr 1; funext x; simp

/-- Reversing the canonical model still induces `SpansShell H M`. -/
theorem spansShell_of_realizesModel_rev {V : Type*} [DecidableEq V] {k m : ℕ}
    {H : Fin k → Finset V} {M : Fin k → Finset (Fin m)}
    (hreal : RealizesModel H (M ∘ Fin.rev)) :
    SpansShell H M :=
  spansShell_trans (spansShell_of_realizesModel hreal)
    (spansShell_symm (spansShell_comp_perm M Fin.revPerm))

/-- Extending `RealizesModel` when `H (Fin.last k)` uses four existing vertices `A`. -/
theorem realizesModel_extend_four {V : Type*} [DecidableEq V] {k m : ℕ}
    {H : Fin (k + 1) → Finset V} {M : Fin k → Finset (Fin m)}
    {f : Fin m → V} (hfinj : Function.Injective f)
    (hfeq : ∀ i : Fin k, H i.castSucc = (M i).image f)
    (hcard_last : (H (Fin.last k)).card = 4) {A : Finset (Fin m)} (hA : A.card = 4)
    (hfilter : Finset.univ.filter (fun r : Fin m ↦ f r ∈ H (Fin.last k)) = A) :
    RealizesModel H (Fin.lastCases A M) := by
  refine realizesModel_iff.mpr ⟨f, hfinj, fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
  · simp only [Fin.lastCases_last]
    have hsub : A.image f ⊆ H (Fin.last k) := fun x hx ↦ by
      obtain ⟨r, hrA, rfl⟩ := Finset.mem_image.mp hx
      rw [← hfilter] at hrA; exact (Finset.mem_filter.mp hrA).2
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injective _ hfinj, hA, hcard_last])).symm
  · simp only [Fin.lastCases_castSucc]; exact hfeq j

/-- Extending `RealizesModel` when `H (Fin.last k)` uses three existing vertices `A` and one new
vertex. -/
theorem realizesModel_extend_three {V : Type*} [DecidableEq V] {k m : ℕ}
    {H : Fin (k + 1) → Finset V} {M : Fin k → Finset (Fin m)}
    {f : Fin m → V} (hfinj : Function.Injective f)
    (hfeq : ∀ i : Fin k, H i.castSucc = (M i).image f)
    (hcard_last : (H (Fin.last k)).card = 4) {A : Finset (Fin m)} (hA : A.card = 3)
    (hfilter : Finset.univ.filter (fun r : Fin m ↦ f r ∈ H (Fin.last k)) = A) :
    RealizesModel H (liftExtend M A) := by
  have hinter : H (Fin.last k) ∩ Finset.univ.image f = A.image f := by
    rw [inter_univ_image_eq, hfilter]
  have hsdiff_card : (H (Fin.last k) \ Finset.univ.image f).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_inter (H (Fin.last k)) (Finset.univ.image f)
    rw [hinter, Finset.card_image_of_injective _ hfinj, hA, hcard_last] at hsum
    omega
  obtain ⟨α, hα⟩ := Finset.card_eq_one.mp hsdiff_card
  obtain ⟨hα_mem, hα_not⟩ := Finset.mem_sdiff.mp (hα.symm ▸ Finset.mem_singleton_self α)
  have hlast_eq : H (Fin.last k) = insert α (A.image f) := by
    rw [← Finset.singleton_union, ← hα, ← hinter, Finset.sdiff_union_inter]
  let f' : Fin (m + 1) → V := Fin.lastCases α f
  have hf'_last : f' (Fin.last m) = α := by simp [f']
  have hf'_cast : ∀ r : Fin m, f' r.castSucc = f r := fun r ↦ by simp [f']
  have hf'_inj : Function.Injective f' := by
    intro a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> intro hab
    · rfl
    · rw [hf'_last, hf'_cast] at hab
      exact False.elim (hα_not (hab ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)))
    · rw [hf'_cast, hf'_last] at hab
      exact False.elim (hα_not (hab.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)))
    · rw [hf'_cast, hf'_cast] at hab
      exact congrArg Fin.castSucc (hfinj hab)
  have hcomp : f' ∘ Fin.castSucc = f := funext hf'_cast
  refine realizesModel_iff.mpr ⟨f', hf'_inj, fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
  · simp only [liftExtend, Fin.lastCases_last, Finset.image_insert, Finset.image_image,
      hf'_last, hcomp, hlast_eq]
  · simp only [liftExtend, Fin.lastCases_castSucc, Finset.image_image, hcomp, hfeq j]

/-- `Fin 6`-indexed presentation of `facets3LE4`. -/
@[expose] def facets3LE4Fin : Fin 4 → Finset (Fin 6) :=
  ![{0, 1, 2, 5}, {1, 2, 3, 5}, {4, 2, 3, 5}, {0, 4, 3, 5}]

/-- `Fin 7`-indexed presentation of `facets3LE5`. -/
@[expose] def facets3LE5Fin : Fin 5 → Finset (Fin 7) :=
  ![{0, 1, 2, 6}, {1, 2, 3, 6}, {4, 2, 3, 6}, {0, 4, 3, 6}, {3, 0, 5, 6}]

/-- `Fin 8`-indexed presentation of `liftFacets facetsLE6Ordered`. -/
@[expose] def facets3LE6OrdFin : Fin 6 → Finset (Fin 8) :=
  ![{0, 6, 2, 7}, {0, 1, 2, 7}, {1, 2, 3, 7}, {4, 2, 3, 7}, {0, 4, 3, 7}, {3, 0, 5, 7}]

/-- `Fin 6`-indexed presentation of `facets3CE5`. -/
@[expose] def facets3CE5Fin : Fin 5 → Finset (Fin 6) :=
  ![{0, 1, 2, 5}, {1, 2, 3, 5}, {4, 2, 3, 5}, {0, 4, 3, 5}, {0, 1, 4, 5}]

/-- `Fin 7`-indexed presentation of `facets3CE6`. -/
@[expose] def facets3CE6Fin : Fin 6 → Finset (Fin 7) :=
  ![{0, 1, 2, 6}, {1, 2, 3, 6}, {4, 2, 3, 6}, {0, 4, 3, 6}, {3, 0, 5, 6}, {0, 2, 5, 6}]

private def equivOptionFin (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun | none => ⟨n, by omega⟩ | some r => ⟨r.1, by omega⟩
  invFun y := if hy : y.1 < n then some ⟨y.1, hy⟩ else none
  left_inv x := by cases x <;> simp
  right_inv y := by
    by_cases hy : y.1 < n
    · simp [hy]
    · ext; simp only [dite_eq_right_iff.mpr fun h ↦ absurd h hy]; have := y.2; omega

private lemma spansShell_facets3LE4Fin : SpansShell facets3LE4Fin facets3LE4 :=
  spansShell_symm (spansShell_of_equiv_image (equivOptionFin 5) (by decide))

private lemma spansShell_facets3LE5Fin : SpansShell facets3LE5Fin facets3LE5 :=
  spansShell_symm (spansShell_of_equiv_image (equivOptionFin 6) fun i ↦ by fin_cases i <;> decide)

private lemma spansShell_facets3LE6OrdFin : SpansShell facets3LE6OrdFin facets3LE6 :=
  spansShell_trans
    (spansShell_symm (spansShell_of_equiv_image (equivOptionFin 7)
      fun i ↦ by fin_cases i <;> decide))
    (spansShell_liftFacets_of_spansShell (by decide) (by decide) spansShell_facetsLE6Ordered)

/-- Equivalence between `facets3CE5Fin` and `facets3CE5`. -/
theorem spansShell_facets3CE5Fin : SpansShell facets3CE5Fin facets3CE5 :=
  spansShell_symm (spansShell_of_equiv_image (equivOptionFin 5) (by decide))

/-- Equivalence between `facets3CE6Fin` and `facets3CE6`. -/
theorem spansShell_facets3CE6Fin : SpansShell facets3CE6Fin facets3CE6 :=
  spansShell_symm (spansShell_of_equiv_image (equivOptionFin 6) fun i ↦ by fin_cases i <;> decide)

end ModelExtensions

/-! ### 2. Truncation Lemma 3.7 -/

section TruncationLemma

private lemma fin_mk_val_eq {n a b : ℕ} (ha : a < n) (hb : b < n) (h : a = b) :
    (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩ :=
  Fin.ext h

/-- Intersection-cardinality characterization of a candidate facet `T` extending `facets3LW m`. -/
theorem threeLW_filter_cases {m : ℕ} (hm : 3 ≤ m) (T : Finset (Fin (m + 3)))
    (hcard : T.card ≤ 4)
    (hlast : (T ∩ facets3LW m ⟨m - 1, by omega⟩).card = 3)
    (hmid : ∀ i : Fin m, 0 < i.1 → i.1 < m - 1 → (T ∩ facets3LW m i).card = 2)
    (hcond : (5 ≤ m ∧ (T ∩ facets3LW m ⟨0, by omega⟩).card = 2) ∨
      (T ∩ facets3LW m ⟨0, by omega⟩).card = 3) :
    (∀ (_ : (T ∩ facets3LW m ⟨0, by omega⟩).card = 2),
      T = {⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩}) ∧
    (∀ (_ : (T ∩ facets3LW m ⟨0, by omega⟩).card = 3),
      T = {⟨m, by omega⟩, ⟨0, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩}) := by
  let t : Fin (m + 3) := ⟨m + 1, by omega⟩
  let b : Fin (m + 3) := ⟨m + 2, by omega⟩
  let v0 : Fin (m + 3) := ⟨0, by omega⟩
  let v1 : Fin (m + 3) := ⟨1, by omega⟩
  let vm1 : Fin (m + 3) := ⟨m - 1, by omega⟩
  let vm : Fin (m + 3) := ⟨m, by omega⟩
  have htb_ne : t ≠ b := by simp [t, b, Fin.ext_iff]
  have htb_both : t ∈ T ∧ b ∈ T := by
    have h_not_missing : ∀ (p q : Fin (m + 3)), (p = t ∧ q = b) ∨ (p = b ∧ q = t) →
        q ∉ T → False := by
      intro p q hpq hq_not
      have hpq_set : ({p, q} : Finset (Fin (m + 3))) = {t, b} := by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.pair_comm b t
      have htb_elim : ∀ {x : Fin (m + 3)}, x ∈ T → x ∈ ({t, b} : Finset (Fin (m + 3))) → x = p := by
        intro x hxT hxtb
        rw [← hpq_set] at hxtb; simp only [Finset.mem_insert, Finset.mem_singleton] at hxtb
        rcases hxtb with rfl | rfl
        · rfl
        · exact False.elim (hq_not hxT)
      have hsubL : T ∩ facets3LW m ⟨m - 1, by omega⟩ ⊆ {vm1, vm, p} := by
        intro x hx; obtain ⟨hxT, hxF⟩ := Finset.mem_inter.mp hx
        rw [facets3LW_apply] at hxF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxF ⊢
        rcases hxF with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl (h2.trans (fin_mk_val_eq _ _ (by omega))))
        · exact Or.inr (Or.inr (htb_elim hxT (by simp [h3, t])))
        · exact Or.inr (Or.inr (htb_elim hxT (by simp [h4, b])))
      have heqL : T ∩ facets3LW m ⟨m - 1, by omega⟩ = {vm1, vm, p} :=
        Finset.eq_of_subset_of_card_le hsubL (by
          rw [hlast]; exact (Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
      have hvm1T : vm1 ∈ T := (Finset.mem_inter.mp (heqL ▸ Finset.mem_insert_self _ _)).1
      have hvmT : vm ∈ T :=
        (Finset.mem_inter.mp (heqL ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1
      have hpT : p ∈ T :=
        (Finset.mem_inter.mp (heqL ▸ Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
      have hp_val : p.1 = m + 1 ∨ p.1 = m + 2 := by
        rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [t, b]
      have hvm1_val : vm1.1 = m - 1 := rfl; have hvm_val : vm.1 = m := rfl
      rcases hcond with ⟨hm5, hzero2⟩ | hzero3
      · have hex_pair : ∀ (r : ℕ) (hr : r + 1 < m),
            (T ∩ facets3LW m ⟨r, by omega⟩).card = 2 → ∃ u ∈ T, u.1 = r ∨ u.1 = r + 1 := by
          intro r hr h2
          let vr : Fin (m + 3) := ⟨r, by omega⟩; let vr1 : Fin (m + 3) := ⟨r + 1, by omega⟩
          have hsub : T ∩ facets3LW m ⟨r, by omega⟩ ⊆ {vr, vr1, p} := by
            intro x hx; obtain ⟨hxT, hxF⟩ := Finset.mem_inter.mp hx
            rw [facets3LW_apply] at hxF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxF ⊢
            rcases hxF with h1 | h2' | h3 | h4
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2')
            · exact Or.inr (Or.inr (htb_elim hxT (by simp [h3, t])))
            · exact Or.inr (Or.inr (htb_elim hxT (by simp [h4, b])))
          have hp_in : p ∈ T ∩ facets3LW m ⟨r, by omega⟩ := by
            refine Finset.mem_inter.mpr ⟨hpT, ?_⟩
            have hp_tb : p ∈ ({t, b} : Finset (Fin (m + 3))) := by rw [← hpq_set]; simp
            rw [facets3LW_apply]; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_tb ⊢
            rcases hp_tb with rfl | rfl <;>
              [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp_in), h2,
              Finset.card_singleton])
          obtain ⟨hu_in, hup⟩ := Finset.mem_sdiff.mp (hu.symm ▸ Finset.mem_singleton_self u)
          have hu3 := hsub hu_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu3 hup
          rcases hu3 with rfl | rfl | rfl
          · exact ⟨vr, (Finset.mem_inter.mp hu_in).1, Or.inl rfl⟩
          · exact ⟨vr1, (Finset.mem_inter.mp hu_in).1, Or.inr rfl⟩
          · exact False.elim (hup rfl)
        obtain ⟨u0, hu0T, hu0⟩ := hex_pair (r := 0) (by omega) hzero2
        obtain ⟨u2, hu2T, hu2⟩ := hex_pair (r := 2) (by omega)
          (hmid ⟨2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
        have h5 : ({u0, u2, vm1, vm, p} : Finset (Fin (m + 3))).card = 5 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hle := Finset.card_le_card (show ({u0, u2, vm1, vm, p} :
            Finset (Fin (m + 3))) ⊆ T from fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
        omega
      · have hsub0 : T ∩ facets3LW m ⟨0, by omega⟩ ⊆ {v0, v1, p} := by
          intro x hx; obtain ⟨hxT, hxF⟩ := Finset.mem_inter.mp hx
          rw [facets3LW_apply] at hxF
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxF ⊢
          rcases hxF with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (htb_elim hxT (by simp [h3, t])))
          · exact Or.inr (Or.inr (htb_elim hxT (by simp [h4, b])))
        have heq0 : T ∩ facets3LW m ⟨0, by omega⟩ = {v0, v1, p} :=
          Finset.eq_of_subset_of_card_le hsub0 (by
            rw [hzero3]; exact (Finset.card_insert_le _ _).trans
              (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
        have hv0T : v0 ∈ T := (Finset.mem_inter.mp (heq0 ▸ Finset.mem_insert_self _ _)).1
        have hv1T : v1 ∈ T :=
          (Finset.mem_inter.mp (heq0 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1
        have hv0_val : v0.1 = 0 := rfl; have hv1_val : v1.1 = 1 := rfl
        have h5 : ({v0, v1, vm1, vm, p} : Finset (Fin (m + 3))).card = 5 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hle := Finset.card_le_card (show ({v0, v1, vm1, vm, p} :
            Finset (Fin (m + 3))) ⊆ T from fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
        omega
    refine ⟨?_, ?_⟩
    · by_contra ht_not; exact h_not_missing b t (Or.inr ⟨rfl, rfl⟩) ht_not
    · by_contra hb_not; exact h_not_missing t b (Or.inl ⟨rfl, rfl⟩) hb_not
  have hmid_not : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ m - 1),
      (⟨r, by omega⟩ : Fin (m + 3)) ∉ T := by
    intro r hr1 hr2 hvT
    let idx : Fin m := ⟨min r (m - 2), by omega⟩
    have h2 := hmid idx (lt_min (by omega) (by omega))
      ((min_le_right r (m - 2)).trans_lt (by omega))
    let vr : Fin (m + 3) := ⟨r, by omega⟩
    have hsub : ({vr, t, b} : Finset (Fin (m + 3))) ⊆ T ∩ facets3LW m idx := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · refine Finset.mem_inter.mpr ⟨hvT, ?_⟩
        rw [facets3LW_apply]; simp only [idx, vr, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff]; omega
      · exact Finset.mem_inter.mpr ⟨htb_both.1, by rw [facets3LW_apply]; simp [t]⟩
      · exact Finset.mem_inter.mpr ⟨htb_both.2, by rw [facets3LW_apply]; simp [b]⟩
    have hc := Finset.card_le_card hsub
    have hvr_val : vr.1 = r := rfl; have ht_val : t.1 = m + 1 := rfl
    have hb_val : b.1 = m + 2 := rfl
    have h3 : ({vr, t, b} : Finset (Fin (m + 3))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair htb_ne]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    omega
  have hvm : vm ∈ T := by
    by_contra hvm_not
    have hsub : T ∩ facets3LW m ⟨m - 1, by omega⟩ ⊆ {t, b} := by
      intro x hx; obtain ⟨hxT, hxF⟩ := Finset.mem_inter.mp hx
      rw [facets3LW_apply] at hxF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxF ⊢
      rcases hxF with h1 | h2 | h3 | h4
      · exact False.elim (hmid_not (m - 1) (by omega) le_rfl (h1 ▸ hxT))
      · have hvm_eq : (⟨m - 1 + 1, by omega⟩ : Fin (m + 3)) = vm := by
          dsimp only [vm]; ext; dsimp only; omega
        exact False.elim (hvm_not ((h2.trans hvm_eq) ▸ hxT))
      · exact Or.inl h3
      · exact Or.inr h4
    have hc := Finset.card_le_card hsub
    rw [hlast, Finset.card_pair htb_ne] at hc; omega
  refine ⟨fun hzero2 ↦ ?_, fun hzero3 ↦ ?_⟩
  · have hv0_not : v0 ∉ T := by
      intro hv0T
      have hsub : ({v0, t, b} : Finset (Fin (m + 3))) ⊆ T ∩ facets3LW m ⟨0, by omega⟩ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hv0T, by rw [facets3LW_apply]; simp [v0]⟩
        · exact Finset.mem_inter.mpr ⟨htb_both.1, by rw [facets3LW_apply]; simp [t]⟩
        · exact Finset.mem_inter.mpr ⟨htb_both.2, by rw [facets3LW_apply]; simp [b]⟩
      have hc := Finset.card_le_card hsub
      have hv0_val : v0.1 = 0 := rfl; have ht_val : t.1 = m + 1 := rfl
      have hb_val : b.1 = m + 2 := rfl
      have h3 : ({v0, t, b} : Finset (Fin (m + 3))).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair htb_ne]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      omega
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hxT ↦ ?_, fun hx ↦ by
      rcases hx with rfl | rfl | rfl <;> [exact hvm; exact htb_both.1; exact htb_both.2]⟩
    by_cases hx0 : x.1 = 0
    · exact False.elim (hv0_not ((Fin.ext hx0 : x = v0) ▸ hxT))
    · by_cases hxm : x.1 ≤ m - 1
      · exact False.elim (hmid_not x.1 (by omega) hxm hxT)
      · have hxlt := x.2
        rcases (show x.1 = m ∨ x.1 = m + 1 ∨ x.1 = m + 2 by omega) with h1 | h2 | h3
        · left; exact Fin.ext h1
        · right; left; exact Fin.ext h2
        · right; right; exact Fin.ext h3
  · have hv0 : v0 ∈ T := by
      by_contra hv0_not
      have hsub : T ∩ facets3LW m ⟨0, by omega⟩ ⊆ {t, b} := by
        intro x hx; obtain ⟨hxT, hxF⟩ := Finset.mem_inter.mp hx
        rw [facets3LW_apply] at hxF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxF ⊢
        rcases hxF with h1 | h2 | h3 | h4
        · rw [h1] at hxT; exact False.elim (hv0_not hxT)
        · rw [h2] at hxT; exact False.elim (hmid_not 1 le_rfl (by omega) hxT)
        · exact Or.inl h3
        · exact Or.inr h4
      have hc := Finset.card_le_card hsub
      rw [hzero3, Finset.card_pair htb_ne] at hc; omega
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hxT ↦ ?_, fun hx ↦ by
      rcases hx with rfl | rfl | rfl | rfl <;>
        [exact hvm; exact hv0; exact htb_both.1; exact htb_both.2]⟩
    by_cases hx0 : x.1 = 0
    · right; left; exact Fin.ext hx0
    · by_cases hxm : x.1 ≤ m - 1
      · exact False.elim (hmid_not x.1 (by omega) hxm hxT)
      · have hxlt := x.2
        rcases (show x.1 = m ∨ x.1 = m + 1 ∨ x.1 = m + 2 by omega) with h1 | h2 | h3
        · left; exact Fin.ext h1
        · right; right; left; exact Fin.ext h2
        · right; right; right; exact Fin.ext h3

private def equivExtend3LW (m : ℕ) : Fin (m + 4) ≃ Fin (m + 4) where
  toFun x :=
    if x.1 ≤ m then ⟨x.1, by omega⟩
    else if x.1 = m + 1 then ⟨m + 2, by omega⟩
    else if x.1 = m + 2 then ⟨m + 3, by omega⟩
    else ⟨m + 1, by omega⟩
  invFun y :=
    if y.1 ≤ m then ⟨y.1, by omega⟩
    else if y.1 = m + 1 then ⟨m + 3, by omega⟩
    else if y.1 = m + 2 then ⟨m + 1, by omega⟩
    else ⟨m + 2, by omega⟩
  left_inv x := by
    have hx := x.2; ext; dsimp only
    simp only [apply_ite Fin.val]; split_ifs <;> omega
  right_inv y := by
    have hy := y.2; ext; dsimp only
    simp only [apply_ite Fin.val]; split_ifs <;> omega

private lemma equivExtend3LW_val (m : ℕ) (x : Fin (m + 4)) :
    (equivExtend3LW m x).1 =
      if x.1 ≤ m then x.1
      else if x.1 = m + 1 then m + 2
      else if x.1 = m + 2 then m + 3
      else m + 1 := by
  dsimp only [equivExtend3LW, Equiv.coe_fn_mk]; split_ifs <;> rfl

private theorem extend_facets3LW_of_five_le {V : Type*} [DecidableEq V] {m : ℕ}
    {H : Fin (m + 1) → Finset V} (hH : IsLinealShellFacets 3 (m + 1) H) (hm : 5 ≤ m)
    (hinit : RealizesModel (fun i : Fin m ↦ H i.castSucc) (facets3LW m)) :
    RealizesModel H (facets3LW (m + 1)) := by
  obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp hinit
  have hcard := (isLinealShellFacets_iff.mp hH).2.2.2.1
  have hinter := (isLinealShellFacets_iff.mp hH).2.2.2.2
  have hlast : ((Finset.univ.filter fun r : Fin (m + 3) ↦ f r ∈ H (Fin.last m)) ∩
      facets3LW m ⟨m - 1, by omega⟩).card = 3 :=
    filter_inter_card_eq hfinj hfeq (by
      have hc := hinter ⟨m - 1, by omega⟩ (Fin.last m) (by simp; omega)
      have hcond : (Fin.last m).1 = (⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1 := by simp; omega
      rwa [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcond))] at hc)
  have hmid : ∀ i : Fin m, i.1 < m - 1 →
      ((Finset.univ.filter fun r : Fin (m + 3) ↦ f r ∈ H (Fin.last m)) ∩
        facets3LW m i).card = 2 := fun i hi ↦
    filter_inter_card_eq hfinj hfeq (by
      have hc := hinter i.castSucc (Fin.last m) (by simp)
      have hcond : ¬ (Fin.last m).1 = i.castSucc.1 + 1 := by simp; omega
      rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (hcond hn))] at hc
      simpa using hc)
  have hfilter := (threeLW_filter_cases (by omega) _
    ((card_filter_le hfinj _).trans (hcard (Fin.last m)).le) hlast
    (fun i _ hi ↦ hmid i hi) (Or.inl ⟨hm, hmid ⟨0, by omega⟩ (by dsimp only; omega)⟩)).1
    (hmid ⟨0, by omega⟩ (by dsimp only; omega))
  have h3 : ({⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩} :
      Finset (Fin (m + 3))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [Fin.ext_iff]
  have hlift := realizesModel_extend_three hfinj hfeq (hcard (Fin.last m)) h3 hfilter
  refine realizesModel_map_equiv hlift (equivExtend3LW m) fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · ext y
    simp only [liftExtend, Fin.lastCases_last, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, facets3LW_apply]
    have hy := y.2
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, hxy⟩
      have hxlt := x.2
      have hxy' := congrArg Fin.val hxy
      rw [equivExtend3LW_val] at hxy'
      rcases hx with rfl | ⟨r, hr, rfl⟩
      · simp only [Fin.val_last] at hxy'; split_ifs at hxy' <;>
          simp only [Fin.ext_iff, Fin.val_last] <;> omega
      · simp only [Fin.val_castSucc] at hxy'
        rcases hr with rfl | rfl | rfl <;>
          (dsimp only at hxy'; split_ifs at hxy' <;>
            simp only [Fin.ext_iff, Fin.val_last] <;> omega)
    · simp only [Fin.ext_iff, equivExtend3LW_val, Fin.val_last]
      rintro (hy1 | hy2 | hy3 | hy4)
      · exact ⟨⟨m, by omega⟩, Or.inr ⟨⟨m, by omega⟩, Or.inl rfl, rfl⟩,
          by dsimp only; split_ifs <;> omega⟩
      · exact ⟨Fin.last (m + 3), Or.inl rfl,
          by simp only [Fin.val_last]; split_ifs <;> omega⟩
      · exact ⟨⟨m + 1, by omega⟩, Or.inr ⟨⟨m + 1, by omega⟩, Or.inr (Or.inl rfl), rfl⟩,
          by dsimp only; split_ifs <;> omega⟩
      · exact ⟨⟨m + 2, by omega⟩, Or.inr ⟨⟨m + 2, by omega⟩, Or.inr (Or.inr rfl), rfl⟩,
          by dsimp only; split_ifs <;> omega⟩
  · ext y
    simp only [liftExtend, Fin.lastCases_castSucc, Finset.mem_image, facets3LW_apply,
      Finset.mem_insert, Finset.mem_singleton]
    have hj := j.2; have hy := y.2
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨r, hr, rfl⟩, hwy⟩
      have hwy' := congrArg Fin.val hwy
      rw [equivExtend3LW_val] at hwy'
      simp only [Fin.val_castSucc] at hwy'
      rcases hr with rfl | rfl | rfl | rfl <;>
        (dsimp only at hwy'; split_ifs at hwy' <;>
          simp only [Fin.ext_iff, Fin.val_castSucc] <;> omega)
    · simp only [Fin.ext_iff, equivExtend3LW_val, Fin.val_castSucc]
      rintro (hy1 | hy2 | hy3 | hy4)
      · exact ⟨⟨j.1, by omega⟩, ⟨⟨j.1, by omega⟩, Or.inl rfl, rfl⟩,
          by dsimp only; split_ifs <;> omega⟩
      · exact ⟨⟨j.1 + 1, by omega⟩, ⟨⟨j.1 + 1, by omega⟩, Or.inr (Or.inl rfl), rfl⟩,
          by dsimp only; split_ifs <;> omega⟩
      · exact ⟨⟨m + 1, by omega⟩, ⟨⟨m + 1, by omega⟩, Or.inr (Or.inr (Or.inl rfl)), rfl⟩,
          by dsimp only; split_ifs <;> omega⟩
      · exact ⟨⟨m + 2, by omega⟩, ⟨⟨m + 2, by omega⟩, Or.inr (Or.inr (Or.inr rfl)), rfl⟩,
          by dsimp only; split_ifs <;> omega⟩

/-- **Truncation Lemma 3.7 (model form)**: if a $3$-lineal shell with $k$ facets
has its first $m \ge 5$ facets realizing $3LW_m$, then all $k$ facets realize $3LW_k$. -/
theorem realizesModel_threeLW_of_init {V : Type*} [DecidableEq V] {k m : ℕ}
    {H : Fin k → Finset V} (hH : IsLinealShellFacets 3 k H)
    (hm5 : 5 ≤ m) (hmk : m ≤ k)
    (hinit : RealizesModel (fun i : Fin m ↦ H ⟨i.1, by omega⟩) (facets3LW m)) :
    RealizesModel H (facets3LW k) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
  induction d with
  | zero => exact hinit
  | succ d ih =>
    have hH's := isLinealShellFacets_iff.mp hH
    have hH_prev : IsLinealShellFacets 3 (m + d) (fun i : Fin (m + d) ↦ H i.castSucc) :=
      isLinealShellFacets_iff.mpr ⟨hH's.1, by omega,
        hH's.2.2.1.comp (Fin.castSucc_injective _), fun i ↦ hH's.2.2.2.1 i.castSucc,
        fun i j hij ↦ hH's.2.2.2.2 i.castSucc j.castSucc hij⟩
    have hH' : IsLinealShellFacets 3 ((m + d) + 1)
        (fun i : Fin ((m + d) + 1) ↦ H ⟨i.1, by omega⟩) :=
      isLinealShellFacets_iff.mpr ⟨hH's.1, by omega,
        fun i j hij ↦ Fin.ext (Fin.mk.inj (hH's.2.2.1 hij)),
        fun i ↦ hH's.2.2.2.1 _, fun i j hij ↦ hH's.2.2.2.2 _ _ hij⟩
    have hres := extend_facets3LW_of_five_le hH' (by omega)
      (ih hH_prev (Nat.le_add_right m d) hinit)
    convert hres using 1

/-- **Truncation Lemma 3.7**: any $3$-lineal shell whose first $m \ge 5$ facets
realize $3LW_m$ is isomorphic to $3LW_k$. -/
theorem spansShell_threeLW_of_realizesModel_init {V : Type*} [DecidableEq V] {k m : ℕ}
    {H : Fin k → Finset V} (hH : IsLinealShellFacets 3 k H)
    (hm5 : 5 ≤ m) (hmk : m ≤ k)
    (hinit : RealizesModel (fun i : Fin m ↦ H ⟨i.1, by omega⟩) (facets3LW m)) :
    SpansShell H (facets3LW k) :=
  spansShell_of_realizesModel (realizesModel_threeLW_of_init hH hm5 hmk hinit)

end TruncationLemma

/-! ### 3. Inductive classification of 3-lineal shells (Theorem 3.8) -/

section Classification3Lineal

private lemma base_3LW2 {V : Type*} [DecidableEq V] {H : Fin 2 → Finset V}
    (hH : IsLinealShellFacets 3 2 H) : RealizesModel H (facets3LW 2) := by
  obtain ⟨_, _, _, hcard, hinter⟩ := isLinealShellFacets_iff.mp hH
  obtain ⟨v₁, t, b, hv₁t, hv₁b, htb, h01_eq⟩ :=
    Finset.card_eq_three.mp (by simpa using hinter 0 1 (by decide))
  have hsub_inter : ({v₁, t, b} : Finset V) ⊆ H 0 ∩ H 1 := h01_eq ▸ Finset.Subset.refl _
  have h0_sub := hsub_inter.trans Finset.inter_subset_left
  have h1_sub := hsub_inter.trans Finset.inter_subset_right
  have h3 : ({v₁, t, b} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hv₁t, hv₁b]), Finset.card_pair htb]
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset h0_sub, hcard 0, h3])
  obtain ⟨v₂, hv₂⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset h1_sub, hcard 1, h3])
  obtain ⟨hv₀H0, hv₀not⟩ := Finset.mem_sdiff.mp (hv₀ ▸ Finset.mem_singleton_self v₀)
  obtain ⟨hv₂H1, hv₂not⟩ := Finset.mem_sdiff.mp (hv₂ ▸ Finset.mem_singleton_self v₂)
  have hv₀2 : v₀ ≠ v₂ := fun h ↦ hv₀not (h01_eq ▸ Finset.mem_inter.mpr ⟨hv₀H0, h ▸ hv₂H1⟩)
  have hH0 : H 0 = {v₀, v₁, t, b} := by
    rw [← Finset.sdiff_union_of_subset h0_sub, hv₀, Finset.singleton_union]
  have hH1 : H 1 = {v₁, v₂, t, b} := by
    rw [← Finset.sdiff_union_of_subset h1_sub, hv₂, Finset.singleton_union]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  let f : Fin 5 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => t | 4 => b
  refine realizesModel_iff.mpr ⟨f, fun a b' hab ↦ ?_, fun i ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₀not hv₂not
    fin_cases a <;> fin_cases b' <;>
      simp_all [f, hv₁t.symm, hv₁b.symm, htb.symm, hv₀2.symm, Ne.symm hv₀not.1,
        Ne.symm hv₀not.2.1, Ne.symm hv₀not.2.2, Ne.symm hv₂not.1, Ne.symm hv₂not.2.1,
        Ne.symm hv₂not.2.2]
  · fin_cases i
    · change H 0 = _; rw [hH0]; ext x; simp [facets3LW_apply, f]
    · change H 1 = _; rw [hH1]; ext x; simp [facets3LW_apply, f]

private lemma lin3_all_inter {k m : ℕ} {V : Type*} [DecidableEq V]
    {H : Fin (k + 1) → Finset V} (hH : IsLinealShellFacets 3 (k + 1) H)
    {M : Fin k → Finset (Fin m)} {f : Fin m → V}
    (hfinj : Function.Injective f) (hfeq : ∀ i : Fin k, H i.castSucc = (M i).image f) :
    ∀ i : Fin k, ((Finset.univ.filter fun r : Fin m ↦ f r ∈ H (Fin.last k)) ∩ M i).card =
      if k = i.1 + 1 then 3 else 2 := fun i ↦
  filter_inter_card_eq hfinj hfeq
    ((isLinealShellFacets_iff.mp hH).2.2.2.2 i.castSucc (Fin.last k) (by simp))

/-- Number of set bits among the lowest `n` bits of `u`. -/
@[expose] def popCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, u => (if u.testBit n then 1 else 0) + popCount n u

/-- Binary-tree range check verifying `p u = true` for `lo ≤ u < lo + 2 ^ d`. -/
@[expose] def checkRange (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => p lo
  | d + 1, lo => checkRange p d lo && checkRange p d (lo + 2 ^ d)

private lemma checkRange_true {p : ℕ → Bool} :
    ∀ (d lo : ℕ), checkRange p d lo = true → ∀ u : ℕ, lo ≤ u → u < lo + 2 ^ d → p u = true
  | 0, lo, h, u, hlo, hhi => by
    have hu : u = lo := by omega
    rw [hu]; exact h
  | d + 1, lo, h, u, hlo, hhi => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hmid : u < lo + 2 ^ d
    · exact checkRange_true d lo h.1 u hlo hmid
    · exact checkRange_true d (lo + 2 ^ d) h.2 u (by omega) (by rw [Nat.pow_succ] at hhi; omega)

/-- Encode a Boolean predicate on `Fin n` as a natural-number bitmask. -/
@[expose] def maskOfPred : ∀ (n : ℕ), (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, p => (if p ⟨n, by omega⟩ then 2 ^ n else 0) + maskOfPred n (fun i ↦ p i.castSucc)

/-- Encode a finite subset `T : Finset (Fin n)` as a natural-number bitmask. -/
@[expose] def maskOfFinset {n : ℕ} (T : Finset (Fin n)) : ℕ :=
  maskOfPred n (fun x ↦ decide (x ∈ T))

private lemma maskOfPred_lt : ∀ (n : ℕ) (p : Fin n → Bool), maskOfPred n p < 2 ^ n
  | 0, _ => by simp [maskOfPred]
  | n + 1, p => by
    have ih := maskOfPred_lt n (fun i ↦ p i.castSucc)
    simp only [maskOfPred, Nat.pow_succ']; split_ifs <;> omega

private lemma testBit_two_pow_add_of_lt {n m : ℕ} (hm : m < 2 ^ n) :
    (2 ^ n + m).testBit n = true := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv : (2 ^ n + m) / 2 ^ n = 1 + m / 2 ^ n := by
    rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos n)]; omega
  rw [hdiv, Nat.div_eq_of_lt hm]; norm_num

private lemma testBit_two_pow_add_of_gt {n k m : ℕ} (hk : k < n) :
    (2 ^ n + m).testBit k = m.testBit k := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - k - 1, by omega⟩
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (k + 1 + d) = 2 ^ d * 2 * 2 ^ k := by rw [Nat.pow_add, Nat.pow_add, pow_one]; ring
  rw [hpow, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
  simp only [Nat.one_and_eq_mod_two, Nat.add_mul_mod_self_right]

private lemma testBit_maskOfPred : ∀ (n : ℕ) (p : Fin n → Bool) (i : Fin n),
    (maskOfPred n p).testBit i.1 = p i
  | 0, _, i => Fin.elim0 i
  | n + 1, p, i => by
    simp only [maskOfPred]
    by_cases hi : i.1 = n
    · have hieq : i = ⟨n, by omega⟩ := Fin.ext hi
      rw [hieq]
      have hlt := maskOfPred_lt n (fun j ↦ p j.castSucc)
      by_cases hp : p ⟨n, by omega⟩ = true
      · simp [hp, testBit_two_pow_add_of_lt hlt]
      · have hpf : p ⟨n, by omega⟩ = false := Bool.eq_false_iff.mpr hp
        simp [hpf, Nat.testBit_lt_two_pow hlt]
    · have hilt : i.1 < n := by have := i.2; omega
      have hieq : i = (⟨i.1, hilt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hieq]
      have ih := testBit_maskOfPred n (fun j ↦ p j.castSucc) ⟨i.1, hilt⟩
      by_cases hp : p ⟨n, by omega⟩ = true
      · simp [hp, testBit_two_pow_add_of_gt hilt, ih]
      · have hpf : p ⟨n, by omega⟩ = false := Bool.eq_false_iff.mpr hp
        simp [hpf, ih]

private lemma popCount_eq_sum : ∀ (n u : ℕ),
    popCount n u = ∑ x : Fin n, if u.testBit x.1 then 1 else 0
  | 0, _ => rfl
  | n + 1, u => by
    rw [popCount, Fin.sum_univ_castSucc, popCount_eq_sum n u]
    simp only [Fin.val_last, Fin.val_castSucc]; omega

private lemma popCount_maskOfFinset {n : ℕ} (T : Finset (Fin n)) :
    popCount n (maskOfFinset T) = T.card := by
  rw [popCount_eq_sum, ← Finset.card_filter]
  congr 1; ext x; simp [maskOfFinset, testBit_maskOfPred]

private lemma popCount_and_maskOfFinset {n : ℕ} (T S : Finset (Fin n)) :
    popCount n (maskOfFinset T &&& maskOfFinset S) = (T ∩ S).card := by
  rw [popCount_eq_sum, ← Finset.card_filter]
  congr 1; ext x; simp [maskOfFinset, Nat.testBit_and, testBit_maskOfPred]

private lemma eq_of_maskOfFinset_eq {n : ℕ} {T A : Finset (Fin n)}
    (h : maskOfFinset T = maskOfFinset A) : T = A := by
  ext x
  have hx := congrArg (fun m ↦ m.testBit x.1) h
  simpa [maskOfFinset, testBit_maskOfPred] using hx

/-- Exhaustive bitmask check establishing `T ∈ ans` for all `T : Finset (Fin n)` of size `≤ 4`
satisfying `(T ∩ M i).card = target i`. -/
theorem finset_mask_check {k n : ℕ} (M : Fin k → Finset (Fin n))
    (target : Fin k → ℕ) (ans : List (Finset (Fin n))) (T : Finset (Fin n)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin k, (T ∩ M i).card = target i)
    (hcheck : checkRange (fun u ↦
      !(popCount n u ≤ 4) ||
      !((List.finRange k).all fun i ↦ popCount n (u &&& maskOfFinset (M i)) == target i) ||
      (ans.map maskOfFinset).contains u) n 0 = true) :
    T ∈ ans := by
  have hlt : maskOfFinset T < 0 + 2 ^ n := by
    rw [Nat.zero_add]; exact maskOfPred_lt n (fun x ↦ decide (x ∈ T))
  have hp := checkRange_true n 0 hcheck (maskOfFinset T) (Nat.zero_le _) hlt
  have h1 : popCount n (maskOfFinset T) ≤ 4 := by rwa [popCount_maskOfFinset]
  have h2 : ((List.finRange k).all fun i ↦
      popCount n (maskOfFinset T &&& maskOfFinset (M i)) == target i) = true := by
    rw [List.all_eq_true]; intro i _
    rw [beq_iff_eq, popCount_and_maskOfFinset]; exact hall i
  simp only [h1, decide_true, Bool.not_true, Bool.false_or, h2] at hp
  obtain ⟨A, hA, hmask⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
  exact eq_of_maskOfFinset_eq hmask.symm ▸ hA

/-- Specialized single-solution bitmask check `T = A`. -/
theorem finset_mask_one {k n : ℕ} (M : Fin k → Finset (Fin n))
    (target : Fin k → ℕ) (A : Finset (Fin n))
    (hcheck : checkRange (fun u ↦
      !(popCount n u ≤ 4) ||
      !((List.finRange k).all fun i ↦ popCount n (u &&& maskOfFinset (M i)) == target i) ||
      ([A].map maskOfFinset).contains u) n 0 = true)
    (T : Finset (Fin n)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin k, (T ∩ M i).card = target i) : T = A :=
  List.mem_singleton.mp (finset_mask_check M target [A] T hc hall hcheck)

/-- Specialized zero-solution bitmask check deriving `False`. -/
theorem finset_mask_nil {k n : ℕ} (M : Fin k → Finset (Fin n)) (target : Fin k → ℕ)
    (hcheck : checkRange (fun u ↦
      !(popCount n u ≤ 4) ||
      !((List.finRange k).all fun i ↦ popCount n (u &&& maskOfFinset (M i)) == target i) ||
      (([] : List (Finset (Fin n))).map maskOfFinset).contains u) n 0 = true)
    (T : Finset (Fin n)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin k, (T ∩ M i).card = target i) : False := by
  have hm := finset_mask_check M target [] T hc hall hcheck; cases hm

private lemma ext_3LW2_candidates (T : Finset (Fin 5)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 2, (T ∩ facets3LW 2 i).card = if 2 = i.1 + 1 then 3 else 2) :
    T = {1, 2, 3} ∨ T = {1, 2, 4} ∨ T = {2, 3, 4} := by
  simpa using finset_mask_check (facets3LW 2) (fun i ↦ if 2 = i.1 + 1 then 3 else 2)
    [{1, 2, 3}, {1, 2, 4}, {2, 3, 4}] T hc hall (by decide)

private lemma ext_3LW3_candidates (T : Finset (Fin 6)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 3, (T ∩ facets3LW 3 i).card = if 3 = i.1 + 1 then 3 else 2) :
    T = {3, 4, 5} ∨ T = {0, 2, 3, 4} ∨ T = {0, 2, 3, 5} := by
  simpa using finset_mask_check (facets3LW 3) (fun i ↦ if 3 = i.1 + 1 then 3 else 2)
    [{3, 4, 5}, {0, 2, 3, 4}, {0, 2, 3, 5}] T hc hall (by decide)

private lemma ext_3LW4_candidates (T : Finset (Fin 7)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 4, (T ∩ facets3LW 4 i).card = if 4 = i.1 + 1 then 3 else 2) :
    T = {4, 5, 6} ∨ T = {1, 3, 4, 5} ∨ T = {1, 3, 4, 6} := by
  simpa using finset_mask_check (facets3LW 4) (fun i ↦ if 4 = i.1 + 1 then 3 else 2)
    [{4, 5, 6}, {1, 3, 4, 5}, {1, 3, 4, 6}] T hc hall (by decide)

private lemma ext_3LE4_candidates (T : Finset (Fin 6)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 4, (T ∩ facets3LE4Fin i).card = if 4 = i.1 + 1 then 3 else 2) :
    T = {0, 3, 5} ∨ T = {0, 1, 3, 4} := by
  simpa using finset_mask_check facets3LE4Fin (fun i ↦ if 4 = i.1 + 1 then 3 else 2)
    [{0, 3, 5}, {0, 1, 3, 4}] T hc hall (by decide)
private lemma ext_3LE5_candidates (T : Finset (Fin 7)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 5, (T ∩ facets3LE5Fin i).card = if 5 = i.1 + 1 then 3 else 2) :
    T = {0, 2, 3, 5} :=
  finset_mask_one facets3LE5Fin (fun i ↦ if 5 = i.1 + 1 then 3 else 2)
    {0, 2, 3, 5} (by decide) T hc hall
private lemma ext_3LE5_rev_candidates (T : Finset (Fin 7)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 5,
      (T ∩ (facets3LE5Fin ∘ Fin.rev) i).card = if 5 = i.1 + 1 then 3 else 2) :
    T = {0, 2, 6} :=
  finset_mask_one (facets3LE5Fin ∘ Fin.rev) (fun i ↦ if 5 = i.1 + 1 then 3 else 2)
    {0, 2, 6} (by decide) T hc hall
private lemma ext_LS5_impossible (T : Finset (Fin 6)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 5, (T ∩ facetsLS5 i).card = if 5 = i.1 + 1 then 3 else 2) : False :=
  finset_mask_nil facetsLS5 (fun i ↦ if 5 = i.1 + 1 then 3 else 2) (by decide) T hc hall
private lemma ext_3LE6_candidates (T : Finset (Fin 8)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 6, (T ∩ facets3LE6OrdFin i).card = if 6 = i.1 + 1 then 3 else 2) :
    T = {0, 2, 3, 5} :=
  finset_mask_one facets3LE6OrdFin (fun i ↦ if 6 = i.1 + 1 then 3 else 2)
    {0, 2, 3, 5} (by decide) T hc hall
private lemma ext_3LE6_rev_candidates (T : Finset (Fin 8)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 6,
      (T ∩ (facets3LE6OrdFin ∘ Fin.rev) i).card = if 6 = i.1 + 1 then 3 else 2) :
    T = {0, 2, 3, 6} :=
  finset_mask_one (facets3LE6OrdFin ∘ Fin.rev) (fun i ↦ if 6 = i.1 + 1 then 3 else 2)
    {0, 2, 3, 6} (by decide) T hc hall
private lemma ext_LF6_candidates (T : Finset (Fin 7)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 6, (T ∩ facetsLF6 i).card = if 6 = i.1 + 1 then 3 else 2) :
    T = {0, 4, 6} :=
  finset_mask_one facetsLF6 (fun i ↦ if 6 = i.1 + 1 then 3 else 2)
    {0, 4, 6} (by decide) T hc hall
private lemma ext_LF7_impossible (T : Finset (Fin 8)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 7, (T ∩ facetsLF7 i).card = if 7 = i.1 + 1 then 3 else 2) : False :=
  finset_mask_nil facetsLF7 (fun i ↦ if 7 = i.1 + 1 then 3 else 2) (by decide) T hc hall
private lemma ext_LF7_rev_candidates (T : Finset (Fin 8)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 7, (T ∩ (facetsLF7 ∘ Fin.rev) i).card = if 7 = i.1 + 1 then 3 else 2) :
    T = {0, 2, 6} :=
  finset_mask_one (facetsLF7 ∘ Fin.rev) (fun i ↦ if 7 = i.1 + 1 then 3 else 2)
    {0, 2, 6} (by decide) T hc hall
private lemma ext_LF8_impossible (T : Finset (Fin 9)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 8, (T ∩ facetsLF8 i).card = if 8 = i.1 + 1 then 3 else 2) : False :=
  finset_mask_nil facetsLF8 (fun i ↦ if 8 = i.1 + 1 then 3 else 2) (by decide) T hc hall
private lemma ext_LF8_rev_impossible (T : Finset (Fin 9)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 8, (T ∩ (facetsLF8 ∘ Fin.rev) i).card = if 8 = i.1 + 1 then 3 else 2) :
    False :=
  finset_mask_nil (facetsLF8 ∘ Fin.rev) (fun i ↦ if 8 = i.1 + 1 then 3 else 2) (by decide) T hc hall
/-- Construct an explicit self-equivalence `Fin n ≃ Fin n` from inverse functions. -/
@[expose] def permOfList {n : ℕ} (toL invL : Fin n → Fin n)
    (h1 : ∀ i : Fin n, invL (toL i) = i) (h2 : ∀ i : Fin n, toL (invL i) = i) : Fin n ≃ Fin n :=
  { toFun := toL, invFun := invL, left_inv := h1, right_inv := h2 }

private lemma extend_3LW2_to_3LW3 {V : Type*} [DecidableEq V] {H : Fin 3 → Finset V}
    (hH : IsLinealShellFacets 3 3 H)
    (hinit : RealizesModel (fun i : Fin 2 ↦ H i.castSucc) (facets3LW 2)) :
    RealizesModel H (facets3LW 3) := by
  obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp hinit
  have hcard2 := (isLinealShellFacets_iff.mp hH).2.2.2.1 2
  rcases ext_3LW2_candidates _ ((card_filter_le hfinj _).trans hcard2.le)
    (lin3_all_inter hH hfinj hfeq) with hT | hT | hT
  · exact realizesModel_map_equiv
      (realizesModel_extend_three hfinj hfeq hcard2 (by decide) hT)
      (permOfList ![0, 4, 2, 5, 1, 3] ![0, 4, 2, 5, 1, 3] (by decide) (by decide)) (by decide)
  · exact realizesModel_map_equiv
      (realizesModel_extend_three hfinj hfeq hcard2 (by decide) hT)
      (permOfList ![0, 4, 2, 1, 5, 3] ![0, 3, 2, 5, 1, 4] (by decide) (by decide)) (by decide)
  · exact realizesModel_map_equiv
      (realizesModel_extend_three hfinj hfeq hcard2 (by decide) hT)
      (permOfList ![0, 1, 2, 4, 5, 3] ![0, 1, 2, 5, 3, 4] (by decide) (by decide)) (by decide)

private lemma extend_3LW3_step {V : Type*} [DecidableEq V] {H : Fin 4 → Finset V}
    (hH : IsLinealShellFacets 3 4 H)
    (hinit : RealizesModel (fun i : Fin 3 ↦ H i.castSucc) (facets3LW 3)) :
    RealizesModel H (facets3LW 4) ∨ RealizesModel H facets3LE4Fin := by
  obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp hinit
  have hcard3 := (isLinealShellFacets_iff.mp hH).2.2.2.1 3
  rcases ext_3LW3_candidates _ ((card_filter_le hfinj _).trans hcard3.le)
    (lin3_all_inter hH hfinj hfeq) with hT | hT | hT
  · exact Or.inl (realizesModel_map_equiv
      (realizesModel_extend_three hfinj hfeq hcard3 (by decide) hT)
      (permOfList ![0, 1, 2, 3, 5, 6, 4] ![0, 1, 2, 3, 6, 4, 5] (by decide) (by decide))
      (by decide))
  · exact Or.inr (realizesModel_map_equiv
      (realizesModel_extend_four hfinj hfeq hcard3 (by decide) hT)
      (permOfList ![0, 1, 3, 4, 5, 2] ![0, 1, 5, 2, 3, 4] (by decide) (by decide)) (by decide))
  · exact Or.inr (realizesModel_map_equiv
      (realizesModel_extend_four hfinj hfeq hcard3 (by decide) hT)
      (permOfList ![0, 1, 3, 4, 2, 5] ![0, 1, 4, 2, 3, 5] (by decide) (by decide)) (by decide))

private lemma extend_3LW4_step {V : Type*} [DecidableEq V] {H : Fin 5 → Finset V}
    (hH : IsLinealShellFacets 3 5 H)
    (hinit : RealizesModel (fun i : Fin 4 ↦ H i.castSucc) (facets3LW 4)) :
    RealizesModel H (facets3LW 5) ∨ RealizesModel H (facets3LE5Fin ∘ Fin.rev) := by
  obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp hinit
  have hcard4 := (isLinealShellFacets_iff.mp hH).2.2.2.1 4
  rcases ext_3LW4_candidates _ ((card_filter_le hfinj _).trans hcard4.le)
    (lin3_all_inter hH hfinj hfeq) with hT | hT | hT
  · exact Or.inl (realizesModel_map_equiv
      (realizesModel_extend_three hfinj hfeq hcard4 (by decide) hT)
      (permOfList ![0, 1, 2, 3, 4, 6, 7, 5] ![0, 1, 2, 3, 4, 7, 5, 6] (by decide) (by decide))
      (by decide))
  · exact Or.inr (realizesModel_map_equiv
      (realizesModel_extend_four hfinj hfeq hcard4 (by decide) hT)
      (permOfList ![5, 0, 4, 2, 1, 6, 3] ![1, 4, 3, 6, 2, 0, 5] (by decide) (by decide))
      (by decide))
  · exact Or.inr (realizesModel_map_equiv
      (realizesModel_extend_four hfinj hfeq hcard4 (by decide) hT)
      (permOfList ![5, 0, 4, 2, 1, 3, 6] ![1, 4, 3, 5, 2, 0, 6] (by decide) (by decide))
      (by decide))

private lemma extend_3LE4_step {V : Type*} [DecidableEq V] {H : Fin 5 → Finset V}
    (hH : IsLinealShellFacets 3 5 H)
    (hinit : RealizesModel (fun i : Fin 4 ↦ H i.castSucc) facets3LE4Fin) :
    RealizesModel H facets3LE5Fin ∨ RealizesModel H facetsLS5 := by
  obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp hinit
  have hcard4 := (isLinealShellFacets_iff.mp hH).2.2.2.1 4
  rcases ext_3LE4_candidates _ ((card_filter_le hfinj _).trans hcard4.le)
    (lin3_all_inter hH hfinj hfeq) with hT | hT
  · exact Or.inl (realizesModel_map_equiv
      (realizesModel_extend_three hfinj hfeq hcard4 (by decide) hT)
      (permOfList ![0, 1, 2, 3, 4, 6, 5] ![0, 1, 2, 3, 4, 6, 5] (by decide) (by decide))
      (by decide))
  · exact Or.inr (realizesModel_map_equiv
      (realizesModel_extend_four hfinj hfeq hcard4 (by decide) hT)
      (permOfList ![3, 0, 1, 5, 2, 4] ![1, 2, 4, 0, 5, 3] (by decide) (by decide)) (by decide))

private lemma extend_five_step {V : Type*} [DecidableEq V] {H : Fin 6 → Finset V}
    (hH : IsLinealShellFacets 3 6 H)
    (hinit : RealizesModel (fun i : Fin 5 ↦ H i.castSucc) (facets3LW 5) ∨
      RealizesModel (fun i : Fin 5 ↦ H i.castSucc) facets3LE5Fin ∨
      RealizesModel (fun i : Fin 5 ↦ H i.castSucc) (facets3LE5Fin ∘ Fin.rev) ∨
      RealizesModel (fun i : Fin 5 ↦ H i.castSucc) facetsLS5) :
    RealizesModel H (facets3LW 6) ∨ RealizesModel H facets3LE6OrdFin ∨
      RealizesModel H (facets3LE6OrdFin ∘ Fin.rev) ∨ RealizesModel H facetsLF6 := by
  have hcard := (isLinealShellFacets_iff.mp hH).2.2.2.1
  rcases hinit with h1 | h2 | h3 | h4
  · exact Or.inl (extend_facets3LW_of_five_le hH (by decide) h1)
  · obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    have hT := ext_3LE5_candidates _ ((card_filter_le hfinj _).trans (hcard 5).le)
      (lin3_all_inter hH hfinj hfeq)
    exact Or.inr (Or.inr (Or.inr (realizesModel_map_equiv
      (realizesModel_extend_four hfinj hfeq (hcard 5) (by decide) hT)
      (permOfList ![6, 1, 0, 4, 3, 5, 2] ![2, 1, 6, 4, 3, 5, 0] (by decide) (by decide))
      (by decide))))
  · obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h3
    have hT := ext_3LE5_rev_candidates _ ((card_filter_le hfinj _).trans (hcard 5).le)
      (lin3_all_inter hH hfinj hfeq)
    exact Or.inr (Or.inr (Or.inl (realizesModel_map_equiv
      (realizesModel_extend_three hfinj hfeq (hcard 5) (by decide) hT)
      (permOfList ![0, 1, 2, 3, 4, 5, 7, 6] ![0, 1, 2, 3, 4, 5, 7, 6] (by decide) (by decide))
      (by decide))))
  · obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h4
    exact False.elim (ext_LS5_impossible _ ((card_filter_le hfinj _).trans (hcard 5).le)
      (lin3_all_inter hH hfinj hfeq))

private lemma extend_six_step {V : Type*} [DecidableEq V] {H : Fin 7 → Finset V}
    (hH : IsLinealShellFacets 3 7 H)
    (hinit : RealizesModel (fun i : Fin 6 ↦ H i.castSucc) (facets3LW 6) ∨
      RealizesModel (fun i : Fin 6 ↦ H i.castSucc) facets3LE6OrdFin ∨
      RealizesModel (fun i : Fin 6 ↦ H i.castSucc) (facets3LE6OrdFin ∘ Fin.rev) ∨
      RealizesModel (fun i : Fin 6 ↦ H i.castSucc) facetsLF6) :
    RealizesModel H (facets3LW 7) ∨ RealizesModel H facetsLF7 ∨
      RealizesModel H (facetsLF7 ∘ Fin.rev) := by
  have hcard := (isLinealShellFacets_iff.mp hH).2.2.2.1
  rcases hinit with h1 | h2 | h3 | h4
  · exact Or.inl (extend_facets3LW_of_five_le hH (by decide) h1)
  · obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    have hT := ext_3LE6_candidates _ ((card_filter_le hfinj _).trans (hcard 6).le)
      (lin3_all_inter hH hfinj hfeq)
    exact Or.inr (Or.inr (realizesModel_map_equiv
      (realizesModel_extend_four hfinj hfeq (hcard 6) (by decide) hT)
      (permOfList ![0, 5, 6, 2, 3, 1, 7, 4] ![0, 5, 3, 4, 7, 1, 2, 6] (by decide) (by decide))
      (by decide)))
  · obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h3
    have hT := ext_3LE6_rev_candidates _ ((card_filter_le hfinj _).trans (hcard 6).le)
      (lin3_all_inter hH hfinj hfeq)
    exact Or.inr (Or.inr (realizesModel_map_equiv
      (realizesModel_extend_four hfinj hfeq (hcard 6) (by decide) hT)
      (permOfList ![0, 3, 2, 6, 5, 7, 1, 4] ![0, 6, 2, 1, 7, 4, 3, 5] (by decide) (by decide))
      (by decide)))
  · obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h4
    have hT := ext_LF6_candidates _ ((card_filter_le hfinj _).trans (hcard 6).le)
      (lin3_all_inter hH hfinj hfeq)
    exact Or.inr (Or.inl (realizesModel_map_equiv
      (realizesModel_extend_three hfinj hfeq (hcard 6) (by decide) hT)
      (permOfList ![0, 1, 2, 3, 4, 5, 6, 7] ![0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide))
      (by decide)))

private lemma extend_seven_step {V : Type*} [DecidableEq V] {H : Fin 8 → Finset V}
    (hH : IsLinealShellFacets 3 8 H)
    (hinit : RealizesModel (fun i : Fin 7 ↦ H i.castSucc) (facets3LW 7) ∨
      RealizesModel (fun i : Fin 7 ↦ H i.castSucc) facetsLF7 ∨
      RealizesModel (fun i : Fin 7 ↦ H i.castSucc) (facetsLF7 ∘ Fin.rev)) :
    RealizesModel H (facets3LW 8) ∨ RealizesModel H facetsLF8 ∨
      RealizesModel H (facetsLF8 ∘ Fin.rev) := by
  have hcard := (isLinealShellFacets_iff.mp hH).2.2.2.1
  rcases hinit with h1 | h2 | h3
  · exact Or.inl (extend_facets3LW_of_five_le hH (by decide) h1)
  · obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    exact False.elim (ext_LF7_impossible _ ((card_filter_le hfinj _).trans (hcard 7).le)
      (lin3_all_inter hH hfinj hfeq))
  · obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h3
    have hT := ext_LF7_rev_candidates _ ((card_filter_le hfinj _).trans (hcard 7).le)
      (lin3_all_inter hH hfinj hfeq)
    exact Or.inr (Or.inr (realizesModel_map_equiv
      (realizesModel_extend_three hfinj hfeq (hcard 7) (by decide) hT)
      (permOfList ![0, 1, 2, 3, 4, 5, 6, 7, 8] ![0, 1, 2, 3, 4, 5, 6, 7, 8] (by decide) (by decide))
      (by decide)))

private lemma extend_eight_step {V : Type*} [DecidableEq V] {H : Fin 9 → Finset V}
    (hH : IsLinealShellFacets 3 9 H)
    (hinit : RealizesModel (fun i : Fin 8 ↦ H i.castSucc) (facets3LW 8) ∨
      RealizesModel (fun i : Fin 8 ↦ H i.castSucc) facetsLF8 ∨
      RealizesModel (fun i : Fin 8 ↦ H i.castSucc) (facetsLF8 ∘ Fin.rev)) :
    RealizesModel H (facets3LW 9) := by
  have hcard := (isLinealShellFacets_iff.mp hH).2.2.2.1
  rcases hinit with h1 | h2 | h3
  · exact extend_facets3LW_of_five_le hH (by decide) h1
  · obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    exact False.elim (ext_LF8_impossible _ ((card_filter_le hfinj _).trans (hcard 8).le)
      (lin3_all_inter hH hfinj hfeq))
  · obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h3
    exact False.elim (ext_LF8_rev_impossible _ ((card_filter_le hfinj _).trans (hcard 8).le)
      (lin3_all_inter hH hfinj hfeq))

/-- Ordered normal-form model realization for a $3$-lineal shell facet sequence. -/
def OrderedModel3L {V : Type*} [DecidableEq V] (k : ℕ) (H : Fin k → Finset V) : Prop :=
  RealizesModel H (facets3LW k) ∨
    (∃ hk : k = 4, RealizesModel H (fun i : Fin k ↦ facets3LE4Fin ⟨i.1, by omega⟩)) ∨
    (∃ hk : k = 5,
      RealizesModel H (fun i : Fin k ↦ facets3LE5Fin ⟨i.1, by omega⟩) ∨
      RealizesModel H (fun i : Fin k ↦ (facets3LE5Fin ∘ Fin.rev) ⟨i.1, by omega⟩) ∨
      RealizesModel H (fun i : Fin k ↦ facetsLS5 ⟨i.1, by omega⟩)) ∨
    (∃ hk : k = 6,
      RealizesModel H (fun i : Fin k ↦ facets3LE6OrdFin ⟨i.1, by omega⟩) ∨
      RealizesModel H (fun i : Fin k ↦ (facets3LE6OrdFin ∘ Fin.rev) ⟨i.1, by omega⟩) ∨
      RealizesModel H (fun i : Fin k ↦ facetsLF6 ⟨i.1, by omega⟩)) ∨
    (∃ hk : k = 7,
      RealizesModel H (fun i : Fin k ↦ facetsLF7 ⟨i.1, by omega⟩) ∨
      RealizesModel H (fun i : Fin k ↦ (facetsLF7 ∘ Fin.rev) ⟨i.1, by omega⟩)) ∨
    (∃ hk : k = 8,
      RealizesModel H (fun i : Fin k ↦ facetsLF8 ⟨i.1, by omega⟩) ∨
      RealizesModel H (fun i : Fin k ↦ (facetsLF8 ∘ Fin.rev) ⟨i.1, by omega⟩))

/-- Characterization of `OrderedModel3L k H`. -/
theorem orderedModel3L_iff {V : Type*} [DecidableEq V] {k : ℕ} {H : Fin k → Finset V} :
    OrderedModel3L k H ↔
      RealizesModel H (facets3LW k) ∨
        (∃ hk : k = 4, RealizesModel H (fun i : Fin k ↦ facets3LE4Fin ⟨i.1, by omega⟩)) ∨
        (∃ hk : k = 5,
          RealizesModel H (fun i : Fin k ↦ facets3LE5Fin ⟨i.1, by omega⟩) ∨
          RealizesModel H (fun i : Fin k ↦ (facets3LE5Fin ∘ Fin.rev) ⟨i.1, by omega⟩) ∨
          RealizesModel H (fun i : Fin k ↦ facetsLS5 ⟨i.1, by omega⟩)) ∨
        (∃ hk : k = 6,
          RealizesModel H (fun i : Fin k ↦ facets3LE6OrdFin ⟨i.1, by omega⟩) ∨
          RealizesModel H (fun i : Fin k ↦ (facets3LE6OrdFin ∘ Fin.rev) ⟨i.1, by omega⟩) ∨
          RealizesModel H (fun i : Fin k ↦ facetsLF6 ⟨i.1, by omega⟩)) ∨
        (∃ hk : k = 7,
          RealizesModel H (fun i : Fin k ↦ facetsLF7 ⟨i.1, by omega⟩) ∨
          RealizesModel H (fun i : Fin k ↦ (facetsLF7 ∘ Fin.rev) ⟨i.1, by omega⟩)) ∨
        (∃ hk : k = 8,
          RealizesModel H (fun i : Fin k ↦ facetsLF8 ⟨i.1, by omega⟩) ∨
          RealizesModel H (fun i : Fin k ↦ (facetsLF8 ∘ Fin.rev) ⟨i.1, by omega⟩)) := by
  rfl

private lemma isLinealShellFacets_init3 {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin (k + 1) → Finset V} (hH : IsLinealShellFacets 3 (k + 1) H) (hk : 2 ≤ k) :
    IsLinealShellFacets 3 k (fun i : Fin k ↦ H i.castSucc) :=
  let h := isLinealShellFacets_iff.mp hH
  isLinealShellFacets_iff.mpr
    ⟨h.1, hk, h.2.2.1.comp (Fin.castSucc_injective _), fun i ↦ h.2.2.2.1 i.castSucc,
      fun i j hij ↦ h.2.2.2.2 i.castSucc j.castSucc hij⟩

/-- Every $3$-lineal shell facet sequence realizes one of the canonical ordered $3$-lineal models
(or its reversal). -/
theorem orderedModel3L_of_isLinealShellFacets {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsLinealShellFacets 3 k H) : OrderedModel3L k H := by
  have hk2 : 2 ≤ k := (isLinealShellFacets_iff.mp hH).2.1
  induction k with
  | zero => omega
  | succ m ih =>
    rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ 9 ≤ m by
      omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hm9
    · exact Or.inl (base_3LW2 hH)
    · exact Or.inl (extend_3LW2_to_3LW3 hH (base_3LW2 (isLinealShellFacets_init3 hH (by omega))))
    · rcases extend_3LW3_step hH (extend_3LW2_to_3LW3 (isLinealShellFacets_init3 hH (by omega))
        (base_3LW2 (isLinealShellFacets_init3 (isLinealShellFacets_init3 hH (by omega))
          (by omega)))) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨rfl, h2⟩)
    · rcases ih (isLinealShellFacets_init3 hH (by omega)) (by omega) with
        h1 | ⟨_, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try omega
      · rcases extend_3LW4_step hH h1 with h1' | h2'
        · exact Or.inl h1'
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl h2')⟩))
      · rcases extend_3LE4_step hH h2 with h1' | h2'
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl h1'⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr h2')⟩))
    · have h5' : RealizesModel (fun i : Fin 5 ↦ H i.castSucc) (facets3LW 5) ∨
          RealizesModel (fun i : Fin 5 ↦ H i.castSucc) facets3LE5Fin ∨
          RealizesModel (fun i : Fin 5 ↦ H i.castSucc) (facets3LE5Fin ∘ Fin.rev) ∨
          RealizesModel (fun i : Fin 5 ↦ H i.castSucc) facetsLS5 := by
        rcases ih (isLinealShellFacets_init3 hH (by omega)) (by omega) with
          h1 | ⟨_, _⟩ | ⟨_, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
          first | exact Or.inl h1 | exact Or.inr h2 | omega
      rcases extend_five_step hH h5' with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl h3)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr h4)⟩)))
    · have h6' : RealizesModel (fun i : Fin 6 ↦ H i.castSucc) (facets3LW 6) ∨
          RealizesModel (fun i : Fin 6 ↦ H i.castSucc) facets3LE6OrdFin ∨
          RealizesModel (fun i : Fin 6 ↦ H i.castSucc) (facets3LE6OrdFin ∘ Fin.rev) ∨
          RealizesModel (fun i : Fin 6 ↦ H i.castSucc) facetsLF6 := by
        rcases ih (isLinealShellFacets_init3 hH (by omega)) (by omega) with
          h1 | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
          first | exact Or.inl h1 | exact Or.inr h2 | omega
      rcases extend_six_step hH h6' with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl h2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr h3⟩))))
    · have h7' : RealizesModel (fun i : Fin 7 ↦ H i.castSucc) (facets3LW 7) ∨
          RealizesModel (fun i : Fin 7 ↦ H i.castSucc) facetsLF7 ∨
          RealizesModel (fun i : Fin 7 ↦ H i.castSucc) (facetsLF7 ∘ Fin.rev) := by
        rcases ih (isLinealShellFacets_init3 hH (by omega)) (by omega) with
          h1 | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, h2⟩ | ⟨_, _⟩ <;>
          first | exact Or.inl h1 | exact Or.inr h2 | omega
      rcases extend_seven_step hH h7' with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr h3⟩))))
    · have h8' : RealizesModel (fun i : Fin 8 ↦ H i.castSucc) (facets3LW 8) ∨
          RealizesModel (fun i : Fin 8 ↦ H i.castSucc) facetsLF8 ∨
          RealizesModel (fun i : Fin 8 ↦ H i.castSucc) (facetsLF8 ∘ Fin.rev) := by
        rcases ih (isLinealShellFacets_init3 hH (by omega)) (by omega) with
          h1 | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, h2⟩ <;>
          first | exact Or.inl h1 | exact Or.inr h2 | omega
      exact Or.inl (extend_eight_step hH h8')
    · rcases ih (isLinealShellFacets_init3 hH (by omega)) (by omega) with
        h1 | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        first | exact Or.inl (extend_facets3LW_of_five_le hH (by omega) h1) | omega

/-- **Truncation Lemma 3.7 (initial-prefix `SpansShell` form)**: if a
$3$-lineal shell has its first $m \ge 5$ facets isomorphic to $3LW_m$, then it is isomorphic to
$3LW_k$. -/
theorem spansShell_threeLW_of_spansShell_init {V : Type*} [DecidableEq V] {k m : ℕ}
    {H : Fin k → Finset V} (hH : IsLinealShellFacets 3 k H) (hm5 : 5 ≤ m) (hmk : m ≤ k)
    (hinit : SpansShell (fun i : Fin m ↦ H ⟨i.1, by omega⟩) (facets3LW m)) :
    SpansShell H (facets3LW k) := by
  let H₀ : Fin m → Finset V := fun i ↦ H ⟨i.1, by omega⟩
  have hH' := isLinealShellFacets_iff.mp hH
  have hH₀ : IsLinealShellFacets 3 m H₀ :=
    isLinealShellFacets_iff.mpr
      ⟨hH'.1, by omega, fun i j hij ↦ Fin.ext (Fin.mk.inj (hH'.2.2.1 hij)),
        fun i ↦ hH'.2.2.2.1 _, fun i j hij ↦ hH'.2.2.2.2 _ _ hij⟩
  have hcard_eq : ∀ {n₁ n₂ : ℕ} {M₁ : Fin m → Finset (Fin n₁)} {M₂ : Fin m → Finset (Fin n₂)},
      RealizesModel H₀ M₁ → SpansShell H₀ M₂ →
      (Finset.univ.biUnion M₁).card = (Finset.univ.biUnion M₂).card := fun hreal₁ hspan₂ ↦
    card_biUnion_eq_of_spansShell
      (spansShell_trans (spansShell_symm (spansShell_of_realizesModel hreal₁)) hspan₂)
  have hreal₀ : RealizesModel H₀ (facets3LW m) := by
    rcases orderedModel3L_of_isLinealShellFacets hH₀ with
      h1 | ⟨rfl, _⟩ | ⟨rfl, h2 | h2 | h2⟩ | ⟨rfl, h2 | h2 | h2⟩ |
      ⟨rfl, h2 | h2⟩ | ⟨rfl, h2 | h2⟩ <;>
      first | exact h1 | omega | exact absurd (hcard_eq h2 hinit) (by decide)
  exact spansShell_threeLW_of_realizesModel_init hH hm5 hmk hreal₀

/-- Non-vacuity witness for `spansShell_threeLW_of_spansShell_init` in the strict truncation
regime `m < k` (`m = 5`, `k = 6`). -/
theorem spansShell_facets3LW_six_of_five : SpansShell (facets3LW 6) (facets3LW 6) := by
  refine spansShell_threeLW_of_spansShell_init (m := 5)
    (isLinealShellFacets_facets3LW (by decide)) (by decide) (by decide) ?_
  let f : Fin 8 → Fin 9 := fun r ↦ if r.1 ≤ 5 then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩
  exact spansShell_of_realizesModel (realizesModel_iff.mpr ⟨f, by decide, by decide⟩)

/-- **Theorem 3.8**: every $3$-lineal shell is isomorphic to $3LW_k$ ($k \ge 2$), $3LE_4$, $3LE_5$,
$3LE_6$, $LS_5$, $LF_6$, $LF_7$, or $LF_8$. -/
theorem classification_threeLinealShell {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsLinealShellFacets 3 k H) :
    SpansShell H (facets3LW k) ∨ SpansShell H facets3LE4 ∨
      SpansShell H facets3LE5 ∨ SpansShell H facets3LE6 ∨
      SpansShell H facetsLS5 ∨ SpansShell H facetsLF6 ∨
      SpansShell H facetsLF7 ∨ SpansShell H facetsLF8 := by
  rcases orderedModel3L_of_isLinealShellFacets hH with
    h1 | ⟨rfl, h2⟩ | ⟨rfl, h2 | h2 | h2⟩ | ⟨rfl, h2 | h2 | h2⟩ | ⟨rfl, h2 | h2⟩ | ⟨rfl, h2 | h2⟩
  · exact Or.inl (spansShell_of_realizesModel h1)
  · exact Or.inr (Or.inl (spansShell_trans (spansShell_of_realizesModel h2)
      spansShell_facets3LE4Fin))
  · exact Or.inr (Or.inr (Or.inl (spansShell_trans (spansShell_of_realizesModel h2)
      spansShell_facets3LE5Fin)))
  · exact Or.inr (Or.inr (Or.inl (spansShell_trans (spansShell_of_realizesModel_rev h2)
      spansShell_facets3LE5Fin)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (spansShell_of_realizesModel h2)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (spansShell_trans (spansShell_of_realizesModel h2)
      spansShell_facets3LE6OrdFin))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (spansShell_trans (spansShell_of_realizesModel_rev h2)
      spansShell_facets3LE6OrdFin))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (spansShell_of_realizesModel h2))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (spansShell_of_realizesModel h2)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (spansShell_of_realizesModel_rev h2)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (spansShell_of_realizesModel h2)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (spansShell_of_realizesModel_rev h2)))))))

private lemma exists_pair_mem_five_facets_transport {V W : Type*} [DecidableEq V] [DecidableEq W]
    {k m : ℕ} {H : Fin k → Finset V} {M : Fin m → Finset W}
    (hH_inj : Function.Injective H)
    (hH_card : ∀ i : Fin k, (H i).card = 4) (hM_card : ∀ j : Fin m, (M j).card = 4)
    (hspan : SpansShell H M) {v₁ v₂ : V} (hvne : v₁ ≠ v₂)
    (hfive : 5 ≤ (Finset.univ.filter fun i : Fin k ↦ v₁ ∈ H i ∧ v₂ ∈ H i).card) :
    ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ 5 ≤ (Finset.univ.filter fun j : Fin m ↦ w₁ ∈ M j ∧ w₂ ∈ M j).card := by
  classical
  let PH := ofFacetFinset (Finset.univ.image H)
  let PM := ofFacetFinset (Finset.univ.image M)
  let P_act : V → Prop := fun v ↦ ({v} : Finset V) ∈ PH
  let Q_act : W → Prop := fun w ↦ ({w} : Finset W) ∈ PM
  let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ v₁ ∈ H i ∧ v₂ ∈ H i
  have hS_pos : 0 < S.card := by dsimp only [S]; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hS_pos
  obtain ⟨hv₁_i₀, hv₂_i₀⟩ := (Finset.mem_filter.mp hi₀).2
  have hv₁_act : P_act v₁ := mem_ofFacetFinset_iff.mpr
    ⟨Finset.singleton_nonempty v₁, H i₀, Finset.mem_image_of_mem _ (Finset.mem_univ i₀),
      Finset.singleton_subset_iff.mpr hv₁_i₀⟩
  have hv₂_act : P_act v₂ := mem_ofFacetFinset_iff.mpr
    ⟨Finset.singleton_nonempty v₂, H i₀, Finset.mem_image_of_mem _ (Finset.mem_univ i₀),
      Finset.singleton_subset_iff.mpr hv₂_i₀⟩
  obtain ⟨e⟩ := spansShell_iff.mp hspan
  let a₁ : {w : W // Q_act w} := e ⟨v₁, hv₁_act⟩
  let a₂ : {w : W // Q_act w} := e ⟨v₂, hv₂_act⟩
  have ha_ne : a₁ ≠ a₂ := fun h ↦ hvne (congrArg Subtype.val ((EquivLike.injective e) h))
  have hw_ne : a₁.1 ≠ a₂.1 := fun h ↦ ha_ne (Subtype.ext h)
  let T : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ a₁.1 ∈ M j ∧ a₂.1 ∈ M j
  have hsub_val : ∀ i : Fin k, ((H i).subtype P_act).image Subtype.val = H i := fun i ↦ by
    ext v; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    refine ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨mem_ofFacetFinset_iff.mpr ⟨Finset.singleton_nonempty v,
      H i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
      Finset.singleton_subset_iff.mpr hv⟩, hv⟩⟩
  have hex_j : ∀ i ∈ S, ∃ j ∈ T,
      (((H i).subtype P_act).image e).image Subtype.val = M j := by
    intro i hi
    obtain ⟨hv₁_i, hv₂_i⟩ := (Finset.mem_filter.mp hi).2
    let σ : Finset {v : V // P_act v} := (H i).subtype P_act
    have hσ_mem : σ ∈ activeComplex PH := mem_activeComplex_iff.mpr (mem_ofFacetFinset_iff.mpr
      ⟨⟨v₁, Finset.mem_map.mpr ⟨⟨v₁, hv₁_act⟩, Finset.mem_subtype.mpr hv₁_i, rfl⟩⟩,
        H i, Finset.mem_image_of_mem _ (Finset.mem_univ i), fun z hz ↦ by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz; exact Finset.mem_subtype.mp hu⟩)
    obtain ⟨_, F, hF, hsubF⟩ := mem_ofFacetFinset_iff.mp (mem_activeComplex_iff.mp
      ((e.image_mem_iff σ).mpr
        (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr hσ_mem)))
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hF
    let τ : Finset W := (σ.image e).image Subtype.val
    have hτ_sub : τ ⊆ M j := fun w hw ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact hsubF (Finset.mem_map_of_mem (Function.Embedding.subtype _) hu)
    have hσ_card : σ.card = 4 := by
      rw [← Finset.card_image_of_injective σ Subtype.val_injective, hsub_val i, hH_card i]
    have hτ_card : τ.card = 4 := by
      dsimp only [τ]
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ (EquivLike.injective e), hσ_card]
    have hτ_eq : τ = M j := Finset.eq_of_subset_of_card_le hτ_sub (by rw [hτ_card, hM_card j])
    have ha₁_mem : a₁.1 ∈ M j := hτ_eq ▸ Finset.mem_image_of_mem Subtype.val
      (Finset.mem_image_of_mem e (Finset.mem_subtype.mpr hv₁_i))
    have ha₂_mem : a₂.1 ∈ M j := hτ_eq ▸ Finset.mem_image_of_mem Subtype.val
      (Finset.mem_image_of_mem e (Finset.mem_subtype.mpr hv₂_i))
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ha₁_mem, ha₂_mem⟩, hτ_eq⟩
  let j₀ : Fin m := (hex_j i₀ hi₀).choose
  let f : Fin k → Fin m := fun i ↦ if hi : i ∈ S then (hex_j i hi).choose else j₀
  have hS_le_T : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn f (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    · have hi' : i ∈ S := Finset.mem_coe.mp hi
      simpa only [f, hi', ↓reduceDIte, Finset.mem_coe] using (hex_j i hi').choose_spec.1
    · have hi₁' : i₁ ∈ S := Finset.mem_coe.mp hi₁
      have hi₂' : i₂ ∈ S := Finset.mem_coe.mp hi₂
      have hf1 : f i₁ = (hex_j i₁ hi₁').choose := by simp only [f, hi₁', ↓reduceDIte]
      have hf2 : f i₂ = (hex_j i₂ hi₂').choose := by simp only [f, hi₂', ↓reduceDIte]
      have hM_eq : M (hex_j i₁ hi₁').choose = M (hex_j i₂ hi₂').choose := by
        rw [← hf1, ← hf2, heq]
      have himg_eq : (((H i₁).subtype P_act).image e).image Subtype.val =
          (((H i₂).subtype P_act).image e).image Subtype.val := by
        rw [(hex_j i₁ hi₁').choose_spec.2, (hex_j i₂ hi₂').choose_spec.2, hM_eq]
      have hsub_eq : (H i₁).subtype P_act = (H i₂).subtype P_act :=
        Finset.image_injective (EquivLike.injective e)
          (Finset.image_injective Subtype.val_injective himg_eq)
      have hH_eq : H i₁ = H i₂ := by
        rw [← hsub_val i₁, ← hsub_val i₂, hsub_eq]
      exact hH_inj hH_eq
  exact ⟨a₁.1, a₂.1, hw_ne, hfive.trans hS_le_T⟩

private lemma exists_pair_mem_five_facets_of_subcomplex_threeLW5 {V : Type*} [DecidableEq V]
    {k : ℕ} {H : Fin k → Finset V} (hH : IsLinealShellFacets 3 k H)
    {L : PreAbstractSimplicialComplex V} (hLK : L ≤ ofFacetFinset (Finset.univ.image H))
    (he : Nonempty (SimplicialEquiv
      (activeComplex L).toPreAbstractSimplicialComplex
      (activeComplex (ofFacetFinset
        (Finset.univ.image (facets3LW 5)))).toPreAbstractSimplicialComplex)) :
    ∃ s : Fin 5 → Fin k, Function.Injective s ∧ SpansShell (fun i ↦ H (s i)) (facets3LW 5) := by
  classical
  obtain ⟨e⟩ := he
  let PM := ofFacetFinset (Finset.univ.image (facets3LW 5))
  let Q_act : Fin 8 → Prop := fun r ↦ ({r} : Finset (Fin 8)) ∈ PM
  have hsub_val : ∀ i : Fin 5, ((facets3LW 5 i).subtype Q_act).image Subtype.val = facets3LW 5 i :=
    fun i ↦ by
      ext r; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
        exists_eq_right]
      refine ⟨fun ⟨_, hr⟩ ↦ hr, fun hr ↦ ⟨mem_ofFacetFinset_iff.mpr ⟨Finset.singleton_nonempty r,
        facets3LW 5 i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
        Finset.singleton_subset_iff.mpr hr⟩, hr⟩⟩
  have hfacets_card : ∀ i : Fin 5, (facets3LW 5 i).card = 4 := by decide
  have hfacets_inj : Function.Injective (facets3LW 5) := by decide
  have hex_s : ∀ i : Fin 5, ∃ j : Fin k,
      ((((facets3LW 5 i).subtype Q_act).image e.symm).image Subtype.val) = H j ∧ H j ∈ L := by
    intro i
    let σ : Finset {r : Fin 8 // Q_act r} := (facets3LW 5 i).subtype Q_act
    have hσ_card : σ.card = 4 := by
      rw [← Finset.card_image_of_injective σ Subtype.val_injective, hsub_val i, hfacets_card i]
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
    have hσ_mem : σ ∈ activeComplex PM := mem_activeComplex_iff.mpr (mem_ofFacetFinset_iff.mpr
      ⟨⟨r₀.1, Finset.mem_map.mpr ⟨r₀, hr₀, rfl⟩⟩,
        facets3LW 5 i, Finset.mem_image_of_mem _ (Finset.mem_univ i), fun z hz ↦ by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz; exact Finset.mem_subtype.mp hu⟩)
    have himg_L_act : σ.image e.symm ∈ activeComplex L := by
      have h := (e.symm.image_mem_iff σ).mpr
        (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr hσ_mem)
      simpa only [Finset.map_eq_image, Function.Embedding.coe_subtype] using
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mp h
    have htau_L : (σ.image e.symm).image Subtype.val ∈ L := by
      simpa only [Finset.map_eq_image, Function.Embedding.coe_subtype] using
        mem_activeComplex_iff.mp himg_L_act
    have htau_K : (σ.image e.symm).image Subtype.val ∈ ofFacetFinset (Finset.univ.image H) :=
      hLK htau_L
    obtain ⟨_, F, hF, hsubF⟩ := mem_ofFacetFinset_iff.mp htau_K
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hF
    have htau_card : ((σ.image e.symm).image Subtype.val).card = 4 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ (EquivLike.injective e.symm), hσ_card]
    have htau_eq : (σ.image e.symm).image Subtype.val = H j :=
      Finset.eq_of_subset_of_card_le hsubF
        (by rw [htau_card, (isLinealShellFacets_iff.mp hH).2.2.2.1 j])
    exact ⟨j, htau_eq, htau_eq ▸ htau_L⟩
  let s : Fin 5 → Fin k := fun i ↦ (hex_s i).choose
  have hs_inj : Function.Injective s := by
    intro i₁ i₂ heq
    have hH_eq : H (s i₁) = H (s i₂) := by rw [heq]
    have himg_eq : (((facets3LW 5 i₁).subtype Q_act).image e.symm).image Subtype.val =
        (((facets3LW 5 i₂).subtype Q_act).image e.symm).image Subtype.val := by
      rw [(hex_s i₁).choose_spec.1, (hex_s i₂).choose_spec.1, hH_eq]
    have hsub_eq : (facets3LW 5 i₁).subtype Q_act = (facets3LW 5 i₂).subtype Q_act :=
      Finset.image_injective (EquivLike.injective e.symm)
        (Finset.image_injective Subtype.val_injective himg_eq)
    exact hfacets_inj (by rw [← hsub_val i₁, ← hsub_val i₂, hsub_eq])
  have hL_eq : L = ofFacetFinset (Finset.univ.image (fun i ↦ H (s i))) := by
    refine SetLike.ext fun ω ↦ ⟨fun hωL ↦ ?_, fun hωF ↦ ?_⟩
    · have hω_act : ω.subtype (fun v ↦ ({v} : Finset V) ∈ L) ∈ activeComplex L := by
        rw [mem_activeComplex_iff]
        have hsub : (ω.subtype (fun v ↦ ({v} : Finset V) ∈ L)).map
            (Function.Embedding.subtype _) = ω := by
          ext v; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
            Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨(L.isRelLowerSet_faces hωL).2
            (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v), hv⟩⟩
        rwa [hsub]
      have he_mem : (ω.subtype (fun v ↦ ({v} : Finset V) ∈ L)).image e ∈ activeComplex PM := by
        have h := (e.image_mem_iff (ω.subtype (fun v ↦ ({v} : Finset V) ∈ L))).mpr
          (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr hω_act)
        simpa only [Finset.map_eq_image, Function.Embedding.coe_subtype] using
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mp h
      obtain ⟨_, F, hF, hsubF⟩ := mem_ofFacetFinset_iff.mp (mem_activeComplex_iff.mp he_mem)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
      refine mem_ofFacetFinset_iff.mpr ⟨(L.isRelLowerSet_faces hωL).1, H (s i),
        Finset.mem_image_of_mem _ (Finset.mem_univ i), fun v hvω ↦ ?_⟩
      have hvL : ({v} : Finset V) ∈ L := (L.isRelLowerSet_faces hωL).2
        (Finset.singleton_subset_iff.mpr hvω) (Finset.singleton_nonempty v)
      have hv_sub : e ⟨v, hvL⟩ ∈ (ω.subtype (fun v ↦ ({v} : Finset V) ∈ L)).image e :=
        Finset.mem_image_of_mem e (Finset.mem_subtype.mpr hvω)
      have hv_M : (e ⟨v, hvL⟩).1 ∈ facets3LW 5 i :=
        hsubF (Finset.mem_map_of_mem (Function.Embedding.subtype _) hv_sub)
      rw [← (hex_s i).choose_spec.1]
      refine Finset.mem_image.mpr ⟨⟨v, hvL⟩, ?_, rfl⟩
      have he_eq : e.symm (e ⟨v, hvL⟩) = ⟨v, hvL⟩ := e.symm_apply_apply _
      rw [← he_eq]
      exact Finset.mem_image_of_mem e.symm (Finset.mem_subtype.mpr hv_M)
    · obtain ⟨hne, _, hmem, hsub⟩ := mem_ofFacetFinset_iff.mp hωF
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      exact (L.isRelLowerSet_faces (hex_s i).choose_spec.2).2 hsub hne
  exact ⟨s, hs_inj, spansShell_iff.mpr ⟨hL_eq ▸ e⟩⟩

private lemma not_exists_pair_five_facetsLE5 :
    ¬ ∃ w₁ w₂ : Option (Fin 6), w₁ ≠ w₂ ∧
      5 ≤ (Finset.univ.filter fun j : Fin 5 ↦ w₁ ∈ facets3LE5 j ∧ w₂ ∈ facets3LE5 j).card := by
  decide

private lemma not_exists_pair_five_facetsLE6 :
    ¬ ∃ w₁ w₂ : Option (Fin 7), w₁ ≠ w₂ ∧
      5 ≤ (Finset.univ.filter fun j : Fin 6 ↦ w₁ ∈ facets3LE6 j ∧ w₂ ∈ facets3LE6 j).card := by
  decide

private lemma not_exists_pair_five_facetsLS5 :
    ¬ ∃ w₁ w₂ : Fin 6, w₁ ≠ w₂ ∧
      5 ≤ (Finset.univ.filter fun j : Fin 5 ↦ w₁ ∈ facetsLS5 j ∧ w₂ ∈ facetsLS5 j).card := by
  decide

private lemma not_exists_pair_five_facetsLF6 :
    ¬ ∃ w₁ w₂ : Fin 7, w₁ ≠ w₂ ∧
      5 ≤ (Finset.univ.filter fun j : Fin 6 ↦ w₁ ∈ facetsLF6 j ∧ w₂ ∈ facetsLF6 j).card := by
  decide

private lemma not_exists_pair_five_facetsLF7 :
    ¬ ∃ w₁ w₂ : Fin 8, w₁ ≠ w₂ ∧
      5 ≤ (Finset.univ.filter fun j : Fin 7 ↦ w₁ ∈ facetsLF7 j ∧ w₂ ∈ facetsLF7 j).card := by
  decide

private lemma not_exists_pair_five_facetsLF8 :
    ¬ ∃ w₁ w₂ : Fin 9, w₁ ≠ w₂ ∧
      5 ≤ (Finset.univ.filter fun j : Fin 8 ↦ w₁ ∈ facetsLF8 j ∧ w₂ ∈ facetsLF8 j).card := by
  decide

/-- **Truncation Lemma 3.7**: if a $3$-lineal shell with $k$ facets contains
five distinct facets spanning a shell isomorphic to $3LW_5$, then it is isomorphic to $3LW_k$. -/
theorem spansShell_threeLW_of_contains_threeLW5 {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsLinealShellFacets 3 k H)
    (hsub : ∃ s : Fin 5 → Fin k, Function.Injective s ∧
      SpansShell (fun i ↦ H (s i)) (facets3LW 5)) :
    SpansShell H (facets3LW k) := by
  obtain ⟨s, hs, hspan5⟩ := hsub
  have h5_model : 5 ≤ (Finset.univ.filter fun i : Fin 5 ↦
      (⟨6, by decide⟩ : Fin 8) ∈ facets3LW 5 i ∧ (⟨7, by decide⟩ : Fin 8) ∈ facets3LW 5 i).card :=
    by decide
  have hH' := isLinealShellFacets_iff.mp hH
  have h3LW5' := isLinealShellFacets_iff.mp (isLinealShellFacets_facets3LW (by decide : 2 ≤ 5))
  obtain ⟨v₁, v₂, hvne, hfive_sub⟩ := exists_pair_mem_five_facets_transport
    h3LW5'.2.2.1 (fun i ↦ h3LW5'.2.2.2.1 i)
    (fun i ↦ hH'.2.2.2.1 (s i)) (spansShell_symm hspan5) (by decide) h5_model
  have hfive : 5 ≤ (Finset.univ.filter fun j : Fin k ↦ v₁ ∈ H j ∧ v₂ ∈ H j).card := by
    refine hfive_sub.trans (Finset.card_le_card_of_injOn s (fun i hi ↦ ?_) fun _ _ _ _ h ↦ hs h)
    simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using
      (Finset.mem_filter.mp hi).2
  rcases classification_threeLinealShell hH with
    hW | hE4 | hE5 | hE6 | hS5 | hF6 | hF7 | hF8
  · exact hW
  · obtain ⟨w₁, w₂, _, hw5⟩ := exists_pair_mem_five_facets_transport hH'.2.2.1 hH'.2.2.2.1
      (fun r ↦ by revert r; decide) hE4 hvne hfive
    have hle4 : (Finset.univ.filter fun j : Fin 4 ↦
        w₁ ∈ facets3LE4 j ∧ w₂ ∈ facets3LE4 j).card ≤ 4 :=
      (Finset.card_filter_le _ _).trans (by decide)
    omega
  · exact absurd (exists_pair_mem_five_facets_transport hH'.2.2.1 hH'.2.2.2.1
      (fun r ↦ by revert r; decide) hE5 hvne hfive) not_exists_pair_five_facetsLE5
  · exact absurd (exists_pair_mem_five_facets_transport hH'.2.2.1 hH'.2.2.2.1
      (fun r ↦ by revert r; decide) hE6 hvne hfive) not_exists_pair_five_facetsLE6
  · exact absurd (exists_pair_mem_five_facets_transport hH'.2.2.1 hH'.2.2.2.1
      (fun r ↦ by revert r; decide) hS5 hvne hfive) not_exists_pair_five_facetsLS5
  · exact absurd (exists_pair_mem_five_facets_transport hH'.2.2.1 hH'.2.2.2.1
      (fun r ↦ by revert r; decide) hF6 hvne hfive) not_exists_pair_five_facetsLF6
  · exact absurd (exists_pair_mem_five_facets_transport hH'.2.2.1 hH'.2.2.2.1
      (fun r ↦ by revert r; decide) hF7 hvne hfive) not_exists_pair_five_facetsLF7
  · exact absurd (exists_pair_mem_five_facets_transport hH'.2.2.1 hH'.2.2.2.1
      (fun r ↦ by revert r; decide) hF8 hvne hfive) not_exists_pair_five_facetsLF8

/-- **Truncation Lemma 3.7 (subcomplex form)**: if a $3$-lineal shell with $k$
facets contains a subcomplex isomorphic to $3LW_5$, then it is isomorphic to $3LW_k$. -/
theorem spansShell_threeLW_of_subcomplex_threeLW5 {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsLinealShellFacets 3 k H)
    {L : PreAbstractSimplicialComplex V} (hLK : L ≤ ofFacetFinset (Finset.univ.image H))
    (hL : Nonempty (SimplicialEquiv
      (activeComplex L).toPreAbstractSimplicialComplex
      (activeComplex (ofFacetFinset
        (Finset.univ.image (facets3LW 5)))).toPreAbstractSimplicialComplex)) :
    SpansShell H (facets3LW k) :=
  spansShell_threeLW_of_contains_threeLW5 hH
    (exists_pair_mem_five_facets_of_subcomplex_threeLW5 hH hLK hL)

/-- Non-vacuity witness for `spansShell_threeLW_of_contains_threeLW5` in a non-initial suffix
subshell (`s = Fin.succ`, `k = 6`). -/
theorem spansShell_facets3LW_six_of_suffix_five : SpansShell (facets3LW 6) (facets3LW 6) := by
  refine spansShell_threeLW_of_contains_threeLW5 (isLinealShellFacets_facets3LW (by decide))
    ⟨Fin.succ, Fin.succ_injective _, ?_⟩
  refine spansShell_symm (spansShell_of_injective_image
    (fun q : Fin 8 ↦ (⟨q.1 + 1, by omega⟩ : Fin 9))
    (fun a b h ↦ Fin.ext (by simp at h; omega)) ?_)
  decide

end Classification3Lineal

end Papers.arxiv_2102_13230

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

public import Papers.arxiv_2108_00618.BierCones
public import PaperLib.Geometry.Convex.PolyhedralFan.SimplicialCoordinates

import Mathlib.Data.Fin.SuccPred
import TauCeti.Geometry.Convex.Cone.Basic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Preposet Contractions and the Braid Arrangement Fan

Preposet-braid cone dictionary, contraction lemma (Lemma 2), and complete simplicial braid
arrangement fan `braidFan n` with unique permutation-to-facet containment for
`arXiv:2108.00618v1` (`bier_fans-3.tex`, Section 1).

## Main declarations

- `Papers.arxiv_2108_00618.isPreposet_bierPreposet`,
  `Papers.arxiv_2108_00618.bierPreposet_iff`,
  `Papers.arxiv_2108_00618.bierPreposet_transGen_sup_eq`,
  `Papers.arxiv_2108_00618.isPreposetContraction_bierPreposet_left`,
  `Papers.arxiv_2108_00618.isPreposetContraction_bierPreposet_right`,
  `Papers.arxiv_2108_00618.preposetBraidCone_transGen_sup`,
  `Papers.arxiv_2108_00618.bierCone_inf`
- `Papers.arxiv_2108_00618.braidFan`, `Papers.arxiv_2108_00618.mem_braidFan_cones`,
  `Papers.arxiv_2108_00618.isComplete_braidFan`,
  `Papers.arxiv_2108_00618.isSimplicial_braidFan`,
  `Papers.arxiv_2108_00618.braidPermCone_mem_braidFan`,
  `Papers.arxiv_2108_00618.existsUnique_facet_braidPermCone_le_bierCone`

## Source correspondence

Source file: `bier_fans-3.tex` (`arXiv:2108.00618v1`).
- Eq. (3), Eq. (7), Lemma 2 (`bier_fans-3.tex:218-247`):
  `bierPreposet_transGen_sup_eq`, `isPreposetContraction_bierPreposet_left`,
  `isPreposetContraction_bierPreposet_right`, `bierCone_inf`.
- Section 1, Theorem 1 (`bier_fans-3.tex:146-217`): `braidFan`,
  `isComplete_braidFan`, `isSimplicial_braidFan`,
  `existsUnique_facet_braidPermCone_le_bierCone`.

## Formalization Notes

- In Eq. (3) (`bier_fans-3.tex:166-170`), `bierPreposet` uses the
  reflexive-transitive closure `Relation.ReflTransGen` of `bierGenRel` so that Lemma 2 holds
  identically (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2108_00618

open Finset Function Set Sum
open scoped Pointwise

/-! ### 1. Preposet contractions and cone intersections (Lemma 2) -/

section PreposetContraction

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}

private lemma mem_dual_ideal_iff' (hK : IsProperComplex K) (S : Finset (Fin n)) :
    (S : Set (Fin n)) ∈ K.alexanderDual.faceIdeal ↔
      ((Sᶜ : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := by
  obtain ⟨hn, hu⟩ := isProperComplex_iff.mp hK; have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [PreAbstractSimplicialComplex.faceIdeal_alexanderDual hu, LowerSet.mem_alexanderDual_iff,
    ← Finset.coe_compl]

private lemma bierGenRel_single (τ : BierExtendedFace K) {a b : Fin n} (h : bierGenRel τ a b) :
    bierPreposet τ a b := by rw [bierPreposet_def]; exact Relation.ReflTransGen.single h

private lemma rest_subset_inf_rest (τ τ' : BierExtendedFace K) : τ.rest ⊆ (τ ⊓ τ').rest :=
  fun _ hk ↦ (τ ⊓ τ').mem_rest_iff.mpr
    ⟨fun h1 ↦ (τ.mem_rest_iff.mp hk).1 (Finset.mem_inter.mp h1).1,
     fun h2 ↦ (τ.mem_rest_iff.mp hk).2 (Finset.mem_inter.mp h2).1⟩

/-- `bierPreposet τ` is a preposet (reflexive and transitive). -/
theorem isPreposet_bierPreposet (τ : BierExtendedFace K) : IsPreposet (bierPreposet τ) := by
  rw [isPreposet_iff, bierPreposet_def]
  exact ⟨fun _ ↦ .refl, fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩

/-- Explicit characterization of `bierPreposet τ i j` under `IsProperComplex K`. -/
theorem bierPreposet_iff (hK : IsProperComplex K) (τ : BierExtendedFace K) {i j : Fin n} :
    bierPreposet τ i j ↔ i = j ∨ bierGenRel τ i j ∨ (i ∈ τ.fst ∧ j ∈ τ.snd) := by
  rw [bierPreposet_def]; refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact .inl rfl
    | @tail b c _ hbc ih =>
      rcases (bierGenRel_iff τ).mp hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩
      · have hd := Finset.disjoint_left.mp τ.disjoint hb
        rcases ih with rfl | hab | ⟨_, hbs⟩
        · exact .inr (.inl hbc)
        · rcases (bierGenRel_iff τ).mp hab with ⟨_, hr⟩ | ⟨_, hr⟩ | ⟨_, hr⟩
          exacts [absurd hb (τ.mem_rest_iff.mp hr).1, absurd hb (τ.mem_rest_iff.mp hr).1,
            absurd hr hd]
        · exact absurd hbs hd
      · have hbf := τ.mem_rest_iff.mp hb; rcases ih with rfl | hab | ⟨_, hbs⟩
        · exact .inr (.inl hbc)
        · rcases (bierGenRel_iff τ).mp hab with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hr⟩
          exacts [.inr (.inl ((bierGenRel_iff τ).mpr (.inl ⟨ha, hc⟩))),
            .inr (.inl ((bierGenRel_iff τ).mpr (.inr (.inl ⟨ha, hc⟩)))), absurd hr hbf.2]
        · exact absurd hbs hbf.2
      · have hbf := τ.mem_rest_iff.mp hb; rcases ih with rfl | hab | ⟨_, hbs⟩
        · exact .inr (.inl hbc)
        · rcases (bierGenRel_iff τ).mp hab with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hr⟩
          exacts [.inr (.inr ⟨ha, hc⟩),
            .inr (.inl ((bierGenRel_iff τ).mpr (.inr (.inr ⟨ha, hc⟩)))), absurd hr hbf.2]
        · exact absurd hbs hbf.2
  · rintro (rfl | h | ⟨hi, hj⟩)
    · exact .refl
    · exact .single h
    · obtain ⟨b, hb⟩ := τ.rest_nonempty hK
      exact (Relation.ReflTransGen.single ((bierGenRel_iff τ).mpr (.inl ⟨hi, hb⟩))).trans
        (.single ((bierGenRel_iff τ).mpr (.inr (.inr ⟨hb, hj⟩))))

private lemma bierPreposet_le_inf_left (τ τ' : BierExtendedFace K) {i j : Fin n}
    (h : bierPreposet τ i j) : bierPreposet (τ ⊓ τ') i j := by
  rw [bierPreposet_def] at h ⊢
  refine Relation.ReflTransGen.mono (fun a b hab ↦ ?_) i j h
  have hr := rest_subset_inf_rest τ τ'
  rcases (bierGenRel_iff τ).mp hab with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · by_cases hi' : a ∈ (τ ⊓ τ').fst
    · exact (bierGenRel_iff _).mpr (.inl ⟨hi', hr hj⟩)
    · exact (bierGenRel_iff _).mpr (.inr (.inl ⟨(τ ⊓ τ').mem_rest_iff.mpr ⟨hi',
        fun h2 ↦ Finset.disjoint_left.mp τ.disjoint hi (Finset.mem_inter.mp h2).1⟩, hr hj⟩))
  · exact (bierGenRel_iff _).mpr (.inr (.inl ⟨hr hi, hr hj⟩))
  · by_cases hj' : b ∈ (τ ⊓ τ').snd
    · exact (bierGenRel_iff _).mpr (.inr (.inr ⟨hr hi, hj'⟩))
    · exact (bierGenRel_iff _).mpr (.inr (.inl ⟨hr hi, (τ ⊓ τ').mem_rest_iff.mpr
        ⟨fun h1 ↦ Finset.disjoint_left.mp τ.disjoint (Finset.mem_inter.mp h1).1 hj, hj'⟩⟩))

/-- **Lemma 2** (`bier_fans-3.tex:218-247`): the transitive closure of
`bierPreposet τ ∪ bierPreposet τ'` coincides with `bierPreposet (τ ⊓ τ')`. -/
theorem bierPreposet_transGen_sup_eq (hK : IsProperComplex K) (τ τ' : BierExtendedFace K) :
    Relation.TransGen (fun i j ↦ bierPreposet τ i j ∨ bierPreposet τ' i j) =
      bierPreposet (τ ⊓ τ') := by
  let T := Relation.TransGen (fun i j ↦ bierPreposet τ i j ∨ bierPreposet τ' i j)
  funext i j; apply propext; constructor
  · intro h; have htr := (isPreposet_iff.mp (isPreposet_bierPreposet (τ ⊓ τ'))).2
    have hR {a b : Fin n} (hab : bierPreposet τ a b ∨ bierPreposet τ' a b) :
        bierPreposet (τ ⊓ τ') a b := hab.elim (bierPreposet_le_inf_left τ τ')
      (fun h' ↦ inf_comm τ τ' ▸ bierPreposet_le_inf_left τ' τ h')
    induction h with
    | single h1 => exact hR h1
    | @tail b c _ hbc ih => exact htr i b c ih (hR hbc)
  · intro h
    have hTl {a b : Fin n} (hab : bierGenRel τ a b) : T a b :=
      .single (.inl (bierGenRel_single τ hab))
    have hTr {a b : Fin n} (hab : bierGenRel τ' a b) : T a b :=
      .single (.inr (bierGenRel_single τ' hab))
    have h_trans (σ σ' : BierExtendedFace K) {s t : Fin n} (hs : s ∈ σ.rest) (ht : t ∈ σ'.rest) :
        Relation.TransGen (fun a b ↦ bierPreposet σ a b ∨ bierPreposet σ' a b) t s := by
      have hEq1 : σ.fst ∪ σ.rest = σ.sndᶜ := Finset.ext fun k ↦ by
        simp only [Finset.mem_union, Finset.mem_compl, σ.mem_rest_iff]
        exact ⟨fun hk ↦ hk.elim (fun h ↦ Finset.disjoint_left.mp σ.disjoint h) (·.2),
          fun hk ↦ by by_cases h1 : k ∈ σ.fst <;> [exact .inl h1; exact .inr ⟨h1, hk⟩]⟩
      have hEq2 : σ'.snd ∪ σ'.rest = σ'.fstᶜ := Finset.ext fun k ↦ by
        simp only [Finset.mem_union, Finset.mem_compl, σ'.mem_rest_iff]
        exact ⟨fun hk ↦ hk.elim (fun h ↦ Finset.disjoint_right.mp σ'.disjoint h) (·.1),
          fun hk ↦ by by_cases h2 : k ∈ σ'.snd <;> [exact .inl h2; exact .inr ⟨hk, h2⟩]⟩
      have hX : ((σ.fst ∪ σ.rest : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := by
        rw [hEq1]; exact (mem_dual_ideal_iff' hK σ.snd).mp σ.snd_mem
      have hY : ((σ'.snd ∪ σ'.rest : Finset (Fin n)) : Set (Fin n)) ∉
          K.alexanderDual.faceIdeal := by
        rw [hEq2, mem_dual_ideal_iff' hK, compl_compl]; exact not_not.mpr σ'.fst_mem
      obtain ⟨z, hz⟩ := show ((σ.fst ∪ σ.rest) ∩ (σ'.snd ∪ σ'.rest)).Nonempty by
        simpa only [← Finset.coe_nonempty, Finset.coe_inter] using
          transversal_of_notMem_faceIdeal hK hX hY
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      exact Relation.TransGen.head (b := z)
        (.inr (bierGenRel_single σ' ((bierGenRel_iff σ').mpr ((Finset.mem_union.mp hz2).elim
          (fun h2 ↦ .inr (.inr ⟨ht, h2⟩)) (fun h2 ↦ .inr (.inl ⟨ht, h2⟩))))))
        (.single (.inl (bierGenRel_single σ ((bierGenRel_iff σ).mpr
          ((Finset.mem_union.mp hz1).elim
            (fun h1 ↦ .inl ⟨h1, hs⟩) (fun h1 ↦ .inr (.inl ⟨h1, hs⟩)))))))
    obtain ⟨s₀, hs₀⟩ := τ.rest_nonempty hK; obtain ⟨t₀, ht₀⟩ := τ'.rest_nonempty hK
    have ht₀s₀ : T t₀ s₀ := h_trans τ τ' hs₀ ht₀
    have hs₀t₀ : T s₀ t₀ := Relation.TransGen.mono (fun _ _ h ↦ h.symm) _ _ (h_trans τ' τ ht₀ hs₀)
    have hrm (z : Fin n) (hz : z ∈ (τ ⊓ τ').rest) : T z s₀ ∧ T s₀ z := by
      rw [BierExtendedFace.mem_rest_iff, BierExtendedFace.inf_fst, BierExtendedFace.inf_snd,
        Finset.mem_inter, Finset.mem_inter, not_and, not_and] at hz
      by_cases hzr : z ∈ τ.rest
      · exact ⟨hTl ((bierGenRel_iff τ).mpr (.inr (.inl ⟨hzr, hs₀⟩))),
          hTl ((bierGenRel_iff τ).mpr (.inr (.inl ⟨hs₀, hzr⟩)))⟩
      · by_cases hzr' : z ∈ τ'.rest
        · exact ⟨(hTr ((bierGenRel_iff τ').mpr (.inr (.inl ⟨hzr', ht₀⟩)))).trans ht₀s₀,
            hs₀t₀.trans (hTr ((bierGenRel_iff τ').mpr (.inr (.inl ⟨ht₀, hzr'⟩))))⟩
        · by_cases hzf : z ∈ τ.fst
          · have hzs' := by_contra fun hns' ↦ hzr' (τ'.mem_rest_iff.mpr ⟨hz.1 hzf, hns'⟩)
            exact ⟨hTl ((bierGenRel_iff τ).mpr (.inl ⟨hzf, hs₀⟩)),
              hs₀t₀.trans (hTr ((bierGenRel_iff τ').mpr (.inr (.inr ⟨ht₀, hzs'⟩))))⟩
          · have hzs := by_contra fun hns ↦ hzr (τ.mem_rest_iff.mpr ⟨hzf, hns⟩)
            have hzf' := by_contra fun hnf' ↦ hzr' (τ'.mem_rest_iff.mpr ⟨hnf', hz.2 hzs⟩)
            exact ⟨(hTr ((bierGenRel_iff τ').mpr (.inl ⟨hzf', ht₀⟩))).trans ht₀s₀,
              hTl ((bierGenRel_iff τ).mpr (.inr (.inr ⟨hs₀, hzs⟩)))⟩
    rw [bierPreposet_def] at h; induction h with
    | refl => exact .single (.inl ((isPreposet_iff.mp (isPreposet_bierPreposet τ)).1 i))
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      rcases (bierGenRel_iff (τ ⊓ τ')).mp hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩
      · exact (hTl ((bierGenRel_iff τ).mpr (.inl ⟨(Finset.mem_inter.mp hb).1, hs₀⟩))).trans
          (hrm c hc).2
      · exact (hrm b hb).1.trans (hrm c hc).2
      · exact (hrm b hb).1.trans
          (hTl ((bierGenRel_iff τ).mpr (.inr (.inr ⟨hs₀, (Finset.mem_inter.mp hc).1⟩))))

/-- `bierPreposet (τ ⊓ τ')` is a preposet contraction of `bierPreposet τ`. -/
theorem isPreposetContraction_bierPreposet_left (hK : IsProperComplex K)
    (τ τ' : BierExtendedFace K) :
    IsPreposetContraction (bierPreposet τ) (bierPreposet (τ ⊓ τ')) := by
  rw [isPreposetContraction_iff]
  refine ⟨isPreposet_bierPreposet τ, isPreposet_bierPreposet (τ ⊓ τ'),
    fun _ _ h ↦ bierPreposet_le_inf_left τ τ' h, fun x y hxy ↦ ?_⟩
  let R := bierPreposet τ
  let Q := bierPreposet (τ ⊓ τ')
  let R' := fun a b ↦ R a b ∨ (R b a ∧ Q a b ∧ Q b a)
  obtain ⟨s₀, hs₀⟩ := τ.rest_nonempty hK; have hs₀' := rest_subset_inf_rest τ τ' hs₀
  have heq {u v} (hu : u ∈ (τ ⊓ τ').rest) (hv : v ∈ (τ ⊓ τ').rest) : Q u v ∧ Q v u :=
    ⟨bierGenRel_single _ ((bierGenRel_iff _).mpr (.inr (.inl ⟨hu, hv⟩))),
     bierGenRel_single _ ((bierGenRel_iff _).mpr (.inr (.inl ⟨hv, hu⟩)))⟩
  have hR' (u : Fin n) (hu : u ∈ (τ ⊓ τ').rest) :
      Relation.ReflTransGen R' u s₀ ∧ Relation.ReflTransGen R' s₀ u := by
    obtain ⟨hQ1, hQ2⟩ := heq hu hs₀'
    by_cases huf : u ∈ τ.fst
    · have hRus₀ : R u s₀ := bierGenRel_single τ ((bierGenRel_iff τ).mpr (.inl ⟨huf, hs₀⟩))
      exact ⟨.single (.inl hRus₀), .single (.inr ⟨hRus₀, hQ2, hQ1⟩)⟩
    · by_cases hus : u ∈ τ.snd
      · have hRs₀u : R s₀ u :=
          bierGenRel_single τ ((bierGenRel_iff τ).mpr (.inr (.inr ⟨hs₀, hus⟩)))
        exact ⟨.single (.inr ⟨hRs₀u, hQ1, hQ2⟩), .single (.inl hRs₀u)⟩
      · have hur : u ∈ τ.rest := τ.mem_rest_iff.mpr ⟨huf, hus⟩
        exact ⟨.single (.inl (bierGenRel_single τ
            ((bierGenRel_iff τ).mpr (.inr (.inl ⟨hur, hs₀⟩))))),
          .single (.inl (bierGenRel_single τ ((bierGenRel_iff τ).mpr (.inr (.inl ⟨hs₀, hur⟩)))))⟩
  rw [bierPreposet_def] at hxy; induction hxy with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    refine ih.trans ?_
    rcases (bierGenRel_iff (τ ⊓ τ')).mp hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩
    · have hRb : Relation.ReflTransGen R' b s₀ := .single (.inl (bierGenRel_single τ
        ((bierGenRel_iff τ).mpr (.inl ⟨(Finset.mem_inter.mp hb).1, hs₀⟩))))
      exact hRb.trans (hR' c hc).2
    · exact (hR' b hb).1.trans (hR' c hc).2
    · have hRc : Relation.ReflTransGen R' s₀ c := .single (.inl (bierGenRel_single τ
        ((bierGenRel_iff τ).mpr (.inr (.inr ⟨hs₀, (Finset.mem_inter.mp hc).1⟩)))))
      exact (hR' b hb).1.trans hRc

/-- `bierPreposet (τ ⊓ τ')` is a preposet contraction of `bierPreposet τ'`. -/
theorem isPreposetContraction_bierPreposet_right (hK : IsProperComplex K)
    (τ τ' : BierExtendedFace K) :
    IsPreposetContraction (bierPreposet τ') (bierPreposet (τ ⊓ τ')) := by
  rw [inf_comm]; exact isPreposetContraction_bierPreposet_left hK τ' τ

/-- Preposet-braid cone intersection: `preposetBraidCone (TransGen (R₁ ⊔ R₂))` equals
`preposetBraidCone R₁ ⊓ preposetBraidCone R₂`. -/
theorem preposetBraidCone_transGen_sup (R₁ R₂ : Fin n → Fin n → Prop) :
    preposetBraidCone (Relation.TransGen (fun i j ↦ R₁ i j ∨ R₂ i j)) =
      preposetBraidCone R₁ ⊓ preposetBraidCone R₂ := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · intro x hx; rw [mem_preposetBraidCone_iff] at hx ⊢
    exact fun i j h ↦ hx i j (.single (.inl h))
  · intro x hx; rw [mem_preposetBraidCone_iff] at hx ⊢
    exact fun i j h ↦ hx i j (.single (.inr h))
  · rintro x ⟨h1, h2⟩; change x ∈ preposetBraidCone R₁ at h1
    change x ∈ preposetBraidCone R₂ at h2; rw [mem_preposetBraidCone_iff] at h1 h2 ⊢
    intro i j hij; induction hij with
    | single h => exact h.elim (h1 _ _) (h2 _ _)
    | tail _ h ih => exact ih.trans (h.elim (h1 _ _) (h2 _ _))

/-- Meet compatibility of Bier cones: `bierCone τ ⊓ bierCone τ' = bierCone (τ ⊓ τ')`. -/
theorem bierCone_inf (hK : IsProperComplex K) (τ τ' : BierExtendedFace K) :
    bierCone τ ⊓ bierCone τ' = bierCone (τ ⊓ τ') := by
  rw [bierCone_def, bierCone_def, bierCone_def, ← bierPreposet_transGen_sup_eq hK τ τ',
    preposetBraidCone_transGen_sup]

end PreposetContraction

/-! ### 2. Braid arrangement fan and unique permutation-to-facet inclusion -/

section BraidFan

private noncomputable def cutVec {n : ℕ} (S : Finset (Fin n)) : ConvexBody.zeroSumSubspace n :=
  -∑ k ∈ S, stdCircuit k

private lemma cutVec_mem_preposetBraidCone {n : ℕ} (R : Fin n → Fin n → Prop)
    (S : Finset (Fin n)) : cutVec S ∈ preposetBraidCone R ↔ ∀ a b, R a b → b ∈ S → a ∈ S := by
  have hcv (a : Fin n) :
      (cutVec S).1 a = (S.card : ℝ) * (n : ℝ)⁻¹ - (if a ∈ S then 1 else 0) := by
    rw [cutVec, Submodule.coe_neg, PiLp.neg_apply, Submodule.coe_sum, WithLp.ofLp_sum,
      Finset.sum_apply]
    simp only [stdCircuit_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, neg_sub]
    congr 1; simp_rw [eq_comm (a := a), Finset.sum_ite_eq']
  rw [mem_preposetBraidCone_iff]; refine forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ ?_
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [hcv, ha, hb]

private lemma fin_sum_ite_le_sub {m : ℕ} (v : Fin (m + 1) → ℝ) (t₀ : Fin (m + 1)) :
    (∑ t : Fin m, if t₀ ≤ t.castSucc then v t.succ - v t.castSucc else 0) =
      v (Fin.last m) - v t₀ := by
  induction m with
  | zero => simp [Fin.eq_zero t₀]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; refine Fin.lastCases ?_ (fun t₁ ↦ ?_) t₀
    · simp only [(Fin.castSucc_lt_last (Fin.last m)).not_ge, ↓reduceIte, sub_self, add_zero]
      exact Finset.sum_eq_zero fun t _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_last t.castSucc).not_ge
    · simp only [Fin.castSucc_le_castSucc_iff, Fin.le_last, ↓reduceIte, Fin.succ_last,
        Fin.succ_castSucc]
      rw [ih (fun k ↦ v k.castSucc) t₁]; ring

private lemma braidCone_eq_bot_of_zero {R : Fin 0 → Fin 0 → Prop} :
    preposetBraidCone R = ⊥ :=
  le_antisymm (fun _ _ ↦ Subtype.ext (PiLp.ext fun i ↦ Fin.elim0 i)) bot_le

private lemma braidCone_simplicial_and_faces {n : ℕ} (hn : 1 ≤ n)
    {R : Fin n → Fin n → Prop} (hR : IsPreposet R ∧ ∀ i j, R i j ∨ R j i) :
    (preposetBraidCone R).FG ∧
      ((preposetBraidCone R : PointedCone ℝ (ConvexBody.zeroSumSubspace n)) :
        ConvexCone ℝ (ConvexBody.zeroSumSubspace n)).Salient ∧
      (preposetBraidCone R).IsSimplicial ∧
      (∀ F : PointedCone ℝ (ConvexBody.zeroSumSubspace n), F.IsFaceOf (preposetBraidCone R) →
        ∃ R' : Fin n → Fin n → Prop,
          IsPreposet R' ∧ (∀ i j, R' i j ∨ R' j i) ∧ F = preposetBraidCone R') := by
  classical
  obtain ⟨hrefl, htrans⟩ := isPreposet_iff.mp hR.1
  let rk (i : Fin n) : ℕ := (Finset.univ.filter (R · i)).card
  have hcs {i j : Fin n} (hij : R i j) :
      Finset.univ.filter (R · i) ⊆ Finset.univ.filter (R · j) := fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans _ _ _ (Finset.mem_filter.mp hk).2 hij⟩
  have hrk (i j : Fin n) : R i j ↔ rk i ≤ rk j :=
    ⟨fun hij ↦ Finset.card_le_card (hcs hij), fun hle ↦ by_contra fun hnR ↦ by
      have hss : Finset.univ.filter (R · j) ⊂ Finset.univ.filter (R · i) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hcs ((hR.2 i j).resolve_left hnR), fun heq ↦ hnR
          (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl i⟩ :
            i ∈ Finset.univ.filter (R · j))).2⟩
      exact (Finset.card_lt_card hss).not_ge hle⟩
  let cards : Finset ℕ := Finset.univ.image rk
  have hne : cards.Nonempty := ⟨rk ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
  let e : Fin (m + 1) ≃o cards := cards.orderIsoOfFin hm
  let lvl (a : Fin n) : Fin (m + 1) :=
    e.symm ⟨rk a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have hlvl_le (a b : Fin n) : R a b ↔ lvl a ≤ lvl b := by
    rw [hrk, ← show (e (lvl a)).1 = rk a by simp [lvl],
      ← show (e (lvl b)).1 = rk b by simp [lvl], Subtype.coe_le_coe, e.le_iff_le]
  have hrep_ex (t : Fin (m + 1)) : ∃ a : Fin n, lvl a = t := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (e t).2
    exact ⟨a, e.injective (Subtype.ext (by simpa [lvl] using ha))⟩
  let rep (t : Fin (m + 1)) : Fin n := (hrep_ex t).choose
  have hrep (t : Fin (m + 1)) : lvl (rep t) = t := (hrep_ex t).choose_spec
  let g (t : Fin (m + 1)) : Finset (Fin n) := Finset.univ.filter (lvl · ≤ t)
  let u (t : Fin m) : ConvexBody.zeroSumSubspace n := cutVec (g t.castSucc)
  have hu_mem (t : Fin m) : u t ∈ preposetBraidCone R :=
    (cutVec_mem_preposetBraidCone R (g t.castSucc)).mpr fun a b hab hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hlvl_le a b).mp hab).trans
        (Finset.mem_filter.mp hb).2⟩
  have hsum_cut (α : Fin m → ℝ) : ∑ t : Fin m, α t • u t = circuitCombination stdCircuit
      (fun a ↦ -∑ t : Fin m, if a ∈ g t.castSucc then α t else 0) := by
    rw [circuitCombination_apply]
    have h1 (t : Fin m) : α t • u t =
        ∑ a : Fin n, (if a ∈ g t.castSucc then -α t else 0) • stdCircuit a := by
      simp only [u, cutVec, smul_neg, neg_smul, Finset.smul_sum, ite_smul, zero_smul,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib]
    simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_smul, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]; intro α hα; rw [hsum_cut] at hα
    have hk : (fun a ↦ -∑ t : Fin m, if a ∈ g t.castSucc then α t else 0) ∈
        LinearMap.ker (circuitCombination stdCircuit) := hα
    rw [(isCircuit_iff.mp (isCircuit_stdCircuit hn)).2.2, Submodule.mem_span_singleton] at hk
    obtain ⟨β, hβ⟩ := hk
    have hba (a : Fin n) : (∑ t : Fin m, if a ∈ g t.castSucc then α t else 0) = -β :=
      neg_eq_iff_eq_neg.mp (by simpa using (congrFun hβ a).symm)
    have hb0 : β = 0 := by
      have h0 := hba (rep (Fin.last m))
      have hnot (t : Fin m) : rep (Fin.last m) ∉ g t.castSucc := by
        simp [g, hrep, (Fin.castSucc_lt_last t).not_ge]
      simp only [hnot, ↓reduceIte, Finset.sum_const_zero] at h0; exact neg_eq_zero.mp h0.symm
    intro t₀
    have h1 : (∑ t : Fin m, if t₀ ≤ t then α t else 0) = 0 := by
      simpa [g, hrep, Fin.castSucc_le_castSucc_iff, hb0] using hba (rep t₀.castSucc)
    have h2 : (∑ t : Fin m, if t₀ < t then α t else 0) = 0 := by
      simpa [g, hrep, Fin.succ_le_castSucc_iff, hb0] using hba (rep t₀.succ)
    have hd : (∑ t : Fin m, if t = t₀ then α t else 0) =
        (∑ t : Fin m, if t₀ ≤ t then α t else 0) - (∑ t : Fin m, if t₀ < t then α t else 0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rcases eq_or_ne t t₀ with rfl | hne; · simp
      · simp [hne, (lt_iff_le_and_ne.trans (and_iff_left hne.symm)).symm]
    rw [h1, h2, sub_zero, Finset.sum_ite_eq'] at hd; simpa using hd
  have hdec : ∀ x ∈ preposetBraidCone R,
      (∀ t : Fin m, 0 ≤ x.1 (rep t.succ) - x.1 (rep t.castSucc)) ∧
        x = ∑ t : Fin m, (x.1 (rep t.succ) - x.1 (rep t.castSucc)) • u t := by
    intro x hx; rw [mem_preposetBraidCone_iff] at hx
    let v : Fin (m + 1) → ℝ := fun t ↦ x.1 (rep t)
    refine ⟨fun t ↦ sub_nonneg.mpr (hx _ _ ((hlvl_le _ _).mpr
      (by rw [hrep, hrep]; exact t.castSucc_le_succ))), ?_⟩
    rw [hsum_cut]; apply Subtype.ext; ext a; rw [circuitCombination_stdCircuit_apply]
    have hco (b : Fin n) :
        (-∑ t : Fin m, if b ∈ g t.castSucc then x.1 (rep t.succ) - x.1 (rep t.castSucc) else 0) =
          x.1 b - v (Fin.last m) := by
      have hxb : x.1 b = v (lvl b) := le_antisymm
        (hx b _ ((hlvl_le _ _).mpr (by rw [hrep]))) (hx _ b ((hlvl_le _ _).mpr (by rw [hrep])))
      simp_rw [show ∀ t : Fin m, b ∈ g t.castSucc ↔ lvl b ≤ t.castSucc from fun t ↦ by simp [g]]
      rw [fin_sum_ite_le_sub v (lvl b), hxb]; ring
    simp_rw [hco, Finset.sum_sub_distrib, ConvexBody.mem_zeroSumSubspace.mp x.2, zero_sub,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hn0]; ring
  have hspan : preposetBraidCone R = PointedCone.hull ℝ (Set.range u) :=
    le_antisymm (fun x hx ↦ let ⟨hnn, hxeq⟩ := hdec x hx; hxeq ▸ Submodule.sum_mem _ fun t _ ↦
      PointedCone.smul_mem _ (hnn t) (PointedCone.subset_hull ⟨t, rfl⟩))
      (Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact hu_mem t))
  refine ⟨hspan ▸ ⟨Finset.univ.image u, by simp⟩, hspan ▸ PointedCone.salient_hull_range hli,
    hspan ▸ PointedCone.IsSimplicial.hull (Set.finite_range u) hli.linearIndepOn_id,
    fun F hF ↦ ?_⟩
  let I : Finset (Fin m) := Finset.univ.filter (u · ∈ F)
  let R' : Fin n → Fin n → Prop := fun a b ↦ ∀ t ∈ I, lvl b ≤ t.castSucc → lvl a ≤ t.castSucc
  have hR' : IsPreposet R' := isPreposet_iff.mpr
    ⟨fun _ _ _ h ↦ h, fun _ _ _ h1 h2 t ht hb ↦ h1 t ht (h2 t ht hb)⟩
  have htot' (a b : Fin n) : R' a b ∨ R' b a := by
    by_contra h; obtain ⟨h1, h2⟩ := not_or.mp h; simp only [R', not_forall, not_le] at h1 h2
    obtain ⟨t₁, _, hb1, ha1⟩ := h1; obtain ⟨t₂, _, ha2, hb2⟩ := h2
    rcases le_total t₁ t₂ with hle | hle
    · exact (hb2.trans_le hb1).not_ge (Fin.castSucc_le_castSucc_iff.mpr hle)
    · exact (ha1.trans_le ha2).not_ge (Fin.castSucc_le_castSucc_iff.mpr hle)
  have hF_eq : F = PointedCone.hull ℝ (u '' {t | u t ∈ F}) :=
    PointedCone.Face.eq_hull_image ⟨F, hF⟩ hspan
  refine ⟨R', hR', htot', le_antisymm ?_ ?_⟩
  · rw [hF_eq]; refine Submodule.span_le.mpr ?_; rintro _ ⟨t, htF, rfl⟩
    exact (cutVec_mem_preposetBraidCone R' (g t.castSucc)).mpr fun a b hab hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hab t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htF⟩) (Finset.mem_filter.mp hb).2⟩
  · intro x hx
    obtain ⟨hnn, hxeq⟩ := hdec x (mem_preposetBraidCone_iff.mpr fun a b hab ↦
      (mem_preposetBraidCone_iff.mp hx) a b fun t _ hb ↦ ((hlvl_le a b).mp hab).trans hb)
    rw [mem_preposetBraidCone_iff] at hx
    have hc0 (t : Fin m) (htI : t ∉ I) : x.1 (rep t.succ) - x.1 (rep t.castSucc) = 0 := by
      have hrel (s : Fin m) (hsI : s ∈ I) :
          lvl (rep t.succ) ≤ s.castSucc ↔ lvl (rep t.castSucc) ≤ s.castSucc := by
        rw [hrep, hrep, Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
        exact lt_iff_le_and_ne.trans (and_iff_left fun hst ↦ htI (hst ▸ hsI))
      exact sub_eq_zero.mpr (le_antisymm
        (hx _ _ fun s hs h ↦ (hrel s hs).mpr h) (hx _ _ fun s hs h ↦ (hrel s hs).mp h))
    rw [hxeq, ← Finset.sum_subset (Finset.subset_univ I) fun t _ ht ↦ by simp [hc0 t ht]]
    exact Submodule.sum_mem _ fun t ht ↦ F.smul_mem (hnn t) (Finset.mem_filter.mp ht).2

private lemma isFaceOf_preposetBraidCone_of_total {n : ℕ} {R Q : Fin n → Fin n → Prop}
    (hR : IsPreposet R ∧ ∀ i j, R i j ∨ R j i) (hRQ : ∀ i j, R i j → Q i j) :
    (preposetBraidCone Q).IsFaceOf (preposetBraidCone R) := by
  classical
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ Q p.1 p.2 ∧ Q p.2 p.1 ∧ R p.1 p.2
  let φ : ConvexBody.zeroSumSubspace n →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ p ∈ S, (x.1 p.2 - x.1 p.1)
      map_add' := fun x y ↦ by
        simp only [Submodule.coe_add, PiLp.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      map_smul' := fun r x ↦ by
        simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hnn : ∀ x ∈ preposetBraidCone R, 0 ≤ φ x := fun x hx ↦ Finset.sum_nonneg fun p hp ↦
    sub_nonneg.mpr ((mem_preposetBraidCone_iff.mp hx) p.1 p.2 (Finset.mem_filter.mp hp).2.2.2)
  have heq : preposetBraidCone Q =
      preposetBraidCone R ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) := by
    refine le_antisymm (le_inf (fun x hx ↦ mem_preposetBraidCone_iff.mpr fun i j hij ↦
        (mem_preposetBraidCone_iff.mp hx) i j (hRQ i j hij)) fun x hx ↦ ?_) ?_
    · rw [mem_preposetBraidCone_iff] at hx; change x ∈ LinearMap.ker φ; rw [LinearMap.mem_ker]
      exact Finset.sum_eq_zero fun p hp ↦ by
        obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hp).2
        exact sub_eq_zero.mpr (le_antisymm (hx _ _ h2) (hx _ _ h1))
    · rintro x ⟨hxR, hxker⟩; change x ∈ preposetBraidCone R at hxR
      change x ∈ LinearMap.ker φ at hxker; rw [LinearMap.mem_ker] at hxker
      rw [mem_preposetBraidCone_iff] at hxR ⊢
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦
        sub_nonneg.mpr (hxR p.1 p.2 (Finset.mem_filter.mp hp).2.2.2)).mp hxker
      intro i j hij; rcases hR.2 i j with hRij | hRji
      · exact hxR i j hRij
      · exact (sub_eq_zero.mp (ht0 (j, i) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hRQ _ _ hRji, hij, hRji⟩))).le
  rw [heq]; exact PointedCone.isFaceOf_inf_ker hnn

/-- The complete simplicial **braid arrangement fan** in `ConvexBody.zeroSumSubspace n`,
consisting of the braid cones `preposetBraidCone R` for total preorders `R` on `Fin n`. -/
noncomputable def braidFan (n : ℕ) : Convex.PolyhedralFan (ConvexBody.zeroSumSubspace n) where
  cones := {σ | ∃ R : Fin n → Fin n → Prop,
    IsPreposet R ∧ (∀ i j, R i j ∨ R j i) ∧ σ = preposetBraidCone R}
  finite_cones := by
    classical
    exact (Set.finite_range (preposetBraidCone (n := n))).subset
      (by rintro _ ⟨R, _, _, rfl⟩; exact ⟨R, rfl⟩)
  isFG := by
    rintro _ ⟨R, hR, htot, rfl⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [braidCone_eq_bot_of_zero]; exact Submodule.fg_bot
    · exact (braidCone_simplicial_and_faces hn ⟨hR, htot⟩).1
  salient := by
    rintro _ ⟨R, hR, htot, rfl⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [braidCone_eq_bot_of_zero]; exact fun x hx hne _ ↦ hne hx
    · exact (braidCone_simplicial_and_faces hn ⟨hR, htot⟩).2.1
  mem_of_isFaceOf := by
    rintro _ F ⟨R, hR, htot, rfl⟩ hF; rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [braidCone_eq_bot_of_zero] at hF
      exact ⟨R, hR, htot, (le_antisymm hF.le bot_le).trans braidCone_eq_bot_of_zero.symm⟩
    · exact (braidCone_simplicial_and_faces hn ⟨hR, htot⟩).2.2.2 F hF
  inf_isFaceOf_left := by
    rintro _ _ ⟨R₁, hR₁, htot₁, rfl⟩ ⟨_, _, _, rfl⟩; rw [← preposetBraidCone_transGen_sup]
    exact isFaceOf_preposetBraidCone_of_total ⟨hR₁, htot₁⟩ fun _ _ hij ↦ .single (.inl hij)

/-- Membership in `(braidFan n).cones`. -/
@[simp] theorem mem_braidFan_cones {n : ℕ} {σ : PointedCone ℝ (ConvexBody.zeroSumSubspace n)} :
    σ ∈ (braidFan n).cones ↔ ∃ R : Fin n → Fin n → Prop,
      IsPreposet R ∧ (∀ i j, R i j ∨ R j i) ∧ σ = preposetBraidCone R := by rfl

/-- `braidFan n` is complete in `ConvexBody.zeroSumSubspace n`. -/
theorem isComplete_braidFan (n : ℕ) : (braidFan n).IsComplete := by
  rw [Convex.PolyhedralFan.isComplete_iff]; intro x
  exact ⟨preposetBraidCone (fun i j ↦ x.1 i ≤ x.1 j),
    mem_braidFan_cones.mpr ⟨fun i j ↦ x.1 i ≤ x.1 j,
      isPreposet_iff.mpr ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_trans⟩, fun _ _ ↦ le_total _ _, rfl⟩,
    mem_preposetBraidCone_iff.mpr fun _ _ h ↦ h⟩

/-- `braidFan n` is simplicial. -/
theorem isSimplicial_braidFan (n : ℕ) : (braidFan n).IsSimplicial := by
  rw [Convex.PolyhedralFan.isSimplicial_iff]
  rintro σ hσ; obtain ⟨R, hR, htot, rfl⟩ := mem_braidFan_cones.mp hσ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [braidCone_eq_bot_of_zero]; exact ⟨∅, Set.finite_empty, linearIndepOn_empty ℝ id, by simp⟩
  · exact (braidCone_simplicial_and_faces hn ⟨hR, htot⟩).2.2.1

/-- Every permutation chamber `braidPermCone π` belongs to `braidFan n`. -/
theorem braidPermCone_mem_braidFan {n : ℕ} (π : Equiv.Perm (Fin n)) :
    braidPermCone π ∈ (braidFan n).cones := by
  refine mem_braidFan_cones.mpr ⟨fun i j ↦ π.symm i ≤ π.symm j,
    isPreposet_iff.mpr ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_trans⟩, fun _ _ ↦ le_total _ _, ?_⟩
  ext x; simp only [mem_braidPermCone_iff, mem_preposetBraidCone_iff, Monotone]
  exact ⟨fun h i j hij ↦ by simpa using h hij,
    fun h a b hab ↦ by simpa using h (π a) (π b) (by simpa using hab)⟩

/-- Under `IsProperComplex K`, every permutation chamber `braidPermCone π` is contained in a
unique facet cone `bierCone τ` (`τ.rest.card = 1`). -/
theorem existsUnique_facet_braidPermCone_le_bierCone {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (π : Equiv.Perm (Fin n)) :
    ∃! τ : BierExtendedFace K, τ.rest.card = 1 ∧ braidPermCone π ≤ bierCone τ := by
  classical
  obtain ⟨hn, _⟩ := isProperComplex_iff.mp hK; have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hioi (q : Fin n) : (Finset.Ioi q).image π = ((Finset.Iic q).image π)ᶜ := by
    ext i; simp only [Finset.mem_image, Finset.mem_Ioi, Finset.mem_compl, Finset.mem_Iic]
    exact ⟨by rintro ⟨j, hj, rfl⟩ ⟨k, hk, hjk⟩; obtain rfl := π.injective hjk; exact hj.not_ge hk,
      fun h ↦ ⟨π.symm i, lt_of_not_ge fun hle ↦ h ⟨π.symm i, hle, by simp⟩, by simp⟩⟩
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ (Finset.Iic k).image π ∉ K
  have hS_ne : S.Nonempty := ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hu : (Finset.Iic (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n)).image π =
          Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ Finset.mem_image.mpr
        ⟨π.symm i, Finset.mem_Iic.mpr (Nat.le_sub_one_of_lt (π.symm i).isLt), by simp⟩
      rwa [hu]⟩⟩
  let p : Fin n := S.min' hS_ne
  have hp_notK : (Finset.Iic p).image π ∉ K := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
  let A₁ := (Finset.Iio p).image π; let A₂ := (Finset.Ioi p).image π
  have hA₁ : (A₁ : Set (Fin n)) ∈ K.faceIdeal := by
    rw [PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff]
    by_cases hp0 : p.1 = 0
    · left; refine Finset.image_eq_empty.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_)
      have hlt : j.1 < p.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hj); omega
    · right; let p' : Fin n := ⟨p.1 - 1, by omega⟩
      have hIio : Finset.Iio p = Finset.Iic p' := Finset.ext fun j ↦ by
        simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]; dsimp [p']; omega
      have hns : p' ∉ S := fun h ↦
        not_lt_of_ge (S.min'_le p' h) (Fin.lt_def.mpr (by dsimp [p']; omega))
      rw [Finset.mem_filter, not_and, not_not] at hns
      simpa [A₁, hIio] using hns (Finset.mem_univ p')
  have hA₂ : (A₂ : Set (Fin n)) ∈ K.alexanderDual.faceIdeal := by
    rw [mem_dual_ideal_iff' hK]; dsimp only [A₂]; rw [hioi p, compl_compl,
      PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff, not_or]
    exact ⟨Finset.Nonempty.ne_empty ⟨π p, Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr le_rfl)⟩,
      hp_notK⟩
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hi1
    obtain ⟨j₂, hj₂, h12⟩ := Finset.mem_image.mp hi2; obtain rfl := π.injective h12
    exact not_lt_of_gt (Finset.mem_Ioi.mp hj₂) (Finset.mem_Iio.mp hj₁)
  let τ : BierExtendedFace K := ⟨A₁, A₂, hA₁, hA₂, hdisj⟩
  have hr : τ.rest = {π p} := Finset.ext fun i ↦ by
    simp only [BierExtendedFace.mem_rest_iff, Finset.mem_singleton, τ, A₁, A₂, Finset.mem_image,
      Finset.mem_Iio, Finset.mem_Ioi, not_exists, not_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ π.symm_apply_eq.mp (le_antisymm
        (not_lt.mp fun h ↦ h2 _ h (by simp)) (not_lt.mp fun h ↦ h1 _ h (by simp))),
      by rintro rfl; exact ⟨fun _ hj heq ↦ (π.injective heq ▸ hj).ne rfl,
        fun _ hj heq ↦ (π.injective heq ▸ hj).ne' rfl⟩⟩
  have hle : braidPermCone π ≤ bierCone τ := by
    intro x hx; rw [mem_braidPermCone_iff] at hx; rw [mem_bierCone_iff]; intro a b hab
    have ha : π.symm a ≤ p := by
      rcases (bierGenRel_iff τ).mp hab with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h; simpa using (Finset.mem_Iio.mp hj).le
      · rw [hr, Finset.mem_singleton] at h; simp [h]
      · rw [hr, Finset.mem_singleton] at h; simp [h]
    have hb : p ≤ π.symm b := by
      rcases (bierGenRel_iff τ).mp hab with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · rw [hr, Finset.mem_singleton] at h; simp [h]
      · rw [hr, Finset.mem_singleton] at h; simp [h]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h; simpa using (Finset.mem_Ioi.mp hj).le
    simpa using hx (ha.trans hb)
  refine ⟨τ, ⟨by rw [hr, Finset.card_singleton], hle⟩, fun τ' ⟨hc', hle'⟩ ↦ ?_⟩
  let x₀ : ConvexBody.zeroSumSubspace n :=
    circuitCombination stdCircuit (fun i ↦ (π.symm i : ℝ))
  have hx₀ (k : Fin n) : x₀.1 (π k) = (k : ℝ) - (n : ℝ)⁻¹ * ∑ i : Fin n, (π.symm i : ℝ) := by
    dsimp only [x₀]; rw [circuitCombination_stdCircuit_apply, Equiv.symm_apply_apply]
  have hxlt {a b : Fin n} (hab : a < b) : x₀.1 (π a) < x₀.1 (π b) := by
    rw [hx₀, hx₀]; linarith [Nat.cast_lt (α := ℝ).mpr (Fin.lt_def.mp hab)]
  have hxc := mem_bierCone_iff.mp (hle' (mem_braidPermCone_iff.mpr fun a b hab ↦ by
    dsimp only; rw [hx₀, hx₀]; linarith [Nat.cast_le (α := ℝ).mpr (Fin.le_def.mp hab)]))
  obtain ⟨ν, hr'⟩ := Finset.card_eq_one.mp hc'; let p' : Fin n := π.symm ν
  have hν : ν = π p' := (π.apply_symm_apply ν).symm
  have hνr : ν ∈ τ'.rest := hr' ▸ Finset.mem_singleton_self ν
  have hnr (j : Fin n) (hne : j ≠ p') : π j ∉ τ'.rest := fun h ↦
    hne (π.injective (hν ▸ Finset.mem_singleton.mp (hr' ▸ h)))
  have hj1 {j : Fin n} (hj : j < p') : π j ∈ τ'.fst := by_contra fun hnf ↦ by
    have hns : π j ∈ τ'.snd := by_contra fun hns' ↦ hnr j hj.ne (τ'.mem_rest_iff.mpr ⟨hnf, hns'⟩)
    have h1 := hxc ν (π j) ((bierGenRel_iff τ').mpr (.inr (.inr ⟨hνr, hns⟩)))
    have h2 := hxlt hj; rw [← hν] at h2; linarith
  have hj2 {j : Fin n} (hj : p' < j) : π j ∈ τ'.snd := by_contra fun hns ↦ by
    have hnf : π j ∈ τ'.fst := by_contra fun hnf' ↦ hnr j hj.ne' (τ'.mem_rest_iff.mpr ⟨hnf', hns⟩)
    have h1 := hxc (π j) ν ((bierGenRel_iff τ').mpr (.inl ⟨hnf, hνr⟩))
    have h2 := hxlt hj; rw [← hν] at h2; linarith
  have hfe : τ'.fst = (Finset.Iio p').image π := Finset.ext fun i ↦ by
    simp only [Finset.mem_image, Finset.mem_Iio]
    refine ⟨fun hi ↦ ?_, by rintro ⟨j, hj, rfl⟩; exact hj1 hj⟩
    have hne : π.symm i ≠ p' := fun h ↦
      (τ'.mem_rest_iff.mp hνr).1 (by rw [hν, ← h, π.apply_symm_apply]; exact hi)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨π.symm i, h, by simp⟩
    · exact absurd (hj2 h) (by simpa using Finset.disjoint_left.mp τ'.disjoint hi)
  have hse : τ'.snd = (Finset.Ioi p').image π := Finset.ext fun i ↦ by
    simp only [Finset.mem_image, Finset.mem_Ioi]
    refine ⟨fun hi ↦ ?_, by rintro ⟨j, hj, rfl⟩; exact hj2 hj⟩
    have hne : π.symm i ≠ p' := fun h ↦
      (τ'.mem_rest_iff.mp hνr).2 (by rw [hν, ← h, π.apply_symm_apply]; exact hi)
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (hj1 h) (by simpa using Finset.disjoint_right.mp τ'.disjoint hi)
    · exact ⟨π.symm i, h, by simp⟩
  have hpeq : p' = p := le_antisymm
    (by_contra fun hlt ↦ by
      rw [not_le] at hlt
      have hm : (((Finset.Iic p).image π : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal :=
        K.faceIdeal.lower (Finset.coe_subset.mpr (hfe ▸ Finset.image_subset_image fun _ hj ↦
          Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hj).trans_lt hlt))) τ'.fst_mem
      exact hp_notK ((PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hm).resolve_left
        (Finset.Nonempty.ne_empty ⟨π p, Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr le_rfl)⟩)))
    (by_contra fun hlt ↦ by
      rw [not_le] at hlt
      have hns : p' ∉ S := fun h ↦ not_lt_of_ge (S.min'_le p' h) hlt
      rw [Finset.mem_filter, not_and, not_not] at hns
      have hs := (mem_dual_ideal_iff' hK τ'.snd).mp τ'.snd_mem
      rw [hse, hioi p', compl_compl] at hs
      exact hs (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr
        (.inr (hns (Finset.mem_univ p')))))
  exact BierExtendedFace.ext (by rw [hfe, hpeq]) (by rw [hse, hpeq])

end BraidFan

end Papers.arxiv_2108_00618

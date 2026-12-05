module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bodini, Matthieu Latapy,
   "Generalized Tilings with Height Functions", arXiv:2101.08347,
   https://arxiv.org/abs/2101.08347. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08347.DualColorableComplexes
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.RotationMap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Tilings with Height Functions: Planar 2-Dual-Colorable Complexes

Formalizes general planar 2-dual-colorable length-`k` cycle complexes and Section 4.1
balanced-boundary contractibility (`potential1.tex:803-847`) of Olivier Bodini and Matthieu Latapy,
*"Generalized Tilings with Height Functions"* (`arXiv:2101.08347`; Morfismos, Vol. 7, No. 1, 2003),
under standard Lean axioms:

- **Planar-map discrete exactness (`H¹(S²) = 0`)**: `exists_potential_of_all_bridges` and
  `exists_potential_of_planarMap_faceSum_zero` on `SimpleGraph.RotationScheme` + `IsPlanarMap`.
- **General Section 4.1 contractibility**: `PlanarTwoColorableCellComplex`,
  `toPolycell_isContractible_of_hasBalancedBoundary`, `unique_tmax_of_isFull`,
  `connected_and_distribLattice_of_isFull`, and `peelMaximalTiling_decides_tilability`.
- **Non-domino (`k = 3` calisson) non-vacuity witness**: `calissonHexagonComplex` (6 alternating
  triangles on 7 vertices) with genus-0 rotation scheme, balanced boundary, connectivity, fullness,
  and a 3-lozenge tiling witness.
-/

namespace Papers.arxiv_2101_08347

open Finset

public section

/-! ### Part 1: Universal Planar-Map Exactness (`H¹(S²) = 0`) -/

/-- The finite set of darts in the `R.facePerm`-orbit of `d₀`. -/
noncomputable def faceOrbitFinset {W : Type*} [Finite W] {G : SimpleGraph W}
    (R : G.RotationScheme) (d₀ : G.Dart) : Finset G.Dart :=
  let _ : Finite G.Dart :=
    Finite.of_injective SimpleGraph.Dart.toProd SimpleGraph.Dart.toProd_injective
  (Set.toFinite {d : G.Dart | R.facePerm.SameCycle d₀ d}).toFinset

/-- Membership in `faceOrbitFinset`. -/
@[simp] lemma mem_faceOrbitFinset {W : Type*} [Finite W] {G : SimpleGraph W}
    (R : G.RotationScheme) (d₀ d : G.Dart) :
    d ∈ faceOrbitFinset R d₀ ↔ R.facePerm.SameCycle d₀ d := by
  simp [faceOrbitFinset]

private lemma sum_sub_faceOrbit {W : Type*} [Finite W] {G : SimpleGraph W}
    (R : G.RotationScheme) (d₀ : G.Dart) (φ : W → ℤ) :
    ∑ d ∈ faceOrbitFinset R d₀, (φ d.snd - φ d.fst) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij (fun d _ ↦ R.facePerm d)
    (fun _ hd ↦ (mem_faceOrbitFinset R d₀ _).mpr (((mem_faceOrbitFinset R d₀ _).mp hd).trans
      ⟨1, by simp⟩)) (fun _ _ _ _ h ↦ R.facePerm.injective h)
    (fun y hy ↦ ⟨R.facePerm.symm y, (mem_faceOrbitFinset R d₀ _).mpr
      (((mem_faceOrbitFinset R d₀ _).mp hy).trans ⟨-1, by simp⟩), R.facePerm.apply_symm_apply y⟩)
    (fun d _ ↦ by rw [R.fst_facePerm d])

/-- **Forest exactness**: if every edge of a finite simple graph `G` is a bridge, then every
skew-symmetric integer `1`-cochain `f : G.Dart → ℤ` is the coboundary of an integer potential
`φ : W → ℤ`. -/
theorem exists_potential_of_all_bridges {W : Type*} [Finite W] {G : SimpleGraph W}
    (hbr : ∀ d : G.Dart, ¬ (G.deleteEdges {d.edge}).Reachable d.fst d.snd)
    {f : G.Dart → ℤ} (hskew : ∀ d : G.Dart, f d.symm = -f d) :
    ∃ φ : W → ℤ, ∀ d : G.Dart, f d = φ d.snd - φ d.fst := by
  classical
  suffices ∀ (n : ℕ) (H : SimpleGraph W), Nat.card H.edgeSet = n →
      (∀ d : H.Dart, ¬ (H.deleteEdges {d.edge}).Reachable d.fst d.snd) →
      ∀ f : H.Dart → ℤ, (∀ d : H.Dart, f d.symm = -f d) →
      ∃ φ : W → ℤ, ∀ d : H.Dart, f d = φ d.snd - φ d.fst from
    this (Nat.card G.edgeSet) G rfl hbr f hskew
  intro n; induction n with
  | zero =>
    intro H hE _ f _; refine ⟨fun _ ↦ 0, fun d ↦ ?_⟩
    have := Nat.card_pos_iff.mpr ⟨⟨d.edge, d.edge_mem⟩, Set.toFinite _⟩; omega
  | succ n ih =>
    intro H hE hbrH f hskewH
    obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card H.edgeSet)).1
    induction e using Sym2.ind with
    | _ u v =>
      let d₁ : H.Dart := ⟨(u, v), he⟩; let H' := H.deleteEdges {d₁.edge}
      let eqv := SimpleGraph.deleteEdgeDartEquiv H d₁.edge
      have hE' : Nat.card H'.edgeSet = n := by
        have := SimpleGraph.card_edgeSet_deleteEdgeDart d₁; dsimp only [H']; omega
      have hbr' : ∀ d' : H'.Dart, ¬ (H'.deleteEdges {d'.edge}).Reachable d'.fst d'.snd :=
        fun d' hr ↦ hbrH (eqv d').1 (hr.mono fun _ _ h ↦ SimpleGraph.deleteEdges_adj.mpr
          ⟨(SimpleGraph.deleteEdges_adj.mp (SimpleGraph.deleteEdges_adj.mp h).1).1,
            (SimpleGraph.deleteEdges_adj.mp h).2⟩)
      obtain ⟨φ', hφ'⟩ := ih H' hE' hbr' (fun d' ↦ f (eqv d').1) (fun d' ↦ hskewH (eqv d').1)
      let δ : ℤ := f d₁ - (φ' d₁.snd - φ' d₁.fst)
      refine ⟨fun x ↦ if H'.Reachable d₁.snd x then φ' x + δ else φ' x, fun d ↦ ?_⟩
      by_cases hedge : d.edge = d₁.edge
      · have hnr : ¬ H'.Reachable d₁.snd d₁.fst := fun hr ↦ hbrH d₁ hr.symm
        rcases (SimpleGraph.dart_edge_eq_iff d d₁).mp hedge with rfl | rfl
        · simp only [SimpleGraph.Reachable.rfl, ↓reduceIte, hnr, δ]; ring
        · change f d₁.symm = (if H'.Reachable d₁.snd d₁.fst then φ' d₁.fst + δ else φ' d₁.fst) -
            (if H'.Reachable d₁.snd d₁.snd then φ' d₁.snd + δ else φ' d₁.snd)
          rw [hskewH d₁]; simp only [SimpleGraph.Reachable.rfl, ↓reduceIte, hnr, δ]; ring
      · have hadj' : H'.Adj d.fst d.snd := SimpleGraph.deleteEdges_adj.mpr ⟨d.adj, hedge⟩
        have hiff : H'.Reachable d₁.snd d.snd ↔ H'.Reachable d₁.snd d.fst :=
          ⟨fun h ↦ h.trans hadj'.symm.reachable, fun h ↦ h.trans hadj'.reachable⟩
        have hval : f d = φ' d.snd - φ' d.fst := by
          have h1 := hφ' (eqv.symm ⟨d, hedge⟩)
          have hfd : f (eqv (eqv.symm ⟨d, hedge⟩)).1 = f d := by simp
          rw [hfd] at h1; exact h1
        by_cases hr : H'.Reachable d₁.snd d.fst
        · simp only [hr, hiff.mpr hr, ↓reduceIte]; linarith
        · simp only [hr, mt hiff.mp hr, ↓reduceIte]; exact hval

private lemma permCongr_sameCycle_iff {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (x y : β) :
    (e.permCongr σ).SameCycle x y ↔ σ.SameCycle (e.symm x) (e.symm y) := by
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩ <;>
    rw [show (e.permCongr σ) ^ k = e.permCongr (σ ^ k) from
      (map_zpow (Equiv.permCongrHom e) σ k).symm, Equiv.permCongr_apply] at *
  · exact e.injective (by simpa using hk)
  · rw [hk, e.apply_symm_apply]

private lemma sameCycle_twoCycle_iff {α : Type*} [Finite α] {σ : Equiv.Perm α} {a b : α}
    (hab : σ a = b) (hba : σ b = a) (x : α) : σ.SameCycle b x ↔ x = a ∨ x = b := by
  constructor
  · intro h; obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq; clear h; induction m with
    | zero => exact Or.inr rfl
    | succ m ihm =>
      rw [pow_succ', Equiv.Perm.mul_apply]; rcases ihm with h | h <;> rw [h]
      · exact Or.inr hab
      · exact Or.inl hba
  · rintro (rfl | rfl)
    · exact ⟨1, by rw [zpow_one]; exact hba⟩
    · exact Equiv.Perm.SameCycle.rfl

/-- **Planar-map discrete exactness (`H¹(S²) = 0`)**: on any finite genus-0 planar map `(G, R)`,
a skew-symmetric integer `1`-cochain `f : G.Dart → ℤ` whose sum vanishes around every
`R.facePerm`-orbit is the coboundary of an integer vertex potential `φ : W → ℤ`. -/
theorem exists_potential_of_planarMap_faceSum_zero {W : Type*} [Finite W] {G : SimpleGraph W}
    {R : G.RotationScheme} (hP : SimpleGraph.IsPlanarMap R) {f : G.Dart → ℤ}
    (hskew : ∀ d : G.Dart, f d.symm = -f d)
    (hface : ∀ d₀ : G.Dart, ∑ d ∈ faceOrbitFinset R d₀, f d = 0) :
    ∃ φ : W → ℤ, ∀ d : G.Dart, f d = φ d.snd - φ d.fst := by
  classical
  suffices ∀ (n : ℕ) (H : SimpleGraph W) (RH : H.RotationScheme),
      Nat.card H.edgeSet = n → SimpleGraph.IsPlanarMap RH →
      ∀ f : H.Dart → ℤ, (∀ d : H.Dart, f d.symm = -f d) →
      (∀ d₀ : H.Dart, ∑ d ∈ faceOrbitFinset RH d₀, f d = 0) →
      ∃ φ : W → ℤ, ∀ d : H.Dart, f d = φ d.snd - φ d.fst from
    this (Nat.card G.edgeSet) G R rfl hP f hskew hface
  intro n; induction n with
  | zero =>
    intro H _ hE _ f _ _; refine ⟨fun _ ↦ 0, fun d ↦ ?_⟩
    have := Nat.card_pos_iff.mpr ⟨⟨d.edge, d.edge_mem⟩, Set.toFinite _⟩; omega
  | succ n ih =>
    intro H RH hE hPH f hskewH hfaceH
    by_cases hall : ∀ d : H.Dart, ¬ (H.deleteEdges {d.edge}).Reachable d.fst d.snd
    · exact exists_potential_of_all_bridges hall hskewH
    · push Not at hall; obtain ⟨d₁, hreach⟩ := hall
      let H' := H.deleteEdges {d₁.edge}; let RH' := RH.deleteEdgeDart d₁
      have hE' : Nat.card H'.edgeSet = n := by
        have := SimpleGraph.card_edgeSet_deleteEdgeDart d₁; dsimp only [H']; omega
      obtain ⟨hPH', hsc_iff⟩ := hPH.deleteEdgeDart d₁
      have hnot : ¬ RH.facePerm.SameCycle d₁ d₁.symm := fun h ↦ (hsc_iff.mp h) hreach
      let eqv := SimpleGraph.deleteEdgeDartEquiv H d₁.edge
      let f' : H'.Dart → ℤ := fun d' ↦ f (eqv d').1
      have _ : Finite H.Dart :=
        Finite.of_injective SimpleGraph.Dart.toProd SimpleGraph.Dart.toProd_injective
      let φ := RH.facePerm; let φ₁ := Equiv.swap d₁ (RH.rot d₁) * φ
      let φ₂ := Equiv.swap d₁.symm (RH.rot d₁.symm) * φ₁
      have hF := RH.facePerm_deleteEdgeDart_eq d₁
      have hφd₂ : φ d₁.symm = RH.rot d₁ := by simp [φ]
      have hsc_d₂ : φ.SameCycle d₁.symm (RH.rot d₁) := ⟨1, by rw [zpow_one]; exact hφd₂⟩
      have hne1 : d₁ ≠ RH.rot d₁ := fun h ↦
        hnot (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one, hφd₂, ← h]⟩)
      have hne2 : d₁.symm ≠ RH.rot d₁.symm := fun h ↦ hnot ⟨1, by rw [zpow_one]; exact h.symm⟩
      have hsplit1 := SimpleGraph.swap_mul_split_orbits hne1
        (SimpleGraph.permOrbitCount_swap_mul_of_not_sameCycle
          (fun h : φ.SameCycle d₁ (RH.rot d₁) ↦ hnot (h.trans hsc_d₂.symm))).2
      rw [show Equiv.swap d₁ (RH.rot d₁) * φ₁ = φ by simp [φ₁, ← mul_assoc]] at hsplit1
      have hφ₁_d₂ : φ₁ d₁.symm = d₁ := by
        change Equiv.swap d₁ (RH.rot d₁) (φ d₁.symm) = d₁; rw [hφd₂, Equiv.swap_apply_right]
      have hφ₁_d₁ : φ₁ d₁ = RH.rot d₁.symm := by
        change Equiv.swap d₁ (RH.rot d₁) (RH.rot d₁.symm) = RH.rot d₁.symm
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ d₁.snd_ne_fst ((RH.fst_rot d₁.symm).symm.trans (congrArg (·.fst) h)))
          (fun h ↦ d₁.snd_ne_fst
            ((RH.fst_rot d₁.symm).symm.trans ((congrArg (·.fst) h).trans (RH.fst_rot d₁))))
      have hsplit2 := SimpleGraph.swap_mul_split_orbits hne2
        (⟨2, by change φ₁ (φ₁ d₁.symm) = RH.rot d₁.symm; rw [hφ₁_d₂, hφ₁_d₁]⟩ :
          φ₁.SameCycle d₁.symm (RH.rot d₁.symm))
      have hφ₁_d₁d₂ : φ₁.SameCycle d₁.symm d₁ := ⟨1, by rw [zpow_one]; exact hφ₁_d₂⟩
      have hφ₂_of_φ₁ : ∀ z, z ≠ d₁ → z ≠ d₁.symm → φ₁.SameCycle d₁.symm z →
          φ₂.SameCycle (RH.rot d₁.symm) z := fun z h1 h2 hsc ↦
        ((hsplit2.2.1 z).mp hsc).resolve_left fun h ↦
          ((sameCycle_twoCycle_iff hF.2.1 hF.2.2.1 z).mp h).elim h1 h2
      have hsc_RH' : ∀ x y : H'.Dart,
          RH'.facePerm.SameCycle x y ↔ φ₂.SameCycle (eqv x).1 (eqv y).1 := fun x y ↦ by
        rw [show RH'.facePerm = eqv.symm.permCongr (φ₂.subtypePerm hF.1) from hF.2.2.2,
          permCongr_sameCycle_iff, Equiv.symm_symm, Equiv.Perm.sameCycle_subtypePerm]
      have hface' : ∀ d₀' : H'.Dart, ∑ d' ∈ faceOrbitFinset RH' d₀', f' d' = 0 := by
        intro d₀'; let x₀ := (eqv d₀').1
        have hx₀_ne := not_or.mp (mt (SimpleGraph.dart_edge_eq_iff x₀ d₁).mpr (eqv d₀').2)
        rw [show ∑ d' ∈ faceOrbitFinset RH' d₀', f' d' =
            ∑ y ∈ (faceOrbitFinset RH' d₀').image (fun d' ↦ (eqv d').1), f y from
          (Finset.sum_image fun _ _ _ _ hab ↦ eqv.injective (Subtype.ext hab)).symm]
        by_cases hmerged : φ.SameCycle d₁ x₀ ∨ φ.SameCycle d₁.symm x₀
        · have hφ₂_x₀ := hφ₂_of_φ₁ x₀ hx₀_ne.1 hx₀_ne.2
            (hφ₁_d₁d₂.trans ((hsplit1.2.1 x₀).mpr (hmerged.imp id fun h ↦ hsc_d₂.symm.trans h)))
          have hset : (faceOrbitFinset RH' d₀').image (fun d' ↦ (eqv d').1) =
              (faceOrbitFinset RH d₁).erase d₁ ∪ (faceOrbitFinset RH d₁.symm).erase d₁.symm := by
            ext y; simp only [mem_image, mem_faceOrbitFinset, mem_union, mem_erase, hsc_RH']
            constructor
            · rintro ⟨d', hd', rfl⟩
              have hne := not_or.mp (mt (SimpleGraph.dart_edge_eq_iff (eqv d').1 d₁).mpr (eqv d').2)
              have h1 := hφ₁_d₁d₂.symm.trans ((hsplit2.2.1 _).mpr (Or.inr (hφ₂_x₀.trans hd')))
              exact ((hsplit1.2.1 _).mp h1).imp (⟨hne.1, ·⟩) (fun hb ↦ ⟨hne.2, hsc_d₂.trans hb⟩)
            · intro hy
              have hy_ne : y ≠ d₁ ∧ y ≠ d₁.symm := hy.elim (fun h ↦ ⟨h.1, fun e ↦ hnot (e ▸ h.2)⟩)
                (fun h ↦ ⟨fun e ↦ hnot (e ▸ h.2).symm, h.1⟩)
              refine ⟨eqv.symm ⟨y, mt (SimpleGraph.dart_edge_eq_iff y d₁).mp
                (not_or.mpr hy_ne)⟩, ?_, by simp⟩
              simpa [x₀] using hφ₂_x₀.symm.trans (hφ₂_of_φ₁ y hy_ne.1 hy_ne.2 (hφ₁_d₁d₂.trans
                ((hsplit1.2.1 y).mpr (hy.imp (·.2) (fun h ↦ hsc_d₂.symm.trans h.2)))))
          have hdisj : Disjoint ((faceOrbitFinset RH d₁).erase d₁)
              ((faceOrbitFinset RH d₁.symm).erase d₁.symm) := Finset.disjoint_left.mpr fun y h1 h2 ↦
            hnot (((mem_faceOrbitFinset RH d₁ y).mp (mem_erase.mp h1).2).trans
              ((mem_faceOrbitFinset RH d₁.symm y).mp (mem_erase.mp h2).2).symm)
          rw [hset, Finset.sum_union hdisj,
            Finset.sum_erase_eq_sub ((mem_faceOrbitFinset RH d₁ d₁).mpr Equiv.Perm.SameCycle.rfl),
            Finset.sum_erase_eq_sub
              ((mem_faceOrbitFinset RH d₁.symm d₁.symm).mpr Equiv.Perm.SameCycle.rfl),
            hfaceH d₁, hfaceH d₁.symm, hskewH d₁]; ring
        · push Not at hmerged
          have hnot_φ₁ : ¬ φ₁.SameCycle d₁ x₀ := fun h ↦
            ((hsplit1.2.1 x₀).mp h).elim hmerged.1 (fun hb ↦ hmerged.2 (hsc_d₂.trans hb))
          have hnot_φ₁' : ¬ φ₁.SameCycle d₁.symm x₀ := fun h ↦ hnot_φ₁ (hφ₁_d₁d₂.symm.trans h)
          have hset : (faceOrbitFinset RH' d₀').image (fun d' ↦ (eqv d').1) =
              faceOrbitFinset RH x₀ := by
            ext y; simp only [mem_image, mem_faceOrbitFinset, hsc_RH']
            constructor
            · rintro ⟨d', hd', rfl⟩
              exact (hsplit1.2.2 x₀ _ hnot_φ₁).mpr ((hsplit2.2.2 x₀ _ hnot_φ₁').mp hd')
            · intro hy
              have hy_ne : y ≠ d₁ ∧ y ≠ d₁.symm :=
                ⟨fun h ↦ hmerged.1 (h ▸ hy).symm, fun h ↦ hmerged.2 (h ▸ hy).symm⟩
              refine ⟨eqv.symm ⟨y, mt (SimpleGraph.dart_edge_eq_iff y d₁).mp
                (not_or.mpr hy_ne)⟩, ?_, by simp⟩
              simpa [x₀] using (hsplit2.2.2 x₀ y hnot_φ₁').mpr ((hsplit1.2.2 x₀ y hnot_φ₁).mp hy)
          rw [hset]; exact hfaceH x₀
      obtain ⟨ψ, hψ⟩ := ih H' RH' hE' hPH' f' (fun d' ↦ hskewH (eqv d').1) hface'
      have hψ_ne : ∀ d : H.Dart, d.edge ≠ d₁.edge → f d = ψ d.snd - ψ d.fst := fun d hd ↦ by
        have h1 := hψ (eqv.symm ⟨d, hd⟩); have hfd : f' (eqv.symm ⟨d, hd⟩) = f d := by simp [f']
        rw [hfd] at h1; exact h1
      have hψ_d₁ : f d₁ = ψ d₁.snd - ψ d₁.fst := by
        let O := faceOrbitFinset RH d₁
        have hd₁O : d₁ ∈ O := (mem_faceOrbitFinset RH d₁ d₁).mpr Equiv.Perm.SameCycle.rfl
        have hsum_f : f d₁ + ∑ d ∈ O.erase d₁, f d = 0 := by
          rw [Finset.add_sum_erase O f hd₁O]; exact hfaceH d₁
        have hsum_ψ : (ψ d₁.snd - ψ d₁.fst) + ∑ d ∈ O.erase d₁, (ψ d.snd - ψ d.fst) = 0 := by
          rw [Finset.add_sum_erase O (fun d ↦ ψ d.snd - ψ d.fst) hd₁O]
          exact sum_sub_faceOrbit RH d₁ ψ
        have hcongr : ∑ d ∈ O.erase d₁, f d = ∑ d ∈ O.erase d₁, (ψ d.snd - ψ d.fst) :=
          Finset.sum_congr rfl fun d hd ↦ hψ_ne d (mt (SimpleGraph.dart_edge_eq_iff d d₁).mp
            (not_or.mpr ⟨(mem_erase.mp hd).1,
              fun h ↦ hnot (h ▸ (mem_faceOrbitFinset RH d₁ d).mp (mem_erase.mp hd).2)⟩))
        linarith
      refine ⟨ψ, fun d ↦ ?_⟩
      by_cases hedge : d.edge = d₁.edge
      · rcases (SimpleGraph.dart_edge_eq_iff d d₁).mp hedge with rfl | rfl
        · exact hψ_d₁
        · rw [hskewH d₁, hψ_d₁]; change -(ψ d₁.snd - ψ d₁.fst) = ψ d₁.fst - ψ d₁.snd; ring
      · exact hψ_ne d hedge

/-! ### Part 2: `PlanarTwoColorableCellComplex` & General Section 4.1 Contractibility -/

/-- A planar 2-dual-colorable length-`k` cell complex (`potential1.tex:803-846`), carrying a
genus-0 planar rotation system `rot` on `toPolycell.undirectedGraph` whose interior facial cycles
realize the ambient counterclockwise boundary of every cell `c ∈ cells`. -/
structure PlanarTwoColorableCellComplex (V : Type*) [DecidableEq V] (k : ℕ) extends
    TwoColorableCellComplex V k where
  /-- Combinatorial rotation system on the undirected underlying graph of `toPolycell`. -/
  rot : toTwoColorableCellComplex.toPolycell.undirectedGraph.RotationScheme
  /-- The rotation system is a genus-0 planar map (`χ = 2 * compCount`). -/
  isPlanar : SimpleGraph.IsPlanarMap rot
  /-- Every cell `c ∈ cells` is an ambient counterclockwise facial cycle of `rot.facePerm`. -/
  cells_are_faces : ∀ c ∈ cells, ∀ i : Fin c.verts.length,
    let u := c.verts[i]
    let v := c.verts[(i.1 + 1) % c.verts.length]'(Nat.mod_lt _
      (List.length_pos_iff.mpr c.nonempty))
    let w := c.verts[(i.1 + 2) % c.verts.length]'(Nat.mod_lt _
      (List.length_pos_iff.mpr c.nonempty))
    ∀ (d₁ d₂ : toTwoColorableCellComplex.toPolycell.undirectedGraph.Dart),
      d₁.fst.1 = u → d₁.snd.1 = v → d₂.fst.1 = v → d₂.snd.1 = w →
      rot.facePerm d₁ = d₂

namespace PlanarTwoColorableCellComplex

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- **General Section 4.1 contractibility (`potential1.tex:842-844`)**: every planar
2-dual-colorable length-`k` cell complex with a balanced boundary is contractible. -/
theorem toPolycell_isContractible_of_hasBalancedBoundary
    (X : PlanarTwoColorableCellComplex V k) (hb : X.toPolycell.HasBalancedBoundary) :
    X.toPolycell.IsContractible := by
  rw [Polycell.isContractible_def]
  refine ⟨hb, fun C hCb ↦ ⟨fun hT c hc ↦
    X.toPolycell.cellFlux_eq_zero_of_isTension X.thurstonDigraph_isOriented hT hc, fun hcells ↦ ?_⟩⟩
  let P := X.toPolycell; let G := P.undirectedGraph
  have _ : Finite P.vertices := Finite.of_fintype _
  have _ : Finite G.Dart :=
    Finite.of_injective SimpleGraph.Dart.toProd SimpleGraph.Dart.toProd_injective
  let f : G.Dart → ℤ := fun d ↦ arcFlux X.thurstonDigraph C d.fst.1 d.snd.1
  have hskew : ∀ d : G.Dart, f d.symm = -f d := fun d ↦ by
    change arcFlux X.thurstonDigraph C d.snd.1 d.fst.1 =
      -arcFlux X.thurstonDigraph C d.fst.1 d.snd.1
    rcases ((P.undirectedGraph_adj d.fst d.snd).mp d.adj).2 with h1 | h2
    · have ha := P.adj_of_mem_edges h1
      rw [arcFlux_of_adj C ha, arcFlux_of_not_adj C (X.thurstonDigraph_isOriented ha)]
    · have ha := P.adj_of_mem_edges h2
      rw [arcFlux_of_adj C ha, arcFlux_of_not_adj C (X.thurstonDigraph_isOriented ha), neg_neg]
  obtain ⟨ψ, hψ⟩ := boundary_potential_of_hasBalancedBoundary X.thurstonDigraph_isOriented P hb
  let psiExt : P.vertices → ℤ := fun x ↦
    if hx : x.1 ∈ P.boundaryVertices then ψ ⟨x.1, hx⟩ else 0
  have hface : ∀ d₀ : G.Dart, ∑ d ∈ faceOrbitFinset X.rot d₀, f d = 0 := by
    intro d₀; let O := faceOrbitFinset X.rot d₀; change ∑ d ∈ O, f d = 0
    by_cases hhit : ∃ d ∈ O, ∃ c ∈ X.cells, (d.fst.1, d.snd.1) ∈ c.ambientArcs
    · obtain ⟨d₁, hd₁O, c, hc, harc⟩ := hhit
      have hpos : 0 < c.verts.length := List.length_pos_iff.mpr c.nonempty
      have hcP : X.thurstonCell hc ∈ P.cells := by
        rw [X.toPolycell_cells]; exact mem_image.mpr ⟨⟨c, hc⟩, mem_attach _ _, rfl⟩
      have harc_mem : ∀ j : Fin c.verts.length,
          let u := c.verts[j]
          let v := c.verts[(j.1 + 1) % c.verts.length]'(Nat.mod_lt _ hpos)
          (u, v) ∈ P.edges ∨ (v, u) ∈ P.edges := fun j ↦ by
        have hA := c.mem_ambientArcs_iff.mpr ⟨j, rfl⟩
        by_cases hb' : c.isBlack
        · exact Or.inl ((P.mem_edges_iff).mpr ⟨X.thurstonCell hc, hcP, by
            rw [X.thurstonCell_edges hc, DualColoredCycle.mem_thurstonArcs_iff]
            simpa [hb'] using hA⟩)
        · exact Or.inr ((P.mem_edges_iff).mpr ⟨X.thurstonCell hc, hcP, by
            rw [X.thurstonCell_edges hc, DualColoredCycle.mem_thurstonArcs_iff]
            simpa [hb'] using hA⟩)
      have hver_mem : ∀ j : Fin c.verts.length, c.verts[j] ∈ P.vertices := fun j ↦ by
        rcases harc_mem j with h1 | h2
        · obtain ⟨d, hdP, hed⟩ := (P.mem_edges_iff).mp h1
          exact (P.mem_vertices_iff).mpr ⟨d, hdP, d.fst_mem_vertices_of_mem_edges hed⟩
        · obtain ⟨d, hdP, hed⟩ := (P.mem_edges_iff).mp h2
          exact (P.mem_vertices_iff).mpr ⟨d, hdP, d.snd_mem_vertices_of_mem_edges hed⟩
      let cellDart : Fin c.verts.length → G.Dart := fun j ↦
        let j1 : Fin c.verts.length := ⟨(j.1 + 1) % c.verts.length, Nat.mod_lt _ hpos⟩
        ⟨(⟨c.verts[j], hver_mem j⟩, ⟨c.verts[j1], hver_mem j1⟩),
          (P.undirectedGraph_adj _ _).mpr ⟨fun heq ↦ by
            have hjeq := (List.Nodup.getElem_inj_iff c.nodup).mp (congrArg Subtype.val heq)
            have hk3 : 3 ≤ c.verts.length := (X.length_eq c hc).symm ▸ X.three_le_k
            have hjlt := j.2; dsimp only [j1] at hjeq
            by_cases hlast : j.1 + 1 = c.verts.length
            · rw [hlast, Nat.mod_self] at hjeq; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hjeq; omega, harc_mem j⟩⟩
      have hstep : ∀ j : Fin c.verts.length,
          X.rot.facePerm (cellDart j) =
            cellDart ⟨(j.1 + 1) % c.verts.length, Nat.mod_lt _ hpos⟩ := fun j ↦
        X.cells_are_faces c hc j (cellDart j) _ rfl rfl rfl (by
          change c.verts[((j.1 + 1) % c.verts.length + 1) % c.verts.length]'(Nat.mod_lt _ hpos) =
            c.verts[(j.1 + 2) % c.verts.length]'(Nat.mod_lt _ hpos)
          congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j.1 + 1 + 1 = j.1 + 2 by omega])
      have hpow : ∀ (m : ℕ) (j : Fin c.verts.length),
          (X.rot.facePerm ^ m) (cellDart j) =
            cellDart ⟨(j.1 + m) % c.verts.length, Nat.mod_lt _ hpos⟩ := by
        intro m; induction m with
        | zero => intro j; simp [Nat.mod_eq_of_lt j.2]
        | succ m ihm =>
          intro j; rw [pow_succ', Equiv.Perm.mul_apply, ihm, hstep]
          congr 1; apply Fin.ext; dsimp only
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      obtain ⟨i₀, hi₀⟩ := c.mem_ambientArcs_iff.mp harc
      have hd₁_eq : d₁ = cellDart i₀ := SimpleGraph.Dart.ext _ _
        (Prod.ext (Subtype.ext (congrArg Prod.fst hi₀)) (Subtype.ext (congrArg Prod.snd hi₀)))
      have hO_eq : O = Finset.univ.image cellDart := by
        ext d; simp only [O, mem_faceOrbitFinset, mem_image, mem_univ, true_and]
        have hsc01 := (mem_faceOrbitFinset X.rot d₀ d₁).mp hd₁O
        constructor
        · intro hcy; obtain ⟨m, hm⟩ := (hsc01.symm.trans hcy).exists_nat_pow_eq
          exact ⟨⟨(i₀.1 + m) % c.verts.length, Nat.mod_lt _ hpos⟩, by
            rw [← hpow m i₀, ← hd₁_eq, hm]⟩
        · rintro ⟨j, rfl⟩
          let m := (j.1 + c.verts.length - i₀.1) % c.verts.length
          refine hsc01.trans ⟨(m : ℤ), ?_⟩; rw [zpow_natCast, hd₁_eq, hpow m i₀]
          congr 1; apply Fin.ext; dsimp only [m]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i₀.1 + (j.1 + c.verts.length - i₀.1) = j.1 + c.verts.length by have := i₀.2; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      have hzero : ∑ e ∈ (X.thurstonCell hc).edges, C e.1 e.2 = 0 := by
        rw [← cellFlux_def]; exact hcells _ hcP
      rw [hO_eq, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff c.nodup).mp
        (congrArg (fun d : G.Dart ↦ d.fst.1) h)))]
      by_cases hb' : c.isBlack
      · rw [← hzero]
        refine Finset.sum_bij (fun j _ ↦ ((cellDart j).fst.1, (cellDart j).snd.1))
          (fun j _ ↦ by
            rw [X.thurstonCell_edges hc, DualColoredCycle.mem_thurstonArcs_iff]
            simp only [hb', ↓reduceIte]; exact c.mem_ambientArcs_iff.mpr ⟨j, rfl⟩)
          (fun _ _ _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff c.nodup).mp (congrArg Prod.fst h)))
          (fun e he ↦ by
            rw [X.thurstonCell_edges hc, DualColoredCycle.mem_thurstonArcs_iff] at he
            simp only [hb', ↓reduceIte] at he
            obtain ⟨j, hj⟩ := c.mem_ambientArcs_iff.mp he; exact ⟨j, mem_univ j, hj.symm⟩)
          (fun j _ ↦ arcFlux_of_adj C ((X.thurstonDigraph_adj _ _).mpr ⟨c, hc, by
            rw [DualColoredCycle.mem_thurstonArcs_iff]; simp only [hb', ↓reduceIte]
            exact c.mem_ambientArcs_iff.mpr ⟨j, rfl⟩⟩))
      · rw [← neg_zero, ← hzero, ← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun j _ ↦ ((cellDart j).snd.1, (cellDart j).fst.1))
          (fun j _ ↦ by
            rw [X.thurstonCell_edges hc, DualColoredCycle.mem_thurstonArcs_iff]
            simp only [hb', Bool.false_eq_true, ↓reduceIte]
            exact c.mem_ambientArcs_iff.mpr ⟨j, rfl⟩)
          (fun _ _ _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff c.nodup).mp (congrArg Prod.snd h)))
          (fun e he ↦ by
            rw [X.thurstonCell_edges hc, DualColoredCycle.mem_thurstonArcs_iff] at he
            simp only [hb', Bool.false_eq_true, ↓reduceIte] at he
            obtain ⟨j, hj⟩ := c.mem_ambientArcs_iff.mp he
            exact ⟨j, mem_univ j, Prod.ext (congrArg Prod.snd hj).symm (congrArg Prod.fst hj).symm⟩)
          (fun j _ ↦ arcFlux_of_not_adj C (X.thurstonDigraph_isOriented
            ((X.thurstonDigraph_adj _ _).mpr ⟨c, hc, by
              rw [DualColoredCycle.mem_thurstonArcs_iff]
              simp only [hb', Bool.false_eq_true, ↓reduceIte]
              exact c.mem_ambientArcs_iff.mpr ⟨j, rfl⟩⟩)))
    · push Not at hhit
      have hgrad : ∀ d ∈ O, f d = psiExt d.snd - psiExt d.fst := fun d hd ↦ by
        have hmem_bnd : ∀ e : V × V, e ∈ P.edges →
            (e = (d.fst.1, d.snd.1) ∨ e = (d.snd.1, d.fst.1)) → e ∈ P.boundary := fun e heP hor ↦ by
          rw [X.toPolycell_boundary, mem_filter]; refine ⟨heP, ?_⟩
          obtain ⟨t₀, ht₀⟩ := P.tile_nonempty_of_mem_edges heP
          refine Finset.card_eq_one.mpr ⟨t₀, ?_⟩; ext t; simp only [mem_singleton]
          refine ⟨fun ht ↦ ?_, fun h ↦ h ▸ ht₀⟩
          obtain ⟨htP, het⟩ := (P.mem_tile_iff).mp ht
          obtain ⟨ht₀P, het₀⟩ := (P.mem_tile_iff).mp ht₀
          rw [X.toPolycell_cells] at htP ht₀P
          obtain ⟨⟨c₁, hc₁⟩, _, rfl⟩ := mem_image.mp htP
          obtain ⟨⟨c₂, hc₂⟩, _, rfl⟩ := mem_image.mp ht₀P
          have hrev : ∀ c (hc : c ∈ X.cells), e ∈ (X.thurstonCell hc).edges →
              (d.snd.1, d.fst.1) ∈ c.ambientArcs := fun c hc hec ↦ by
            rw [X.thurstonCell_edges hc] at hec
            have hs : s(d.fst.1, d.snd.1) ∈ c.undirectedEdges := by
              rcases hor with rfl | rfl
              · exact c.sym2_mem_undirectedEdges_of_mem_thurstonArcs hec
              · rw [Sym2.eq_swap]; exact c.sym2_mem_undirectedEdges_of_mem_thurstonArcs hec
            rw [DualColoredCycle.undirectedEdges_def, mem_image] at hs
            obtain ⟨⟨a, b⟩, hab, heqs⟩ := hs
            rcases Sym2.eq_iff.mp heqs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hhit d hd c hc hab).elim
            · exact hab
          by_cases hceq : c₁ = c₂
          · subst hceq; rfl
          · exact (X.planar_orientation_compatible c₁ hc₁ c₂ hc₂ hceq _ _
              (hrev c₁ hc₁ het) (hrev c₂ hc₂ het₀)).elim
        rcases ((P.undirectedGraph_adj d.fst d.snd).mp d.adj).2 with h1 | h2
        · have hbnd := hmem_bnd _ h1 (Or.inl rfl)
          have hbf := (P.mem_boundaryVertices_iff).mpr ⟨_, hbnd, Or.inl rfl⟩
          have hbs := (P.mem_boundaryVertices_iff).mpr ⟨_, hbnd, Or.inr rfl⟩
          have hp : ψ ⟨d.snd.1, hbs⟩ - ψ ⟨d.fst.1, hbf⟩ = 1 := hψ _ hbnd
          simp only [f, arcFlux_of_adj C (P.adj_of_mem_edges h1), hCb _ hbnd, psiExt, hbf, hbs,
            ↓reduceDIte, hp]
        · have hbnd := hmem_bnd _ h2 (Or.inr rfl)
          have hbf := (P.mem_boundaryVertices_iff).mpr ⟨_, hbnd, Or.inr rfl⟩
          have hbs := (P.mem_boundaryVertices_iff).mpr ⟨_, hbnd, Or.inl rfl⟩
          have hp : ψ ⟨d.fst.1, hbf⟩ - ψ ⟨d.snd.1, hbs⟩ = 1 := hψ _ hbnd
          simp only [f, arcFlux_of_not_adj C (X.thurstonDigraph_isOriented (P.adj_of_mem_edges h2)),
            hCb _ hbnd, psiExt, hbf, hbs, ↓reduceDIte]; omega
      rw [Finset.sum_congr rfl hgrad]; exact sum_sub_faceOrbit X.rot d₀ psiExt
  obtain ⟨φ, hφ⟩ := exists_potential_of_planarMap_faceSum_zero X.isPlanar hskew hface
  refine P.isTension_of_potential X.thurstonDigraph_isOriented C φ fun u v huv ↦ ?_
  have ha := P.adj_of_mem_edges huv
  have hne : u ≠ v := fun h ↦
    X.thurstonDigraph_isOriented.isLoopless u.1 (by rw [← congrArg Subtype.val h] at ha; exact ha)
  simpa [f, arcFlux_of_adj C ha] using
    hφ ⟨(u, v), (P.undirectedGraph_adj u v).mpr ⟨hne, Or.inl huv⟩⟩

/-- Unique maximal tiling (`Unique`) for any connected, full, balanced-boundary, tilable
`PlanarTwoColorableCellComplex` (`potential1.tex:573-585, 842-846`). -/
@[instance_reducible]
noncomputable def unique_tmax_of_isFull (X : PlanarTwoColorableCellComplex V k)
    (hb : X.toPolycell.HasBalancedBoundary)
    (hconn : X.toPolycell.IsConnected) (hfull : X.toPolycell.IsFull)
    (ν : X.toPolycell.boundaryVertices) (htil : X.toPolycell.IsTilable) :
    Unique (X.toPolycell.Tmax hconn ν k) :=
  X.toPolycell.unique_tmax_of_isFull X.thurstonDigraph_isOriented X.toPolycell_isKRegular
    (X.toPolycell_isContractible_of_hasBalancedBoundary hb)
    X.card_toPolycell_tile_eq_two_and_uniqueTileEdge.2 hconn hfull ν htil

/-- Connectedness of `Ā_P` and order-faithful distributive-lattice structure for any connected,
full, balanced-boundary, tilable `PlanarTwoColorableCellComplex`
(`potential1.tex:568-571, 738-751, 842-847`). -/
theorem connected_and_distribLattice_of_isFull (X : PlanarTwoColorableCellComplex V k)
    (hb : X.toPolycell.HasBalancedBoundary)
    (hconn : X.toPolycell.IsConnected) (hfull : X.toPolycell.IsFull)
    (ν : X.toPolycell.boundaryVertices) (htil : X.toPolycell.IsTilable) :
    (X.toPolycell.undirectedFlipGraph X.thurstonDigraph_isOriented
        X.toPolycell_isKRegular (X.toPolycell_isContractible_of_hasBalancedBoundary hb)
        X.card_toPolycell_tile_eq_two_and_uniqueTileEdge.2 hconn ν).Connected ∧
      ∃ L : DistribLattice X.toPolycell.Tiling,
        ∀ Q₁ Q₂, @LE.le _ L.toLE Q₁ Q₂ ↔
          X.toPolycell.flipLe X.thurstonDigraph_isOriented X.toPolycell_isKRegular
            (X.toPolycell_isContractible_of_hasBalancedBoundary hb)
            X.card_toPolycell_tile_eq_two_and_uniqueTileEdge.2 hconn ν Q₁ Q₂ :=
  let hC := X.toPolycell_isContractible_of_hasBalancedBoundary hb
  let hu := X.card_toPolycell_tile_eq_two_and_uniqueTileEdge.2
  ⟨X.toPolycell.connected_undirectedFlipGraph_of_isFull X.thurstonDigraph_isOriented
      X.toPolycell_isKRegular hC hu hconn hfull ν htil,
    X.toPolycell.fullFlipDistribLattice X.thurstonDigraph_isOriented
      X.toPolycell_isKRegular hC hu hconn hfull ν,
    fun Q₁ Q₂ ↦ X.toPolycell.fullFlipDistribLattice_le_iff X.thurstonDigraph_isOriented
      X.toPolycell_isKRegular hC hu hconn hfull ν Q₁ Q₂⟩

/-- Algorithm 1 decides tilability for any connected, full, balanced-boundary
`PlanarTwoColorableCellComplex` (`potential1.tex:605-609, 842-847`). -/
theorem peelMaximalTiling_decides_tilability (X : PlanarTwoColorableCellComplex V k)
    (hb : X.toPolycell.HasBalancedBoundary)
    (hconn : X.toPolycell.IsConnected) (hfull : X.toPolycell.IsFull)
    (ν : X.toPolycell.boundaryVertices) :
    (let S := X.toPolycell.interiorEdges.filter fun e ↦
        (X.toPolycell.peelMaximalTiling hfull ν k).tension e = 1 - (k : ℤ)
     ∀ c ∈ X.toPolycell.cells, (c.edges ∩ S).card = 1) ↔ X.toPolycell.IsTilable :=
  X.toPolycell.peelMaximalTiling_decides_tilability X.thurstonDigraph_isOriented
    X.toPolycell_isKRegular (X.toPolycell_isContractible_of_hasBalancedBoundary hb)
    X.card_toPolycell_tile_eq_two_and_uniqueTileEdge.2 hconn hfull ν

end PlanarTwoColorableCellComplex

/-! ### Part 3: Concrete Non-Domino (`k = 3` Calisson) Non-Vacuity Witness -/

/-- The `i`-th triangular face (`i : Fin 6`) of the 7-vertex hexagonal calisson complex:
`[0, 1, 2]` (black), `[0, 2, 3]` (white), `[0, 3, 4]` (black), `[0, 4, 5]` (white),
`[0, 5, 6]` (black), `[0, 6, 1]` (white). -/
def calissonTriangle (i : Fin 6) : DualColoredCycle (Fin 7) where
  verts := [0, ⟨i.1 + 1, by omega⟩, ⟨(i.1 + 1) % 6 + 1, by omega⟩]
  nonempty := by simp
  nodup := by fin_cases i <;> decide
  isBlack := decide (i.1 % 2 = 0)

private lemma calissonTriangle_ambientArcs (i : Fin 6) :
    (calissonTriangle i).ambientArcs =
      {(0, ⟨i.1 + 1, by omega⟩), (⟨i.1 + 1, by omega⟩, ⟨(i.1 + 1) % 6 + 1, by omega⟩),
       (⟨(i.1 + 1) % 6 + 1, by omega⟩, 0)} := by
  ext e; rw [DualColoredCycle.mem_ambientArcs_iff]; simp only [calissonTriangle, mem_insert,
    mem_singleton]; constructor
  · rintro ⟨⟨m, hm⟩, rfl⟩; change m < 3 at hm; interval_cases m <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, by simp⟩, rfl⟩
    · exact ⟨⟨1, by simp⟩, rfl⟩
    · exact ⟨⟨2, by simp⟩, by simp⟩

private lemma calissonTriangle_undirectedEdges (i : Fin 6) :
    (calissonTriangle i).undirectedEdges =
      {s(0, ⟨i.1 + 1, by omega⟩), s(⟨i.1 + 1, by omega⟩, ⟨(i.1 + 1) % 6 + 1, by omega⟩),
       s(⟨(i.1 + 1) % 6 + 1, by omega⟩, 0)} := by
  rw [DualColoredCycle.undirectedEdges_def, calissonTriangle_ambientArcs]; simp

private def calissonAdjBool (u v : Fin 7) : Bool :=
  u != v && (u == 0 || v == 0 || u.1 % 6 + 1 == v.1 || v.1 % 6 + 1 == u.1)
private def calissonBndBool (u v : Fin 7) : Bool :=
  u != 0 && v != 0 && u.1 % 2 == 1 && (v.1 == u.1 % 6 + 1 || u.1 == v.1 % 6 + 1)
private def calissonArcBool (u v : Fin 7) : Bool :=
  (u == 0 && (v == 1 || v == 3 || v == 5)) ||
  (v == 0 && (u == 2 || u == 4 || u == 6)) || calissonBndBool u v
private def calissonNext (u v : Fin 7) : Fin 7 :=
  if u = 0 then if v = 0 then 0 else ⟨(v.1 + 4) % 6 + 1, by omega⟩
  else if v = 0 then ⟨u.1 % 6 + 1, by omega⟩
  else if v.1 = u.1 % 6 + 1 then ⟨(u.1 + 4) % 6 + 1, by omega⟩
  else if v.1 = (u.1 + 4) % 6 + 1 then 0 else v
private def calissonPrev (u v : Fin 7) : Fin 7 := (calissonNext u)^[if u = 0 then 5 else 2] v
private def calissonFaceId (u v : Fin 7) : Fin 7 :=
  if u = 0 then ⟨(v.1 + 5) % 6, by omega⟩
  else if v = 0 then ⟨(u.1 + 4) % 6, by omega⟩
  else if v.1 = u.1 % 6 + 1 then ⟨(u.1 + 5) % 6, by omega⟩ else 6
private def calissonFaceRepProd (i : Fin 7) : Fin 7 × Fin 7 :=
  if h : i.1 < 6 then (0, ⟨i.1 + 1, by omega⟩) else (2, 1)
private def calissonFaceStep (p : Fin 7 × Fin 7) : Fin 7 × Fin 7 := (p.2, calissonNext p.2 p.1)

private def calissonSimpleGraph : SimpleGraph (Fin 7) where
  Adj u v := calissonAdjBool u v = true
  symm := ⟨fun {u v} ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

private local instance instDecidableRelCalissonSimpleGraph :
    DecidableRel calissonSimpleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (calissonAdjBool u v = true))

private def calissonRotPerm : Equiv.Perm calissonSimpleGraph.Dart where
  toFun d := ⟨(d.fst, calissonNext d.fst d.snd), (by decide : ∀ u v : Fin 7,
    calissonAdjBool u v = true → calissonAdjBool u (calissonNext u v) = true) d.fst d.snd d.adj⟩
  invFun d := ⟨(d.fst, calissonPrev d.fst d.snd), (by decide : ∀ u v : Fin 7,
    calissonAdjBool u v = true → calissonAdjBool u (calissonPrev u v) = true) d.fst d.snd d.adj⟩
  left_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl ((by decide : ∀ u v : Fin 7,
    calissonAdjBool u v = true → calissonPrev u (calissonNext u v) = v) d.fst d.snd d.adj))
  right_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl ((by decide : ∀ u v : Fin 7,
    calissonAdjBool u v = true → calissonNext u (calissonPrev u v) = v) d.fst d.snd d.adj))

private def calissonRot : calissonSimpleGraph.RotationScheme where
  rot := calissonRotPerm
  fst_rot _ := rfl
  sameCycle_of_fst_eq {d₁ d₂} hfst := by
    obtain ⟨k, hk⟩ := (by decide : ∀ u v w : Fin 7, calissonAdjBool u v = true →
      calissonAdjBool u w = true → ∃ k : Fin 6, (calissonNext u)^[k.1] v = w)
      d₁.fst d₁.snd d₂.snd d₁.adj (hfst ▸ d₂.adj)
    refine ⟨(k.1 : ℤ), ?_⟩; rw [zpow_natCast]
    have hiter : ∀ (m : ℕ) (d : calissonSimpleGraph.Dart),
        ((calissonRotPerm ^ m) d).toProd = (d.fst, (calissonNext d.fst)^[m] d.snd) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro d; rw [pow_succ', Equiv.Perm.mul_apply]; have h1 := ihm d
        change (((calissonRotPerm ^ m) d).fst,
          calissonNext ((calissonRotPerm ^ m) d).fst ((calissonRotPerm ^ m) d).snd) = _
        rw [congrArg Prod.fst h1, congrArg Prod.snd h1, Function.iterate_succ_apply']
    exact SimpleGraph.Dart.ext _ _ ((hiter k.1 d₁).trans (Prod.ext hfst hk))

private lemma calissonSimpleGraph_connected : calissonSimpleGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ x : Fin 7, calissonSimpleGraph.Reachable 0 x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (show calissonAdjBool 0 x = true by
        fin_cases x <;> simp_all [calissonAdjBool])
  exact (h0 u).symm.trans (h0 v)

private lemma calissonRot_isPlanarMap : SimpleGraph.IsPlanarMap calissonRot := by
  have hV : Nat.card (Fin 7) = 7 := by simp
  have hE : Nat.card calissonSimpleGraph.edgeSet = 12 := by rw [Nat.card_eq_fintype_card]; decide
  have hIso : SimpleGraph.isoCount calissonSimpleGraph = 0 := by
    have : IsEmpty {v : Fin 7 // ∀ w, ¬ calissonSimpleGraph.Adj v w} := ⟨fun ⟨v, hv⟩ ↦ by
      fin_cases v <;> first | exact hv 1 (by decide) | exact hv 0 (by decide)⟩
    exact Nat.card_of_isEmpty
  have hComp : SimpleGraph.compCount calissonSimpleGraph = 1 := by
    have _ : Unique calissonSimpleGraph.ConnectedComponent :=
      ⟨⟨calissonSimpleGraph.connectedComponentMk 0⟩, fun c ↦ SimpleGraph.ConnectedComponent.ind
        (fun x ↦ SimpleGraph.ConnectedComponent.sound (calissonSimpleGraph_connected x 0)) c⟩
    exact Nat.card_unique
  have hFaceStep_pow : ∀ (m : ℕ) (d : calissonSimpleGraph.Dart),
      ((calissonRot.facePerm ^ m) d).toProd = calissonFaceStep^[m] d.toProd := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro d; rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ihm d]; rfl
  have hId_step : ∀ u v : Fin 7, calissonAdjBool u v = true →
      calissonFaceId v (calissonNext v u) = calissonFaceId u v := by decide
  have hId_pow : ∀ (m : ℕ) (d : calissonSimpleGraph.Dart),
      calissonFaceId ((calissonRot.facePerm ^ m) d).fst ((calissonRot.facePerm ^ m) d).snd =
        calissonFaceId d.fst d.snd := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro d; rw [pow_succ', Equiv.Perm.mul_apply]
      exact (hId_step _ _ ((calissonRot.facePerm ^ m) d).adj).trans (ihm d)
  let rep : Fin 7 → calissonSimpleGraph.Dart := fun i ↦ ⟨calissonFaceRepProd i, (by decide :
    ∀ i : Fin 7, calissonAdjBool (calissonFaceRepProd i).1 (calissonFaceRepProd i).2 = true) i⟩
  have hOrb : SimpleGraph.permOrbitCount calissonRot.facePerm = 7 := by
    rw [SimpleGraph.permOrbitCount_def]
    refine (Nat.card_congr (Equiv.mk
      (Quotient.lift (fun d : calissonSimpleGraph.Dart ↦ calissonFaceId d.fst d.snd)
        (fun d₁ _ h ↦ by obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq; exact (hId_pow m d₁).symm))
      (fun i ↦ ⟦rep i⟧)
      (fun q ↦ Quotient.inductionOn q fun d ↦ by
        apply Quotient.sound
        obtain ⟨k, hk⟩ := (by decide : ∀ u v : Fin 7, calissonAdjBool u v = true →
          ∃ k : Fin 6, calissonFaceStep^[k.1] (calissonFaceRepProd (calissonFaceId u v)) = (u, v))
          d.fst d.snd d.adj
        exact ⟨(k.1 : ℤ), by
          rw [zpow_natCast]; exact SimpleGraph.Dart.ext _ _ ((hFaceStep_pow k.1 _).trans hk)⟩)
      (by decide : ∀ i : Fin 7,
        calissonFaceId (calissonFaceRepProd i).1 (calissonFaceRepProd i).2 = i))).trans (by simp)
  have hFace0 : SimpleGraph.permOrbitCount calissonRot.facePerm +
      SimpleGraph.isoCount calissonSimpleGraph = 7 := by rw [hOrb, hIso]
  have hFace : calissonRot.faceCount = 7 := hFace0
  have hEuler0 : (Nat.card (Fin 7) : ℤ) - (Nat.card calissonSimpleGraph.edgeSet : ℤ) +
      (calissonRot.faceCount : ℤ) = 2 := by
    rw [hV, hE, hFace]; norm_num
  have hEuler : calissonRot.eulerChar = 2 := hEuler0
  exact (SimpleGraph.isPlanarMap_iff calissonRot).mpr (by rw [hEuler, hComp]; norm_num)

/-- The 7-vertex hexagonal calisson `TwoColorableCellComplex (Fin 7) 3`. -/
def calissonCellComplex : TwoColorableCellComplex (Fin 7) 3 where
  three_le_k := le_rfl
  cells := Finset.univ.image calissonTriangle
  length_eq c hc := by obtain ⟨i, _, rfl⟩ := mem_image.mp hc; rfl
  inter_edges_subsingleton c₁ hc₁ c₂ hc₂ hne := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc₁; obtain ⟨j, _, rfl⟩ := mem_image.mp hc₂
    have hij : i ≠ j := fun h ↦ hne (congrArg calissonTriangle h)
    rw [calissonTriangle_undirectedEdges, calissonTriangle_undirectedEdges]
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  edge_card_le_two s := by
    refine le_trans (Finset.card_le_card (show
      ((Finset.univ.image calissonTriangle).filter fun c ↦ s ∈ c.undirectedEdges) ⊆
      (Finset.univ.filter fun i : Fin 6 ↦ s ∈ (calissonTriangle i).undirectedEdges).image
        calissonTriangle by
      intro c hc; obtain ⟨hcI, hs⟩ := mem_filter.mp hc; obtain ⟨i, _, rfl⟩ := mem_image.mp hcI
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hs⟩, rfl⟩))
      (le_trans Finset.card_image_le ?_)
    induction s using Sym2.ind with
    | _ u v => simp_rw [calissonTriangle_undirectedEdges]; fin_cases u <;> fin_cases v <;> decide
  two_colorable c₁ hc₁ c₂ hc₂ hne s hs₁ hs₂ := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc₁; obtain ⟨j, _, rfl⟩ := mem_image.mp hc₂
    have hij : i ≠ j := fun h ↦ hne (congrArg calissonTriangle h)
    rw [calissonTriangle_undirectedEdges] at hs₁ hs₂
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide |
      (simp only [mem_insert, mem_singleton] at hs₁ hs₂
       rcases hs₁ with rfl | rfl | rfl <;> simp at hs₂)
  planar_orientation_compatible c₁ hc₁ c₂ hc₂ hne u v h1 h2 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc₁; obtain ⟨j, _, rfl⟩ := mem_image.mp hc₂
    have hij : i ≠ j := fun h ↦ hne (congrArg calissonTriangle h)
    rw [calissonTriangle_ambientArcs] at h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
      (rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        exact absurd (h1.symm.trans h2) (by decide))

private lemma calissonTriangle_mem_thurstonArcs_iff (i : Fin 6) (u v : Fin 7) :
    (u, v) ∈ (calissonTriangle i).thurstonArcs ↔
      (if i.1 % 2 = 0 then (u, v) else (v, u)) ∈
        ({(0, ⟨i.1 + 1, by omega⟩), (⟨i.1 + 1, by omega⟩, ⟨(i.1 + 1) % 6 + 1, by omega⟩),
          (⟨(i.1 + 1) % 6 + 1, by omega⟩, 0)} : Finset (Fin 7 × Fin 7)) := by
  rw [DualColoredCycle.mem_thurstonArcs_iff, calissonTriangle_ambientArcs]
  simp only [calissonTriangle, decide_eq_true_eq]

private lemma calisson_mem_edges_iff (u v : Fin 7) :
    (u, v) ∈ calissonCellComplex.toPolycell.edges ↔ calissonArcBool u v = true := by
  rw [Polycell.mem_edges_iff]; constructor
  · rintro ⟨d, hd, hed⟩; rw [calissonCellComplex.toPolycell_cells] at hd
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := mem_image.mp hd
    rw [calissonCellComplex.thurstonCell_edges hc] at hed
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc; rw [calissonTriangle_mem_thurstonArcs_iff] at hed
    clear * - hed; revert i u v hed; decide
  · intro h
    obtain ⟨i, hi⟩ := (by decide : ∀ u v : Fin 7, calissonArcBool u v = true →
      ∃ i : Fin 6, (if i.1 % 2 = 0 then (u, v) else (v, u)) ∈
        ({(0, ⟨i.1 + 1, by omega⟩), (⟨i.1 + 1, by omega⟩, ⟨(i.1 + 1) % 6 + 1, by omega⟩),
          (⟨(i.1 + 1) % 6 + 1, by omega⟩, 0)} : Finset (Fin 7 × Fin 7))) u v h
    have hc : calissonTriangle i ∈ calissonCellComplex.cells := mem_image.mpr ⟨i, mem_univ i, rfl⟩
    refine ⟨calissonCellComplex.thurstonCell hc, ?_, ?_⟩
    · rw [calissonCellComplex.toPolycell_cells]
      exact mem_image.mpr ⟨⟨calissonTriangle i, hc⟩, mem_attach _ _, rfl⟩
    · rw [calissonCellComplex.thurstonCell_edges hc, calissonTriangle_mem_thurstonArcs_iff]
      exact hi

private lemma calisson_mem_vertices (v : Fin 7) : v ∈ calissonCellComplex.toPolycell.vertices := by
  obtain ⟨w, hw | hw⟩ := (by decide : ∀ v : Fin 7,
      ∃ w : Fin 7, calissonArcBool v w = true ∨ calissonArcBool w v = true) v
  · obtain ⟨c, hc, hec⟩ := (calissonCellComplex.toPolycell.mem_edges_iff).mp
      ((calisson_mem_edges_iff v w).mpr hw)
    exact (calissonCellComplex.toPolycell.mem_vertices_iff).mpr
      ⟨c, hc, c.fst_mem_vertices_of_mem_edges hec⟩
  · obtain ⟨c, hc, hec⟩ := (calissonCellComplex.toPolycell.mem_edges_iff).mp
      ((calisson_mem_edges_iff w v).mpr hw)
    exact (calissonCellComplex.toPolycell.mem_vertices_iff).mpr
      ⟨c, hc, c.snd_mem_vertices_of_mem_edges hec⟩

private def calissonGraphIso :
    calissonSimpleGraph ≃g calissonCellComplex.toPolycell.undirectedGraph where
  toFun v := ⟨v, calisson_mem_vertices v⟩
  invFun v := v.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    rw [Polycell.undirectedGraph_adj]
    change ((⟨u, calisson_mem_vertices u⟩ : calissonCellComplex.toPolycell.vertices) ≠
      ⟨v, calisson_mem_vertices v⟩ ∧ ((u, v) ∈ calissonCellComplex.toPolycell.edges ∨
        (v, u) ∈ calissonCellComplex.toPolycell.edges)) ↔ calissonAdjBool u v = true
    simp only [ne_eq, Subtype.mk.injEq, calisson_mem_edges_iff]; revert u v; decide

/-- Concrete non-domino (`k = 3`, calisson) planar 2-dual-colorable cell complex: the 7-vertex
hexagonal complex of 6 alternating triangles around a central vertex (`potential1.tex:831-847`). -/
def calissonHexagonComplex : PlanarTwoColorableCellComplex (Fin 7) 3 where
  toTwoColorableCellComplex := calissonCellComplex
  rot := calissonGraphIso.mapRotationScheme calissonRot
  isPlanar := calissonGraphIso.isPlanarMap_mapRotationScheme.mpr calissonRot_isPlanarMap
  cells_are_faces c hc i d₁ d₂ h1f h1s h2f h2s := by
    rw [calissonGraphIso.facePerm_mapRotationScheme, Equiv.permCongr_apply]
    apply SimpleGraph.Dart.ext; apply Prod.ext <;> apply Subtype.ext
    · change d₁.snd.1 = d₂.fst.1; rw [h1s, h2f]
    · change calissonNext d₁.snd.1 d₁.fst.1 = d₂.snd.1; rw [h1f, h1s, h2s]
      obtain ⟨j, _, rfl⟩ := mem_image.mp hc; rcases i with ⟨m, hm⟩; change m < 3 at hm
      fin_cases j <;> interval_cases m <;> simp [calissonTriangle, calissonNext]

private lemma calisson_mem_boundary_iff (u v : Fin 7) :
    (u, v) ∈ calissonHexagonComplex.toPolycell.boundary ↔ calissonBndBool u v = true := by
  change (u, v) ∈ calissonCellComplex.toPolycell.boundary ↔ _
  have hci : ∀ i : Fin 6, calissonTriangle i ∈ calissonCellComplex.cells :=
    fun i ↦ mem_image.mpr ⟨i, mem_univ i, rfl⟩
  have hcard : (calissonCellComplex.toPolycell.tile (u, v)).card =
      (Finset.univ.filter fun i : Fin 6 ↦ (u, v) ∈ (calissonTriangle i).thurstonArcs).card := by
    refine (Finset.card_bij (fun i _ ↦ calissonCellComplex.thurstonCell (hci i)) ?_ ?_ ?_).symm
    · intro i hi
      rw [Polycell.mem_tile_iff, calissonCellComplex.toPolycell_cells,
        calissonCellComplex.thurstonCell_edges (hci i)]
      exact ⟨mem_image.mpr ⟨⟨calissonTriangle i, hci i⟩, mem_attach _ _, rfl⟩,
        (mem_filter.mp hi).2⟩
    · intro i _ j _ h
      have he := congrArg DirectedCircuit.edges h
      rw [calissonCellComplex.thurstonCell_edges (hci i),
        calissonCellComplex.thurstonCell_edges (hci j)] at he
      have hiff : ∀ a b : Fin 7, (a, b) ∈ (calissonTriangle i).thurstonArcs ↔
          (a, b) ∈ (calissonTriangle j).thurstonArcs := fun _ _ ↦ by rw [he]
      simp_rw [calissonTriangle_mem_thurstonArcs_iff] at hiff
      clear * - hiff; revert i j hiff; decide
    · intro d hd; obtain ⟨hdP, hed⟩ := (Polycell.mem_tile_iff _).mp hd
      rw [calissonCellComplex.toPolycell_cells] at hdP
      obtain ⟨⟨c, hc⟩, _, rfl⟩ := mem_image.mp hdP; obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      rw [calissonCellComplex.thurstonCell_edges] at hed
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, hed⟩, rfl⟩
  rw [calissonCellComplex.toPolycell_boundary, mem_filter, calisson_mem_edges_iff, hcard]
  simp_rw [calissonTriangle_mem_thurstonArcs_iff]; clear hcard hci; revert u v; decide

/-- `calissonHexagonComplex` has balanced boundary (`potential1.tex:842-844`). -/
theorem calissonHexagonComplex_hasBalancedBoundary :
    calissonHexagonComplex.toPolycell.HasBalancedBoundary := by
  rw [Polycell.hasBalancedBoundary_def]; intro u p
  let P := calissonHexagonComplex.toPolycell
  let ψ : P.boundaryVertices → ℤ := fun v ↦ if v.1.1 % 2 = 0 then 1 else 0
  have hpot : ∀ a b : P.boundaryVertices, P.boundaryDigraph.Adj a b → (1 : ℤ) = ψ b - ψ a := by
    intro ⟨a, _⟩ ⟨b, _⟩ hab; rw [Polycell.boundaryDigraph_adj, calisson_mem_boundary_iff] at hab
    exact (by decide : ∀ x y : Fin 7, calissonBndBool x y = true →
      (1 : ℤ) = (if y.1 % 2 = 0 then 1 else 0) - (if x.1 % 2 = 0 then 1 else 0)) a b hab
  rw [Polycell.boundaryFlux_def, walkFlux_of_potential (P.boundaryDigraph_isOriented
    calissonHexagonComplex.thurstonDigraph_isOriented) _ ψ hpot p, sub_self]

/-- `calissonHexagonComplex` is connected. -/
theorem calissonHexagonComplex_isConnected :
    calissonHexagonComplex.toPolycell.IsConnected := by
  rw [Polycell.isConnected_def]; change calissonCellComplex.toPolycell.undirectedGraph.Connected
  have _ : Nonempty calissonCellComplex.toPolycell.vertices := ⟨calissonGraphIso 0⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  simpa using (calissonSimpleGraph_connected (calissonGraphIso.symm u)
    (calissonGraphIso.symm v)).map calissonGraphIso.toHom

/-- `calissonHexagonComplex` is full (its undirected boundary is a connected 6-cycle). -/
theorem calissonHexagonComplex_isFull :
    calissonHexagonComplex.toPolycell.IsFull := by
  rw [Polycell.isFull_def]; let P := calissonHexagonComplex.toPolycell
  have hmem : ∀ v : Fin 7, v ∈ P.boundaryVertices ↔ v ≠ 0 := fun v ↦ by
    rw [Polycell.mem_boundaryVertices_iff]; constructor
    · rintro ⟨⟨a, b⟩, hab, h⟩; rw [calisson_mem_boundary_iff] at hab
      rcases h with rfl | rfl <;> (clear * - hab; revert a b hab; decide)
    · intro hv
      obtain ⟨w, hw | hw⟩ := (by decide : ∀ v : Fin 7, v ≠ 0 →
        ∃ w : Fin 7, calissonBndBool v w = true ∨ calissonBndBool w v = true) v hv
      · exact ⟨(v, w), (calisson_mem_boundary_iff v w).mpr hw, Or.inl rfl⟩
      · exact ⟨(w, v), (calisson_mem_boundary_iff w v).mpr hw, Or.inr rfl⟩
  let b (k : Fin 6) : P.boundaryVertices :=
    ⟨⟨k.1 + 1, by omega⟩, (hmem _).mpr fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  have hstep_dec : ∀ k : Fin 5,
      calissonBndBool ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ = true ∨
      calissonBndBool ⟨k.1 + 2, by omega⟩ ⟨k.1 + 1, by omega⟩ = true := by decide
  have hchain : ∀ m : ℕ, (hm : m < 6) → P.boundaryGraph.Reachable (b 0) (b ⟨m, hm⟩) := by
    intro m; induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ihm =>
      intro hm
      have hstep : P.boundaryGraph.Adj (b ⟨m, by omega⟩) (b ⟨m + 1, hm⟩) :=
        (P.boundaryGraph_adj _ _).mpr ⟨fun h ↦ by
          have := congrArg (fun x : P.boundaryVertices ↦ x.1.1) h; dsimp [b] at this; omega,
          (hstep_dec ⟨m, by omega⟩).imp (calisson_mem_boundary_iff _ _).mpr
            (calisson_mem_boundary_iff _ _).mpr⟩
      exact (ihm (by omega)).trans hstep.reachable
  have hr : ∀ v : P.boundaryVertices, P.boundaryGraph.Reachable (b 0) v := by
    rintro ⟨⟨v, hvlt⟩, hv⟩; have hv0 : v ≠ 0 := fun h ↦ (hmem _).mp hv (Fin.ext h)
    have heq : (⟨⟨v, hvlt⟩, hv⟩ : P.boundaryVertices) = b ⟨v - 1, by omega⟩ :=
      Subtype.ext (Fin.ext (by simp [b]; omega))
    rw [heq]; exact hchain (v - 1) (by omega)
  have _ : Nonempty P.boundaryVertices := ⟨b 0⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hr u).symm.trans (hr v)

/-- `calissonHexagonComplex` is tilable (witnessed by the 3-lozenge tiling with interior spoke
edges `(0, 1)`, `(0, 3)`, `(0, 5)`). -/
theorem calissonHexagonComplex_isTilable :
    calissonHexagonComplex.toPolycell.IsTilable := by
  let P := calissonHexagonComplex.toPolycell
  let S : Finset (Fin 7 × Fin 7) := {(0, 1), (0, 3), (0, 5)}
  have hsub : S ⊆ P.interiorEdges := fun ⟨u, v⟩ huv ↦ by
    rw [Polycell.mem_interiorEdges_iff, calisson_mem_boundary_iff]
    change (u, v) ∈ calissonCellComplex.toPolycell.edges ∧ ¬ calissonBndBool u v = true
    rw [calisson_mem_edges_iff]; simp only [S, mem_insert, mem_singleton, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hcard : ∀ c ∈ P.cells, (c.edges ∩ S).card = 1 := fun d hd ↦ by
    rw [calissonHexagonComplex.toPolycell_cells] at hd
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := mem_image.mp hd; rw [calissonHexagonComplex.thurstonCell_edges hc]
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    rw [show (calissonTriangle i).thurstonArcs ∩ S =
      S.filter fun e ↦ e ∈ (calissonTriangle i).thurstonArcs by ext; simp [and_comm]]
    have hmem : ∀ e : Fin 7 × Fin 7, e ∈ (calissonTriangle i).thurstonArcs ↔
        (if i.1 % 2 = 0 then e else (e.2, e.1)) ∈
          ({(0, ⟨i.1 + 1, by omega⟩), (⟨i.1 + 1, by omega⟩, ⟨(i.1 + 1) % 6 + 1, by omega⟩),
            (⟨(i.1 + 1) % 6 + 1, by omega⟩, 0)} : Finset (Fin 7 × Fin 7)) :=
      fun ⟨u, v⟩ ↦ calissonTriangle_mem_thurstonArcs_iff i u v
    simp_rw [hmem]; clear * -; revert i; decide
  exact (P.isTilable_def).mpr ⟨(P.tilingEquivValidEdgeSet
    calissonHexagonComplex.card_toPolycell_tile_eq_two_and_uniqueTileEdge.2).symm
    ⟨S, hsub, hcard⟩⟩

/-- Non-vacuity witness: `calissonHexagonComplex` is contractible by general Section 4.1
contractibility. -/
theorem calissonHexagonComplex_isContractible :
    calissonHexagonComplex.toPolycell.IsContractible :=
  calissonHexagonComplex.toPolycell_isContractible_of_hasBalancedBoundary
    calissonHexagonComplex_hasBalancedBoundary

/-- Non-vacuity witness on a genuine non-domino (`k = 3`, calisson) complex: connectedness of
`Ā_P` and order-faithful distributive-lattice structure on tilings of `calissonHexagonComplex`. -/
theorem calissonHexagonComplex_connected_and_distribLattice
    (ν : calissonHexagonComplex.toPolycell.boundaryVertices) :
    (calissonHexagonComplex.toPolycell.undirectedFlipGraph
        calissonHexagonComplex.thurstonDigraph_isOriented
        calissonHexagonComplex.toPolycell_isKRegular calissonHexagonComplex_isContractible
        calissonHexagonComplex.card_toPolycell_tile_eq_two_and_uniqueTileEdge.2
        calissonHexagonComplex_isConnected ν).Connected ∧
      ∃ L : DistribLattice calissonHexagonComplex.toPolycell.Tiling,
        ∀ Q₁ Q₂, @LE.le _ L.toLE Q₁ Q₂ ↔
          calissonHexagonComplex.toPolycell.flipLe
            calissonHexagonComplex.thurstonDigraph_isOriented
            calissonHexagonComplex.toPolycell_isKRegular calissonHexagonComplex_isContractible
            calissonHexagonComplex.card_toPolycell_tile_eq_two_and_uniqueTileEdge.2
            calissonHexagonComplex_isConnected ν Q₁ Q₂ :=
  calissonHexagonComplex.connected_and_distribLattice_of_isFull
    calissonHexagonComplex_hasBalancedBoundary calissonHexagonComplex_isConnected
    calissonHexagonComplex_isFull ν calissonHexagonComplex_isTilable

end

end Papers.arxiv_2101_08347

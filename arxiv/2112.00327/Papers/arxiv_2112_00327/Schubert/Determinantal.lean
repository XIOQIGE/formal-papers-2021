module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import Papers.arxiv_2112_00327.Schubert.Defs
public import Papers.arxiv_2112_00327.Schubert.Minors

/-!
# The Determinantal Subfunctor $Y_\sigma$ and Closedness of $Y_\sigma / B$

Formalizes the determinantal subfunctor $Y_\sigma \subseteq \mathrm{GL}_{\mathbb{N}}$, its
$B$-bi-invariance, its containment and Bruhat-order criterion on permutation matrices, and the
closedness of $Y_\sigma / B \subseteq \mathrm{GL}_{\mathbb{N}} / B$ from Section 10 (`AG_Paper.tex`,
lines 2654--2692, 2700, 2734--2737) of Nathaniel Gallup, *Well-Ordered Flag Spaces as Functors of
Points* (`arXiv:2112.00327v1`), under standard Lean axioms.

## Main declarations
* `detSubmatrix`, `map_detSubmatrix`, `detNatTrans`, `ySubfunctor`, `ySubfunctorLiteralSwapped`,
  `one_notMem_ySubfunctorLiteralSwapped`, `isClosedSubfunctor_ySubfunctor`,
  `isFppfSheaf_ySubfunctor`.
* `lowerLeftLinearMap`, `lowerRowEquiv`, `initColEquiv`, `lowerLeftLinearMap_mul_borel`,
  `finsuppMinorIdeal_lowerLeftLinearMap_mul_borel`, `mul_mem_ySubfunctor`,
  `isRightStabInvariant_ySubfunctor`.
* `permMatrix_mem_ySubfunctor_self`, `bruhatLE_of_permMatrix_mem_ySubfunctor`, `yAmbientSuborbit`,
  `yQuotientSubfunctor`, `preimage_glNatQuotientMap_yQuotientSubfunctor`,
  `isFppfSheaf_yQuotientSubfunctor`, `isFppfQuotient_yQuotientSubfunctor`,
  `isClosedSubfunctor_yQuotientSubfunctor`.

## Source correspondence
* $\det_{P, Q}$ and closedness of $Y_\sigma$ (2654), fppf sheaf property of $Y_\sigma$ (2657--2674),
  Lemma `\label{lem: Y sigma stable under B mult}` (2677--2691), permutation-matrix steps of
  Proposition `\label{prop: closed version of a schubert cell contains closure of the schubert`
  `cell}` (2698 & 2700), and Proposition `\label{ref: quotient of y subfunctor is closed}` (2734).

## Formalization Notes
* On line 2654 of `arXiv:2112.00327v1` (`AG_Paper.tex`), $P \subseteq [1, p]$ and
  $Q \subseteq [q, \infty)$ are swapped relative to $r_{\ge p, q}(\sigma)$ (2304) and
  $\pi_p \circ g \circ \iota_q : \mathrm{Span}(e_j \mid j \le q) \to
  \mathrm{Span}(e_i \mid i \ge p)$ (2682 & 2700; `P ⊆ [p, ∞)`, `Q ⊆ [0, q]` in `0`-indexed `ℕ`).
  Under `ySubfunctorLiteralSwapped`, $1 \notin Y_1(k)$ over every nontrivial $k$
  (`one_notMem_ySubfunctorLiteralSwapped`, at $p = 1, q = 0, \ell = 1, P = Q = \{0\}$),
  contradicting $\sigma \in Y_\sigma$ (2698) and $B 1 B \subseteq Y_1 \iff 1 \le 1$ (2694).
  `ySubfunctor` uses `(∀ i ∈ P, p ≤ i)` and `(∀ j ∈ Q, j ≤ q)`.
-/

@[expose] public section
namespace Papers.arxiv_2112_00327
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open scoped _root_.TensorProduct
namespace AlgebraicGeometry
universe u

/-! ### 1. Determinantal Morphisms $\det_{P, Q}$, $Y_\sigma$, Erratum, and Sheaf Property -/
section DeterminantalSubfunctor
/-- Ordered $\ell \times \ell$ submatrix determinant $\det(g_{P, Q})$ (`AG_Paper.tex`, 2654). -/
noncomputable def detSubmatrix {R : Type*} [CommRing R] {ℓ : ℕ}
    (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) (P Q : Finset ℕ)
    (hP : P.card = ℓ) (hQ : Q.card = ℓ) : R :=
  Matrix.det (Matrix.of fun a b : Fin ℓ ↦
    g (natIdxOrderIso.{u}.symm (P.orderEmbOfFin hP a))
      (natIdxOrderIso.{u}.symm (Q.orderEmbOfFin hQ b)))
/-- `detSubmatrix` commutes with entrywise ring homomorphisms via `ColFiniteMatrix.mapRingHom`. -/
@[simp, grind =] theorem detSubmatrix_mapRingHom {R S : Type*} [CommRing R] [CommRing S] {ℓ : ℕ}
    (φ : R →+* S) (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) (P Q : Finset ℕ)
    (hP : P.card = ℓ) (hQ : Q.card = ℓ) :
    detSubmatrix (ColFiniteMatrix.mapRingHom NatIdx.{u} φ g) P Q hP hQ =
      φ (detSubmatrix g P Q hP hQ) := by rw [detSubmatrix, detSubmatrix, RingHom.map_det]; congr 1
/-- Applying $\varphi : R \to_{+\ast} S$ to `detSubmatrix` (`AG_Paper.tex`, line 2670). -/
theorem map_detSubmatrix {R S : Type*} [CommRing R] [CommRing S] {ℓ : ℕ} (φ : R →+* S)
    (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) (P Q : Finset ℕ)
    (hP : P.card = ℓ) (hQ : Q.card = ℓ) :
    φ (detSubmatrix g P Q hP hQ) =
      detSubmatrix (ColFiniteMatrix.mapRingHom NatIdx.{u} φ g) P Q hP hQ :=
  (detSubmatrix_mapRingHom φ g P Q hP hQ).symm
@[simp, grind =] theorem detSubmatrix_map {R S : Type*} [CommRing R] [CommRing S] {ℓ : ℕ}
    (φ : R →+* S) (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) (P Q : Finset ℕ)
    (hP : P.card = ℓ) (hQ : Q.card = ℓ) :
    detSubmatrix (g.map φ φ.map_zero) P Q hP hQ = φ (detSubmatrix g P Q hP hQ) :=
  detSubmatrix_mapRingHom φ g P Q hP hQ
/-- Determinantal morphism $\det_{P, Q} : \mathrm{GL}_{\mathbb{N}} \to \mathbb{A}^1_k$ (2654). -/
noncomputable def detNatTrans (k : Type u) [CommRing k] {ℓ : ℕ} (P Q : Finset ℕ)
    (hP : P.card = ℓ) (hQ : Q.card = ℓ) : glNatFunctor k ⟶ affineLine k where
  app R := ↾fun (g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ) ↦
    (detSubmatrix g.val P Q hP hQ : R)
  naturality _ _ φ := ConcreteCategory.hom_ext _ _
    fun (g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} _)ˣ) ↦
      (map_detSubmatrix φ.hom.toRingHom g.val P Q hP hQ).symm
@[grind =] theorem detNatTrans_app (k : Type u) [CommRing k] {ℓ : ℕ} (P Q : Finset ℕ)
    (hP : P.card = ℓ) (hQ : Q.card = ℓ) (R : CommAlgCat.{u} k)
    (g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ) :
    (detNatTrans k P Q hP hQ).app R g = detSubmatrix g.val P Q hP hQ := rfl
/-- Determinantal subfunctor $Y_\sigma \subseteq \mathrm{GL}_{\mathbb{N}}$ cut out by lower-left
minors with $\ell > r_{\ge p, q}(\sigma)$, $P \subseteq [p, \infty)$, $Q \subseteq [0, q]$. -/
noncomputable def ySubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    Subfunctor (glNatFunctor k) where
  obj R := { g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ |
    ∀ (p q ℓ : ℕ), Equiv.Perm.bruhatLowerLeftCount σ p q < ℓ →
      ∀ (P Q : Finset ℕ) (hP : P.card = ℓ) (hQ : Q.card = ℓ),
        (∀ i ∈ P, p ≤ i) → (∀ j ∈ Q, j ≤ q) → detSubmatrix g.1 P Q hP hQ = 0 }
  map {_ _} φ (g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} _)ˣ) hg p q ℓ hℓ P Q hP hQ hPp hQq := by
    change detSubmatrix (ColFiniteMatrix.mapRingHom NatIdx.{u} φ.hom.toRingHom g.1) P Q hP hQ = 0
    rw [detSubmatrix_mapRingHom, hg p q ℓ hℓ P Q hP hQ hPp hQq, map_zero]
@[simp, grind =] theorem mem_ySubfunctor_iff {k : Type u} [CommRing k] {σ : _root_.Equiv.Perm ℕ}
    {R : CommAlgCat.{u} k} {g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ} :
    g ∈ (ySubfunctor k σ).obj R ↔ ∀ (p q ℓ : ℕ), Equiv.Perm.bruhatLowerLeftCount σ p q < ℓ →
      ∀ (P Q : Finset ℕ) (hP : P.card = ℓ) (hQ : Q.card = ℓ),
        (∀ i ∈ P, p ≤ i) → (∀ j ∈ Q, j ≤ q) → detSubmatrix g.1 P Q hP hQ = 0 := Iff.rfl
/-- Subfunctor with literally swapped bounds `(∀ i ∈ P, i ≤ p)` and `(∀ j ∈ Q, q ≤ j)` (2654). -/
noncomputable def ySubfunctorLiteralSwapped (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    Subfunctor (glNatFunctor k) where
  obj R := { g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ |
    ∀ (p q ℓ : ℕ), Equiv.Perm.bruhatLowerLeftCount σ p q < ℓ →
      ∀ (P Q : Finset ℕ) (hP : P.card = ℓ) (hQ : Q.card = ℓ),
        (∀ i ∈ P, i ≤ p) → (∀ j ∈ Q, q ≤ j) → detSubmatrix g.1 P Q hP hQ = 0 }
  map {_ _} φ (g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} _)ˣ) hg p q ℓ hℓ P Q hP hQ hPp hQq := by
    change detSubmatrix (ColFiniteMatrix.mapRingHom NatIdx.{u} φ.hom.toRingHom g.1) P Q hP hQ = 0
    rw [detSubmatrix_mapRingHom, hg p q ℓ hℓ P Q hP hQ hPp hQq, map_zero]
/-- **Erratum counterexample (`arXiv:2112.00327v1`, `AG_Paper.tex`, line 2654)**: over any
nontrivial commutative ring $k$, $1 \notin Y_1(k)$ under the literal swapped bounds. -/
theorem one_notMem_ySubfunctorLiteralSwapped (k : Type u) [CommRing k] [Nontrivial k] :
    (1 : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} (CommAlgCat.of k k))ˣ) ∉
      (ySubfunctorLiteralSwapped k 1).obj (CommAlgCat.of k k) := fun hmem ↦ by
  have hcount : Equiv.Perm.bruhatLowerLeftCount (1 : _root_.Equiv.Perm ℕ) 1 0 < 1 := by
    rw [Equiv.Perm.bruhatLowerLeftCount_def]; decide
  have h0 := hmem 1 0 1 hcount {0} {0} (Finset.card_singleton 0) (Finset.card_singleton 0)
    (fun i hi ↦ by simp [Finset.mem_singleton.mp hi])
    (fun j hj ↦ by simp [Finset.mem_singleton.mp hj])
  have hdet : detSubmatrix (1 : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} (CommAlgCat.of k k))ˣ).1
      {0} {0} (Finset.card_singleton 0) (Finset.card_singleton 0) = (1 : k) := by
    rw [detSubmatrix, Matrix.det_fin_one]; simp [Finset.orderEmbOfFin_singleton]
  exact one_ne_zero (hdet.symm.trans h0)
/-- $Y_\sigma \subseteq \mathrm{GL}_{\mathbb{N}}$ is a closed subfunctor (`AG_Paper.tex`, 2654). -/
theorem isClosedSubfunctor_ySubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    IsClosedSubfunctor (ySubfunctor k σ) := by
  let ι := { t : ℕ × ℕ × ℕ × Finset ℕ × Finset ℕ //
    Equiv.Perm.bruhatLowerLeftCount σ t.1 t.2.1 < t.2.2.1 ∧ t.2.2.2.1.card = t.2.2.1 ∧
      t.2.2.2.2.card = t.2.2.1 ∧ (∀ i ∈ t.2.2.2.1, t.1 ≤ i) ∧ (∀ j ∈ t.2.2.2.2, j ≤ t.2.1) }
  let η : ι → (glNatFunctor k ⟶ affineLine k) :=
    fun idx ↦ detNatTrans k idx.1.2.2.2.1 idx.1.2.2.2.2 idx.2.2.1 idx.2.2.2.1
  have heq : vanishingSubfunctor η = ySubfunctor k σ := Subfunctor.ext <| funext fun _ ↦
    Set.ext fun _ ↦ by
      rw [mem_vanishingSubfunctor_iff]
      exact ⟨fun h p q ℓ hℓ P Q hP hQ hPp hQq ↦ h ⟨(p, q, ℓ, P, Q), hℓ, hP, hQ, hPp, hQq⟩,
        fun h idx ↦ h idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.2.1 idx.1.2.2.2.1 idx.1.2.2.2.2
          idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2.1 idx.2.2.2.2.2⟩
  exact heq ▸ isClosedSubfunctor_vanishingSubfunctor η
/-- Coordinatewise evaluation of `detSubmatrix` on $\prod_m R_m$ (`AG_Paper.tex`, line 2662). -/
@[simp, grind =] theorem detSubmatrix_piAlg_apply {k : Type u} [CommRing k] {n : ℕ}
    (R : Fin n → CommAlgCat.{u} k) {ℓ : ℕ}
    (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} (CommAlgCat.piAlg R))
    (P Q : Finset ℕ) (hP : P.card = ℓ) (hQ : Q.card = ℓ) (m : Fin n) :
    (detSubmatrix g P Q hP hQ : ∀ m : Fin n, R m) m =
      detSubmatrix (ColFiniteMatrix.mapRingHom NatIdx.{u} (CommAlgCat.piProj R m).hom.toRingHom g)
        P Q hP hQ := map_detSubmatrix (CommAlgCat.piProj R m).hom.toRingHom g P Q hP hQ
/-- Membership in $Y_\sigma(\prod_m R_m)$ holds iff every projection lies in $Y_\sigma(R_m)$. -/
theorem mem_ySubfunctor_piAlg_iff (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) {n : ℕ}
    (R : Fin n → CommAlgCat.{u} k) (g : (glNatFunctor k).obj (CommAlgCat.piAlg R)) :
    g ∈ (ySubfunctor k σ).obj (CommAlgCat.piAlg R) ↔
      ∀ m : Fin n, (glNatFunctor k).map (CommAlgCat.piProj R m) g ∈ (ySubfunctor k σ).obj (R m) :=
  ⟨fun hg m ↦ (ySubfunctor k σ).map (CommAlgCat.piProj R m) hg,
    fun hm p q ℓ hℓ P Q hP hQ hPp hQq ↦ funext fun m ↦
      (detSubmatrix_piAlg_apply R g.1 P Q hP hQ m).trans (hm m p q ℓ hℓ P Q hP hQ hPp hQq)⟩
/-- $Y_\sigma$ preserves finite products (`(FP1)`, `AG_Paper.tex`, lines 2662--2663). -/
theorem satisfiesFP1_ySubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    SatisfiesFP1 (ySubfunctor k σ).toFunctor := fun n R ↦ by
  have hGL := (isFppfSheaf_generalLinearGroupFunctor k NatIdx.{u}).satisfiesFP1 n R
  refine ⟨fun x y hxy ↦ Subtype.ext <| hGL.1
      (funext fun m ↦ congrArg Subtype.val (congrFun hxy m)), fun t ↦ ?_⟩
  obtain ⟨g, hg⟩ := hGL.2 fun m ↦ (t m).1
  refine ⟨⟨g, (mem_ySubfunctor_piAlg_iff k σ R g).mpr fun m ↦ ?_⟩,
    funext fun m ↦ Subtype.ext (congrFun hg m)⟩
  have hgm : (glNatFunctor k).map (CommAlgCat.piProj R m) g = (t m).1 := congrFun hg m
  rw [hgm]; exact (t m).2
/-- Faithfully flat injectivity reflects vanishing of `detSubmatrix` (lines 2668--2673). -/
theorem detSubmatrix_eq_zero_of_isFppfHom {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k}
    {φ : R ⟶ S} (hφ : IsFppfHom φ) {ℓ : ℕ} (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)
    (P Q : Finset ℕ) (hP : P.card = ℓ) (hQ : Q.card = ℓ)
    (hdet : detSubmatrix (ColFiniteMatrix.mapRingHom NatIdx.{u} φ.hom.toRingHom g) P Q hP hQ = 0) :
    detSubmatrix g P Q hP hQ = 0 := hφ.injective <| by
  change φ.hom.toRingHom (detSubmatrix g P Q hP hQ) = φ.hom 0
  rw [map_zero, ← detSubmatrix_mapRingHom]; exact hdet
/-- Along fppf $\varphi : R \to S$, $\mathrm{GL}_{\mathbb{N}}(\varphi)(g) \in Y_\sigma(S) \iff
g \in Y_\sigma(R)$. -/
theorem mem_ySubfunctor_map_iff_of_isFppfHom {k : Type u} [CommRing k] {σ : _root_.Equiv.Perm ℕ}
    {R S : CommAlgCat.{u} k} {φ : R ⟶ S} (hφ : IsFppfHom φ) {g : (glNatFunctor k).obj R} :
    (glNatFunctor k).map φ g ∈ (ySubfunctor k σ).obj S ↔ g ∈ (ySubfunctor k σ).obj R :=
  ⟨fun hg p q ℓ hℓ P Q hP hQ hPp hQq ↦
      detSubmatrix_eq_zero_of_isFppfHom hφ g.1 P Q hP hQ (hg p q ℓ hℓ P Q hP hQ hPp hQq),
    fun hg ↦ (ySubfunctor k σ).map φ hg⟩
/-- $Y_\sigma$ satisfies single-cover fppf equalizer descent (`(FP2)`, lines 2664--2674). -/
theorem satisfiesFP2_ySubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    SatisfiesFP2 (ySubfunctor k σ).toFunctor := fun {_ _} φ hφ ↦ by
  have hGL := (isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mp
    (isFppfSheaf_generalLinearGroupFunctor k NatIdx.{u})).2 φ hφ
  refine ⟨fun x y hxy ↦ Subtype.ext (hGL.1 x.1 y.1 (congrArg Subtype.val hxy)), fun s hs ↦ ?_⟩
  obtain ⟨g, hg⟩ := hGL.2 s.1 (congrArg Subtype.val hs)
  exact ⟨⟨g, (mem_ySubfunctor_map_iff_of_isFppfHom hφ).mp (hg ▸ s.2)⟩, Subtype.ext hg⟩
/-- **Proposition (`AG_Paper.tex`, lines 2657--2674)**: $Y_\sigma$ is an fppf sheaf. -/
theorem isFppfSheaf_ySubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    IsFppfSheaf (ySubfunctor k σ).toFunctor := (isClosedSubfunctor_ySubfunctor k σ).isFppfSheaf
  (isFppfSheaf_generalLinearGroupFunctor k NatIdx.{u})
end DeterminantalSubfunctor

/-! ### 2. Lower-Left Linear Map $\pi_p \circ g \circ \iota_q$ and $B$-Stability of $Y_\sigma$ -/
section BorelStability
/-- Inclusion $\iota_q : R^{\oplus \{j \le q\}} \to R^{\oplus \mathbb{N}}$ (line 2682). -/
noncomputable def initColIncl (R : Type*) [Semiring R] (q : ℕ) :
    ({ j : ℕ // j ≤ q } →₀ R) →ₗ[R] (NatIdx.{u} →₀ R) :=
  Finsupp.lmapDomain R R (fun j : { j : ℕ // j ≤ q } ↦ natIdxOrderIso.{u}.symm j.1)
/-- Coordinate projection $R^{\oplus \mathbb{N}} \to R^{\oplus \{j \le q\}}$. -/
noncomputable def initColProj (R : Type*) [Semiring R] (q : ℕ) :
    (NatIdx.{u} →₀ R) →ₗ[R] ({ j : ℕ // j ≤ q } →₀ R) where
  toFun v := Finsupp.comapDomain (fun j : { j : ℕ // j ≤ q } ↦ natIdxOrderIso.{u}.symm j.1) v
    (natIdxOrderIso.{u}.symm.injective.comp Subtype.val_injective).injOn
  map_add' _ _ := Finsupp.ext fun _ ↦ by simp
  map_smul' _ _ := Finsupp.ext fun _ ↦ by simp
/-- Inclusion $R^{\oplus \{i \ge p\}} \to R^{\oplus \mathbb{N}}$. -/
noncomputable def lowerRowIncl (R : Type*) [Semiring R] (p : ℕ) :
    ({ i : ℕ // p ≤ i } →₀ R) →ₗ[R] (NatIdx.{u} →₀ R) :=
  Finsupp.lmapDomain R R (fun i : { i : ℕ // p ≤ i } ↦ natIdxOrderIso.{u}.symm i.1)
/-- Coordinate projection $\pi_p : R^{\oplus \mathbb{N}} \to R^{\oplus \{i \ge p\}}$ (line 2682). -/
noncomputable def lowerRowProj (R : Type*) [Semiring R] (p : ℕ) :
    (NatIdx.{u} →₀ R) →ₗ[R] ({ i : ℕ // p ≤ i } →₀ R) where
  toFun v := Finsupp.comapDomain (fun i : { i : ℕ // p ≤ i } ↦ natIdxOrderIso.{u}.symm i.1) v
    (natIdxOrderIso.{u}.symm.injective.comp Subtype.val_injective).injOn
  map_add' _ _ := Finsupp.ext fun _ ↦ by simp
  map_smul' _ _ := Finsupp.ext fun _ ↦ by simp
/-- Lower-left $R$-linear map $\pi_p \circ g \circ \iota_q$ (`AG_Paper.tex`, line 2682). -/
noncomputable def lowerLeftLinearMap {R : Type*} [CommRing R] (p q : ℕ)
    (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) :
    ({ j : ℕ // j ≤ q } →₀ R) →ₗ[R] ({ i : ℕ // p ≤ i } →₀ R) :=
  lowerRowProj.{u} R p ∘ₗ ColFiniteMatrix.toLinearMapEquiv g ∘ₗ initColIncl.{u} R q
@[simp, grind =] theorem lowerLeftLinearMap_single_one_apply {R : Type*} [CommRing R] (p q : ℕ)
    (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) (j : { j : ℕ // j ≤ q })
    (i : { i : ℕ // p ≤ i }) : lowerLeftLinearMap.{u} p q g (Finsupp.single j 1) i =
      g (natIdxOrderIso.{u}.symm i.1) (natIdxOrderIso.{u}.symm j.1) := by
  simp [lowerLeftLinearMap, lowerRowProj, initColIncl]
@[simp, grind =] theorem lowerLeftLinearMap_mapRingHom {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p q : ℕ) (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) :
    lowerLeftLinearMap.{u} p q (ColFiniteMatrix.mapRingHom NatIdx.{u} φ g) =
      LinearMap.finsuppMapRingHom φ (lowerLeftLinearMap.{u} p q g) :=
  LinearMap.eq_finsuppMapRingHom_of_apply_single φ (lowerLeftLinearMap.{u} p q g) fun _ _ ↦ by simp
private theorem orderEmbOfFin_subtype_val {r : ℕ → Prop} {ℓ : ℕ} (S : Finset { n : ℕ // r n })
    {T : Finset ℕ} (hS : S.card = ℓ) (hT : T.card = ℓ) (hmem : ∀ x ∈ S, x.1 ∈ T) (a : Fin ℓ) :
    (S.orderEmbOfFin hS a).1 = T.orderEmbOfFin hT a :=
  congrFun (Finset.orderEmbOfFin_unique hT (f := fun k : Fin ℓ ↦ (S.orderEmbOfFin hS k).1)
    (fun k ↦ hmem _ (Finset.orderEmbOfFin_mem S hS k))
    (fun _ _ hk ↦ Subtype.coe_lt_coe.mpr ((S.orderEmbOfFin hS).strictMono hk))) a
/-- Ordered $\ell \times \ell$ minors of `lowerLeftLinearMap p q g` agree with `detSubmatrix`. -/
theorem finsuppMinor_lowerLeftLinearMap {R : Type*} [CommRing R] {ℓ : ℕ} (p q : ℕ)
    (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) (P : Finset { i : ℕ // p ≤ i })
    (Q : Finset { j : ℕ // j ≤ q }) (hP : P.card = ℓ) (hQ : Q.card = ℓ) :
    LinearMap.finsuppMinor (lowerLeftLinearMap.{u} p q g) P Q hP hQ =
      detSubmatrix g (P.map ⟨Subtype.val, Subtype.val_injective⟩)
        (Q.map ⟨Subtype.val, Subtype.val_injective⟩)
        ((Finset.card_map _).trans hP) ((Finset.card_map _).trans hQ) := by
  let embP : { i : ℕ // p ≤ i } ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let embQ : { j : ℕ // j ≤ q } ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
  rw [Matrix.of_apply, Matrix.of_apply, lowerLeftLinearMap_single_one_apply,
    orderEmbOfFin_subtype_val P hP _ (fun x hx ↦ (Finset.mem_map (f := embP)).mpr ⟨x, hx, rfl⟩),
    orderEmbOfFin_subtype_val Q hQ _ (fun y hy ↦ (Finset.mem_map (f := embQ)).mpr ⟨y, hy, rfl⟩)]
/-- Every lower-left `detSubmatrix` of $g$ is a minor of `lowerLeftLinearMap p q g`. -/
theorem detSubmatrix_eq_finsuppMinor_lowerLeftLinearMap {R : Type*} [CommRing R] {ℓ : ℕ} (p q : ℕ)
    (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) (P Q : Finset ℕ) (hP : P.card = ℓ)
    (hQ : Q.card = ℓ) (hPp : ∀ i ∈ P, p ≤ i) (hQq : ∀ j ∈ Q, j ≤ q) :
    ∃ (P' : Finset { i : ℕ // p ≤ i }) (Q' : Finset { j : ℕ // j ≤ q })
      (hP' : P'.card = ℓ) (hQ' : Q'.card = ℓ), detSubmatrix g P Q hP hQ =
        LinearMap.finsuppMinor (lowerLeftLinearMap.{u} p q g) P' Q' hP' hQ' := by
  let P' := P.subtype (fun i ↦ p ≤ i); let Q' := Q.subtype (fun j ↦ j ≤ q)
  have hPmap : P'.map ⟨Subtype.val, Subtype.val_injective⟩ = P := by
    ext i; simp only [P', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hi ↦ ⟨⟨i, hPp i hi⟩, hi, rfl⟩⟩
  have hQmap : Q'.map ⟨Subtype.val, Subtype.val_injective⟩ = Q := by
    ext j; simp only [Q', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hj ↦ ⟨⟨j, hQq j hj⟩, hj, rfl⟩⟩
  have hP' : P'.card = ℓ :=
    (Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩).symm.trans (hPmap.symm ▸ hP)
  have hQ' : Q'.card = ℓ :=
    (Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩).symm.trans (hQmap.symm ▸ hQ)
  refine ⟨P', Q', hP', hQ', congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)⟩
  rw [Matrix.of_apply, Matrix.of_apply, lowerLeftLinearMap_single_one_apply,
    orderEmbOfFin_subtype_val P' hP' hP (fun _ hx ↦ Finset.mem_subtype.mp hx),
    orderEmbOfFin_subtype_val Q' hQ' hQ (fun _ hy ↦ Finset.mem_subtype.mp hy)]
/-- Characterization of $Y_\sigma(R)$ via $\mathfrak{d}_\ell(\pi_p \circ g \circ \iota_q) = 0$. -/
theorem mem_ySubfunctor_iff_finsuppMinorIdeal {k : Type u} [CommRing k] {σ : _root_.Equiv.Perm ℕ}
    {R : CommAlgCat.{u} k} {g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ} :
    g ∈ (ySubfunctor k σ).obj R ↔ ∀ (p q ℓ : ℕ), Equiv.Perm.bruhatLowerLeftCount σ p q < ℓ →
      LinearMap.finsuppMinorIdeal ℓ (lowerLeftLinearMap.{u} p q g.1) = ⊥ := by
  rw [mem_ySubfunctor_iff]; refine forall₃_congr fun p q ℓ ↦ imp_congr_right fun _ ↦ ?_
  rw [← le_bot_iff, LinearMap.finsuppMinorIdeal_le_iff]; simp only [Ideal.mem_bot]
  refine ⟨fun h P' Q' hP' hQ' ↦ ?_, fun h P Q hP hQ hPp hQq ↦ ?_⟩
  · rw [finsuppMinor_lowerLeftLinearMap]
    exact h _ _ _ _ (by intro _ hi; obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi; exact x.2)
      (by intro _ hj; obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hj; exact y.2)
  · obtain ⟨P', Q', hP', hQ', heq⟩ :=
      detSubmatrix_eq_finsuppMinor_lowerLeftLinearMap p q g.1 P Q hP hQ hPp hQq
    exact heq.trans (h P' Q' hP' hQ')
/-- Characterization of $Y_\sigma(R)$ via $\bigwedge^\ell(\pi_p \circ g \circ \iota_q) = 0$. -/
theorem mem_ySubfunctor_iff_exteriorPower {k : Type u} [CommRing k] {σ : _root_.Equiv.Perm ℕ}
    {R : CommAlgCat.{u} k} {g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ} :
    g ∈ (ySubfunctor k σ).obj R ↔ ∀ (p q ℓ : ℕ), Equiv.Perm.bruhatLowerLeftCount σ p q < ℓ →
      _root_.exteriorPower.map ℓ (lowerLeftLinearMap.{u} p q g.1) = 0 := by
  rw [mem_ySubfunctor_iff_finsuppMinorIdeal]; exact forall₃_congr fun _ _ _ ↦ imp_congr_right
    fun _ ↦ LinearMap.finsuppMinorIdeal_eq_bot_iff_exteriorPower_map_eq_zero _
/-- Lower-right diagonal block endomorphism on $R^{\oplus \{i \ge p\}}$ induced by $x$. -/
noncomputable def lowerRowEndo {R : Type*} [CommRing R] (p : ℕ)
    (x : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) :
    ({ i : ℕ // p ≤ i } →₀ R) →ₗ[R] ({ i : ℕ // p ≤ i } →₀ R) :=
  lowerRowProj.{u} R p ∘ₗ ColFiniteMatrix.toLinearMapEquiv x ∘ₗ lowerRowIncl.{u} R p
private theorem apply_lowerRowProj_of_isUpperTriangular {R : Type*} [CommRing R] (p : ℕ)
    {x : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R} (hx : x.IsUpperTriangular)
    (v : NatIdx.{u} →₀ R) : lowerRowProj.{u} R p (ColFiniteMatrix.toLinearMapEquiv x v) =
      lowerRowEndo.{u} p x (lowerRowProj.{u} R p v) := by
  refine DFunLike.congr_fun (show lowerRowProj.{u} R p ∘ₗ ColFiniteMatrix.toLinearMapEquiv x =
    lowerRowEndo.{u} p x ∘ₗ lowerRowProj.{u} R p from Finsupp.lhom_ext fun idx r ↦
      Finsupp.ext fun i ↦ ?_) v
  rw [← Finsupp.smul_single_one idx r, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
  congr 1; rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hp : p ≤ natIdxOrderIso.{u} idx
  · have hproj : lowerRowProj.{u} R p (Finsupp.single idx 1) =
        Finsupp.single ⟨natIdxOrderIso.{u} idx, hp⟩ 1 := by
      ext i'; simp [lowerRowProj, Finsupp.single_apply, Subtype.ext_iff,
        ← natIdxOrderIso.{u}.eq_symm_apply]
    rw [hproj]; simp [lowerRowEndo, lowerRowIncl, lowerRowProj]
  · have hproj : lowerRowProj.{u} R p (Finsupp.single idx 1) = 0 := by
      ext i'; have hne : idx ≠ natIdxOrderIso.{u}.symm i'.1 := fun h ↦ by
        rw [h, OrderIso.apply_symm_apply] at hp; exact hp i'.2
      simp [lowerRowProj, Finsupp.single_eq_of_ne hne.symm]
    have hlt : idx < natIdxOrderIso.{u}.symm i.1 := by
      rw [← natIdxOrderIso.{u}.lt_iff_lt, OrderIso.apply_symm_apply]
      exact (lt_of_not_ge hp).trans_le i.2
    rw [hproj, map_zero, Finsupp.zero_apply]
    simp [lowerRowProj, hx (natIdxOrderIso.{u}.symm i.1) idx hlt]
private theorem lowerRowEndo_mul {R : Type*} [CommRing R] (p : ℕ)
    {x y : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R} (hx : x.IsUpperTriangular) :
    lowerRowEndo.{u} p (x * y) = lowerRowEndo.{u} p x ∘ₗ lowerRowEndo.{u} p y :=
  LinearMap.ext fun _ ↦ by
    dsimp only [lowerRowEndo]; simp only [ColFiniteMatrix.mul_eq_mul,
      ColFiniteMatrix.toLinearMapEquiv_mul, LinearMap.comp_apply]
    exact apply_lowerRowProj_of_isUpperTriangular p hx _
private theorem lowerRowEndo_one {R : Type*} [CommRing R] (p : ℕ) :
    lowerRowEndo.{u} p (1 : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) = LinearMap.id :=
  Finsupp.lhom_ext fun _ _ ↦ Finsupp.ext fun _ ↦ by
    simp [lowerRowEndo, lowerRowProj, lowerRowIncl, Finsupp.single_apply, Subtype.ext_iff]
/-- $R$-linear automorphism $b'$ on $R^{\oplus \{i \ge p\}}$ for $b \in B(R)$ (lines 2682--2686). -/
noncomputable def lowerRowEquiv {R : Type*} [CommRing R] (p : ℕ)
    (b : upperTriangularSubgroup NatIdx.{u} R) :
    ({ i : ℕ // p ≤ i } →₀ R) ≃ₗ[R] ({ i : ℕ // p ≤ i } →₀ R) :=
  LinearEquiv.ofLinearMap (lowerRowEndo.{u} p b.1.val) (lowerRowEndo.{u} p b.1.inv)
    (by rw [← lowerRowEndo_mul p b.2, b.1.val_inv, lowerRowEndo_one])
    (by rw [← lowerRowEndo_mul p b.2.units_inv, b.1.inv_val, lowerRowEndo_one])
/-- Upper-left diagonal block endomorphism on $R^{\oplus \{j \le q\}}$ induced by $x$. -/
noncomputable def initColEndo {R : Type*} [CommRing R] (q : ℕ)
    (x : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) :
    ({ j : ℕ // j ≤ q } →₀ R) →ₗ[R] ({ j : ℕ // j ≤ q } →₀ R) :=
  initColProj.{u} R q ∘ₗ ColFiniteMatrix.toLinearMapEquiv x ∘ₗ initColIncl.{u} R q
private theorem apply_initColIncl_of_isUpperTriangular {R : Type*} [CommRing R] (q : ℕ)
    {x : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R} (hx : x.IsUpperTriangular)
    (v : { j : ℕ // j ≤ q } →₀ R) : ColFiniteMatrix.toLinearMapEquiv x (initColIncl.{u} R q v) =
      initColIncl.{u} R q (initColEndo.{u} q x v) := by
  have hsymm : ∀ (w : { j : ℕ // j ≤ q } →₀ R) (j₀ : { j : ℕ // j ≤ q }),
      initColIncl.{u} R q w (natIdxOrderIso.{u}.symm j₀.1) = w j₀ := fun w j₀ ↦
    Finsupp.induction_linear w (by simp) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) fun _ _ ↦ by
      simp [initColIncl, Finsupp.single_apply, Subtype.ext_iff]
  refine DFunLike.congr_fun (show ColFiniteMatrix.toLinearMapEquiv x ∘ₗ initColIncl.{u} R q =
    initColIncl.{u} R q ∘ₗ initColEndo.{u} q x from Finsupp.lhom_ext fun j r ↦
      Finsupp.ext fun idx ↦ ?_) v
  rw [← Finsupp.smul_single_one j r, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
  congr 1; rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hq : natIdxOrderIso.{u} idx ≤ q
  · let j₀ : { j : ℕ // j ≤ q } := ⟨natIdxOrderIso.{u} idx, hq⟩
    have heq : idx = natIdxOrderIso.{u}.symm j₀.1 := (natIdxOrderIso.{u}.symm_apply_apply idx).symm
    rw [heq, hsymm]; simp [initColEndo, initColProj]
  · have hnotmem : ∀ j' : { j : ℕ // j ≤ q }, natIdxOrderIso.{u}.symm j'.1 ≠ idx := fun j' h ↦ by
      rw [← h, OrderIso.apply_symm_apply] at hq; exact hq j'.2
    have hrhs : (initColIncl.{u} R q (initColEndo.{u} q x (Finsupp.single j 1))) idx = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j', hj'⟩; exact hnotmem j' hj')
    have hlt : natIdxOrderIso.{u}.symm j.1 < idx := by
      rw [← natIdxOrderIso.{u}.lt_iff_lt, OrderIso.apply_symm_apply]
      exact j.2.trans_lt (lt_of_not_ge hq)
    rw [hrhs, initColIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      ColFiniteMatrix.toLinearMapEquiv_single_one_apply, hx idx _ hlt]
private theorem initColEndo_mul {R : Type*} [CommRing R] (q : ℕ)
    {x y : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R} (hy : y.IsUpperTriangular) :
    initColEndo.{u} q (x * y) = initColEndo.{u} q x ∘ₗ initColEndo.{u} q y :=
  LinearMap.ext fun v ↦ by
    change initColProj.{u} R q (ColFiniteMatrix.toLinearMapEquiv (x * y) (initColIncl.{u} R q v)) =
      initColProj.{u} R q (ColFiniteMatrix.toLinearMapEquiv x
        (initColIncl.{u} R q (initColEndo.{u} q y v)))
    simp only [ColFiniteMatrix.mul_eq_mul, ColFiniteMatrix.toLinearMapEquiv_mul,
      LinearMap.comp_apply, apply_initColIncl_of_isUpperTriangular q hy v]
private theorem initColEndo_one {R : Type*} [CommRing R] (q : ℕ) :
    initColEndo.{u} q (1 : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) = LinearMap.id :=
  Finsupp.lhom_ext fun _ _ ↦ Finsupp.ext fun _ ↦ by
    simp [initColEndo, initColProj, initColIncl, Finsupp.single_apply, Subtype.ext_iff]
/-- $R$-linear automorphism $c'$ on $R^{\oplus \{j \le q\}}$ for $c \in B(R)$ (lines 2682--2686). -/
noncomputable def initColEquiv {R : Type*} [CommRing R] (q : ℕ)
    (c : upperTriangularSubgroup NatIdx.{u} R) :
    ({ j : ℕ // j ≤ q } →₀ R) ≃ₗ[R] ({ j : ℕ // j ≤ q } →₀ R) :=
  LinearEquiv.ofLinearMap (initColEndo.{u} q c.1.val) (initColEndo.{u} q c.1.inv)
    (by rw [← initColEndo_mul q c.2.units_inv, c.1.val_inv, initColEndo_one])
    (by rw [← initColEndo_mul q c.2, c.1.inv_val, initColEndo_one])
/-- Factorization $\pi_p \circ (b g c) \circ \iota_q = b' \circ (\pi_p \circ g \circ \iota_q) \circ
c'$ for $b, c \in B(R)$ (`AG_Paper.tex`, line 2682). -/
theorem lowerLeftLinearMap_mul_borel {R : Type*} [CommRing R] (p q : ℕ)
    (b c : upperTriangularSubgroup NatIdx.{u} R) (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) :
    lowerLeftLinearMap.{u} p q (b.1.val * g * c.1.val) =
      (lowerRowEquiv.{u} p b).toLinearMap ∘ₗ lowerLeftLinearMap.{u} p q g ∘ₗ
        (initColEquiv.{u} q c).toLinearMap := LinearMap.ext fun v ↦ by
  change lowerRowProj.{u} R p (ColFiniteMatrix.toLinearMapEquiv (b.1.val * g * c.1.val)
      (initColIncl.{u} R q v)) =
    lowerRowEndo.{u} p b.1.val (lowerRowProj.{u} R p (ColFiniteMatrix.toLinearMapEquiv g
      (initColIncl.{u} R q (initColEndo.{u} q c.1.val v))))
  simp only [ColFiniteMatrix.mul_eq_mul, ColFiniteMatrix.toLinearMapEquiv_mul,
    LinearMap.comp_apply, apply_initColIncl_of_isUpperTriangular q c.2 v,
    apply_lowerRowProj_of_isUpperTriangular p b.2]
/-- Borel conjugation preserves every lower-left minor ideal $\mathfrak{d}_\ell$. -/
theorem finsuppMinorIdeal_lowerLeftLinearMap_mul_borel {R : Type*} [CommRing R] (p q ℓ : ℕ)
    (b c : upperTriangularSubgroup NatIdx.{u} R) (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) :
    LinearMap.finsuppMinorIdeal ℓ (lowerLeftLinearMap.{u} p q (b.1.val * g * c.1.val)) =
      LinearMap.finsuppMinorIdeal ℓ (lowerLeftLinearMap.{u} p q g) := by
  rw [lowerLeftLinearMap_mul_borel, LinearMap.finsuppMinorIdeal_comp_linearEquiv]
/-- Exterior-power invariance $\bigwedge^\ell(\pi_p \circ (b g c) \circ \iota_q) = 0 \iff
\bigwedge^\ell(\pi_p \circ g \circ \iota_q) = 0$ (`AG_Paper.tex`, lines 2687--2690). -/
theorem exteriorPower_map_lowerLeftLinearMap_mul_borel_eq_zero_iff {R : Type*} [CommRing R]
    (p q ℓ : ℕ) (b c : upperTriangularSubgroup NatIdx.{u} R)
    (g : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R) :
    _root_.exteriorPower.map ℓ (lowerLeftLinearMap.{u} p q (b.1.val * g * c.1.val)) = 0 ↔
      _root_.exteriorPower.map ℓ (lowerLeftLinearMap.{u} p q g) = 0 := by
  rw [lowerLeftLinearMap_mul_borel, LinearMap.exteriorPower_map_comp_linearEquiv_eq_zero_iff]
/-- **Lemma (`\label{lem: Y sigma stable under B mult}`, `AG_Paper.tex`, lines 2677--2691)**:
$Y_\sigma$ is stable under simultaneous left and right multiplication by $B$. -/
theorem mul_mem_ySubfunctor {k : Type u} [CommRing k] {σ : _root_.Equiv.Perm ℕ}
    {R : CommAlgCat.{u} k} {g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ}
    (hg : g ∈ (ySubfunctor k σ).obj R) (b c : upperTriangularSubgroup NatIdx.{u} R) :
    (b.1 * g * c.1 : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ) ∈ (ySubfunctor k σ).obj R := by
  rw [mem_ySubfunctor_iff_exteriorPower] at hg ⊢; exact fun p q ℓ hℓ ↦
    (exteriorPower_map_lowerLeftLinearMap_mul_borel_eq_zero_iff p q ℓ b c g.1).mpr (hg p q ℓ hℓ)
/-- Left $B$-multiplication stability of $Y_\sigma$. -/
theorem mul_mem_ySubfunctor_left {k : Type u} [CommRing k] {σ : _root_.Equiv.Perm ℕ}
    {R : CommAlgCat.{u} k} (b : upperTriangularSubgroup NatIdx.{u} R)
    {g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ} (hg : g ∈ (ySubfunctor k σ).obj R) :
    (b.1 * g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ) ∈ (ySubfunctor k σ).obj R := by
  simpa using mul_mem_ySubfunctor hg b 1
/-- Right $B$-multiplication stability of $Y_\sigma$. -/
theorem mul_mem_ySubfunctor_right {k : Type u} [CommRing k] {σ : _root_.Equiv.Perm ℕ}
    {R : CommAlgCat.{u} k} {g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ}
    (hg : g ∈ (ySubfunctor k σ).obj R) (c : upperTriangularSubgroup NatIdx.{u} R) :
    (g * c.1 : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ) ∈ (ySubfunctor k σ).obj R := by
  simpa using mul_mem_ySubfunctor hg 1 c
/-- $Y_\sigma$ is invariant under `upperTriangularRightAction`. -/
theorem isInvariant_upperTriangularRightAction_ySubfunctor (k : Type u) [CommRing k]
    (σ : _root_.Equiv.Perm ℕ) :
    (upperTriangularRightAction k NatIdx.{u}).IsInvariant (ySubfunctor k σ) :=
  fun _ b {_} hg ↦ mul_mem_ySubfunctor_right hg b⁻¹
/-- $Y_\sigma$ is right-invariant under $\mathrm{Stab}_{\mathrm{GL}_{\mathbb{N}}}(E) = B$. -/
theorem isRightStabInvariant_ySubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    (glFlagAction k OmegaPlusOne.{u}).IsRightStabInvariant
      (standardFlagBasePoint k OmegaPlusOne.{u}) (ySubfunctor k σ) :=
  fun R {_} h hz ↦ mul_mem_ySubfunctor_right hz
    ⟨h.1, stabilizerSubgroup_standardFlagBasePoint k OmegaPlusOne.{u} R ▸ h.2⟩
end BorelStability

/-! ### 3. Permutation Matrices in $Y_\sigma$ and Bruhat-Order Criterion -/
section PermutationMatrices
@[grind =] theorem permMatrix_permNatIdxEquiv_apply {R : Type*} [Semiring R]
    (τ : _root_.Equiv.Perm ℕ) (i j : ℕ) :
    (ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ) :
        (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ).val
      (natIdxOrderIso.{u}.symm i) (natIdxOrderIso.{u}.symm j) = if i = τ j then 1 else 0 := by
  classical rw [ColFiniteMatrix.permMatrix_val_apply, permNatIdxEquiv_apply_symm]
  simp only [natIdxOrderIso.{u}.symm.injective.eq_iff]
/-- Every permutation matrix $\sigma$ lies in $Y_\sigma(R)$ (`AG_Paper.tex`, line 2698). -/
theorem permMatrix_mem_ySubfunctor_self (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ)
    (R : CommAlgCat.{u} k) :
    ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} σ) ∈ (ySubfunctor k σ).obj R := by
  rw [mem_ySubfunctor_iff]; intro p q ℓ hℓ P Q hP hQ hPp hQq
  let S : Finset ℕ := (Finset.Iic q).filter (fun n ↦ p ≤ σ n)
  obtain ⟨j₀, hj₀Q, hj₀S⟩ := Finset.not_subset.mp
    (fun hsub : Q ⊆ S ↦ hℓ.not_ge (hQ ▸ Finset.card_le_card hsub))
  have hσj₀ : σ j₀ < p := lt_of_not_ge fun hpσ ↦
    hj₀S (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hQq j₀ hj₀Q), hpσ⟩)
  obtain ⟨b₀, rfl⟩ : j₀ ∈ Set.range (Q.orderEmbOfFin hQ) :=
    (Finset.range_orderEmbOfFin Q hQ).symm ▸ hj₀Q
  rw [detSubmatrix]; refine Matrix.det_eq_zero_of_column_eq_zero b₀ fun a ↦ ?_
  have hne := (hσj₀.trans_le (hPp _ (Finset.orderEmbOfFin_mem P hP a))).ne'; simp [hne]
/-- $B \sigma B \subseteq Y_\sigma$ over any commutative ring $k$ (`AG_Paper.tex`, line 2698). -/
theorem bruhatCellNat_le_ySubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    bruhatCellNat k σ ≤ ySubfunctor k σ := by
  rintro R _ ⟨b, c, rfl⟩; exact mul_mem_ySubfunctor (permMatrix_mem_ySubfunctor_self k σ R) b c
/-- $\mathrm{sh}(B \sigma B) \subseteq Y_\sigma$ over any commutative ring $k$. -/
theorem fppfBruhatCellNat_le_ySubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    fppfBruhatCellNat k σ ≤ ySubfunctor k σ :=
  fppfSheafifySubfunctor_le (isFppfSheaf_generalLinearGroupFunctor k NatIdx.{u})
    (isFppfSheaf_ySubfunctor k σ) (bruhatCellNat_le_ySubfunctor k σ)
/-- $\overline{B \sigma B} \subseteq Y_\sigma$ over any commutative ring $k$ (line 2698). -/
theorem bruhatClosureNat_le_ySubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    bruhatClosureNat k σ ≤ ySubfunctor k σ :=
  subfunctorClosure_minimal (bruhatCellNat_le_ySubfunctor k σ) (isClosedSubfunctor_ySubfunctor k σ)
private theorem det_permFinMatrix_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {ℓ : ℕ}
    (π : _root_.Equiv.Perm (Fin ℓ)) :
    Matrix.det (Matrix.of fun a b : Fin ℓ ↦ if a = π b then (1 : R) else 0) ≠ 0 := by
  let M : Matrix (Fin ℓ) (Fin ℓ) R := Matrix.of fun a b ↦ if a = π b then 1 else 0
  have hdet : M.det = Equiv.Perm.sign π • (1 : R) := by
    rw [Matrix.det_apply, Finset.sum_eq_single π]; · simp [M]
    · intro ρ _ hρπ; have hex : ∃ i, ρ i ≠ π i := by by_contra! hall; exact hρπ (Equiv.ext hall)
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M, hi]), smul_zero]
    · intro h; exact (h (Finset.mem_univ π)).elim
  change M.det ≠ 0; rw [hdet]; rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · rw [h, one_smul]; exact one_ne_zero
  · rw [h, Units.neg_smul, one_smul]; exact neg_ne_zero.mpr one_ne_zero
/-- **Bruhat-order converse on permutation matrices (`AG_Paper.tex`, line 2700)**: if $R$ is a
nontrivial commutative $k$-algebra and $\tau \in Y_\sigma(R)$, then $\tau \le \sigma$. -/
theorem bruhatLE_of_permMatrix_mem_ySubfunctor {k : Type u} [CommRing k]
    {σ τ : _root_.Equiv.Perm ℕ} {R : CommAlgCat.{u} k} [Nontrivial R]
    (hτ : ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ) ∈ (ySubfunctor k σ).obj R) :
    Equiv.Perm.BruhatLE τ σ := by
  rw [Equiv.Perm.bruhatLE_iff_lowerLeftCount]; intro p q; by_contra! hlt
  let ℓ : ℕ := Equiv.Perm.bruhatLowerLeftCount τ p q
  let Q : Finset ℕ := (Finset.Iic q).filter (fun j ↦ p ≤ τ j); have hQ : Q.card = ℓ := rfl
  let P : Finset ℕ := Q.image τ
  have hP : P.card = ℓ := (Finset.card_image_of_injective Q τ.injective).trans hQ
  have hPp : ∀ i ∈ P, p ≤ i := fun i hi ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_filter.mp hj).2
  have hQq : ∀ j ∈ Q, j ≤ q := fun j hj ↦ Finset.mem_Iic.mp (Finset.mem_filter.mp hj).1
  have hzero := hτ p q ℓ hlt P Q hP hQ hPp hQq; let eQ : Fin ℓ ≃ Q := (Q.orderIsoOfFin hQ).toEquiv
  let eP : Fin ℓ ≃ P := (P.orderIsoOfFin hP).toEquiv; let τQP : Q ≃ P :=
    { toFun := fun x ↦ ⟨τ x.1, Finset.mem_image_of_mem τ x.2⟩
      invFun := fun y ↦ ⟨τ.symm y.1, by
        obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp y.2; simpa [← hjy] using hj⟩
      left_inv := fun x ↦ Subtype.ext (τ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (τ.apply_symm_apply y.1) }
  let π : _root_.Equiv.Perm (Fin ℓ) := eQ.trans (τQP.trans eP.symm)
  have hmat : (Matrix.of fun a b : Fin ℓ ↦
      (ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ) :
          (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ).1
        (natIdxOrderIso.{u}.symm (P.orderEmbOfFin hP a))
        (natIdxOrderIso.{u}.symm (Q.orderEmbOfFin hQ b))) =
      Matrix.of fun a b : Fin ℓ ↦ if a = π b then (1 : R) else 0 := by
    ext a b; rw [Matrix.of_apply, Matrix.of_apply, permMatrix_permNatIdxEquiv_apply]
    have hiff : P.orderEmbOfFin hP a = τ (Q.orderEmbOfFin hQ b) ↔ a = π b := by
      change (eP a : ℕ) = (τQP (eQ b) : ℕ) ↔ a = eP.symm (τQP (eQ b))
      rw [← Subtype.ext_iff, Equiv.eq_symm_apply]
    simp only [hiff]
  rw [detSubmatrix, hmat] at hzero; exact det_permFinMatrix_ne_zero π hzero
/-- Over nontrivial $k$, $B \tau B \subseteq Y_\sigma$ implies $\tau \le \sigma$. -/
theorem bruhatLE_of_bruhatCellNat_le_ySubfunctor {k : Type u} [CommRing k] [Nontrivial k]
    {σ τ : _root_.Equiv.Perm ℕ} (hle : bruhatCellNat k τ ≤ ySubfunctor k σ) :
    Equiv.Perm.BruhatLE τ σ :=
  bruhatLE_of_permMatrix_mem_ySubfunctor (R := CommAlgCat.of k k)
    (hle (CommAlgCat.of k k) (permMatrix_mem_bruhatMatrixDoubleCoset _ OmegaPlusOne.{u} _))
end PermutationMatrices

/-! ### 4. Quotient $Y_\sigma / B \subseteq \mathrm{GL}_{\mathbb{N}} / B$ and Closedness -/
section QuotientClosedness
/-- Ambient fppf suborbit $\mathrm{Orb}_{Y_\sigma}(E) \subseteq \mathrm{Fl}_{\omega + 1}$ (2734). -/
noncomputable def yAmbientSuborbit (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    Subfunctor (flagFunctor k OmegaPlusOne.{u}) :=
  (glFlagAction k OmegaPlusOne.{u}).fppfSuborbit
    (standardFlagBasePoint k OmegaPlusOne.{u}) (ySubfunctor k σ)
/-- Quotient determinantal subfunctor $Y_\sigma / B \subseteq \mathcal{F}_{\omega + 1}$ (2734). -/
noncomputable def yQuotientSubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    Subfunctor (flagOrbitNat k).toFunctor := (yAmbientSuborbit k σ).preimage (flagOrbitNat k).ι
theorem yAmbientSuborbit_le_flagOrbitNat (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    yAmbientSuborbit k σ ≤ flagOrbitNat k :=
  (glFlagAction k OmegaPlusOne.{u}).fppfSuborbit_le_fppfOrbit
    (standardFlagBasePoint k OmegaPlusOne.{u}) (ySubfunctor k σ)
@[simp, grind =] theorem mem_yQuotientSubfunctor_iff {k : Type u} [CommRing k]
    {σ : _root_.Equiv.Perm ℕ} {R : CommAlgCat.{u} k} {y : (flagOrbitNat k).toFunctor.obj R} :
    y ∈ (yQuotientSubfunctor k σ).obj R ↔ y.1 ∈ (yAmbientSuborbit k σ).obj R := Iff.rfl
/-- Natural isomorphism `(yQuotientSubfunctor k σ).toFunctor ≅ (yAmbientSuborbit k σ).toFunctor`. -/
noncomputable def yQuotientIsoAmbientSuborbit (k : Type u) [CommRing k]
    (σ : _root_.Equiv.Perm ℕ) :
    (yQuotientSubfunctor k σ).toFunctor ≅ (yAmbientSuborbit k σ).toFunctor :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso
      { toFun := fun y ↦ ⟨y.1.1, y.2⟩
        invFun := fun z ↦ ⟨⟨z.1, yAmbientSuborbit_le_flagOrbitNat k σ R z.2⟩, z.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl })
    (fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl)
private theorem inv_mul_mem_upperTriangular_of_smul_eq {k : Type u} [CommRing k]
    {S : CommAlgCat.{u} k} {g₁ g₂ : (glNatGroupFunctor k).obj S}
    (h : (glFlagAction k OmegaPlusOne.{u}).smul g₁
        (basePoint (flagFunctor k OmegaPlusOne.{u})
          (standardFlagBasePoint k OmegaPlusOne.{u}) S) =
      (glFlagAction k OmegaPlusOne.{u}).smul g₂
        (basePoint (flagFunctor k OmegaPlusOne.{u})
          (standardFlagBasePoint k OmegaPlusOne.{u}) S)) :
    (let m₁ : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} S)ˣ := g₁
     let m₂ : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} S)ˣ := g₂
     m₁⁻¹ * m₂ ∈ upperTriangularSubgroup NatIdx.{u} S) := by
  let m₁ : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} S)ˣ := g₁
  let m₂ : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} S)ˣ := g₂
  have hm : ColFiniteMatrix.toLinearEquiv m₁ • standardIFlag S OmegaPlusOne.{u} =
      ColFiniteMatrix.toLinearEquiv m₂ • standardIFlag S OmegaPlusOne.{u} := by
    rw [basePoint_standardFlagBasePoint] at h; exact h
  change m₁⁻¹ * m₂ ∈ upperTriangularSubgroup NatIdx.{u} S
  rw [← toLinearEquiv_smul_standardIFlag_eq_iff, map_mul, mul_smul, ← hm, ← mul_smul, ← map_mul,
    inv_mul_cancel, map_one, one_smul]
private theorem smul_mem_yAmbientSuborbit_iff {k : Type u} [CommRing k] {σ : _root_.Equiv.Perm ℕ}
    {R : CommAlgCat.{u} k} {g : (glNatGroupFunctor k).obj R} :
    (glFlagAction k OmegaPlusOne.{u}).smul g
        (basePoint (flagFunctor k OmegaPlusOne.{u})
          (standardFlagBasePoint k OmegaPlusOne.{u}) R) ∈
      (yAmbientSuborbit k σ).obj R ↔ g ∈ (ySubfunctor k σ).obj R := by
  rw [yAmbientSuborbit, KGroupAction.mem_fppfSuborbit_iff]
  refine ⟨fun ⟨S, φ, hφ, z, hz, hflag⟩ ↦ ?_, fun hg ↦ ⟨R, 𝟙 R, IsFppfHom.id R, g, hg, ?_⟩⟩
  · rw [(glFlagAction k OmegaPlusOne.{u}).map_smul_apply, map_basePoint] at hflag
    have hstab := inv_mul_mem_upperTriangular_of_smul_eq hflag.symm
    let z' : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} S)ˣ := z
    let gS : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} S)ˣ := ((glNatGroupFunctor k).map φ).hom g
    have hgS : (glNatFunctor k).map φ g ∈ (ySubfunctor k σ).obj S := by
      change gS ∈ (ySubfunctor k σ).obj S
      have heq : (z' * (z'⁻¹ * gS) : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} S)ˣ) = gS :=
        mul_inv_cancel_left z' gS
      exact heq ▸ mul_mem_ySubfunctor_right hz ⟨z'⁻¹ * gS, hstab⟩
    exact (mem_ySubfunctor_map_iff_of_isFppfHom hφ).mp hgS
  · rw [CategoryTheory.Functor.map_id, types_id_apply]
/-- Pointwise saturation $\pi_R(g) \in (Y_\sigma / B)(R) \iff g \in Y_\sigma(R)$. -/
@[grind =] theorem mem_yQuotientSubfunctor_glNatQuotientMap_iff {k : Type u} [CommRing k]
    {σ : _root_.Equiv.Perm ℕ} {R : CommAlgCat.{u} k} {g : (glNatFunctor k).obj R} :
    (glNatQuotientMap k).app R g ∈ (yQuotientSubfunctor k σ).obj R ↔
      g ∈ (ySubfunctor k σ).obj R := smul_mem_yAmbientSuborbit_iff
/-- Saturated preimage identity $\pi^{-1}(Y_\sigma / B) = Y_\sigma$. -/
@[simp] theorem preimage_glNatQuotientMap_yQuotientSubfunctor (k : Type u) [CommRing k]
    (σ : _root_.Equiv.Perm ℕ) :
    (yQuotientSubfunctor k σ).preimage (glNatQuotientMap k) = ySubfunctor k σ :=
  Subfunctor.ext <| funext fun _ ↦ Set.ext fun _ ↦ mem_yQuotientSubfunctor_glNatQuotientMap_iff
/-- $Y_\sigma / B$ is an fppf sheaf. -/
theorem isFppfSheaf_yQuotientSubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    IsFppfSheaf (yQuotientSubfunctor k σ).toFunctor :=
  ((glFlagAction k OmegaPlusOne.{u}).isFppfSheaf_fppfSuborbit
    (standardFlagBasePoint k OmegaPlusOne.{u}) (isFppfSheaf_ySubfunctor k σ).satisfiesFP1
    (isFppfSheaf_flagFunctor k OmegaPlusOne.{u})).of_iso (yQuotientIsoAmbientSuborbit k σ).symm
/-- Quotient projection $\pi_{Y_\sigma} : Y_\sigma \to Y_\sigma / B$. -/
noncomputable def toYQuotientSubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    (ySubfunctor k σ).toFunctor ⟶ (yQuotientSubfunctor k σ).toFunctor :=
  (glFlagAction k OmegaPlusOne.{u}).toFppfSuborbit
      (standardFlagBasePoint k OmegaPlusOne.{u}) (ySubfunctor k σ) ≫
    (yQuotientIsoAmbientSuborbit k σ).inv
/-- Universal fppf-quotient property of $Y_\sigma / B$ modulo $\mathrm{Stab}(E) = B$. -/
theorem isFppfQuotient_yQuotientSubfunctor (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) :
    ((glFlagAction k OmegaPlusOne.{u}).restrictStabilizerRightAction
      (standardFlagBasePoint k OmegaPlusOne.{u})
      (isRightStabInvariant_ySubfunctor k σ)).IsFppfQuotient
      (yQuotientSubfunctor k σ).toFunctor (toYQuotientSubfunctor k σ) := by
  have hsub := (glFlagAction k OmegaPlusOne.{u}).isFppfQuotient_fppfSuborbit
    (standardFlagBasePoint k OmegaPlusOne.{u}) (isRightStabInvariant_ySubfunctor k σ)
    (isFppfSheaf_ySubfunctor k σ).satisfiesFP1 (isFppfSheaf_flagFunctor k OmegaPlusOne.{u})
  let π₀ : (ySubfunctor k σ).toFunctor ⟶ (yAmbientSuborbit k σ).toFunctor :=
    (glFlagAction k OmegaPlusOne.{u}).toFppfSuborbit
      (standardFlagBasePoint k OmegaPlusOne.{u}) (ySubfunctor k σ)
  let eIso := yQuotientIsoAmbientSuborbit k σ
  have hπ : toYQuotientSubfunctor k σ = π₀ ≫ eIso.inv := rfl
  have hcond₀ : ((glFlagAction k OmegaPlusOne.{u}).restrictStabilizerRightAction
      (standardFlagBasePoint k OmegaPlusOne.{u})
      (isRightStabInvariant_ySubfunctor k σ)).actionNatTrans ≫ π₀ =
      ((glFlagAction k OmegaPlusOne.{u}).restrictStabilizerRightAction
      (standardFlagBasePoint k OmegaPlusOne.{u})
      (isRightStabInvariant_ySubfunctor k σ)).sndNatTrans ≫ π₀ := hsub.2.1
  refine ⟨isFppfSheaf_yQuotientSubfunctor k σ, by rw [hπ, ← Category.assoc, hcond₀, Category.assoc],
    fun {W} hW f hf ↦ ?_⟩
  obtain ⟨f', hf', huniq⟩ := hsub.2.2 hW f hf
  let f'₀ : (yAmbientSuborbit k σ).toFunctor ⟶ W := f'; have hf'_eq : π₀ ≫ f'₀ = f := hf'
  refine ⟨eIso.hom ≫ f'₀, by
      change (π₀ ≫ eIso.inv) ≫ eIso.hom ≫ f'₀ = f
      rw [Category.assoc, Iso.inv_hom_id_assoc, hf'_eq], fun g hg ↦ ?_⟩
  have hg' : π₀ ≫ (eIso.inv ≫ g) = f := by rw [← Category.assoc, ← hπ, hg]
  have heq : eIso.inv ≫ g = f'₀ := huniq (eIso.inv ≫ g) hg'
  calc g = (eIso.hom ≫ eIso.inv) ≫ g := by rw [eIso.hom_inv_id, Category.id_comp]
    _ = eIso.hom ≫ f'₀ := by rw [Category.assoc, heq]
private theorem ideal_map_iSup {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B)
    {ι : Sort*} (I : ι → Ideal A) : Ideal.map θ (⨆ i, I i) = ⨆ i, Ideal.map θ (I i) :=
  le_antisymm (Ideal.map_le_iff_le_comap.mpr <| iSup_le fun i ↦
      Ideal.map_le_iff_le_comap.mp (le_iSup (fun j ↦ Ideal.map θ (I j)) i))
    (iSup_le fun i ↦ Ideal.map_mono (le_iSup I i))
/-- **Proposition (`\label{ref: quotient of y subfunctor is closed}`, lines 2734--2737)**:
$Y_\sigma / B$ is a closed subfunctor of $\mathrm{GL}_{\mathbb{N}} / B$. -/
theorem isClosedSubfunctor_yQuotientSubfunctor (k : Type u) [CommRing k]
    (σ : _root_.Equiv.Perm ℕ) : IsClosedSubfunctor (yQuotientSubfunctor k σ) := by
  intro R η; let y : (flagOrbitNat k).toFunctor.obj R := η.app R (𝟙 R)
  have hy_orb : y.1 ∈ ((glFlagAction k OmegaPlusOne.{u}).fppfOrbit
      (standardFlagBasePoint k OmegaPlusOne.{u})).obj R := y.2
  rw [KGroupAction.mem_fppfOrbit_iff] at hy_orb; obtain ⟨S, φ, hφ, g, hyS⟩ := hy_orb
  let g₀ : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} S)ˣ := g
  let rkIdx := { t : ℕ × ℕ × ℕ // Equiv.Perm.bruhatLowerLeftCount σ t.1 t.2.1 < t.2.2 }
  let J : Ideal S := ⨆ idx : rkIdx,
    LinearMap.finsuppMinorIdeal idx.1.2.2 (lowerLeftLinearMap.{u} idx.1.1 idx.1.2.1 g₀.1)
  have hmap_J : ∀ {T : CommAlgCat.{u} k} (θ : S ⟶ T), Ideal.map θ.hom.toRingHom J =
      ⨆ idx : rkIdx, LinearMap.finsuppMinorIdeal idx.1.2.2 (lowerLeftLinearMap.{u} idx.1.1 idx.1.2.1
        (ColFiniteMatrix.mapRingHom NatIdx.{u} θ.hom.toRingHom g₀.1)) := fun θ ↦ by
    dsimp only [J]; rw [ideal_map_iSup]; refine iSup_congr fun idx ↦ ?_
    rw [lowerLeftLinearMap_mapRingHom, LinearMap.finsuppMinorIdeal_finsuppMapRingHom]
  have hJ_coface : Ideal.map (pushoutInl φ φ).hom.toRingHom J =
      Ideal.map (pushoutInr φ φ).hom.toRingHom J := by
    let P := pushoutAlg φ φ
    let g₁ : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} P)ˣ :=
      ((glNatGroupFunctor k).map (pushoutInl φ φ)).hom g
    let g₂ : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} P)ˣ :=
      ((glNatGroupFunctor k).map (pushoutInr φ φ)).hom g
    have hcomm : (flagFunctor k OmegaPlusOne.{u}).map (pushoutInl φ φ)
        ((flagFunctor k OmegaPlusOne.{u}).map φ y.1) =
        (flagFunctor k OmegaPlusOne.{u}).map (pushoutInr φ φ)
        ((flagFunctor k OmegaPlusOne.{u}).map φ y.1) := by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, pushout_condition]
    rw [hyS, (glFlagAction k OmegaPlusOne.{u}).map_smul_apply, map_basePoint,
      (glFlagAction k OmegaPlusOne.{u}).map_smul_apply, map_basePoint] at hcomm
    let b : upperTriangularSubgroup NatIdx.{u} P :=
      ⟨g₁⁻¹ * g₂, inv_mul_mem_upperTriangular_of_smul_eq hcomm⟩
    have hg₂ : g₂.1 = (1 : upperTriangularSubgroup NatIdx.{u} P).1.val * g₁.1 * b.1.val := by
      change g₂.1 = (1 * g₁ * (g₁⁻¹ * g₂)).1; rw [one_mul, mul_inv_cancel_left]
    rw [hmap_J (pushoutInl φ φ), hmap_J (pushoutInr φ φ)]; refine iSup_congr fun idx ↦ ?_
    change LinearMap.finsuppMinorIdeal idx.1.2.2 (lowerLeftLinearMap.{u} idx.1.1 idx.1.2.1 g₁.1) =
      LinearMap.finsuppMinorIdeal idx.1.2.2 (lowerLeftLinearMap.{u} idx.1.1 idx.1.2.1 g₂.1)
    rw [hg₂, finsuppMinorIdeal_lowerLeftLinearMap_mul_borel]
  refine ⟨Ideal.comap φ.hom.toRingHom J,
    Subfunctor.ext <| funext fun A ↦ Set.ext fun (ψ : R ⟶ A) ↦ ?_⟩
  rw [(hφ.exists_ideal_zeroLocus_iff_of_coface_eq hJ_coface).2.2 A ψ, mem_zeroLocusSubfunctor_iff]
  let Q_alg := pushoutAlg ψ φ; let α : A ⟶ Q_alg := pushoutInl ψ φ
  let β : S ⟶ Q_alg := pushoutInr ψ φ; have hα : IsFppfHom α := hφ.pushoutInl_of_right ψ
  let gβ : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} Q_alg)ˣ := ((glNatGroupFunctor k).map β).hom g
  have hker_iff : J ≤ RingHom.ker β.hom.toRingHom ↔ gβ ∈ (ySubfunctor k σ).obj Q_alg := by
    change J ≤ Ideal.comap β.hom.toRingHom ⊥ ↔ gβ ∈ (ySubfunctor k σ).obj Q_alg
    rw [← Ideal.map_le_iff_le_comap, le_bot_iff, hmap_J β, mem_ySubfunctor_iff_finsuppMinorIdeal,
      ← le_bot_iff, iSup_le_iff]
    exact ⟨fun h p q ℓ hℓ ↦ le_bot_iff.mp (h ⟨(p, q, ℓ), hℓ⟩),
      fun h idx ↦ le_bot_iff.mpr (h idx.1.1 idx.1.2.1 idx.1.2.2 idx.2)⟩
  have hη_val : (η.app A ψ).1 = (flagFunctor k OmegaPlusOne.{u}).map ψ y.1 :=
    congrArg Subtype.val (coyonedaAlg_natTrans_app η A ψ)
  have hη_flag : (flagFunctor k OmegaPlusOne.{u}).map α (η.app A ψ).1 =
      (glFlagAction k OmegaPlusOne.{u}).smul (((glNatGroupFunctor k).map β).hom g)
        (basePoint (flagFunctor k OmegaPlusOne.{u})
          (standardFlagBasePoint k OmegaPlusOne.{u}) Q_alg) := by
    rw [hη_val, ← Functor.map_comp_apply, pushout_condition, Functor.map_comp_apply, hyS,
      (glFlagAction k OmegaPlusOne.{u}).map_smul_apply, map_basePoint]
  have hquot_iff : gβ ∈ (ySubfunctor k σ).obj Q_alg ↔
      (flagFunctor k OmegaPlusOne.{u}).map α (η.app A ψ).1 ∈ (yAmbientSuborbit k σ).obj Q_alg := by
    rw [hη_flag]; exact smul_mem_yAmbientSuborbit_iff.symm
  have hambSheaf : IsFppfSheaf (yAmbientSuborbit k σ).toFunctor :=
    (glFlagAction k OmegaPlusOne.{u}).isFppfSheaf_fppfSuborbit
      (standardFlagBasePoint k OmegaPlusOne.{u}) (isFppfSheaf_ySubfunctor k σ).satisfiesFP1
      (isFppfSheaf_flagFunctor k OmegaPlusOne.{u})
  have hfppf_iff :
      (flagFunctor k OmegaPlusOne.{u}).map α (η.app A ψ).1 ∈ (yAmbientSuborbit k σ).obj Q_alg ↔
        (η.app A ψ).1 ∈ (yAmbientSuborbit k σ).obj A :=
    ⟨fun hQ ↦ fppfSheafifySubfunctor_le (isFppfSheaf_flagFunctor k OmegaPlusOne.{u}) hambSheaf
        le_rfl A ⟨Q_alg, α, hα, hQ⟩, fun hA ↦ (yAmbientSuborbit k σ).map α hA⟩
  change (η.app A ψ).1 ∈ (yAmbientSuborbit k σ).obj A ↔ J ≤ RingHom.ker β.hom.toRingHom
  exact (hfppf_iff.symm.trans hquot_iff.symm).trans hker_iff.symm
/-- Containment $\mathrm{sh}(B \sigma B) / B \subseteq Y_\sigma / B$. -/
theorem schubertQuotientCellNat_le_yQuotientSubfunctor (k : Type u) [CommRing k]
    (σ : _root_.Equiv.Perm ℕ) : schubertQuotientCellNat k σ ≤ yQuotientSubfunctor k σ := by
  have hamb : schubertCellSubfunctor k OmegaPlusOne.{u} (permNatIdxEquiv.{u} σ) ≤
      yAmbientSuborbit k σ := by
    rw [← fppfSuborbit_fppfBruhatDoubleCosetSubfunctor_eq_schubertCellSubfunctor]
    exact fppfSheafifySubfunctor_mono fun R _ ⟨z, hz⟩ ↦
      ⟨⟨z.1, fppfBruhatCellNat_le_ySubfunctor k σ R z.2⟩, hz⟩
  exact fun R _ hy ↦ hamb R hy
/-- Containment $\overline{\mathrm{sh}(B \sigma B) / B} \subseteq Y_\sigma / B$ (line 2740). -/
theorem schubertSubfunctorNat_le_yQuotientSubfunctor (k : Type u) [CommRing k]
    (σ : _root_.Equiv.Perm ℕ) : schubertSubfunctorNat k σ ≤ yQuotientSubfunctor k σ :=
  subfunctorClosure_minimal (schubertQuotientCellNat_le_yQuotientSubfunctor k σ)
    (isClosedSubfunctor_yQuotientSubfunctor k σ)
end QuotientClosedness
end AlgebraicGeometry
end Papers.arxiv_2112_00327

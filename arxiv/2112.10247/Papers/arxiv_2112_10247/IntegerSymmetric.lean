module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Towards a Singular Value
   Decomposition and spectral theory for all rings", arXiv:2112.10247,
   https://arxiv.org/abs/2112.10247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2112_10247.FreeMonoids

/-!
# Integer Symmetric Matrices (`arXiv:2112.10247`, §4, Theorem 4 Row 9)

Free-abelian-monoid classification for symmetric integer matrices `(ℤ, z* = z)` from Ran Gutin,
*"Towards a Singular Value Decomposition and spectral theory for all rings"*
(`arXiv:2112.10247v1`, `svds_via_monoids.tex`):

- **Signed permutation unitaries**: `isUnitaryMatrix_int_iff_signedPerm`, `signedPermMatrix`.
- **Support graphs and connected components**: `HermInt.supportGraph`, `HermInt.IsConnected`,
  `HermInt.componentHerm`, `HermInt.components`.
- **Atomic free generation**: `isAtom_hermBar_int_iff`, `theorem_4_row9`,
  `isFreeAbelianMonoid_hermBar_int`.

## Source correspondence

- §4, Theorem 4 Row 9 (`svds_via_monoids.tex:458, 486-493`): `isUnitaryMatrix_int_iff_signedPerm`,
  `HermInt.supportGraph`, `HermInt.IsConnected`, `isAtom_hermBar_int_iff`, `theorem_4_row9`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_10247

open Matrix

private lemma int_sq_sum_eq_one {n : ℕ} (f : Fin n → ℤ) (hsum : ∑ j : Fin n, f j ^ 2 = 1) :
    ∃! j : Fin n, f j ≠ 0 := by
  have hex : ∃ j : Fin n, f j ≠ 0 := by
    by_contra hall; push Not at hall
    have hz : ∑ j : Fin n, f j ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
    omega
  rcases hex with ⟨j₀, hj₀⟩
  refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
  by_contra hne
  have h1 : 1 ≤ f j₀ ^ 2 := by rcases lt_or_gt_of_ne hj₀ with h | h <;> nlinarith
  have h2 : 1 ≤ f j ^ 2 := by rcases lt_or_gt_of_ne hj with h | h <;> nlinarith
  have hle : f j₀ ^ 2 + f j ^ 2 ≤ ∑ k : Fin n, f k ^ 2 := by
    have hle' := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j₀, j} : Finset (Fin n))) fun k _ _ ↦ sq_nonneg (f k)
    rwa [Finset.sum_pair (Ne.symm hne)] at hle'
  omega

/-- Over `ℤ` with `z* = z`, an `n × n` matrix `U` is unitary iff it is a signed permutation
matrix (`svds_via_monoids.tex:488-489`). -/
theorem isUnitaryMatrix_int_iff_signedPerm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    IsUnitaryMatrix U ↔
      ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℤ),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧
          ∀ i j, U i j = if σ i = j then ε i else 0 := by
  constructor
  · rintro ⟨hUU, hU'U⟩
    have hrow : ∀ i : Fin n, ∃! j : Fin n, U i j ≠ 0 := fun i ↦
      int_sq_sum_eq_one (fun j ↦ U i j)
        (by simpa [Matrix.mul_apply, sq] using congrFun (congrFun hUU i) i)
    have hcol : ∀ j : Fin n, ∃! i : Fin n, U i j ≠ 0 := fun j ↦
      int_sq_sum_eq_one (fun i ↦ U i j)
        (by simpa [Matrix.mul_apply, sq] using congrFun (congrFun hU'U j) j)
    let f : Fin n → Fin n := fun i ↦ Classical.choose (hrow i)
    have hf_ne : ∀ i, U i (f i) ≠ 0 := fun i ↦ (Classical.choose_spec (hrow i)).1
    have hf_uniq : ∀ i j, U i j ≠ 0 → j = f i := fun i j ↦ (Classical.choose_spec (hrow i)).2 j
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      rcases hcol (f i₁) with ⟨_, _, hi₀⟩
      exact (hi₀ i₁ (hf_ne i₁)).trans (hi₀ i₂ (h ▸ hf_ne i₂)).symm
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let ε : Fin n → ℤ := fun i ↦ U i (σ i)
    refine ⟨σ, ε, fun i ↦ ?_, fun i j ↦ ?_⟩
    · have hi := congrFun (congrFun hUU i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        Matrix.one_apply_eq] at hi
      rw [Finset.sum_eq_single (σ i)] at hi
      · have hfac : (ε i - 1) * (ε i + 1) = 0 := by linarith [show ε i * ε i = 1 from hi]
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · intro j _ hj; simp [show U i j = 0 by by_contra hne; exact hj (hf_uniq i j hne)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases h : σ i = j
      · subst h; simp [ε]
      · simp only [h, ↓reduceIte]; by_contra hne; exact h (hf_uniq i j hne).symm
  · rintro ⟨σ, ε, hε, hU⟩
    have hεsq : ∀ i, ε i * ε i = 1 := fun i ↦ by rcases hε i with h | h <;> simp [h]
    refine ⟨?_, ?_⟩
    · ext i k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, hU, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i)]
      · by_cases hik : i = k
        · subst hik; simp [hεsq i]
        · simp [hik, show σ k ≠ σ i from fun h ↦ hik (σ.injective h).symm]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · ext i k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, hU, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ.symm i)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        by_cases hik : i = k
        · subst hik; simp [hεsq]
        · simp [hik]
      · intro b _ hb; simp [show σ b ≠ i from fun h ↦ hb (σ.symm_apply_eq.mpr h.symm).symm]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- Construct a signed permutation matrix over `ℤ` from a permutation `σ` and sign vector `ε`. -/
def signedPermMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if σ i = j then ε i else 0

private lemma signedPermMatrix_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℤ)
    (B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (signedPermMatrix σ ε * B * (signedPermMatrix σ ε)ᴴ) i j =
      ε i * ε j * B (σ i) (σ j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, signedPermMatrix,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single (σ i)]
    · simp only [↓reduceIte]; ring
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Support graph of a symmetric integer matrix `A : Herm ℤ`: vertices `Fin A.dim` with an edge
between distinct `i ≠ j` whenever `A.matrix i j ≠ 0`. -/
def HermInt.supportGraph (A : Herm ℤ) : SimpleGraph (Fin A.dim) where
  Adj i j := i ≠ j ∧ A.matrix i j ≠ 0
  symm := ⟨fun i j h ↦ by
    refine ⟨h.1.symm, ?_⟩
    have hsym : A.matrix j i = A.matrix i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun A.isHermitian.eq i) j
    rw [hsym]; exact h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- A symmetric integer matrix `A : Herm ℤ` is connected if `A.dim > 0` and its support graph is
connected. -/
def HermInt.IsConnected (A : Herm ℤ) : Prop :=
  0 < A.dim ∧ (HermInt.supportGraph A).Connected

private lemma hermInt_unitarySim_iff_signedPerm {A B : Herm ℤ} :
    Herm.UnitarySim A B ↔
      ∃ (h : A.dim = B.dim) (σ : Equiv.Perm (Fin A.dim)) (ε : Fin A.dim → ℤ),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧
          ∀ i j, A.matrix i j = ε i * ε j * castMatrix h.symm h.symm B.matrix (σ i) (σ j) := by
  constructor
  · rintro ⟨h, U, hU, hmat⟩
    rcases (isUnitaryMatrix_int_iff_signedPerm U).mp hU with ⟨σ, ε, hε, hUeq⟩
    have hUs : U = signedPermMatrix σ ε := by ext i j; exact hUeq i j
    exact ⟨h, σ, ε, hε, fun i j ↦ by rw [hmat, hUs, signedPermMatrix_conj_apply]⟩
  · rintro ⟨h, σ, ε, hε, hmat⟩
    refine ⟨h, signedPermMatrix σ ε,
      (isUnitaryMatrix_int_iff_signedPerm _).mpr ⟨σ, ε, hε, fun _ _ ↦ rfl⟩, ?_⟩
    ext i j; rw [signedPermMatrix_conj_apply, hmat]

private lemma hermInt_unitarySim_of_equiv {A B : Herm ℤ} (e : Fin A.dim ≃ Fin B.dim)
    (ε : Fin A.dim → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hmat : ∀ i j, A.matrix i j = ε i * ε j * B.matrix (e i) (e j)) :
    Herm.UnitarySim A B := by
  have hd : A.dim = B.dim := by simpa using Fintype.card_congr e
  let σ : Equiv.Perm (Fin A.dim) := e.trans (finCongr hd.symm)
  refine hermInt_unitarySim_iff_signedPerm.mpr ⟨hd, σ, ε, hε, fun i j ↦ ?_⟩
  simpa [σ, castMatrix_apply, finCongr] using hmat i j

private noncomputable def hermIntInduced (A : Herm ℤ) (S : Finset (Fin A.dim)) : Herm ℤ where
  dim := S.card
  matrix := Matrix.of fun p q ↦ A.matrix (S.equivFin.symm p).1 (S.equivFin.symm q).1
  isHermitian := by
    ext p q
    rw [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, Matrix.of_apply]
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun A.isHermitian.eq (S.equivFin.symm p).1) (S.equivFin.symm q).1

private lemma hermIntInduced_unitarySim_of_equiv {A B : Herm ℤ}
    {SA : Finset (Fin A.dim)} {SB : Finset (Fin B.dim)}
    (eS : SA ≃ SB) (ε : SA → ℤ) (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (hmat : ∀ x y : SA, A.matrix x.1 y.1 = ε x * ε y * B.matrix (eS x).1 (eS y).1) :
    Herm.UnitarySim (hermIntInduced A SA) (hermIntInduced B SB) := by
  refine hermInt_unitarySim_of_equiv (SA.equivFin.symm.trans (eS.trans SB.equivFin))
    (fun p ↦ ε (SA.equivFin.symm p)) (fun p ↦ hε (SA.equivFin.symm p)) fun p q ↦ ?_
  change A.matrix (SA.equivFin.symm p).1 (SA.equivFin.symm q).1 =
    ε (SA.equivFin.symm p) * ε (SA.equivFin.symm q) *
      B.matrix (SB.equivFin.symm (SB.equivFin (eS (SA.equivFin.symm p)))).1
        (SB.equivFin.symm (SB.equivFin (eS (SA.equivFin.symm q)))).1
  simp only [Equiv.symm_apply_apply]
  exact hmat (SA.equivFin.symm p) (SA.equivFin.symm q)

private noncomputable def hermIntCompFinset (A : Herm ℤ)
    (c : (HermInt.supportGraph A).ConnectedComponent) : Finset (Fin A.dim) := by
  classical
  exact Finset.univ.filter fun i ↦ (HermInt.supportGraph A).connectedComponentMk i = c

/-- Submatrix of `A : Herm ℤ` induced on a connected component `c` of `HermInt.supportGraph A`. -/
noncomputable def HermInt.componentHerm (A : Herm ℤ)
    (c : (HermInt.supportGraph A).ConnectedComponent) : Herm ℤ :=
  hermIntInduced A (hermIntCompFinset A c)

private lemma mem_hermIntCompFinset {A : Herm ℤ}
    {c : (HermInt.supportGraph A).ConnectedComponent} {i : Fin A.dim} :
    i ∈ hermIntCompFinset A c ↔ (HermInt.supportGraph A).connectedComponentMk i = c := by
  classical
  simp [hermIntCompFinset]

private lemma hermInt_componentHerm_isConnected (A : Herm ℤ)
    (c : (HermInt.supportGraph A).ConnectedComponent) :
    HermInt.IsConnected (HermInt.componentHerm A c) := by
  let S := hermIntCompFinset A c
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hne : S.Nonempty := SimpleGraph.ConnectedComponent.ind
    (β := fun c ↦ (hermIntCompFinset A c).Nonempty)
    (fun v ↦ ⟨v, mem_hermIntCompFinset.mpr rfl⟩) c
  have hpos : 0 < (HermInt.componentHerm A c).dim := hne.card_pos
  have : Nonempty (Fin (HermInt.componentHerm A c).dim) := ⟨⟨0, hpos⟩⟩
  refine ⟨hpos, ⟨fun p q ↦ ?_⟩⟩
  obtain ⟨w⟩ : (HermInt.supportGraph A).Reachable (e p).1 (e q).1 :=
    SimpleGraph.ConnectedComponent.exact
      ((mem_hermIntCompFinset.mp (e p).2).trans (mem_hermIntCompFinset.mp (e q).2).symm)
  have liftWalk : ∀ {u v : Fin A.dim} (hu : u ∈ S) (hv : v ∈ S)
      (wk : (HermInt.supportGraph A).Walk u v),
      (HermInt.supportGraph (HermInt.componentHerm A c)).Reachable
        (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := by
    intro u v hu hv wk
    induction wk with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hy : y ∈ S := mem_hermIntCompFinset.mpr
        ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy).symm.trans
          (mem_hermIntCompFinset.mp hu))
      have hadj : (HermInt.supportGraph (HermInt.componentHerm A c)).Adj
          (e.symm ⟨x, hu⟩) (e.symm ⟨y, hy⟩) := by
        refine ⟨fun heq ↦ hxy.1 (by simpa using congrArg (fun k ↦ (e k).1) heq), ?_⟩
        change A.matrix (e (e.symm ⟨x, hu⟩)).1 (e (e.symm ⟨y, hy⟩)).1 ≠ 0
        simpa using hxy.2
      exact hadj.reachable.trans (ih hy hv)
  have hres := liftWalk (e p).2 (e q).2 w
  rw [Subtype.coe_eta, Subtype.coe_eta] at hres
  rwa [Equiv.symm_apply_apply e p, Equiv.symm_apply_apply e q] at hres

/-- Multiset of unitary-similarity classes of connected components of `A : Herm ℤ`. -/
noncomputable def HermInt.components (A : Herm ℤ) : Multiset (HermBar ℤ) := by
  classical
  have : Fintype (HermInt.supportGraph A).ConnectedComponent := Fintype.ofFinite _
  exact Finset.univ.val.map fun c ↦ (HermInt.componentHerm A c).toBar

private lemma hermInt_components_congr {A B : Herm ℤ} (hsim : Herm.UnitarySim A B) :
    HermInt.components A = HermInt.components B := by
  classical
  rcases hermInt_unitarySim_iff_signedPerm.mp hsim with ⟨hd, σ, ε, hε, hmat⟩
  cases A with | mk As hAh =>
  cases B with | mk Bs hBh =>
  cases As with | mk Adim Amat =>
  cases Bs with | mk Bdim Bmat =>
  dsimp at hd σ ε hε hmat; subst hd
  have hmat' : ∀ i j, Amat i j = ε i * ε j * Bmat (σ i) (σ j) := fun i j ↦ hmat i j
  let A : Herm ℤ := ⟨⟨Adim, Amat⟩, hAh⟩
  let B : Herm ℤ := ⟨⟨Adim, Bmat⟩, hBh⟩
  have hε_ne : ∀ i, ε i ≠ 0 := fun i ↦ by rcases hε i with h | h <;> simp [h]
  let φ : HermInt.supportGraph A ≃g HermInt.supportGraph B :=
    { toEquiv := σ
      map_rel_iff' := fun {i j} ↦ by
        simp only [HermInt.supportGraph, A, B, hmat', ne_eq,
          mul_eq_zero, hε_ne, false_or, σ.injective.eq_iff] }
  let eComp := φ.connectedComponentEquiv
  let : Fintype (HermInt.supportGraph A).ConnectedComponent := Fintype.ofFinite _
  let : Fintype (HermInt.supportGraph B).ConnectedComponent := Fintype.ofFinite _
  have hcomp_eq : ∀ c, (HermInt.componentHerm A c).toBar =
      (HermInt.componentHerm B (eComp c)).toBar := fun c ↦ by
    let eS : hermIntCompFinset A c ≃ hermIntCompFinset B (eComp c) :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨φ i, mem_hermIntCompFinset.mpr (by
          change (HermInt.supportGraph B).connectedComponentMk (φ i) = c.map φ
          rw [SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp]
          exact mem_hermIntCompFinset.mp hi)⟩
        invFun := fun ⟨j, hj⟩ ↦ ⟨φ.symm j, mem_hermIntCompFinset.mpr (by
          rw [SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map]
          exact mem_hermIntCompFinset.mp hj)⟩
        left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (φ.left_inv i)
        right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (φ.right_inv j) }
    exact Quotient.sound (s := Herm.unitarySimSetoid ℤ)
      (hermIntInduced_unitarySim_of_equiv eS (fun x ↦ ε x.1) (fun x ↦ hε x.1)
        fun x y ↦ hmat' x.1 y.1)
  change (Finset.univ.val.map fun c ↦ (HermInt.componentHerm A c).toBar) =
    (Finset.univ.val.map fun c ↦ (HermInt.componentHerm B c).toBar)
  have huniv : (Finset.univ : Finset (HermInt.supportGraph B).ConnectedComponent).val =
      (Finset.univ : Finset (HermInt.supportGraph A).ConnectedComponent).val.map eComp := by
    have hmap : Finset.univ.map eComp.toEmbedding =
        (Finset.univ : Finset (HermInt.supportGraph B).ConnectedComponent) := by
      ext c; simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and,
        iff_true]
      exact ⟨eComp.symm c, eComp.apply_symm_apply c⟩
    rw [← hmap, Finset.map_val]; rfl
  rw [huniv, Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ ↦ hcomp_eq c

private lemma hermInt_components_zero : HermInt.components (0 : Herm ℤ) = 0 := by
  classical
  let : Fintype (HermInt.supportGraph (0 : Herm ℤ)).ConnectedComponent := Fintype.ofFinite _
  have : IsEmpty (HermInt.supportGraph (0 : Herm ℤ)).ConnectedComponent :=
    SimpleGraph.isEmpty_connectedComponent_iff.mpr Fin.isEmpty
  change (Finset.univ.val.map _) = 0
  have hu : (Finset.univ : Finset (HermInt.supportGraph (0 : Herm ℤ)).ConnectedComponent) = ∅ :=
    Finset.univ_eq_empty_iff.mpr inferInstance
  rw [hu]; rfl

private lemma hermInt_components_add (A B : Herm ℤ) :
    HermInt.components (A + B) = HermInt.components A + HermInt.components B := by
  classical
  let : Fintype (HermInt.supportGraph A).ConnectedComponent := Fintype.ofFinite _
  let : Fintype (HermInt.supportGraph B).ConnectedComponent := Fintype.ofFinite _
  let : Fintype (HermInt.supportGraph (A + B)).ConnectedComponent := Fintype.ofFinite _
  let embA : HermInt.supportGraph A →g HermInt.supportGraph (A + B) :=
    { toFun := Fin.castAdd B.dim
      map_rel' := fun {i j} h ↦ ⟨fun heq ↦ h.1 (Fin.castAdd_injective _ _ heq),
        by simpa [HermInt.supportGraph] using h.2⟩ }
  let embB : HermInt.supportGraph B →g HermInt.supportGraph (A + B) :=
    { toFun := Fin.natAdd A.dim
      map_rel' := fun {i j} h ↦ ⟨fun heq ↦ h.1 (Fin.natAdd_injective _ _ heq),
        by simpa [HermInt.supportGraph] using h.2⟩ }
  have hno_cross : ∀ {u v : Fin (A.dim + B.dim)},
      (HermInt.supportGraph (A + B)).Adj u v → (u.val < A.dim ↔ v.val < A.dim) := by
    intro u v huv
    rcases finSumFinEquiv.surjective u with ⟨u' | u', rfl⟩ <;>
      rcases finSumFinEquiv.surjective v with ⟨v' | v', rfl⟩
    · simp
    · exact absurd (blockDiagMat_apply_castAdd_natAdd A.matrix B.matrix u' v') huv.2
    · exact absurd (blockDiagMat_apply_natAdd_castAdd A.matrix B.matrix u' v') huv.2
    · simp
  have hreach_side : ∀ {u v : Fin (A.dim + B.dim)},
      (HermInt.supportGraph (A + B)).Reachable u v → (u.val < A.dim ↔ v.val < A.dim) := by
    intro u v ⟨wk⟩; induction wk with | nil => rfl | cons h _ ih => exact (hno_cross h).trans ih
  have hreach_A : ∀ {i j : Fin A.dim},
      (HermInt.supportGraph (A + B)).Reachable (Fin.castAdd B.dim i) (Fin.castAdd B.dim j) →
      (HermInt.supportGraph A).Reachable i j := fun {i j} ⟨wk⟩ ↦ by
    have aux : ∀ {u v : Fin (A.dim + B.dim)} (w : (HermInt.supportGraph (A + B)).Walk u v)
        (hu : u.val < A.dim) (hv : v.val < A.dim),
        (HermInt.supportGraph A).Reachable ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
      intro u v w hu hv; induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hy : y.val < A.dim := (hno_cross hxy).mp hu
        have hadj : (HermInt.supportGraph A).Adj ⟨x.val, hu⟩ ⟨y.val, hy⟩ := by
          refine ⟨fun heq ↦ hxy.1 (Fin.ext (congrArg (Fin.val : Fin A.dim → ℕ) heq)), ?_⟩
          have hnz := hxy.2
          rw [show x = Fin.castAdd B.dim ⟨x.val, hu⟩ from Fin.ext rfl,
            show y = Fin.castAdd B.dim ⟨y.val, hy⟩ from Fin.ext rfl,
            Herm.add_matrix, blockDiagMat_apply_castAdd_castAdd] at hnz
          exact hnz
        exact hadj.reachable.trans (ih hy hv)
    simpa using aux wk i.isLt j.isLt
  have hreach_B : ∀ {i j : Fin B.dim},
      (HermInt.supportGraph (A + B)).Reachable (Fin.natAdd A.dim i) (Fin.natAdd A.dim j) →
      (HermInt.supportGraph B).Reachable i j := fun {i j} ⟨wk⟩ ↦ by
    have aux : ∀ {u v : Fin (A.dim + B.dim)} (w : (HermInt.supportGraph (A + B)).Walk u v)
        (hu : ¬ u.val < A.dim) (hv : ¬ v.val < A.dim),
        (HermInt.supportGraph B).Reachable ⟨u.val - A.dim, by omega⟩ ⟨v.val - A.dim, by omega⟩ := by
      intro u v w hu hv; induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hy : ¬ y.val < A.dim := fun h ↦ hu ((hno_cross hxy).mpr h)
        have hadj : (HermInt.supportGraph B).Adj
            ⟨x.val - A.dim, by omega⟩ ⟨y.val - A.dim, by omega⟩ := by
          refine ⟨fun heq ↦ hxy.1 (Fin.ext (by
            have := congrArg (Fin.val : Fin B.dim → ℕ) heq; dsimp at this; omega)), ?_⟩
          have hnz := hxy.2
          rw [show x = Fin.natAdd A.dim ⟨x.val - A.dim, by omega⟩ from Fin.ext (by dsimp; omega),
            show y = Fin.natAdd A.dim ⟨y.val - A.dim, by omega⟩ from Fin.ext (by dsimp; omega),
            Herm.add_matrix, blockDiagMat_apply_natAdd_natAdd] at hnz
          exact hnz
        exact hadj.reachable.trans (ih hy hv)
    simpa using aux wk (by simp) (by simp)
  let f : (HermInt.supportGraph A).ConnectedComponent ⊕
      (HermInt.supportGraph B).ConnectedComponent →
      (HermInt.supportGraph (A + B)).ConnectedComponent :=
    Sum.elim (SimpleGraph.ConnectedComponent.map embA) (SimpleGraph.ConnectedComponent.map embB)
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, fun c ↦ c.ind fun u ↦ ?_⟩
    · rintro (c₁ | c₁) (c₂ | c₂) h
      · exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.ind₂ (fun i j hij ↦
          SimpleGraph.ConnectedComponent.sound
            (hreach_A (SimpleGraph.ConnectedComponent.exact hij))) c₁ c₂ h)
      · exact c₁.ind (fun i ↦ c₂.ind fun j hij ↦ by
          have h2 := (hreach_side (SimpleGraph.ConnectedComponent.exact hij)).mp i.isLt
          change (Fin.natAdd A.dim j).val < A.dim at h2
          simp at h2) h
      · exact c₁.ind (fun i ↦ c₂.ind fun j hij ↦ by
          have h2 := (hreach_side (SimpleGraph.ConnectedComponent.exact hij)).mpr j.isLt
          change (Fin.natAdd A.dim i).val < A.dim at h2
          simp at h2) h
      · exact congrArg Sum.inr (SimpleGraph.ConnectedComponent.ind₂ (fun i j hij ↦
          SimpleGraph.ConnectedComponent.sound
            (hreach_B (SimpleGraph.ConnectedComponent.exact hij))) c₁ c₂ h)
    · rcases finSumFinEquiv.surjective u with ⟨i | j, rfl⟩
      · exact ⟨Sum.inl ((HermInt.supportGraph A).connectedComponentMk i), rfl⟩
      · exact ⟨Sum.inr ((HermInt.supportGraph B).connectedComponentMk j), rfl⟩
  let eSum := Equiv.ofBijective f hf_bij
  have hcomp_inl : ∀ c, (HermInt.componentHerm (A + B) (eSum (Sum.inl c))).toBar =
      (HermInt.componentHerm A c).toBar := fun c ↦ by
    let eS : hermIntCompFinset A c ≃ hermIntCompFinset (A + B) (eSum (Sum.inl c)) :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨Fin.castAdd B.dim i, mem_hermIntCompFinset.mpr (by
          change (HermInt.supportGraph (A + B)).connectedComponentMk (embA i) = c.map embA
          rw [← SimpleGraph.ConnectedComponent.map_mk, mem_hermIntCompFinset.mp hi])⟩
        invFun := fun ⟨u, hu⟩ ↦
          have hu' : (HermInt.supportGraph (A + B)).connectedComponentMk u = c.map embA :=
            mem_hermIntCompFinset.mp hu
          have hu_lt : u.val < A.dim :=
            c.ind (fun i hi ↦ (hreach_side (SimpleGraph.ConnectedComponent.exact hi)).mpr i.isLt)
              hu'
          ⟨⟨u.val, hu_lt⟩, mem_hermIntCompFinset.mpr (c.ind (fun i hi ↦ by
            rw [show u = Fin.castAdd B.dim ⟨u.val, hu_lt⟩ from Fin.ext rfl] at hi
            exact SimpleGraph.ConnectedComponent.sound
              (hreach_A (SimpleGraph.ConnectedComponent.exact hi))) hu')⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext rfl) }
    exact (Quotient.sound (s := Herm.unitarySimSetoid ℤ)
      (hermIntInduced_unitarySim_of_equiv eS (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) fun x y ↦ by
        change A.matrix x.1 y.1 =
          1 * 1 * blockDiagMat A.matrix B.matrix (Fin.castAdd B.dim x.1) (Fin.castAdd B.dim y.1)
        simp)).symm
  have hcomp_inr : ∀ c, (HermInt.componentHerm (A + B) (eSum (Sum.inr c))).toBar =
      (HermInt.componentHerm B c).toBar := fun c ↦ by
    have hge_of : ∀ {u : Fin (A + B).dim}, u ∈ hermIntCompFinset (A + B) (eSum (Sum.inr c)) →
        A.dim ≤ u.val := fun {u} hu ↦ by
      have hu' : (HermInt.supportGraph (A + B)).connectedComponentMk u = c.map embB :=
        mem_hermIntCompFinset.mp hu
      by_contra hlt
      exact c.ind (fun j hj ↦ by
        have h1 := (hreach_side (SimpleGraph.ConnectedComponent.exact hj)).mp (Nat.lt_of_not_le hlt)
        change (Fin.natAdd A.dim j).val < A.dim at h1
        simp at h1) hu'
    let eS : hermIntCompFinset B c ≃ hermIntCompFinset (A + B) (eSum (Sum.inr c)) :=
      { toFun := fun ⟨j, hj⟩ ↦ ⟨Fin.natAdd A.dim j, mem_hermIntCompFinset.mpr (by
          change (HermInt.supportGraph (A + B)).connectedComponentMk (embB j) = c.map embB
          rw [← SimpleGraph.ConnectedComponent.map_mk, mem_hermIntCompFinset.mp hj])⟩
        invFun := fun ⟨u, hu⟩ ↦
          have hu_ge : A.dim ≤ u.val := hge_of hu
          have hu_sub : u.val - A.dim < B.dim := by
            have := u.isLt; dsimp [Herm.add_dim] at this; omega
          have hu' : (HermInt.supportGraph (A + B)).connectedComponentMk u = c.map embB :=
            mem_hermIntCompFinset.mp hu
          ⟨⟨u.val - A.dim, hu_sub⟩, mem_hermIntCompFinset.mpr (c.ind (fun j hj ↦ by
            rw [show u = Fin.natAdd A.dim ⟨u.val -
              A.dim, hu_sub⟩ from Fin.ext (by dsimp; omega)] at hj
            exact SimpleGraph.ConnectedComponent.sound
              (hreach_B (SimpleGraph.ConnectedComponent.exact hj))) hu')⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext (by simp))
        right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (Fin.ext (by dsimp; have := hge_of hu; omega)) }
    exact (Quotient.sound (s := Herm.unitarySimSetoid ℤ)
      (hermIntInduced_unitarySim_of_equiv eS (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) fun x y ↦ by
        change B.matrix x.1 y.1 =
          1 * 1 * blockDiagMat A.matrix B.matrix (Fin.natAdd A.dim x.1) (Fin.natAdd A.dim y.1)
        simp)).symm
  change (Finset.univ.val.map fun c ↦ (HermInt.componentHerm (A + B) c).toBar) =
    (Finset.univ.val.map fun c ↦ (HermInt.componentHerm A c).toBar) +
      (Finset.univ.val.map fun c ↦ (HermInt.componentHerm B c).toBar)
  have huniv :
      (Finset.univ : Finset (HermInt.supportGraph (A + B)).ConnectedComponent).val =
        (Finset.univ.val.map (fun c ↦ eSum (Sum.inl c))) +
          (Finset.univ.val.map (fun c ↦ eSum (Sum.inr c))) := by
    have hmap : Finset.univ.map eSum.toEmbedding =
        (Finset.univ : Finset (HermInt.supportGraph (A + B)).ConnectedComponent) := by
      ext c; simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and,
        iff_true]
      exact ⟨eSum.symm c, eSum.apply_symm_apply c⟩
    rw [← hmap, Finset.map_val]
    have hsum : (Finset.univ : Finset ((HermInt.supportGraph A).ConnectedComponent ⊕
        (HermInt.supportGraph B).ConnectedComponent)) = Finset.univ.disjSum Finset.univ := by
      ext (x | y) <;> simp
    rw [hsum]; change (Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr).map eSum = _
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]; rfl
  rw [huniv, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun c _ ↦ hcomp_inl c)
    (Multiset.map_congr rfl fun c _ ↦ hcomp_inr c)

private lemma hermInt_components_singleton_of_isConnected {A : Herm ℤ}
    (hA : HermInt.IsConnected A) : HermInt.components A = {A.toBar} := by
  classical
  let : Fintype (HermInt.supportGraph A).ConnectedComponent := Fintype.ofFinite _
  have : Unique (HermInt.supportGraph A).ConnectedComponent :=
    @uniqueOfSubsingleton _ (hA.2.preconnected.subsingleton_connectedComponent)
      ((HermInt.supportGraph A).connectedComponentMk ⟨0, hA.1⟩)
  change Finset.univ.val.map (fun c ↦ (HermInt.componentHerm A c).toBar) = {A.toBar}
  rw [Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton]
  congr 1
  let c₀ : (HermInt.supportGraph A).ConnectedComponent := default
  let S := hermIntCompFinset A c₀
  let eS : S ≃ Fin A.dim :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, mem_hermIntCompFinset.mpr (Subsingleton.elim _ _)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Quotient.sound (s := Herm.unitarySimSetoid ℤ)
    (hermInt_unitarySim_of_equiv (S.equivFin.symm.trans eS) (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)
      fun p q ↦ by
        change A.matrix (S.equivFin.symm p).1 (S.equivFin.symm q).1 =
          1 * 1 * A.matrix (S.equivFin.symm p).1 (S.equivFin.symm q).1
        ring)

private lemma hermInt_eq_sum_components (A : Herm ℤ) :
    A.toBar = (HermInt.components A).sum := by
  classical
  have haux : ∀ (n : ℕ) (B : Herm ℤ), B.dim = n → B.toBar = (HermInt.components B).sum := by
    intro n
    induction n using Nat.strong_induction_on with | ind n ih =>
    intro B hBn
    by_cases h0 : B.dim = 0
    · have hB0 : B = 0 := Herm.ext h0 (by ext i; exact Fin.elim0 i)
      subst hB0; rw [hermInt_components_zero]; rfl
    · have hpos : 0 < B.dim := Nat.pos_of_ne_zero h0
      by_cases hconn : HermInt.IsConnected B
      · rw [hermInt_components_singleton_of_isConnected hconn, Multiset.sum_singleton]
      · let c₀ := (HermInt.supportGraph B).connectedComponentMk ⟨0, hpos⟩
        let S : Finset (Fin B.dim) := hermIntCompFinset B c₀
        let Sc : Finset (Fin B.dim) := Sᶜ
        have hS_pos : 0 < S.card :=
          Finset.card_pos.mpr ⟨⟨0, hpos⟩, mem_hermIntCompFinset.mpr rfl⟩
        have hSc_pos : 0 < Sc.card := by
          apply Finset.card_pos.mpr; by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hconn; have : Nonempty (Fin B.dim) := ⟨⟨0, hpos⟩⟩
          refine ⟨hpos, ⟨fun i j ↦ ?_⟩⟩
          have hmem : ∀ x : Fin B.dim, (HermInt.supportGraph B).connectedComponentMk x = c₀ := by
            intro x; by_contra hne
            have hx : x ∈ Sc := Finset.mem_compl.mpr (fun hxS ↦ hne (mem_hermIntCompFinset.mp hxS))
            rw [hempty] at hx; exact Finset.notMem_empty x hx
          exact SimpleGraph.ConnectedComponent.exact ((hmem i).trans (hmem j).symm)
        let B₁ : Herm ℤ := hermIntInduced B S
        let B₂ : Herm ℤ := hermIntInduced B Sc
        have hdim_sum : S.card + Sc.card = B.dim := by simp [Sc]
        let eMid : Fin B₁.dim ⊕ Fin B₂.dim ≃ Fin B.dim :=
          (Equiv.sumCongr S.equivFin.symm Sc.equivFin.symm).trans
            { toFun := Sum.elim Subtype.val Subtype.val
              invFun := fun i ↦ if hi : i ∈ S then Sum.inl ⟨i, hi⟩
                else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
              left_inv := fun x ↦ by
                rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
                · simp [hi]
                · simp [Finset.mem_compl.mp hi]
              right_inv := fun i ↦ by by_cases hi : i ∈ S <;> simp [hi] }
        let eAll : Fin (B₁ + B₂).dim ≃ Fin B.dim :=
          (finSumFinEquiv (m := B₁.dim) (n := B₂.dim)).symm.trans eMid
        have heAll_inl : ∀ p' : Fin B₁.dim,
            eAll (finSumFinEquiv (Sum.inl p')) = (S.equivFin.symm p').1 := fun p' ↦
          congrArg eMid (finSumFinEquiv.symm_apply_apply (Sum.inl p'))
        have heAll_inr : ∀ q' : Fin B₂.dim,
            eAll (finSumFinEquiv (Sum.inr q')) = (Sc.equivFin.symm q').1 := fun q' ↦
          congrArg eMid (finSumFinEquiv.symm_apply_apply (Sum.inr q'))
        have hsim : Herm.UnitarySim B (B₁ + B₂) := by
          refine (hermInt_unitarySim_of_equiv eAll (fun _ ↦ 1)
            (fun _ ↦ Or.inl rfl) fun p q ↦ ?_).symm
          simp only [one_mul]
          rcases finSumFinEquiv.surjective p with ⟨p' | p', rfl⟩ <;>
            rcases finSumFinEquiv.surjective q with ⟨q' | q', rfl⟩
          · rw [heAll_inl, heAll_inl, finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
              Herm.add_matrix, blockDiagMat_apply_castAdd_castAdd]
            rfl
          · simp only [Herm.add_matrix, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
              blockDiagMat_apply_castAdd_natAdd]
            symm; by_contra hnz
            have hpS := mem_hermIntCompFinset.mp (S.equivFin.symm p').2
            have hqSc : (HermInt.supportGraph B).connectedComponentMk (Sc.equivFin.symm q').1 ≠
              c₀ :=
              fun h ↦ Finset.mem_compl.mp (Sc.equivFin.symm q').2 (mem_hermIntCompFinset.mpr h)
            have hnz' : B.matrix (S.equivFin.symm p').1 (Sc.equivFin.symm q').1 ≠ 0 := by
              rw [← heAll_inl p', ← heAll_inr q']
              simpa using hnz
            have hadj :
                (HermInt.supportGraph B).Adj (S.equivFin.symm p').1 (Sc.equivFin.symm q').1 :=
              ⟨fun heq ↦ hqSc (heq ▸ hpS), hnz'⟩
            exact hqSc
              ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hpS)
          · simp only [Herm.add_matrix, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
              blockDiagMat_apply_natAdd_castAdd]
            symm; by_contra hnz
            have hqS := mem_hermIntCompFinset.mp (S.equivFin.symm q').2
            have hpSc : (HermInt.supportGraph B).connectedComponentMk (Sc.equivFin.symm p').1 ≠
              c₀ :=
              fun h ↦ Finset.mem_compl.mp (Sc.equivFin.symm p').2 (mem_hermIntCompFinset.mpr h)
            have hnz' : B.matrix (Sc.equivFin.symm p').1 (S.equivFin.symm q').1 ≠ 0 := by
              rw [← heAll_inr p', ← heAll_inl q']
              simpa using hnz
            have hadj :
                (HermInt.supportGraph B).Adj (Sc.equivFin.symm p').1 (S.equivFin.symm q').1 :=
              ⟨fun heq ↦ hpSc (heq.symm ▸ hqS), hnz'⟩
            exact hpSc
              ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hqS)
          · rw [heAll_inr, heAll_inr, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
              Herm.add_matrix, blockDiagMat_apply_natAdd_natAdd]
            rfl
        have hBbar : B.toBar = B₁.toBar + B₂.toBar :=
          Quotient.sound (s := Herm.unitarySimSetoid ℤ) hsim
        have hB1 : B₁.dim = S.card := rfl
        have hB2 : B₂.dim = Sc.card := rfl
        rw [hermInt_components_congr hsim, hermInt_components_add, Multiset.sum_add,
          ← ih B₁.dim (by omega) B₁ rfl, ← ih B₂.dim (by omega) B₂ rfl, hBbar]
  exact haux A.dim A rfl

private noncomputable def hermBarIntComponentsHom : HermBar ℤ →+ Multiset (HermBar ℤ) where
  toFun := Quotient.lift (s := Herm.unitarySimSetoid ℤ) HermInt.components
    (fun _ _ h ↦ hermInt_components_congr h)
  map_zero' := hermInt_components_zero
  map_add' a b := Quotient.inductionOn₂ (s₁ := Herm.unitarySimSetoid ℤ)
    (s₂ := Herm.unitarySimSetoid ℤ) a b hermInt_components_add

/-- Characterization of atoms in `HermBar ℤ`: a class `[A]` is an atom iff `A` has positive
dimension and a connected support graph (`svds_via_monoids.tex:486-493`). -/
theorem isAtom_hermBar_int_iff (A : Herm ℤ) :
    IsAtom A.toBar ↔ HermInt.IsConnected A := by
  classical
  constructor
  · rintro ⟨hne0, hsplit⟩
    have hpos : 0 < A.dim := by
      by_contra h0
      exact hne0 (congrArg Herm.toBar (Herm.ext (Nat.eq_zero_of_not_pos h0)
        (by ext i; exact Fin.elim0 i)))
    refine ⟨hpos, ?_⟩
    let : Fintype (HermInt.supportGraph A).ConnectedComponent := Fintype.ofFinite _
    rw [← SimpleGraph.card_connectedComponent_eq_one_iff, Nat.card_eq_fintype_card]
    have hcard_ge : 1 ≤ Fintype.card (HermInt.supportGraph A).ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨(HermInt.supportGraph A).connectedComponentMk ⟨0, hpos⟩⟩
    have hcard_le : Fintype.card (HermInt.supportGraph A).ConnectedComponent ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (HermInt.components A).card := by
        change 2 ≤ (Finset.univ.val.map _).card; rw [Multiset.card_map]
        change 2 ≤ Fintype.card (HermInt.supportGraph A).ConnectedComponent; omega
      obtain ⟨x, hx⟩ :=
        Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (HermInt.components A).card)
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
      have ht_pos : 0 < t.card := by have := congrArg Multiset.card ht; simp at this; omega
      obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp ht_pos
      have hsum : A.toBar = x + t.sum := by rw [hermInt_eq_sum_components A, ht, Multiset.sum_cons]
      have hx_ne : x ≠ 0 := by
        rcases Multiset.mem_map.mp hx with ⟨c, _, rfl⟩
        intro hz; have hd := congrArg (HermBar.dimHom ℤ) hz
        simp only [HermBar.dimHom_toBar, map_zero] at hd
        exact (hermInt_componentHerm_isConnected A c).1.ne' hd
      have ht_ne : t.sum ≠ 0 := by
        rcases Multiset.mem_map.mp (ht ▸ Multiset.mem_cons_of_mem hy) with ⟨c, _, rfl⟩
        obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hy
        intro hz; have hd := congrArg (HermBar.dimHom ℤ) hz
        simp only [Multiset.sum_cons, map_add, HermBar.dimHom_toBar, map_zero] at hd
        have hcpos := (hermInt_componentHerm_isConnected A c).1; omega
      rcases hsplit x t.sum hsum with hx0 | ht0
      · exact hx_ne hx0
      · exact ht_ne ht0
    omega
  · intro hconn
    refine ⟨fun hz ↦ ?_, fun b c hbc ↦ ?_⟩
    · have hd := congrArg (HermBar.dimHom ℤ) hz
      simp only [HermBar.dimHom_toBar, map_zero] at hd; exact hconn.1.ne' hd
    · have hcomp := congrArg hermBarIntComponentsHom hbc
      rw [map_add] at hcomp
      change HermInt.components A = hermBarIntComponentsHom b + hermBarIntComponentsHom c at hcomp
      rw [hermInt_components_singleton_of_isConnected hconn] at hcomp
      have hcard := congrArg Multiset.card hcomp
      simp only [Multiset.card_singleton, Multiset.card_add] at hcard
      have hsum_id : ∀ x : HermBar ℤ, (hermBarIntComponentsHom x).sum = x := fun x ↦
        Quotient.inductionOn (s := Herm.unitarySimSetoid ℤ) x fun X ↦
          (hermInt_eq_sum_components X).symm
      rcases (by omega : (hermBarIntComponentsHom b).card = 0 ∨
          (hermBarIntComponentsHom c).card = 0) with hb0 | hc0
      · exact Or.inl (by rw [← hsum_id b, Multiset.card_eq_zero.mp hb0, Multiset.sum_zero])
      · exact Or.inr (by rw [← hsum_id c, Multiset.card_eq_zero.mp hc0, Multiset.sum_zero])

/-- Theorem 4, Row 9 (`svds_via_monoids.tex:458, 486-493`): `HermBar ℤ` (symmetric integer
matrices modulo signed-permutation similarity) is freely generated by its atoms (the classes of
symmetric integer matrices with connected support graph). -/
theorem theorem_4_row9 :
    IsFreelyGeneratedBy (HermBar ℤ) (atoms (HermBar ℤ)) := by
  have hmem_atom : ∀ (a x : HermBar ℤ),
      x ∈ hermBarIntComponentsHom a → x ∈ atoms (HermBar ℤ) := fun a ↦
    Quotient.inductionOn (s := Herm.unitarySimSetoid ℤ) a fun A x hx ↦ by
      rcases Multiset.mem_map.mp (show x ∈ HermInt.components A from hx) with ⟨c, _, rfl⟩
      exact (isAtom_hermBar_int_iff (HermInt.componentHerm A c)).mpr
        (hermInt_componentHerm_isConnected A c)
  let inv : HermBar ℤ → Multiset (atoms (HermBar ℤ)) := fun a ↦
    (hermBarIntComponentsHom a).pmap Subtype.mk (fun x hx ↦ hmem_atom a x hx)
  have hmap_inv : ∀ a : HermBar ℤ, (inv a).map Subtype.val = hermBarIntComponentsHom a := fun a ↦ by
    dsimp [inv]; rw [Multiset.map_pmap, Multiset.pmap_eq_map]; simp
  have hright : Function.RightInverse inv (freeAbelianEval (atoms (HermBar ℤ))) := fun a ↦ by
    rw [freeAbelianEval_apply, hmap_inv]
    exact Quotient.inductionOn (s := Herm.unitarySimSetoid ℤ) a fun A ↦
      (hermInt_eq_sum_components A).symm
  have hleft : Function.LeftInverse inv (freeAbelianEval (atoms (HermBar ℤ))) := fun s ↦ by
    apply Multiset.map_injective Subtype.val_injective
    rw [hmap_inv]
    refine Multiset.induction_on s (by simp) fun p t ih ↦ ?_
    have hev : freeAbelianEval (atoms (HermBar ℤ)) (p ::ₘ t) =
        p.val + freeAbelianEval (atoms (HermBar ℤ)) t := by
      rw [← Multiset.singleton_add, map_add, freeAbelianEval_singleton]
    rw [hev, map_add, ih]
    have hp : hermBarIntComponentsHom p.val = {p.val} := by
      rcases p with ⟨x, hx⟩
      exact Quotient.inductionOn (s := Herm.unitarySimSetoid ℤ) x (fun X hX ↦
        hermInt_components_singleton_of_isConnected ((isAtom_hermBar_int_iff X).mp hX)) hx
    rw [hp]; simp
  exact ⟨hleft.injective, hright.surjective⟩

/-- Corollary of Theorem 4, Row 9: `HermBar ℤ` is a free abelian monoid. -/
theorem isFreeAbelianMonoid_hermBar_int : IsFreeAbelianMonoid (HermBar ℤ) :=
  ⟨atoms (HermBar ℤ), theorem_4_row9⟩

end Papers.arxiv_2112_10247

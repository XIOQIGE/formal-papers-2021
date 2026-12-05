module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03359.TriangularBasis

/-!
# Free Lie Algebra $L(Y)$, Lie $T$-Ideal $\langle [w_1, w_2] \rangle_{L_T}$, and $q$-Straightening

This module develops the free Lie subalgebra $L(Y)$, derived subalgebra $[L(Y), L(Y)]$, verbal
Lie $T$-ideal $\langle [w_1, w_2] \mid w_i \in \Omega_i \rangle_{L_T}$, graded $T_2$-ideal
embedding, and Lie $T$-ideal straightening of every variable commutator into proper ordered
$q$-commutators, supporting `Papers.arxiv_2105_03359.TriangularBasisSpan`:

1. `freeLieSubalgebra`, `derivedFreeLieSubmodule`, `freeLieSubalgebra_eq_span_of_sup_derived`,
   `lieTIdealOmega`, `lieTIdealOmega_le_derivedFreeLieSubmodule`,
   `lieTIdealOmega_le_tIdealSpanNU`, and `embedY_lieTIdealOmega_subset_t2IdealSpan`.
2. `isVarCommutator_mem_properQComm_sup_lieTIdealOmega` and
   `derivedFreeLieSubmodule_le_properQComm_sup_lieTIdealOmega`.

## Main declarations

- `Papers.arxiv_2105_03359.freeLieSubalgebra`,
  `Papers.arxiv_2105_03359.derivedFreeLieSubmodule`,
  `Papers.arxiv_2105_03359.lieTIdealOmega`
- `Papers.arxiv_2105_03359.embedY_lieTIdealOmega_subset_t2IdealSpan`
- `Papers.arxiv_2105_03359.isVarCommutator_mem_properQComm_sup_lieTIdealOmega`
- `Papers.arxiv_2105_03359.derivedFreeLieSubmodule_le_properQComm_sup_lieTIdealOmega`

## Source correspondence

- `\label{triangular basis}` (lines 256–265 of `artigoversaofinalarkiv.tex`) and graded
  $T_2$-ideal inclusion on lines 564–565.

## Formalization Notes

- See `Papers/arxiv_2105_03359/TriangularBasisSpan.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

/-! ### 1. Free Lie algebra $L(Y)$, derived subalgebra, and verbal Lie $T$-ideal -/

section FreeLieAndTIdeal

/-- The free `F`-Lie algebra $L(Y)$ inside `NonUnitalFreeAlgebra F ℕ`, realized as the smallest
`F`-submodule containing `Set.range NonUnitalFreeAlgebra.of` and closed under `lieBracket`. -/
noncomputable def freeLieSubalgebra (F : Type*) [CommRing F] :
    Submodule F (NonUnitalFreeAlgebra F ℕ) :=
  sInf {L : Submodule F (NonUnitalFreeAlgebra F ℕ) |
    Set.range (NonUnitalFreeAlgebra.of (R := F)) ⊆ (L : Set (NonUnitalFreeAlgebra F ℕ)) ∧
      ∀ u ∈ L, ∀ v ∈ L, lieBracket u v ∈ L}

/-- Definitional formula for `freeLieSubalgebra`. -/
theorem freeLieSubalgebra_def (F : Type*) [CommRing F] :
    freeLieSubalgebra F = sInf {L : Submodule F (NonUnitalFreeAlgebra F ℕ) |
      Set.range (NonUnitalFreeAlgebra.of (R := F)) ⊆ (L : Set (NonUnitalFreeAlgebra F ℕ)) ∧
        ∀ u ∈ L, ∀ v ∈ L, lieBracket u v ∈ L} := rfl

/-- Every generator `NonUnitalFreeAlgebra.of i` lies in `freeLieSubalgebra F`. -/
theorem of_mem_freeLieSubalgebra (F : Type*) [CommRing F] (i : ℕ) :
    NonUnitalFreeAlgebra.of i ∈ freeLieSubalgebra F :=
  Submodule.mem_sInf.mpr fun _ ⟨h₁, _⟩ ↦ h₁ ⟨i, rfl⟩

/-- `freeLieSubalgebra F` is closed under `lieBracket`. -/
theorem lieBracket_mem_freeLieSubalgebra {F : Type*} [CommRing F]
    {u v : NonUnitalFreeAlgebra F ℕ} (hu : u ∈ freeLieSubalgebra F)
    (hv : v ∈ freeLieSubalgebra F) : lieBracket u v ∈ freeLieSubalgebra F :=
  Submodule.mem_sInf.mpr fun L ⟨h₁, h₂⟩ ↦
    h₂ u (Submodule.mem_sInf.mp hu L ⟨h₁, h₂⟩) v (Submodule.mem_sInf.mp hv L ⟨h₁, h₂⟩)

/-- The derived Lie subalgebra $[L(Y), L(Y)]$ inside `NonUnitalFreeAlgebra F ℕ`, spanned over `F`
by all variable commutators `IsVarCommutator F`. -/
noncomputable def derivedFreeLieSubmodule (F : Type*) [CommRing F] :
    Submodule F (NonUnitalFreeAlgebra F ℕ) :=
  Submodule.span F {p | IsVarCommutator F p}

/-- Definitional formula for `derivedFreeLieSubmodule`. -/
theorem derivedFreeLieSubmodule_def (F : Type*) [CommRing F] :
    derivedFreeLieSubmodule F = Submodule.span F {p | IsVarCommutator F p} := rfl

private theorem varCommutator_mem_freeLie {F : Type*} [CommRing F] {l : List ℕ} (hl : l ≠ []) :
    varCommutator F l ∈ freeLieSubalgebra F := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ys z ih =>
    rcases eq_or_ne ys [] with rfl | hys
    · simpa [varCommutator_singleton] using of_mem_freeLieSubalgebra F z
    · rw [varCommutator_append_singleton F hys z]
      exact lieBracket_mem_freeLieSubalgebra (ih hys) (of_mem_freeLieSubalgebra F z)

/-- `derivedFreeLieSubmodule F` is contained in `freeLieSubalgebra F`. -/
theorem derivedFreeLieSubmodule_le_freeLieSubalgebra (F : Type*) [CommRing F] :
    derivedFreeLieSubmodule F ≤ freeLieSubalgebra F :=
  Submodule.span_le.mpr fun _ ⟨l, hl, h⟩ ↦
    h ▸ varCommutator_mem_freeLie (by intro e; simp [e] at hl)

/-- Right-bracketing a generator preserves `derivedFreeLieSubmodule F`. -/
theorem lieBracket_derived_of_mem {F : Type*} [CommRing F]
    {u : NonUnitalFreeAlgebra F ℕ} (hu : u ∈ derivedFreeLieSubmodule F) (z : ℕ) :
    lieBracket u (NonUnitalFreeAlgebra.of z) ∈ derivedFreeLieSubmodule F := by
  induction hu using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [lieBracket_add_left]; exact add_mem ha hb
  | smul r a _ ha => rw [lieBracket_smul_left]; exact Submodule.smul_mem _ r ha
  | mem p hp => exact Submodule.subset_span (hp.bracket_of z)

private theorem lieBracket_derived_varComm_mem {F : Type*} [CommRing F] :
    ∀ {l : List ℕ}, l ≠ [] → ∀ {u : NonUnitalFreeAlgebra F ℕ}, u ∈ derivedFreeLieSubmodule F →
      lieBracket u (varCommutator F l) ∈ derivedFreeLieSubmodule F := by
  intro l; induction l using List.reverseRecOn with
  | nil => intro h; contradiction
  | append_singleton ys z ih =>
    intro _ u hu; rcases eq_or_ne ys [] with rfl | hys
    · simpa [varCommutator_singleton] using lieBracket_derived_of_mem hu z
    · rw [varCommutator_append_singleton F hys z]
      have hjac : lieBracket u (lieBracket (varCommutator F ys) (NonUnitalFreeAlgebra.of z)) =
          lieBracket (lieBracket u (varCommutator F ys)) (NonUnitalFreeAlgebra.of z) -
            lieBracket (lieBracket u (NonUnitalFreeAlgebra.of z)) (varCommutator F ys) := by
        simp only [lieBracket_def, mul_sub, sub_mul, mul_assoc]; abel
      change lieBracket u (lieBracket (varCommutator F ys) (NonUnitalFreeAlgebra.of z)) ∈ _
      rw [hjac]
      exact sub_mem (lieBracket_derived_of_mem (ih hys hu) z)
        (ih hys (lieBracket_derived_of_mem hu z))

/-- Decomposition $L(Y) = \mathrm{span}_F(Y) + [L(Y), L(Y)]$ inside `NonUnitalFreeAlgebra F ℕ`. -/
theorem freeLieSubalgebra_eq_span_of_sup_derived (F : Type*) [CommRing F] :
    freeLieSubalgebra F =
      Submodule.span F (Set.range (NonUnitalFreeAlgebra.of (R := F))) ⊔
        derivedFreeLieSubmodule F := by
  let M : Submodule F (NonUnitalFreeAlgebra F ℕ) :=
    Submodule.span F (Set.range (NonUnitalFreeAlgebra.of (R := F))) ⊔ derivedFreeLieSubmodule F
  have hM_br : ∀ a ∈ M, ∀ b ∈ M, lieBracket a b ∈ derivedFreeLieSubmodule F := by
    have hM_eq : M = Submodule.span F
        (Set.range (NonUnitalFreeAlgebra.of (R := F)) ∪ {p | IsVarCommutator F p}) := by
      simp only [M, Submodule.span_union, derivedFreeLieSubmodule_def]
    intro a ha b hb; rw [hM_eq] at ha hb
    induction ha using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [lieBracket_add_left]; exact add_mem hx hy
    | smul r x _ hx => rw [lieBracket_smul_left]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | zero => simp
      | add u v _ _ hu hv => rw [lieBracket_add_right]; exact add_mem hu hv
      | smul r u _ hu => rw [lieBracket_smul_right]; exact Submodule.smul_mem _ r hu
      | mem y hy =>
        rcases hx with ⟨i, rfl⟩ | hx_c <;> rcases hy with ⟨j, rfl⟩ | hy_c
        · exact Submodule.subset_span ⟨[i, j], by simp, (varCommutator_pair F i j).symm⟩
        · obtain ⟨l, hl, rfl⟩ := hy_c; rw [lieBracket_anticomm]
          exact neg_mem (Submodule.subset_span (IsVarCommutator.bracket_of ⟨l, hl, rfl⟩ i))
        · exact Submodule.subset_span (hx_c.bracket_of j)
        · obtain ⟨l, hl, rfl⟩ := hy_c
          exact lieBracket_derived_varComm_mem (by intro e; simp [e] at hl)
            (Submodule.subset_span hx_c)
  refine le_antisymm (sInf_le ⟨fun _ hx ↦ Submodule.mem_sup_left (Submodule.subset_span hx),
    fun a ha b hb ↦ Submodule.mem_sup_right (hM_br a ha b hb)⟩) ?_
  refine sup_le ?_ (derivedFreeLieSubmodule_le_freeLieSubalgebra F)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩; exact of_mem_freeLieSubalgebra F i

/-- The Lie bracket of any two elements of `freeLieSubalgebra F` lies in
`derivedFreeLieSubmodule F`. -/
theorem lieBracket_mem_derivedFreeLieSubmodule {F : Type*} [CommRing F]
    {u v : NonUnitalFreeAlgebra F ℕ} (hu : u ∈ freeLieSubalgebra F)
    (hv : v ∈ freeLieSubalgebra F) : lieBracket u v ∈ derivedFreeLieSubmodule F := by
  have hsup : freeLieSubalgebra F = Submodule.span F
      (Set.range (NonUnitalFreeAlgebra.of (R := F)) ∪ {p | IsVarCommutator F p}) := by
    rw [freeLieSubalgebra_eq_span_of_sup_derived, Submodule.span_union, derivedFreeLieSubmodule_def]
  rw [hsup] at hu hv
  induction hu using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [lieBracket_add_left]; exact add_mem hx hy
  | smul r x _ hx => rw [lieBracket_smul_left]; exact Submodule.smul_mem _ r hx
  | mem x hx =>
    induction hv using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [lieBracket_add_right]; exact add_mem ha hb
    | smul r a _ ha => rw [lieBracket_smul_right]; exact Submodule.smul_mem _ r ha
    | mem y hy =>
      rcases hx with ⟨i, rfl⟩ | hx_c <;> rcases hy with ⟨j, rfl⟩ | hy_c
      · exact Submodule.subset_span ⟨[i, j], by simp, (varCommutator_pair F i j).symm⟩
      · rw [lieBracket_anticomm]; exact neg_mem (Submodule.subset_span (hy_c.bracket_of i))
      · exact Submodule.subset_span (hx_c.bracket_of j)
      · obtain ⟨l, hl, rfl⟩ := hy_c
        exact lieBracket_derived_varComm_mem (by intro e; simp [e] at hl)
          (Submodule.subset_span hx_c)

/-- Underlying `F`-linear map of a non-unital `F`-algebra homomorphism. -/
def nonUnitalAlgHomToLinearMap {F A B : Type*} [CommRing F] [NonUnitalSemiring A]
    [NonUnitalSemiring B] [Module F A] [Module F B] (φ : A →ₙₐ[F] B) : A →ₗ[F] B where
  toFun := φ
  map_add' := map_add φ
  map_smul' := map_smul φ

@[simp, grind =]
theorem nonUnitalAlgHomToLinearMap_apply {F A B : Type*} [CommRing F] [NonUnitalSemiring A]
    [NonUnitalSemiring B] [Module F A] [Module F B] (φ : A →ₙₐ[F] B) (x : A) :
    nonUnitalAlgHomToLinearMap φ x = φ x := rfl

private theorem eval_mem_freeLie {F : Type*} [CommRing F] {σ : ℕ → NonUnitalFreeAlgebra F ℕ}
    (hσ : ∀ i, σ i ∈ freeLieSubalgebra F) {u : NonUnitalFreeAlgebra F ℕ}
    (hu : u ∈ freeLieSubalgebra F) : NonUnitalFreeAlgebra.eval σ u ∈ freeLieSubalgebra F := by
  have hle : freeLieSubalgebra F ≤
      (freeLieSubalgebra F).comap (nonUnitalAlgHomToLinearMap (NonUnitalFreeAlgebra.eval σ)) :=
    sInf_le ⟨by rintro _ ⟨i, rfl⟩; simpa [nonUnitalAlgHomToLinearMap] using hσ i,
      fun a ha b hb ↦ by
        simpa [nonUnitalAlgHomToLinearMap, map_lieBracket] using
          lieBracket_mem_freeLieSubalgebra ha hb⟩
  exact hle hu

private theorem eval_mem_derivedFreeLie {F : Type*} [CommRing F] {σ : ℕ → NonUnitalFreeAlgebra F ℕ}
    (hσ : ∀ i, σ i ∈ freeLieSubalgebra F) {u : NonUnitalFreeAlgebra F ℕ}
    (hu : u ∈ derivedFreeLieSubmodule F) :
    NonUnitalFreeAlgebra.eval σ u ∈ derivedFreeLieSubmodule F := by
  induction hu using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem p hp =>
    obtain ⟨l, hl, rfl⟩ := hp
    induction l using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton ys z _ =>
      have hys : ys ≠ [] := by intro e; simp [e] at hl
      change NonUnitalFreeAlgebra.eval σ (varCommutator F (ys ++ [z])) ∈ _
      rw [varCommutator_append_singleton F hys z, ← lieBracket_def, map_lieBracket,
        NonUnitalFreeAlgebra.eval_of]
      exact lieBracket_mem_derivedFreeLieSubmodule
        (eval_mem_freeLie hσ (varCommutator_mem_freeLie hys)) (hσ z)

/-- The verbal Lie $T$-ideal $\langle [w_1, w_2] \mid w_i \in \Omega_i \rangle_{L_T}$ inside
`NonUnitalFreeAlgebra F ℕ`: smallest `F`-submodule containing $\{[w_1, w_2] \mid w_i \in \Omega_i\}$
closed under Lie brackets with `freeLieSubalgebra F` and substitutions into `freeLieSubalgebra F`.
-/
noncomputable def lieTIdealOmega (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F ℕ) :=
  sInf {I | (∀ w₁ ∈ omegaSet F 0, ∀ w₂ ∈ omegaSet F 1, lieBracket w₁ w₂ ∈ I) ∧
    (∀ x ∈ I, ∀ u ∈ freeLieSubalgebra F, lieBracket x u ∈ I) ∧
    (∀ σ : ℕ → NonUnitalFreeAlgebra F ℕ, (∀ i, σ i ∈ freeLieSubalgebra F) →
      ∀ x ∈ I, NonUnitalFreeAlgebra.eval σ x ∈ I)}

/-- Definitional formula for `lieTIdealOmega`. -/
theorem lieTIdealOmega_def (F : Type*) [Field F] [Fintype F] :
    lieTIdealOmega F = sInf {I |
      (∀ w₁ ∈ omegaSet F 0, ∀ w₂ ∈ omegaSet F 1, lieBracket w₁ w₂ ∈ I) ∧
      (∀ x ∈ I, ∀ u ∈ freeLieSubalgebra F, lieBracket x u ∈ I) ∧
      (∀ σ : ℕ → NonUnitalFreeAlgebra F ℕ, (∀ i, σ i ∈ freeLieSubalgebra F) →
        ∀ x ∈ I, NonUnitalFreeAlgebra.eval σ x ∈ I)} := rfl

private theorem lieTIdealOmega_props (F : Type*) [Field F] [Fintype F] :
    (∀ w₁ ∈ omegaSet F 0, ∀ w₂ ∈ omegaSet F 1, lieBracket w₁ w₂ ∈ lieTIdealOmega F) ∧
    (∀ x ∈ lieTIdealOmega F, ∀ u ∈ freeLieSubalgebra F, lieBracket x u ∈ lieTIdealOmega F) ∧
    (∀ σ : ℕ → NonUnitalFreeAlgebra F ℕ, (∀ i, σ i ∈ freeLieSubalgebra F) →
      ∀ x ∈ lieTIdealOmega F, NonUnitalFreeAlgebra.eval σ x ∈ lieTIdealOmega F) :=
  ⟨fun w₁ h₁ w₂ h₂ ↦ Submodule.mem_sInf.mpr fun _ hI ↦ hI.1 w₁ h₁ w₂ h₂,
   fun x hx u hu ↦ Submodule.mem_sInf.mpr fun I hI ↦ hI.2.1 x (Submodule.mem_sInf.mp hx I hI) u hu,
   fun σ hσ x hx ↦ Submodule.mem_sInf.mpr fun I hI ↦ hI.2.2 σ hσ x (Submodule.mem_sInf.mp hx I hI)⟩

private theorem iterCommutator_mem_derived_of_pos {F : Type*} [CommRing F]
    {u v : NonUnitalFreeAlgebra F ℕ} (hu : u ∈ freeLieSubalgebra F)
    (hv : v ∈ freeLieSubalgebra F) :
    ∀ {r : ℕ}, 1 ≤ r → iterCommutator u v r ∈ derivedFreeLieSubmodule F := by
  intro r hr; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m with
  | zero => exact lieBracket_mem_derivedFreeLieSubmodule hu hv
  | succ m ih =>
    rw [iterCommutator_succ]
    exact lieBracket_mem_derivedFreeLieSubmodule
      (derivedFreeLieSubmodule_le_freeLieSubalgebra F (ih (by omega))) hv

private theorem lieBracket_frobDiff_mem_derived {F : Type*} [Field F] [Fintype F]
    {u a : NonUnitalFreeAlgebra F ℕ} (hu : u ∈ freeLieSubalgebra F)
    (ha : a ∈ freeLieSubalgebra F) : lieBracket u (frobDiff F a) ∈ derivedFreeLieSubmodule F := by
  rw [frobDiff_def, lieBracket_sub_right, ← iterCommutator_card_nonUnital]
  exact sub_mem (iterCommutator_mem_derived_of_pos hu ha Fintype.one_lt_card.le)
    (lieBracket_mem_derivedFreeLieSubmodule hu ha)

/-- `lieTIdealOmega F` is contained in `derivedFreeLieSubmodule F`. -/
theorem lieTIdealOmega_le_derivedFreeLieSubmodule (F : Type*) [Field F] [Fintype F] :
    lieTIdealOmega F ≤ derivedFreeLieSubmodule F := by
  refine sInf_le ⟨fun w₁ hw₁ w₂ hw₂ ↦ ?_,
    fun x hx u hu ↦ lieBracket_mem_derivedFreeLieSubmodule
      (derivedFreeLieSubmodule_le_freeLieSubalgebra F hx) hu,
    fun σ hσ _ hx ↦ eval_mem_derivedFreeLie hσ hx⟩
  have h01 : ∀ i j : ℕ, lieBracket (NonUnitalFreeAlgebra.of i) (NonUnitalFreeAlgebra.of j) ∈
      freeLieSubalgebra F := fun i j ↦
    lieBracket_mem_freeLieSubalgebra (of_mem_freeLieSubalgebra F i) (of_mem_freeLieSubalgebra F j)
  rw [omegaSet_zero] at hw₁; rw [omegaSet_one] at hw₂
  rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
  · exact lieBracket_mem_derivedFreeLieSubmodule (h01 0 1) (h01 2 3)
  · exact lieBracket_frobDiff_mem_derived (h01 0 1) (of_mem_freeLieSubalgebra F 3)
  · rw [lieBracket_anticomm]
    exact neg_mem (lieBracket_frobDiff_mem_derived (h01 2 3) (of_mem_freeLieSubalgebra F 1))
  · rw [frobDiff_def F (NonUnitalFreeAlgebra.of 3), lieBracket_sub_right,
      ← iterCommutator_card_nonUnital]
    have hbase : lieBracket (frobDiff F (NonUnitalFreeAlgebra.of 1)) (NonUnitalFreeAlgebra.of 3) ∈
        derivedFreeLieSubmodule F := by
      rw [lieBracket_anticomm]
      exact neg_mem (lieBracket_frobDiff_mem_derived (of_mem_freeLieSubalgebra F 3)
        (of_mem_freeLieSubalgebra F 1))
    have hq_eq : Fintype.card F = 1 + (Fintype.card F - 1) :=
      (Nat.add_sub_of_le Fintype.one_lt_card.le).symm
    rw [hq_eq, iterCommutator_add, iterCommutator_one]
    have hiter : ∀ k : ℕ, iterCommutator
        (lieBracket (frobDiff F (NonUnitalFreeAlgebra.of 1)) (NonUnitalFreeAlgebra.of 3))
        (NonUnitalFreeAlgebra.of 3) k ∈ derivedFreeLieSubmodule F := fun k ↦ by
      induction k with
      | zero => exact hbase
      | succ k ih => exact lieBracket_derived_of_mem ih 3
    exact sub_mem (hiter _) hbase

/-- Span of all Lie commutators `[a, b]` and Frobenius differences `a^q - a`. -/
noncomputable def omegaSpan (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F ℕ) :=
  Submodule.span F ({u | ∃ a b, u = lieBracket a b} ∪ {u | ∃ a, u = frobDiff F a})

/-- Definitional formula for `omegaSpan`. -/
theorem omegaSpan_def (F : Type*) [Field F] [Fintype F] :
    omegaSpan F =
      Submodule.span F ({u | ∃ a b, u = lieBracket a b} ∪ {u | ∃ a, u = frobDiff F a}) := rfl

/-- Any product of two elements in `omegaSpan F` lies in `tIdealSpanNU F (ut2OrdinaryGen F)`. -/
theorem omegaSpan_mul_mem_tIdeal {F : Type*} [Field F] [Fintype F]
    {u v : NonUnitalFreeAlgebra F ℕ} (hu : u ∈ omegaSpan F) (hv : v ∈ omegaSpan F) :
    u * v ∈ tIdealSpanNU F (ut2OrdinaryGen F) := by
  have hT := isOrdinaryTIdeal_tIdealSpanNU F (ut2OrdinaryGen F)
  induction hu using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mem x hx =>
    induction hv using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
    | mem y hy =>
      rcases hx with ⟨a₀, a₁, rfl⟩ | ⟨a₁, rfl⟩ <;> rcases hy with ⟨a₂, a₃, rfl⟩ | ⟨a₃, rfl⟩
      · let σ : ℕ → NonUnitalFreeAlgebra F ℕ := fun | 0 => a₀ | 1 => a₁ | 2 => a₂ | _ => a₃
        have hg : lieBracket (NonUnitalFreeAlgebra.of 0) (NonUnitalFreeAlgebra.of 1) *
            lieBracket (NonUnitalFreeAlgebra.of 2) (NonUnitalFreeAlgebra.of 3) ∈
            tIdealSpanNU F (ut2OrdinaryGen F) :=
          subset_tIdealSpanNU _ ⟨_, by simp, _, by simp, rfl⟩
        simpa [σ] using hT.2.2 (NonUnitalFreeAlgebra.eval σ) _ hg
      · let σ : ℕ → NonUnitalFreeAlgebra F ℕ := fun | 0 => a₀ | 1 => a₁ | _ => a₃
        have hg : lieBracket (NonUnitalFreeAlgebra.of 0) (NonUnitalFreeAlgebra.of 1) *
            frobDiff F (NonUnitalFreeAlgebra.of 3) ∈ tIdealSpanNU F (ut2OrdinaryGen F) :=
          subset_tIdealSpanNU _ ⟨_, by simp, _, by simp, rfl⟩
        simpa [σ] using hT.2.2 (NonUnitalFreeAlgebra.eval σ) _ hg
      · let σ : ℕ → NonUnitalFreeAlgebra F ℕ := fun | 1 => a₁ | 2 => a₂ | _ => a₃
        have hg : frobDiff F (NonUnitalFreeAlgebra.of 1) *
            lieBracket (NonUnitalFreeAlgebra.of 2) (NonUnitalFreeAlgebra.of 3) ∈
            tIdealSpanNU F (ut2OrdinaryGen F) :=
          subset_tIdealSpanNU _ ⟨_, by simp, _, by simp, rfl⟩
        simpa [σ] using hT.2.2 (NonUnitalFreeAlgebra.eval σ) _ hg
      · let σ : ℕ → NonUnitalFreeAlgebra F ℕ := fun | 1 => a₁ | _ => a₃
        have hg : frobDiff F (NonUnitalFreeAlgebra.of 1) *
            frobDiff F (NonUnitalFreeAlgebra.of 3) ∈ tIdealSpanNU F (ut2OrdinaryGen F) :=
          subset_tIdealSpanNU _ ⟨_, by simp, _, by simp, rfl⟩
        simpa [σ] using hT.2.2 (NonUnitalFreeAlgebra.eval σ) _ hg

/-- `lieTIdealOmega F` is contained in the associative $T$-ideal
`tIdealSpanNU F (ut2OrdinaryGen F)`. -/
theorem lieTIdealOmega_le_tIdealSpanNU (F : Type*) [Field F] [Fintype F] :
    lieTIdealOmega F ≤ tIdealSpanNU F (ut2OrdinaryGen F) := by
  have hT := isOrdinaryTIdeal_tIdealSpanNU F (ut2OrdinaryGen F)
  have hom_sub : ∀ i : Fin 2, omegaSet F i ⊆ omegaSpan F := fun i w hw ↦ by
    rw [omegaSet_def] at hw; rcases hw with rfl | rfl
    · exact Submodule.subset_span (Or.inl ⟨_, _, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨_, rfl⟩)
  refine sInf_le ⟨fun w₁ hw₁ w₂ hw₂ ↦ sub_mem
      (omegaSpan_mul_mem_tIdeal (hom_sub 0 hw₁) (hom_sub 1 hw₂))
      (omegaSpan_mul_mem_tIdeal (hom_sub 1 hw₂) (hom_sub 0 hw₁)),
    fun x hx u _ ↦ sub_mem (hT.2.1 x hx u) (hT.1 u x hx),
    fun σ _ x hx ↦ hT.2.2 (NonUnitalFreeAlgebra.eval σ) x hx⟩

/-- Graded $T_2$-ideal inclusion: `embedY F '' lieTIdealOmega F` is contained in
`t2IdealSpan F {w₁ * w₂ | w₁ ∈ omegaSetSuper F 0, w₂ ∈ omegaSetSuper F 1}`. -/
theorem embedY_lieTIdealOmega_subset_t2IdealSpan (F : Type*) [Field F] [Fintype F] :
    (embedY F '' (lieTIdealOmega F : Set _) : Set _) ⊆
      t2IdealSpan F {f | ∃ w₁ ∈ omegaSetSuper F 0, ∃ w₂ ∈ omegaSetSuper F 1, f = w₁ * w₂} := by
  let J := t2IdealSpan F {f | ∃ w₁ ∈ omegaSetSuper F 0, ∃ w₂ ∈ omegaSetSuper F 1, f = w₁ * w₂}
  have hJ := isT2Ideal_t2IdealSpan F
    {f | ∃ w₁ ∈ omegaSetSuper F 0, ∃ w₂ ∈ omegaSetSuper F 1, f = w₁ * w₂}
  have hle : lieTIdealOmega F ≤ J.comap (nonUnitalAlgHomToLinearMap (embedY F)) := by
    refine sInf_le ⟨fun w₁ hw₁ w₂ hw₂ ↦ ?_, fun x hx u _ ↦ ?_, fun σ _ x hx ↦ ?_⟩
    · change embedY F (lieBracket w₁ w₂) ∈ J
      rw [map_lieBracket, lieBracket_def]
      have h12 : embedY F w₁ * embedY F w₂ ∈ J :=
        subset_t2IdealSpan _ ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
      let τ : SuperVar → NonUnitalFreeAlgebra F SuperVar := fun
        | .y 0 => NonUnitalFreeAlgebra.of (.y 2)
        | .y 1 => NonUnitalFreeAlgebra.of (.y 3)
        | .y 2 => NonUnitalFreeAlgebra.of (.y 0)
        | .y 3 => NonUnitalFreeAlgebra.of (.y 1)
        | v => NonUnitalFreeAlgebra.of v
      have hτ : IsSuperValuation (freeSuperGrading F) τ :=
        ⟨fun i ↦ by rcases i with _ | _ | _ | _ | _ <;> exact of_y_mem_freeSuperGrading_zero F _,
         fun j ↦ of_z_mem_freeSuperGrading_one F j⟩
      have hswap0 : ∀ w ∈ omegaSet F 0, ∃ w' ∈ omegaSet F 1,
          NonUnitalFreeAlgebra.eval τ (embedY F w') = embedY F w := by
        rintro w (rfl | rfl)
        · exact ⟨_, Or.inl rfl, by simp [embedY_def, τ]⟩
        · exact ⟨_, Or.inr rfl, by simp [embedY_def, τ]⟩
      have hswap1 : ∀ w ∈ omegaSet F 1, ∃ w' ∈ omegaSet F 0,
          NonUnitalFreeAlgebra.eval τ (embedY F w') = embedY F w := by
        rintro w (rfl | rfl)
        · exact ⟨_, Or.inl rfl, by simp [embedY_def, τ]⟩
        · exact ⟨_, Or.inr rfl, by simp [embedY_def, τ]⟩
      obtain ⟨w₁', hw₁', he₁⟩ := hswap0 w₁ hw₁
      obtain ⟨w₂', hw₂', he₂⟩ := hswap1 w₂ hw₂
      have h21' : embedY F w₂' * embedY F w₁' ∈ J :=
        subset_t2IdealSpan _ ⟨_, ⟨w₂', hw₂', rfl⟩, _, ⟨w₁', hw₁', rfl⟩, rfl⟩
      have h21 : embedY F w₂ * embedY F w₁ ∈ J := by
        have := hJ.2.2 _ (isSuperEndo_eval hτ) _ h21'
        rwa [map_mul, he₂, he₁] at this
      exact sub_mem h12 h21
    · change embedY F (lieBracket x u) ∈ J
      rw [map_lieBracket, lieBracket_def]
      exact sub_mem (hJ.2.1 _ hx _) (hJ.1 _ _ hx)
    · change embedY F (NonUnitalFreeAlgebra.eval σ x) ∈ J
      let σ' : SuperVar → NonUnitalFreeAlgebra F SuperVar
        | .y i => embedY F (σ i)
        | .z j => NonUnitalFreeAlgebra.of (.z j)
      have hσ' : IsSuperValuation (freeSuperGrading F) σ' :=
        ⟨fun i ↦ embedY_mem_freeSuperGrading_zero F (σ i), of_z_mem_freeSuperGrading_one F⟩
      have hcomp : (NonUnitalFreeAlgebra.eval σ').comp (embedY F) =
          (embedY F).comp (NonUnitalFreeAlgebra.eval σ) := by
        ext i; simp [embedY_def, σ']
      have heq := DFunLike.congr_fun hcomp x
      simp only [NonUnitalAlgHom.comp_apply] at heq
      rw [← heq]; exact hJ.2.2 _ (isSuperEndo_eval hσ') _ hx
  rintro _ ⟨x, hx, rfl⟩; exact hle hx

private theorem lieBracket_derived_mem_lieTIdealOmega {F : Type*} [Field F] [Fintype F]
    {u v : NonUnitalFreeAlgebra F ℕ} (hu : u ∈ derivedFreeLieSubmodule F)
    (hv : v ∈ derivedFreeLieSubmodule F) : lieBracket u v ∈ lieTIdealOmega F := by
  have hP := lieTIdealOmega_props F
  have hbr_var : ∀ {l : List ℕ}, 2 ≤ l.length → ∃ a ∈ freeLieSubalgebra F,
      ∃ b ∈ freeLieSubalgebra F, varCommutator F l = lieBracket a b := by
    intro l hl; induction l using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton ys z _ =>
      have hys : ys ≠ [] := by intro e; simp [e] at hl
      exact ⟨_, varCommutator_mem_freeLie hys, _, of_mem_freeLieSubalgebra F z,
        varCommutator_append_singleton F hys z⟩
  induction hu using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [lieBracket_add_left]; exact add_mem hx hy
  | smul r x _ hx => rw [lieBracket_smul_left]; exact Submodule.smul_mem _ r hx
  | mem p hp =>
    obtain ⟨l₁, hl₁, rfl⟩ := hp; obtain ⟨a, ha, b, hb, heq1⟩ := hbr_var hl₁
    rw [heq1]
    induction hv using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [lieBracket_add_right]; exact add_mem hx hy
    | smul r x _ hx => rw [lieBracket_smul_right]; exact Submodule.smul_mem _ r hx
    | mem q hq =>
      obtain ⟨l₂, hl₂, rfl⟩ := hq; obtain ⟨c, hc, d, hd, heq2⟩ := hbr_var hl₂
      rw [heq2]
      let σ : ℕ → NonUnitalFreeAlgebra F ℕ := fun | 0 => a | 1 => b | 2 => c | _ => d
      have hσ : ∀ i, σ i ∈ freeLieSubalgebra F := fun | 0 => ha | 1 => hb | 2 => hc | _ + 3 => hd
      have h0 : lieBracket (NonUnitalFreeAlgebra.of (R := F) 0) (NonUnitalFreeAlgebra.of 1) ∈
          omegaSet F 0 := by simp
      have h1 : lieBracket (NonUnitalFreeAlgebra.of (R := F) 2) (NonUnitalFreeAlgebra.of 3) ∈
          omegaSet F 1 := by simp
      simpa [σ] using hP.2.2 σ hσ _ (hP.1 _ h0 _ h1)

private theorem doubleCommLieSpan_le_lieTIdealOmega {F : Type*} [Field F] [Fintype F]
    (l : List ℕ) : doubleCommLieSpan F l ≤ lieTIdealOmega F := by
  rw [doubleCommLieSpan_def]; refine Submodule.span_le.mpr ?_
  rintro q ⟨m, hm, hq⟩; clear hm
  induction hq with
  | base hl₁ hl₂ =>
    exact lieBracket_derived_mem_lieTIdealOmega
      (Submodule.subset_span ⟨_, hl₁.two_le_length, rfl⟩)
      (Submodule.subset_span ⟨_, hl₂.two_le_length, rfl⟩)
  | bracket_var z _ ih =>
    exact (lieTIdealOmega_props F).2.1 _ ih _ (of_mem_freeLieSubalgebra F z)
  | @bracket_comm m₁ m₂ q _ hm₂ ih =>
    change q * varCommutator F m₂ - varCommutator F m₂ * q ∈ lieTIdealOmega F
    rw [← lieBracket_def]
    exact (lieTIdealOmega_props F).2.1 _ ih _
      (varCommutator_mem_freeLie (by intro e; simp [e] at hm₂))

/-- Submodule `derivedFreeLieSubmodule F ⊔ span {y_i^q - y_i}`. -/
noncomputable def frobOrDerived (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F ℕ) :=
  derivedFreeLieSubmodule F ⊔
    Submodule.span F (Set.range fun i : ℕ ↦ frobDiff F (NonUnitalFreeAlgebra.of i))

/-- Definitional formula for `frobOrDerived`. -/
theorem frobOrDerived_def (F : Type*) [Field F] [Fintype F] :
    frobOrDerived F = derivedFreeLieSubmodule F ⊔
      Submodule.span F (Set.range fun i : ℕ ↦ frobDiff F (NonUnitalFreeAlgebra.of i)) := rfl

/-- Bracketing an element of `frobOrDerived F` with a variable lies in
`derivedFreeLieSubmodule F`. -/
theorem lieBracket_frobOrDerived_of_mem {F : Type*} [Field F] [Fintype F]
    {u : NonUnitalFreeAlgebra F ℕ} (hu : u ∈ frobOrDerived F) (x : ℕ) :
    lieBracket u (NonUnitalFreeAlgebra.of x) ∈ derivedFreeLieSubmodule F := by
  have hsp : frobOrDerived F = Submodule.span F
      ({p | IsVarCommutator F p} ∪
        Set.range fun i : ℕ ↦ frobDiff F (NonUnitalFreeAlgebra.of i)) := by
    rw [frobOrDerived_def, Submodule.span_union, derivedFreeLieSubmodule_def]
  rw [hsp] at hu
  induction hu using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [lieBracket_add_left]; exact add_mem ha hb
  | smul r a _ ha => rw [lieBracket_smul_left]; exact Submodule.smul_mem _ r ha
  | mem p hp =>
    rcases hp with hp_c | ⟨i, rfl⟩
    · exact Submodule.subset_span (hp_c.bracket_of x)
    · rw [lieBracket_anticomm]
      exact neg_mem (lieBracket_frobDiff_mem_derived (of_mem_freeLieSubalgebra F x)
        (of_mem_freeLieSubalgebra F i))

private theorem lieBracket_frobOrDerived_frobDiff_mem {F : Type*} [Field F] [Fintype F]
    {u : NonUnitalFreeAlgebra F ℕ} (hu : u ∈ frobOrDerived F) (c : ℕ) :
    lieBracket u (frobDiff F (NonUnitalFreeAlgebra.of c)) ∈ lieTIdealOmega F := by
  have hP := lieTIdealOmega_props F
  have hsp : frobOrDerived F = Submodule.span F
      ({p | IsVarCommutator F p} ∪
        Set.range fun i : ℕ ↦ frobDiff F (NonUnitalFreeAlgebra.of i)) := by
    rw [frobOrDerived, Submodule.span_union, derivedFreeLieSubmodule_def]
  rw [hsp] at hu
  induction hu using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [lieBracket_add_left]; exact add_mem ha hb
  | smul r a _ ha => rw [lieBracket_smul_left]; exact Submodule.smul_mem _ r ha
  | mem p hp =>
    rcases hp with ⟨l, hl, rfl⟩ | ⟨i, rfl⟩
    · induction l using List.reverseRecOn with
      | nil => simp at hl
      | append_singleton ys z _ =>
        have hys : ys ≠ [] := by intro e; simp [e] at hl
        change lieBracket (varCommutator F (ys ++ [z])) _ ∈ _
        rw [varCommutator_append_singleton F hys z, ← lieBracket_def]
        let σ : ℕ → NonUnitalFreeAlgebra F ℕ :=
          fun | 0 => varCommutator F ys | 1 => NonUnitalFreeAlgebra.of z
              | _ => NonUnitalFreeAlgebra.of c
        have hσ : ∀ k, σ k ∈ freeLieSubalgebra F := fun
          | 0 => varCommutator_mem_freeLie hys | 1 => of_mem_freeLieSubalgebra F z
          | _ + 2 => of_mem_freeLieSubalgebra F c
        have h0 : lieBracket (NonUnitalFreeAlgebra.of (R := F) 0) (NonUnitalFreeAlgebra.of 1) ∈
            omegaSet F 0 := by simp
        have h1 : frobDiff F (NonUnitalFreeAlgebra.of 3 : NonUnitalFreeAlgebra F ℕ) ∈
            omegaSet F 1 := by simp
        have heval := (lieTIdealOmega_props F).2.2 σ hσ _ (hP.1 _ h0 _ h1)
        have hsig : NonUnitalFreeAlgebra.eval σ
            (lieBracket (lieBracket (NonUnitalFreeAlgebra.of (R := F) 0)
                (NonUnitalFreeAlgebra.of 1))
              (frobDiff F (NonUnitalFreeAlgebra.of 3))) =
            lieBracket (lieBracket (varCommutator F ys) (NonUnitalFreeAlgebra.of z))
              (frobDiff F (NonUnitalFreeAlgebra.of c)) := by simp [σ]
        rwa [hsig] at heval
    · let σ : ℕ → NonUnitalFreeAlgebra F ℕ :=
        fun | 1 => NonUnitalFreeAlgebra.of i | _ => NonUnitalFreeAlgebra.of c
      have hσ : ∀ k, σ k ∈ freeLieSubalgebra F := fun
        | 0 => of_mem_freeLieSubalgebra F c | 1 => of_mem_freeLieSubalgebra F i
        | _ + 2 => of_mem_freeLieSubalgebra F c
      have h0 : frobDiff F (NonUnitalFreeAlgebra.of 1 : NonUnitalFreeAlgebra F ℕ) ∈
          omegaSet F 0 := by simp
      have h1 : frobDiff F (NonUnitalFreeAlgebra.of 3 : NonUnitalFreeAlgebra F ℕ) ∈
          omegaSet F 1 := by simp
      simpa [σ] using hP.2.2 σ hσ _ (hP.1 _ h0 _ h1)

end FreeLieAndTIdeal

/-! ### 2. Lie $T$-ideal straightening and $q$-reduction of variable commutators -/

section LieQStraightening

private noncomputable def lieBrSeq {F : Type*} [CommRing F] (u : NonUnitalFreeAlgebra F ℕ)
    (ys : List ℕ) : NonUnitalFreeAlgebra F ℕ :=
  ys.foldl (fun acc y ↦ lieBracket acc (NonUnitalFreeAlgebra.of y)) u

private theorem lieBrSeq_sub_mem {F : Type*} [Field F] [Fintype F]
    {u₁ u₂ : NonUnitalFreeAlgebra F ℕ} (h : u₁ - u₂ ∈ lieTIdealOmega F) (ys : List ℕ) :
    lieBrSeq u₁ ys - lieBrSeq u₂ ys ∈ lieTIdealOmega F := by
  induction ys generalizing u₁ u₂ with
  | nil => exact h
  | cons y tl ih =>
    refine ih ?_; rw [← lieBracket_sub_left]
    exact (lieTIdealOmega_props F).2.1 _ h _ (of_mem_freeLieSubalgebra F y)

private theorem lieBrSeq_perm_sub_mem {F : Type*} [Field F] [Fintype F]
    {ys₁ ys₂ : List ℕ} (hp : ys₁.Perm ys₂) {u : NonUnitalFreeAlgebra F ℕ}
    (hu : u ∈ frobOrDerived F) : lieBrSeq u ys₁ - lieBrSeq u ys₂ ∈ lieTIdealOmega F := by
  induction hp generalizing u with
  | nil => simp [lieBrSeq]
  | cons x _ ih => exact ih (Submodule.mem_sup_left (lieBracket_frobOrDerived_of_mem hu x))
  | swap x y l =>
    refine lieBrSeq_sub_mem ?_ l
    have hjac : lieBracket (lieBracket u (NonUnitalFreeAlgebra.of y)) (NonUnitalFreeAlgebra.of x) -
        lieBracket (lieBracket u (NonUnitalFreeAlgebra.of x)) (NonUnitalFreeAlgebra.of y) =
        lieBracket u (lieBracket (NonUnitalFreeAlgebra.of y) (NonUnitalFreeAlgebra.of x)) := by
      simp only [lieBracket_def, mul_sub, sub_mul, mul_assoc]; abel
    rw [hjac]
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
    rw [lieBracket_add_left]
    have hxy_d : lieBracket (NonUnitalFreeAlgebra.of (R := F) y) (NonUnitalFreeAlgebra.of x) ∈
        derivedFreeLieSubmodule F :=
      Submodule.subset_span ⟨[y, x], by simp, (varCommutator_pair F y x).symm⟩
    refine add_mem (lieBracket_derived_mem_lieTIdealOmega hu₁ hxy_d) ?_
    have hsub2 : ∀ {w : NonUnitalFreeAlgebra F ℕ},
        w ∈ Submodule.span F (Set.range fun i : ℕ ↦ frobDiff F (NonUnitalFreeAlgebra.of i)) →
        lieBracket w (lieBracket (NonUnitalFreeAlgebra.of y) (NonUnitalFreeAlgebra.of x)) ∈
          lieTIdealOmega F := by
      intro w hw
      induction hw using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => rw [lieBracket_add_left]; exact add_mem ha hb
      | smul r a _ ha => rw [lieBracket_smul_left]; exact Submodule.smul_mem _ r ha
      | mem p hp =>
        obtain ⟨i, rfl⟩ := hp; rw [lieBracket_anticomm]
        let σ : ℕ → NonUnitalFreeAlgebra F ℕ :=
          fun | 0 => NonUnitalFreeAlgebra.of y | 1 => NonUnitalFreeAlgebra.of x
              | _ => NonUnitalFreeAlgebra.of i
        have hσ : ∀ k, σ k ∈ freeLieSubalgebra F := fun
          | 0 => of_mem_freeLieSubalgebra F y | 1 => of_mem_freeLieSubalgebra F x
          | _ + 2 => of_mem_freeLieSubalgebra F i
        have h0 : lieBracket (NonUnitalFreeAlgebra.of (R := F) 0) (NonUnitalFreeAlgebra.of 1) ∈
            omegaSet F 0 := by simp
        have h1 : frobDiff F (NonUnitalFreeAlgebra.of 3 : NonUnitalFreeAlgebra F ℕ) ∈
            omegaSet F 1 := by simp
        have heval := (lieTIdealOmega_props F).2.2 σ hσ _ ((lieTIdealOmega_props F).1 _ h0 _ h1)
        have hsig : NonUnitalFreeAlgebra.eval σ
            (lieBracket (lieBracket (NonUnitalFreeAlgebra.of (R := F) 0)
                (NonUnitalFreeAlgebra.of 1))
              (frobDiff F (NonUnitalFreeAlgebra.of 3))) =
            lieBracket (lieBracket (NonUnitalFreeAlgebra.of y) (NonUnitalFreeAlgebra.of x))
              (frobDiff F (NonUnitalFreeAlgebra.of i)) := by simp [σ]
        rw [hsig] at heval; exact neg_mem heval
    exact hsub2 hu₂
  | trans _ _ ih₁ ih₂ =>
    have := add_mem (ih₁ hu) (ih₂ hu)
    rwa [sub_add_sub_cancel] at this

private theorem iterCommutator_eq_lieBrSeq {F : Type*} [CommRing F]
    (u : NonUnitalFreeAlgebra F ℕ) (x r : ℕ) :
    iterCommutator u (NonUnitalFreeAlgebra.of x) r = lieBrSeq u (List.replicate r x) := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, lieBrSeq, List.foldl_cons, ← lieBrSeq, ← ih,
      ← iterCommutator_one u, ← iterCommutator_add, add_comm]

private theorem iterCommutatorSeq_eq_lieBrSeq {F : Type*} [CommRing F]
    (u : NonUnitalFreeAlgebra F ℕ) (ps : List (ℕ × ℕ)) :
    iterCommutatorSeq u (ps.map fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) =
      lieBrSeq u (ps.flatMap fun p ↦ List.replicate p.2 p.1) := by
  induction ps generalizing u with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, iterCommutatorSeq_cons, List.flatMap_cons, lieBrSeq,
      List.foldl_append]
    change iterCommutatorSeq (iterCommutator u (NonUnitalFreeAlgebra.of hd.1) hd.2)
        (tl.map fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) =
      lieBrSeq (lieBrSeq u (List.replicate hd.2 hd.1))
        (tl.flatMap fun p ↦ List.replicate p.2 p.1)
    rw [ih, iterCommutator_eq_lieBrSeq]

private def redExp (q e : ℕ) : ℕ :=
  if 1 < q ∧ q ≤ e then redExp q (e - (q - 1)) else e
termination_by e
decreasing_by omega

private theorem redExp_lt {q : ℕ} (hq : 1 < q) : ∀ e : ℕ, redExp q e < q := by
  intro e; induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [redExp]; split_ifs with h
    · exact ih (e - (q - 1)) (by omega)
    · omega

private theorem redExp_pos {q : ℕ} (hq : 1 < q) : ∀ {e : ℕ}, 1 ≤ e → 1 ≤ redExp q e := by
  intro e; induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro he; rw [redExp]; split_ifs with h
    · exact ih (e - (q - 1)) (by omega) (by omega)
    · exact he

private theorem iterCommutator_redExp_sub_mem {F : Type*} [Field F] [Fintype F]
    {u : NonUnitalFreeAlgebra F ℕ} (hu : u ∈ frobOrDerived F) (x : ℕ) :
    ∀ e : ℕ, iterCommutator u (NonUnitalFreeAlgebra.of x) e -
      iterCommutator u (NonUnitalFreeAlgebra.of x) (redExp (Fintype.card F) e) ∈
        lieTIdealOmega F := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  intro e; induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [redExp]; split_ifs with h
    · have hstep : iterCommutator u (NonUnitalFreeAlgebra.of x) e -
          iterCommutator u (NonUnitalFreeAlgebra.of x) (e - (Fintype.card F - 1)) ∈
            lieTIdealOmega F := by
        let u' := iterCommutator u (NonUnitalFreeAlgebra.of x) (e - Fintype.card F)
        have hu' : u' ∈ frobOrDerived F := by
          rcases Nat.eq_zero_or_pos (e - Fintype.card F) with h0 | hpos
          · simpa [u', h0] using hu
          · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
            have hd : u' ∈ derivedFreeLieSubmodule F := by
              simp only [u', hm]; clear hm hpos
              induction m with
              | zero => exact lieBracket_frobOrDerived_of_mem hu x
              | succ m ihm => exact lieBracket_derived_of_mem ihm x
            exact Submodule.mem_sup_left hd
        have he1 : e = (e - Fintype.card F) + Fintype.card F := by omega
        have he2 : e - (Fintype.card F - 1) = (e - Fintype.card F) + 1 := by omega
        rw [show iterCommutator u (NonUnitalFreeAlgebra.of x) e =
            iterCommutator u' (NonUnitalFreeAlgebra.of x) (Fintype.card F) by
            rw [← iterCommutator_add, ← he1],
          show iterCommutator u (NonUnitalFreeAlgebra.of x) (e - (Fintype.card F - 1)) =
            iterCommutator u' (NonUnitalFreeAlgebra.of x) 1 by
            rw [← iterCommutator_add, ← he2],
          iterCommutator_one, iterCommutator_card_nonUnital, ← lieBracket_sub_right, ← frobDiff_def]
        exact lieBracket_frobOrDerived_frobDiff_mem hu' x
      have := add_mem hstep (ih (e - (Fintype.card F - 1)) (by omega))
      rwa [sub_add_sub_cancel] at this
    · simp

private theorem iterCommutatorSeq_redExp_sub_mem {F : Type*} [Field F] [Fintype F]
    {u : NonUnitalFreeAlgebra F ℕ} (hu : u ∈ frobOrDerived F) (ps : List (ℕ × ℕ)) :
    iterCommutatorSeq u (ps.map fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) -
      iterCommutatorSeq u ((ps.map fun p ↦ (p.1, redExp (Fintype.card F) p.2)).map
        fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) ∈ lieTIdealOmega F := by
  induction ps generalizing u with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, iterCommutatorSeq_cons]
    have h1 : iterCommutatorSeq (iterCommutator u (NonUnitalFreeAlgebra.of hd.1) hd.2)
          (tl.map fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) -
        iterCommutatorSeq (iterCommutator u (NonUnitalFreeAlgebra.of hd.1)
          (redExp (Fintype.card F) hd.2))
          (tl.map fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) ∈ lieTIdealOmega F := by
      rw [iterCommutatorSeq_eq_lieBrSeq, iterCommutatorSeq_eq_lieBrSeq]
      exact lieBrSeq_sub_mem (iterCommutator_redExp_sub_mem hu hd.1 hd.2) _
    have hu' : iterCommutator u (NonUnitalFreeAlgebra.of hd.1) (redExp (Fintype.card F) hd.2) ∈
        frobOrDerived F := by
      generalize redExp (Fintype.card F) hd.2 = r
      induction r with
      | zero => exact hu
      | succ r ihr => exact Submodule.mem_sup_left (lieBracket_frobOrDerived_of_mem ihr hd.1)
    have := add_mem h1 (ih hu'); rwa [sub_add_sub_cancel] at this

private theorem count_flatMap_replicate (js : List ℕ) (hnd : js.Nodup) (f : ℕ → ℕ) (a : ℕ) :
    (js.flatMap fun k ↦ List.replicate (f k) k).count a = if a ∈ js then f a else 0 := by
  induction js with
  | nil => simp
  | cons k tl ih =>
    obtain ⟨hk, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hnd', List.mem_cons]
    by_cases hak : a = k
    · subst hak; simp [hk]
    · simp [hak, Ne.symm hak]

private theorem zip_map_eq {α β : Type*} (xs : List α) (f : α → β) :
    xs.zip (xs.map f) = xs.map fun x ↦ (x, f x) := by
  induction xs with | nil => rfl | cons x xs ih => simp [ih]

private theorem zip_map_fst_eq' {α β : Type*} {xs : List α} {ys : List β}
    (h : xs.length = ys.length) : (xs.zip ys).map Prod.fst = xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys with | nil => simp at h | cons y ys => simp [ih (Nat.succ.inj h)]

/-- `ℕ →₀ ℕ` built from a list of `(variable, exponent)` pairs. -/
noncomputable def finsuppOfPairs' : List (ℕ × ℕ) → (ℕ →₀ ℕ)
  | [] => 0
  | p :: ps => Finsupp.single p.1 p.2 + finsuppOfPairs' ps

/-- Definitional formula for `finsuppOfPairs'` on `[]`. -/
@[simp]
theorem finsuppOfPairs'_nil : finsuppOfPairs' [] = 0 := rfl

/-- Definitional formula for `finsuppOfPairs'` on `p :: ps`. -/
@[simp]
theorem finsuppOfPairs'_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    finsuppOfPairs' (p :: ps) = Finsupp.single p.1 p.2 + finsuppOfPairs' ps := rfl

/-- Value of `finsuppOfPairs'` at a key not appearing in the list. -/
theorem finsuppOfPairs'_apply_of_notMem {i : ℕ} :
    ∀ {ps : List (ℕ × ℕ)}, i ∉ ps.map Prod.fst → finsuppOfPairs' ps i = 0
  | [], _ => rfl
  | p :: ps, hi => by
    have hne : i ≠ p.1 := fun h ↦ hi (h ▸ List.mem_cons_self)
    have htl : i ∉ ps.map Prod.fst := fun h ↦ hi (List.mem_cons_of_mem _ h)
    simp [Finsupp.single_eq_of_ne hne, finsuppOfPairs'_apply_of_notMem htl]

/-- Value of `finsuppOfPairs'` at a key appearing in a nodup-key list. -/
theorem finsuppOfPairs'_apply_of_mem :
    ∀ {ps : List (ℕ × ℕ)}, (ps.map Prod.fst).Nodup → ∀ p ∈ ps, finsuppOfPairs' ps p.1 = p.2
  | [], _, _, hp => by cases hp
  | q :: ps, hnd, p, hp => by
    obtain ⟨hq_not, hnd_tl⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [finsuppOfPairs'_apply_of_notMem hq_not]
    · have hne : p.1 ≠ q.1 := fun h ↦ hq_not (h ▸ List.mem_map_of_mem hmem)
      simp [Finsupp.single_eq_of_ne hne,
        finsuppOfPairs'_apply_of_mem hnd_tl p hmem]

/-- Every variable commutator `IsVarCommutator F p` belongs to the sum of the `F`-span of
proper ordered $q$-commutators and `lieTIdealOmega F`. -/
theorem isVarCommutator_mem_properQComm_sup_lieTIdealOmega
    {F : Type*} [Field F] [Fintype F] {p : NonUnitalFreeAlgebra F ℕ} (hp : IsVarCommutator F p) :
    p ∈ Submodule.span F {q | IsProperOrderedQCommutator F q} ⊔ lieTIdealOmega F := by
  let P_sp := Submodule.span F {q | IsProperOrderedQCommutator F q}
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hmem_of_sub : ∀ {x y : NonUnitalFreeAlgebra F ℕ}, x - y ∈ lieTIdealOmega F →
      y ∈ P_sp ⊔ lieTIdealOmega F → x ∈ P_sp ⊔ lieTIdealOmega F := fun {x y} h hy ↦ by
    have hxy : (x - y) + y = x := sub_add_cancel x y
    exact hxy ▸ add_mem (Submodule.mem_sup_right h) hy
  have hord_case : ∀ {l : List ℕ}, IsOrderedVarList l →
      varCommutator F l ∈ P_sp ⊔ lieTIdealOmega F := by
    intro l hord; rcases l with _ | ⟨j₁, _ | ⟨j₂, rest⟩⟩
    · have := hord.two_le_length; simp at this
    · have := hord.two_le_length; simp at this
    · obtain ⟨hj₂_lt, hrest_pw⟩ := (isOrderedVarList_cons_cons_iff j₁ j₂ rest).mp hord
      have hrest_ge : ∀ x ∈ rest, j₂ ≤ x := (List.pairwise_cons.mp hrest_pw).1
      have hvar_eq : varCommutator F (j₁ :: j₂ :: rest) =
          lieBrSeq (lieBracket (NonUnitalFreeAlgebra.of j₁) (NonUnitalFreeAlgebra.of j₂)) rest := by
        clear hord hj₂_lt hrest_pw hrest_ge
        induction rest using List.reverseRecOn with
        | nil => exact varCommutator_pair F j₁ j₂
        | append_singleton ys z ih =>
          have hcons : j₁ :: j₂ :: (ys ++ [z]) = (j₁ :: j₂ :: ys) ++ [z] := rfl
          rw [hcons, varCommutator_append_singleton F (List.cons_ne_nil _ _) z, ih]
          change lieBracket (lieBrSeq _ ys) (NonUnitalFreeAlgebra.of z) = _
          simp [lieBrSeq, List.foldl_append]
      let js := ((rest.toFinset.erase j₁).erase j₂).sort (· ≤ ·)
      have hjs_nd : js.Nodup := Finset.sort_nodup _ _
      have hj₁_not_js : j₁ ∉ js := by simp [js, Finset.mem_erase]
      have hj₂_not_js : j₂ ∉ js := by simp [js]
      have hnd_all : (j₁ :: j₂ :: js).Nodup :=
        List.nodup_cons.mpr ⟨by simp [hj₂_lt.ne', hj₁_not_js],
          List.nodup_cons.mpr ⟨hj₂_not_js, hjs_nd⟩⟩
      have hsort_all : (j₂ :: js).SortedLT := by
        refine (List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, (Finset.sortedLT_sort _).pairwise⟩).sortedLT
        have hx_m : x ∈ (rest.toFinset.erase j₁).erase j₂ := (Finset.mem_sort _).mp hx
        have hne2 : x ≠ j₂ := (Finset.mem_erase.mp hx_m).1
        have hxr : x ∈ rest :=
          List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_m).2).2
        exact lt_of_le_of_ne (hrest_ge x hxr) hne2.symm
      let ps₀ : List (ℕ × ℕ) := (j₂, rest.count j₂) :: (j₁, rest.count j₁) ::
        js.zip (js.map rest.count)
      have hperm₀ : rest.Perm (ps₀.flatMap fun p ↦ List.replicate p.2 p.1) := by
        rw [List.perm_iff_count]; intro a
        simp only [ps₀, List.flatMap_cons, List.count_append, List.count_replicate,
          zip_map_eq, List.flatMap_map, count_flatMap_replicate js hjs_nd]
        by_cases ha2 : a = j₂
        · subst ha2; simp [hj₂_not_js, hj₂_lt.ne']
        · by_cases ha1 : a = j₁
          · subst ha1; simp [hj₁_not_js, hj₂_lt.ne]
          · by_cases har : a ∈ rest
            · have hajs : a ∈ js := by simp [js, ha1, ha2, List.mem_toFinset.mpr har]
              simp [Ne.symm ha1, Ne.symm ha2, hajs]
            · have hajs : a ∉ js := by simp [js, List.mem_toFinset.not.mpr har]
              simp [Ne.symm ha1, Ne.symm ha2, hajs, List.count_eq_zero_of_not_mem har]
      have hu0 : lieBracket (NonUnitalFreeAlgebra.of (R := F) j₁) (NonUnitalFreeAlgebra.of j₂) ∈
          frobOrDerived F :=
        Submodule.mem_sup_left (Submodule.subset_span ⟨[j₁, j₂], by simp,
          (varCommutator_pair F j₁ j₂).symm⟩)
      rw [hvar_eq]
      refine hmem_of_sub (lieBrSeq_perm_sub_mem hperm₀ hu0) ?_
      rw [← iterCommutatorSeq_eq_lieBrSeq]
      refine hmem_of_sub (iterCommutatorSeq_redExp_sub_mem hu0 ps₀) ?_
      let s₂' := 1 + redExp (Fintype.card F) (rest.count j₂)
      let s₁' := 1 + redExp (Fintype.card F) (rest.count j₁)
      let ss' := js.map fun k ↦ redExp (Fintype.card F) (rest.count k)
      have hs₂'_le : s₂' ≤ Fintype.card F := by
        have := redExp_lt hq (rest.count j₂); dsimp only [s₂']; omega
      have hs₁'_le : s₁' ≤ Fintype.card F := by
        have := redExp_lt hq (rest.count j₁); dsimp only [s₁']; omega
      have hss'_bnd : ∀ s ∈ ss', 1 ≤ s ∧ s < Fintype.card F := by
        intro s hs; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
        have hkr : k ∈ rest := List.mem_toFinset.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_sort _).mp hk)).2).2
        exact ⟨redExp_pos hq (List.count_pos_iff.mpr hkr), redExp_lt hq _⟩
      have hlen_ss' : js.length = ss'.length := by simp [ss']
      have hrew_qI : iterCommutatorSeq
          (lieBracket (NonUnitalFreeAlgebra.of j₁) (NonUnitalFreeAlgebra.of j₂))
          ((ps₀.map fun p ↦ (p.1, redExp (Fintype.card F) p.2)).map
            fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) =
          qCommTypeI F j₁ j₂ js s₁' s₂' ss' := by
        have hzip_ss' : (js.zip (js.map rest.count)).map
            (fun p ↦ (p.1, redExp (Fintype.card F) p.2)) = js.zip ss' := by
          simp [ss', zip_map_eq, List.map_map]
        simp only [ps₀, List.map_cons, hzip_ss', iterCommutatorSeq_cons, qCommTypeI_def,
          s₁', s₂', Nat.add_sub_cancel_left]
        rw [iterCommutator_add, iterCommutator_one]
      rw [hrew_qI]
      have hstep_s₂ : ∀ s₂₀ : ℕ, 1 ≤ s₂₀ → s₂₀ < Fintype.card F →
          qCommTypeI F j₁ j₂ js s₁' s₂₀ ss' ∈ P_sp ⊔ lieTIdealOmega F := by
        intro s₂₀ hs₂₀_pos hs₂₀_lt
        rcases lt_or_eq_of_le hs₁'_le with hs₁'_lt | hs₁'_eq
        · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl
            ⟨j₁, j₂, js, s₁', s₂₀, ss', hlen_ss', hnd_all, hj₂_lt, hsort_all,
              by omega, hs₁'_lt, hs₂₀_pos, hs₂₀_lt, hss'_bnd, rfl⟩))
        · let tail := (js.zip ss').map fun p ↦ (NonUnitalFreeAlgebra.of (R := F) p.1, p.2)
          have hswap : qCommTypeI F j₁ j₂ js (Fintype.card F) s₂₀ ss' -
              iterCommutatorSeq (iterCommutator
                (lieBracket (NonUnitalFreeAlgebra.of j₁) (NonUnitalFreeAlgebra.of j₂))
                (NonUnitalFreeAlgebra.of j₁) (Fintype.card F - 1))
                ((NonUnitalFreeAlgebra.of j₂, s₂₀ - 1) :: tail) ∈ lieTIdealOmega F := by
            have hlhs : qCommTypeI F j₁ j₂ js (Fintype.card F) s₂₀ ss' =
                lieBrSeq (lieBracket (NonUnitalFreeAlgebra.of j₁) (NonUnitalFreeAlgebra.of j₂))
                  ((List.replicate (s₂₀ - 1) j₂ ++ List.replicate (Fintype.card F - 1) j₁) ++
                    (js.zip ss').flatMap fun p ↦ List.replicate p.2 p.1) := by
              have hs₂₀_eq : s₂₀ = 1 + (s₂₀ - 1) := (Nat.add_sub_of_le hs₂₀_pos).symm
              rw [qCommTypeI_def, iterCommutatorSeq_cons, iterCommutatorSeq_cons]
              have hs2_br : iterCommutator (NonUnitalFreeAlgebra.of (R := F) j₁)
                  (NonUnitalFreeAlgebra.of j₂) s₂₀ =
                  iterCommutator (lieBracket (NonUnitalFreeAlgebra.of j₁)
                    (NonUnitalFreeAlgebra.of j₂)) (NonUnitalFreeAlgebra.of j₂) (s₂₀ - 1) := by
                conv_lhs => rw [hs₂₀_eq, iterCommutator_add, iterCommutator_one]
              rw [hs2_br, iterCommutatorSeq_eq_lieBrSeq, iterCommutator_eq_lieBrSeq,
                iterCommutator_eq_lieBrSeq]
              simp only [lieBrSeq, List.foldl_append]
            have hrhs : iterCommutatorSeq (iterCommutator
                  (lieBracket (NonUnitalFreeAlgebra.of j₁) (NonUnitalFreeAlgebra.of j₂))
                  (NonUnitalFreeAlgebra.of j₁) (Fintype.card F - 1))
                  ((NonUnitalFreeAlgebra.of j₂, s₂₀ - 1) :: tail) =
                lieBrSeq (lieBracket (NonUnitalFreeAlgebra.of j₁) (NonUnitalFreeAlgebra.of j₂))
                  ((List.replicate (Fintype.card F - 1) j₁ ++ List.replicate (s₂₀ - 1) j₂) ++
                    (js.zip ss').flatMap fun p ↦ List.replicate p.2 p.1) := by
              rw [show (NonUnitalFreeAlgebra.of (R := F) j₂, s₂₀ - 1) :: tail =
                ((j₂, s₂₀ - 1) :: js.zip ss').map
                  fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2) from rfl,
                iterCommutatorSeq_eq_lieBrSeq, iterCommutator_eq_lieBrSeq]
              simp [lieBrSeq, List.foldl_append]
            rw [hlhs, hrhs]
            exact lieBrSeq_perm_sub_mem (List.perm_append_comm.append_right _) hu0
          rw [hs₁'_eq]; refine hmem_of_sub hswap ?_
          have hid : iterCommutator
              (lieBracket (NonUnitalFreeAlgebra.of (R := F) j₁) (NonUnitalFreeAlgebra.of j₂))
              (NonUnitalFreeAlgebra.of j₁) (Fintype.card F - 1) =
              lieBracket (NonUnitalFreeAlgebra.of j₁) (NonUnitalFreeAlgebra.of j₂) +
                lieBracket (frobDiff F (NonUnitalFreeAlgebra.of j₁))
                  (NonUnitalFreeAlgebra.of j₂) := by
            have hneg : ∀ (u v : NonUnitalFreeAlgebra F ℕ) (n : ℕ),
                iterCommutator (-u) v n = -iterCommutator u v n := fun u v n ↦ by
              induction n with
              | zero => rfl
              | succ n ihn =>
                rw [iterCommutator_succ, ihn, lieBracket_neg_left, iterCommutator_succ]
            rw [lieBracket_anticomm (NonUnitalFreeAlgebra.of j₁), hneg, ← iterCommutator_one
              (NonUnitalFreeAlgebra.of j₂), ← iterCommutator_add,
              Nat.add_sub_of_le hq.le, iterCommutator_card_nonUnital,
              show nuPow (NonUnitalFreeAlgebra.of (R := F) j₁) (Fintype.card F) =
                frobDiff F (NonUnitalFreeAlgebra.of j₁) + NonUnitalFreeAlgebra.of j₁ by
                rw [frobDiff_def, sub_add_cancel],
              lieBracket_add_right, lieBracket_anticomm (NonUnitalFreeAlgebra.of j₂)
                (frobDiff F (NonUnitalFreeAlgebra.of j₁)),
              lieBracket_anticomm (NonUnitalFreeAlgebra.of j₂) (NonUnitalFreeAlgebra.of j₁)]
            simp [lieBracket_def, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          have hadd_seq : ∀ (a b : NonUnitalFreeAlgebra F ℕ)
              (xs : List (NonUnitalFreeAlgebra F ℕ × ℕ)),
              iterCommutatorSeq (a + b) xs = iterCommutatorSeq a xs + iterCommutatorSeq b xs := by
            intro a b xs; induction xs generalizing a b with
            | nil => rfl
            | cons x xs ihx =>
              have hadd_it : ∀ (c d v : NonUnitalFreeAlgebra F ℕ) (n : ℕ),
                  iterCommutator (c + d) v n = iterCommutator c v n + iterCommutator d v n := by
                intro c d v n; induction n with
                | zero => rfl
                | succ n ihn => simp [iterCommutator_succ, ihn, lieBracket_add_left]
              simp [iterCommutatorSeq_cons, hadd_it, ihx]
          rw [hid, hadd_seq]
          have ht1 : iterCommutatorSeq
              (lieBracket (NonUnitalFreeAlgebra.of j₁) (NonUnitalFreeAlgebra.of j₂))
              ((NonUnitalFreeAlgebra.of j₂, s₂₀ - 1) :: tail) =
              qCommTypeI F j₁ j₂ js 1 s₂₀ ss' := by
            have hs₂₀_eq : s₂₀ = 1 + (s₂₀ - 1) := (Nat.add_sub_of_le hs₂₀_pos).symm
            simp only [qCommTypeI_def, Nat.sub_self, iterCommutatorSeq_cons, iterCommutator_zero]
            conv_rhs => rw [hs₂₀_eq, iterCommutator_add, iterCommutator_one]
          have ht2 : iterCommutatorSeq
              (lieBracket (frobDiff F (NonUnitalFreeAlgebra.of j₁)) (NonUnitalFreeAlgebra.of j₂))
              ((NonUnitalFreeAlgebra.of j₂, s₂₀ - 1) :: tail) =
              qCommTypeII F j₁ ((j₂, s₂₀) :: js.zip ss') := by
            have hs₂₀_eq : s₂₀ = 1 + (s₂₀ - 1) := (Nat.add_sub_of_le hs₂₀_pos).symm
            simp only [qCommTypeII_def, List.map_cons, iterCommutatorSeq_cons]
            conv_rhs => rw [hs₂₀_eq, iterCommutator_add, iterCommutator_one]
          rw [ht1, ht2]
          have hp1 : IsProperOrderedQCommutator F (qCommTypeI F j₁ j₂ js 1 s₂₀ ss') :=
            Or.inl ⟨j₁, j₂, js, 1, s₂₀, ss', hlen_ss', hnd_all, hj₂_lt, hsort_all,
              le_rfl, hq, hs₂₀_pos, hs₂₀_lt, hss'_bnd, rfl⟩
          have hp2 : IsProperOrderedQCommutator F (qCommTypeII F j₁ ((j₂, s₂₀) :: js.zip ss')) := by
            have hfst_lt : ((j₂, s₂₀) :: js.zip ss').map Prod.fst = j₂ :: js := by
              rw [List.map_cons, zip_map_fst_eq' hlen_ss']
            refine Or.inr ⟨j₁, (j₂, s₂₀) :: js.zip ss', hfst_lt ▸ hnd_all, hfst_lt ▸ hsort_all,
              ?_, by simp; omega, rfl⟩
            intro t ht; simp only [List.map_cons, List.mem_cons] at ht
            rcases ht with rfl | ht'
            · exact hs₂₀_lt
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht'
              exact (hss'_bnd x.2 (List.of_mem_zip hx).2).2
          exact add_mem (Submodule.mem_sup_left (Submodule.subset_span hp1))
            (Submodule.mem_sup_left (Submodule.subset_span hp2))
      rcases lt_or_eq_of_le hs₂'_le with hs₂'_lt | hs₂'_eq
      · exact hstep_s₂ s₂' (by omega) hs₂'_lt
      · rw [hs₂'_eq]
        have hsplit2 : iterCommutator (NonUnitalFreeAlgebra.of (R := F) j₁)
            (NonUnitalFreeAlgebra.of j₂) (Fintype.card F) =
            lieBracket (NonUnitalFreeAlgebra.of j₁) (NonUnitalFreeAlgebra.of j₂) -
              lieBracket (frobDiff F (NonUnitalFreeAlgebra.of j₂))
                (NonUnitalFreeAlgebra.of j₁) := by
          rw [iterCommutator_card_nonUnital,
            show nuPow (NonUnitalFreeAlgebra.of (R := F) j₂) (Fintype.card F) =
              frobDiff F (NonUnitalFreeAlgebra.of j₂) + NonUnitalFreeAlgebra.of j₂ by
              rw [frobDiff_def, sub_add_cancel],
            lieBracket_add_right, lieBracket_anticomm (NonUnitalFreeAlgebra.of j₁)
              (frobDiff F (NonUnitalFreeAlgebra.of j₂))]
          abel
        have hsub_seq : ∀ (x y : NonUnitalFreeAlgebra F ℕ)
            (xs : List (NonUnitalFreeAlgebra F ℕ × ℕ)),
            iterCommutatorSeq (x - y) xs = iterCommutatorSeq x xs - iterCommutatorSeq y xs := by
          intro x y xs; induction xs generalizing x y with
          | nil => rfl
          | cons w xs ihx =>
            have hsub_it : ∀ (c d v : NonUnitalFreeAlgebra F ℕ) (n : ℕ),
                iterCommutator (c - d) v n = iterCommutator c v n - iterCommutator d v n := by
              intro c d v n; induction n with
              | zero => rfl
              | succ n ihn => simp [iterCommutator_succ, ihn, lieBracket_sub_left]
            simp [iterCommutatorSeq_cons, hsub_it, ihx]
        have hqI_eq : qCommTypeI F j₁ j₂ js s₁' (Fintype.card F) ss' =
            qCommTypeI F j₁ j₂ js s₁' 1 ss' -
              iterCommutatorSeq (frobDiff F (NonUnitalFreeAlgebra.of j₂))
                (((j₁, s₁') :: js.zip ss').map fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) := by
          simp only [qCommTypeI_def, iterCommutatorSeq_cons, hsplit2, hsub_seq, iterCommutator_one,
            List.map_cons]
          congr 2; have hs₁'_p : s₁' = 1 + (s₁' - 1) := (Nat.add_sub_of_le (by omega)).symm
          conv_rhs => rw [hs₁'_p, iterCommutator_add, iterCommutator_one]
        rw [hqI_eq]; refine sub_mem (hstep_s₂ 1 le_rfl hq) ?_
        let ks := (insert j₁ js.toFinset).sort (· ≤ ·)
        let expf : ℕ → ℕ := fun k ↦ if k = j₁ then s₁' else finsuppOfPairs' (js.zip ss') k
        have hks_nd : ks.Nodup := Finset.sort_nodup _ _
        have hfst_zip : (js.zip ss').map Prod.fst = js := zip_map_fst_eq' hlen_ss'
        have hnd_zip : ((js.zip ss').map Prod.fst).Nodup := by rw [hfst_zip]; exact hjs_nd
        have hperm_ks : (((j₁, s₁') :: js.zip ss').flatMap fun p ↦ List.replicate p.2 p.1).Perm
            ((ks.zip (ks.map expf)).flatMap fun p ↦ List.replicate p.2 p.1) := by
          rw [List.perm_iff_count]; intro b
          simp only [List.flatMap_cons, List.count_append, List.count_replicate, zip_map_eq,
            List.flatMap_map, count_flatMap_replicate ks hks_nd]
          by_cases hb1 : b = j₁
          · subst hb1
            have hcnt0 : ((js.zip ss').flatMap fun p ↦ List.replicate p.2 p.1).count b = 0 :=
              List.count_eq_zero_of_not_mem fun hm ↦ by
                obtain ⟨q, hq_m, hqb⟩ := List.mem_flatMap.mp hm
                have hq1 : q.1 = b := (List.mem_replicate.mp hqb).2.symm
                exact hj₁_not_js (hfst_zip ▸ hq1 ▸ List.mem_map_of_mem hq_m)
            simp [ks, expf, hcnt0]
          · by_cases hbjs : b ∈ js
            · have hb_fst : b ∈ (js.zip ss').map Prod.fst := by rwa [hfst_zip]
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb_fst
              have hcnt_x : ((js.zip ss').flatMap fun p ↦ List.replicate p.2 p.1).count x.1 =
                  finsuppOfPairs' (js.zip ss') x.1 := by
                have hf_eq : js.zip ss' = js.map fun k ↦ (k, finsuppOfPairs' (js.zip ss') k) := by
                  apply List.ext_getElem (by simp [hlen_ss']); intro m hm₁ hm₂
                  have hm_len : m < js.length := by simpa using hm₂
                  have hpair : (js[m]'hm_len, ss'[m]'(hlen_ss' ▸ hm_len)) ∈ js.zip ss' :=
                    List.mem_iff_getElem.mpr ⟨m, hm₁, by simp⟩
                  simp [finsuppOfPairs'_apply_of_mem hnd_zip _ hpair]
                conv_lhs => rw [hf_eq, List.flatMap_map, count_flatMap_replicate js hjs_nd]
                simp [hbjs]
              simp [ks, expf, hb1, Ne.symm hb1, List.mem_toFinset.mpr hbjs, hcnt_x]
            · have hcnt0 : ((js.zip ss').flatMap fun p ↦ List.replicate p.2 p.1).count b = 0 :=
                List.count_eq_zero_of_not_mem fun hm ↦ by
                  obtain ⟨q, hq_m, hqb⟩ := List.mem_flatMap.mp hm
                  have hq1 : q.1 = b := (List.mem_replicate.mp hqb).2.symm
                  exact hbjs (hfst_zip ▸ hq1 ▸ List.mem_map_of_mem hq_m)
              simp [ks, expf, hb1, Ne.symm hb1, List.mem_toFinset.not.mpr hbjs, hcnt0]
        have hfrob_mem : frobDiff F (NonUnitalFreeAlgebra.of j₂) ∈ frobOrDerived F :=
          Submodule.mem_sup_right (Submodule.subset_span ⟨j₂, rfl⟩)
        rw [iterCommutatorSeq_eq_lieBrSeq]
        refine hmem_of_sub (lieBrSeq_perm_sub_mem hperm_ks hfrob_mem) ?_
        rw [← iterCommutatorSeq_eq_lieBrSeq]
        refine hmem_of_sub (iterCommutatorSeq_redExp_sub_mem hfrob_mem _) ?_
        let lt_II := ks.map fun k ↦ (k, redExp (Fintype.card F) (expf k))
        have heq_II : iterCommutatorSeq (frobDiff F (NonUnitalFreeAlgebra.of j₂))
            (((ks.zip (ks.map expf)).map fun p ↦ (p.1, redExp (Fintype.card F) p.2)).map
              fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) = qCommTypeII F j₂ lt_II := by
          simp only [zip_map_eq, List.map_map, Function.comp_def, qCommTypeII_def, lt_II]
        rw [heq_II]
        have hfst_II : lt_II.map Prod.fst = ks := by simp [lt_II, Function.comp_def]
        have hj₂_not_ks : j₂ ∉ ks := by simp [ks, hj₂_lt.ne, List.mem_toFinset.not.mpr hj₂_not_js]
        have hj₁_ks : (j₁, redExp (Fintype.card F) (expf j₁)) ∈ lt_II :=
          List.mem_map_of_mem (by simp [ks])
        have hpos_j₁ : 1 ≤ redExp (Fintype.card F) (expf j₁) :=
          redExp_pos hq (by simp [expf]; omega)
        refine Submodule.mem_sup_left (Submodule.subset_span (Or.inr
          ⟨j₂, lt_II, hfst_II ▸ List.nodup_cons.mpr ⟨hj₂_not_ks, hks_nd⟩,
            hfst_II ▸ Finset.sortedLT_sort _, ?_, ?_, rfl⟩))
        · intro t ht; obtain ⟨k, _, rfl⟩ := List.mem_map.mp (by simpa [lt_II] using ht)
          exact redExp_lt hq _
        · exact le_trans hpos_j₁ (List.le_sum_of_mem (List.mem_map_of_mem hj₁_ks))
  obtain ⟨l, hl, rfl⟩ := hp
  have hstr := varCommutator_mem_ordered_sup_doubleComm F hl
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hstr
  rw [← huv]
  refine add_mem ?_ (Submodule.mem_sup_right (doubleCommLieSpan_le_lieTIdealOmega l hv))
  clear huv hv v
  rw [orderedCommSpan_def] at hu
  induction hu using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => exact Submodule.smul_mem _ r ha
  | mem q hq => obtain ⟨l', _, ho, rfl⟩ := hq; exact hord_case ho

/-- `derivedFreeLieSubmodule F` is contained in the sum of the `F`-span of proper ordered
$q$-commutators and `lieTIdealOmega F`. -/
theorem derivedFreeLieSubmodule_le_properQComm_sup_lieTIdealOmega
    (F : Type*) [Field F] [Fintype F] :
    derivedFreeLieSubmodule F ≤
      Submodule.span F {q | IsProperOrderedQCommutator F q} ⊔ lieTIdealOmega F :=
  Submodule.span_le.mpr fun _ hp ↦
    isVarCommutator_mem_properQComm_sup_lieTIdealOmega hp

end LieQStraightening

end Papers.arxiv_2105_03359

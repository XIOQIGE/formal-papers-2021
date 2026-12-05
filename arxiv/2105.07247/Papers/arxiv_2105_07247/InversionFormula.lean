module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Dokchitser and Vladimir Dokchitser,
   "Character formula for conjugacy classes in a coset", arXiv:2105.07247v2,
   https://arxiv.org/abs/2105.07247 (also published in Arithmetic of L-Functions, Proceedings
   of an International Conference held at ICMAT, Madrid, May 2023, EMS Congress Reports, 2024,
   doi:10.4171/ECR/20). Original paper copyright (c) 2021-2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Papers.arxiv_2105_07247.StructuralLemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.RepresentationTheory.Quotient

/-!
# Inversion formula for coset characters

This module formalizes Corollary 9 (Inversion formula) of Tim Dokchitser and Vladimir Dokchitser,
*Character formula for conjugacy classes in a coset* (`arXiv:2105.07247v2`), including the
Vandermonde/Newton power-sum reconstruction and independence of root choices.

## Main declarations

* `Papers.arxiv_2105_07247.stabCard`: the stabilizer size `m_ρ = #Stab(ρ) = ⟨Res_N ρ, Res_N ρ⟩`.
* `Papers.arxiv_2105_07247.exists_decomposition_coset_ker`: Corollary 9 (i), decomposing any
  character `Θ` as `∑_[ρ] Ψ_ρ ⊗ ρ` with `N ≤ ker Ψ_ρ`.
* `Papers.arxiv_2105_07247.smul_irrep_eq_iff_pow_stabCard_eq_one`,
  `Papers.arxiv_2105_07247.mul_irrep_eq_of_sum_eq`,
  `Papers.arxiv_2105_07247.eigenvalues_rel_of_mul_irrep_eq`: Corollary 9 (ii), uniqueness of
  `Ψ_ρ ⊗ ρ`, the cyclic stabilizer criterion `(ψ₁ * ψ₂⁻¹)^{m_ρ} = 1`, and well-definedness of
  the eigenvalues of `Ψ_ρ(q)` up to `m_ρ`-th roots of unity.
* `Papers.arxiv_2105_07247.inversion_formula_eval_pow`,
  `Papers.arxiv_2105_07247.inversion_formula_eval_pow_subgroup`: Corollary 9 (iii), explicit
  inversion formula for `Ψ_ρ(q^{d m_ρ})`.
* `Papers.arxiv_2105_07247.multiset_units_eq_of_sum_pow_eq`,
  `Papers.arxiv_2105_07247.mul_irrep_eq_of_eval_pow_le`,
  `Papers.arxiv_2105_07247.mul_irrep_eq_of_eval_pow_eq`,
  `Papers.arxiv_2105_07247.existsUnique_eigenvalue_pow_multiset`,
  `Papers.arxiv_2105_07247.exists_roots_sum_eq_character_apply`,
  `Papers.arxiv_2105_07247.mul_irrep_eq_of_charpoly_roots_pow_eq`,
  `Papers.arxiv_2105_07247.mul_irrep_independent_of_roots_choice`: Corollary 9 (iv),
  Newton/Vandermonde power-sum determination of `λ₁, …, λₙ ∈ ℂˣ`, the formula
  `Ψ_ρ(q) = ∑ μ_k` for `μ_k^{m_ρ} = λ_k`, uniqueness of `Ψ_ρ ⊗ ρ` from (iii), and independence
  from the choice of `m_ρ`-th roots.

## Source correspondence

* Corollary 9 (Inversion formula, parts (i)–(iv), `clifford.tex`, lines 394–427) in `clifford.tex`
  (`arXiv:2105.07247v2`).
-/

public section

namespace Papers.arxiv_2105_07247

open scoped Pointwise Matrix

/-! ### Stabilizer multiplicity `m_ρ` -/

section StabCard

variable {G : Type*} [Group G]

/-- The stabilizer multiplicity `m_ρ = #Stab_{Q^}(ρ)` (which equals `⟨Res_N ρ, Res_N ρ⟩` when
`G ⧸ N` is finite abelian). -/
noncomputable def stabCard (N : Subgroup G) [N.Normal]
    (ρ : TauCeti.irreducibleCharacters ℂ G) : ℕ :=
  Nat.card (MulAction.stabilizer (QuotientDual N) ρ)

theorem stabCard_def (N : Subgroup G) [N.Normal] (ρ : TauCeti.irreducibleCharacters ℂ G) :
    stabCard N ρ = Nat.card (MulAction.stabilizer (QuotientDual N) ρ) :=
  (rfl)

/-- The stabilizer multiplicity `m_ρ` of any irreducible character of a finite group is
strictly positive. -/
theorem stabCard_pos [Finite G] (N : Subgroup G) [N.Normal]
    (ρ : TauCeti.irreducibleCharacters ℂ G) : 0 < stabCard N ρ := by
  have : Finite (QuotientDual N) := inferInstance
  rw [stabCard_def]
  exact Nat.card_pos

/-- Characters in the same `QuotientDual N`-orbit have the same stabilizer multiplicity `m_ρ`. -/
theorem stabCard_eq_of_mk_eq {N : Subgroup G} [N.Normal]
    {ρ₁ ρ₂ : TauCeti.irreducibleCharacters ℂ G}
    (h : (Quotient.mk'' ρ₁ : IrrepOrbit G N) = Quotient.mk'' ρ₂) :
    stabCard N ρ₁ = stabCard N ρ₂ := by
  obtain ⟨ψ, hψ⟩ := Quotient.exact' h
  have hstab :
      MulAction.stabilizer (QuotientDual N) ρ₁ = MulAction.stabilizer (QuotientDual N) ρ₂ := by
    ext χ
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← hψ, ← mul_smul,
      mul_comm χ ψ, mul_smul]
    exact smul_left_cancel_iff ψ
  rw [stabCard_def, stabCard_def, hstab]

/-- Orbit-stabilizer product formula `#[ρ] * m_ρ = (G : N)` when `G ⧸ N` is abelian. -/
theorem orbitCard_mul_stabCard [Finite G] {N : Subgroup G} [N.Normal]
    [IsMulCommutative (G ⧸ N)] (ρ : TauCeti.irreducibleCharacters ℂ G) :
    orbitCard (Quotient.mk'' ρ : IrrepOrbit G N) * stabCard N ρ = N.index := by
  rw [stabCard_def, orbitCard_mul_card_stabilizer, card_quotientDual_eq_index]

/-- Equality `m_ρ = ⟨Res_N ρ, Res_N ρ⟩` relating stabilizer multiplicity to the Hermitian
self-pairing of the restricted character. -/
theorem stabCard_cast_eq_hermitianPairing_res [Finite G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative (G ⧸ N)] [Fintype N] (ρ : TauCeti.irreducibleCharacters ℂ G) :
    (stabCard N ρ : ℂ) =
      hermitianPairing
        (TauCeti.ClassFunction.comap N.subtype (irrepClassFunction ρ))
        (TauCeti.ClassFunction.comap N.subtype (irrepClassFunction ρ)) :=
  card_stabilizer_eq_hermitianPairing_res N ρ

end StabCard

/-! ### Private helpers for diagonal quotient representations and spectral decompositions -/

section Helpers

private theorem mem_zpowers_of_zpowers_eq_top {Q : Type*} [Group Q] {qbar : Q}
    (hq : Subgroup.zpowers qbar = ⊤) (x : Q) : x ∈ Subgroup.zpowers qbar :=
  hq ▸ Subgroup.mem_top x

private theorem orderOf_dvd_of_zpowers_eq_top {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤)
    {μ : ℂˣ} (hμ : μ ^ N.index = 1) :
    orderOf μ ∣ orderOf (QuotientGroup.mk q : G ⧸ N) := by
  have hord : orderOf (QuotientGroup.mk q : G ⧸ N) = N.index := by
    rw [← Nat.card_zpowers, hq, Subgroup.index_eq_card]
    exact Nat.card_congr (Equiv.Set.univ (G ⧸ N))
  exact orderOf_dvd_iff_pow_eq_one.mpr (hord ▸ hμ)

private noncomputable def cyclicQuotientChar {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤) (μ : ℂˣ)
    (hμ : μ ^ N.index = 1) : QuotientDual N :=
  monoidHomOfForallMemZpowers (mem_zpowers_of_zpowers_eq_top hq)
    (orderOf_dvd_of_zpowers_eq_top N hq hμ)

private theorem cyclicQuotientChar_apply_mk {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤) (μ : ℂˣ)
    (hμ : μ ^ N.index = 1) :
    cyclicQuotientChar N hq μ hμ (QuotientGroup.mk q) = μ :=
  monoidHomOfForallMemZpowers_apply_gen (mem_zpowers_of_zpowers_eq_top hq)
    (orderOf_dvd_of_zpowers_eq_top N hq hμ)

private noncomputable def diagQuotientRep {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (l : List (QuotientDual N)) : FDRep ℂ G :=
  FDRep.of
    { toFun := fun g ↦
        (Matrix.diagonal fun i : Fin l.length ↦
          ((l[i] (QuotientGroup.mk g) : ℂˣ) : ℂ)).toLin'
      map_one' := by
        simp only [QuotientGroup.mk_one, map_one, Units.val_one, Matrix.diagonal_one,
          Matrix.toLin'_one]
        rfl
      map_mul' := fun g₁ g₂ ↦ by
        rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
        congr 1
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        simp only [QuotientGroup.mk_mul, map_mul, Units.val_mul] }

private theorem ker_le_diagQuotientRep {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (l : List (QuotientDual N)) : N ≤ (diagQuotientRep N l).ρ.ker := by
  intro g hg
  rw [MonoidHom.mem_ker, diagQuotientRep, FDRep.of_ρ']
  change (Matrix.diagonal fun i : Fin l.length ↦
    ((l[i] (QuotientGroup.mk g) : ℂˣ) : ℂ)).toLin' = 1
  have h1 : (QuotientGroup.mk g : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff g).mpr hg
  simp only [h1, map_one, Units.val_one, Matrix.diagonal_one, Matrix.toLin'_one]
  rfl

private theorem character_diagQuotientRep {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (l : List (QuotientDual N)) (g : G) :
    (diagQuotientRep N l).character g =
      ((l : Multiset (QuotientDual N)).map fun χ : QuotientDual N ↦
        ((χ (QuotientGroup.mk g) : ℂˣ) : ℂ)).sum := by
  rw [diagQuotientRep, FDRep.character, FDRep.of_ρ']
  change LinearMap.trace ℂ (Fin l.length → ℂ)
      (Matrix.diagonal fun i : Fin l.length ↦
        ((l[i] (QuotientGroup.mk g) : ℂˣ) : ℂ)).toLin' = _
  rw [Matrix.trace_toLin'_eq, Matrix.trace_diagonal, Multiset.map_coe, Multiset.sum_coe,
    ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

private theorem roots_charpoly_diagQuotientRep {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (l : List (QuotientDual N)) (g : G) :
    (LinearMap.charpoly ((diagQuotientRep N l).ρ g)).roots =
      ((l : Multiset (QuotientDual N)).map fun χ : QuotientDual N ↦
        ((χ (QuotientGroup.mk g) : ℂˣ) : ℂ)) := by
  rw [diagQuotientRep, FDRep.of_ρ']
  change (Matrix.diagonal fun i : Fin l.length ↦
    ((l[i] (QuotientGroup.mk g) : ℂˣ) : ℂ)).toLin'.charpoly.roots = _
  rw [Matrix.charpoly_toLin', Matrix.charpoly_diagonal, Fin.prod_univ_def, ← List.ofFn_eq_map]
  have hmap :
      (List.ofFn fun i : Fin l.length ↦
          Polynomial.X - Polynomial.C ((l[i] (QuotientGroup.mk g) : ℂˣ) : ℂ)) =
        (l.map fun χ : QuotientDual N ↦ ((χ (QuotientGroup.mk g) : ℂˣ) : ℂ)).map
          fun a : ℂ ↦ Polynomial.X - Polynomial.C a := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp
  rw [hmap, ← Multiset.prod_coe, ← Multiset.map_coe, Polynomial.roots_multiset_prod_X_sub_C,
    ← Multiset.map_coe]

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β]
    (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem exists_iso_diagQuotientRep {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] [IsMulCommutative (G ⧸ N)] (Ψ : FDRep ℂ G) (hker : N ≤ Ψ.ρ.ker) :
    ∃ l : List (QuotientDual N), Nonempty (Ψ ≅ diagQuotientRep N l) := by
  classical
  have : Representation.IsTrivial (Ψ.ρ.comp N.subtype) :=
    ⟨fun n ↦ MonoidHom.mem_ker.mp (hker n.2)⟩
  let W : FDRep ℂ (G ⧸ N) := FDRep.of (Representation.ofQuotient Ψ.ρ N)
  have hQ : Invertible (Nat.card (G ⧸ N) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hirr_char (i : Fin (Nat.card (ConjClasses (G ⧸ N)))) :
      ∃ χ : QuotientDual N,
        TauCeti.irreducibleCharacter (G := G ⧸ N) ℂ i = fun x ↦ (χ x : ℂ) := by
    let Vᵢ : FDRep ℂ (G ⧸ N) := FDRep.of (TauCeti.irreducibleRepresentation ℂ i)
    have hVᵢ_irr : (TauCeti.irreducibleRepresentation (G := G ⧸ N) ℂ i).IsIrreducible :=
      inferInstance
    have : CategoryTheory.Simple Vᵢ := (FDRep.simple_iff_isIrreducible Vᵢ).mpr hVᵢ_irr
    have hcomm : ∀ x y : G ⧸ N, Commute (Vᵢ.ρ x) (Vᵢ.ρ y) := fun x y ↦ by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
      open scoped IsMulCommutative in
      rw [mul_comm' x y]
    obtain ⟨χ, hχ⟩ := FDRep.exists_character_eq_of_commute Vᵢ hcomm
    refine ⟨χ, ?_⟩
    rw [← hχ, FDRep.character_of, TauCeti.character_irreducibleRepresentation]
  choose χ hχ using hirr_char
  let mult : Fin (Nat.card (ConjClasses (G ⧸ N))) → ℕ := fun i ↦
    Module.finrank ℂ (Representation.IntertwiningMap W.ρ (TauCeti.irreducibleRepresentation ℂ i))
  let l : List (QuotientDual N) :=
    (List.finRange (Nat.card (ConjClasses (G ⧸ N)))).flatMap fun i ↦
      List.replicate (mult i) (χ i)
  have hdec := TauCeti.character_eq_sum_nsmul_irreducibleCharacter W
  have hchar : Ψ.character = (diagQuotientRep N l).character := by
    funext g
    have hW_g : W.character (QuotientGroup.mk g) = Ψ.character g := by
      change LinearMap.trace ℂ W.V (W.ρ (QuotientGroup.mk g)) =
        LinearMap.trace ℂ Ψ.V (Ψ.ρ g)
      rw [FDRep.of_ρ']
      exact congrArg (LinearMap.trace ℂ Ψ.V)
        (LinearMap.ext fun v ↦ Representation.ofQuotient_coe_apply Ψ.ρ N g v)
    rw [← hW_g, hdec, Finset.sum_apply, character_diagQuotientRep]
    have hsum_l :
        ((l : Multiset (QuotientDual N)).map fun η : QuotientDual N ↦
            ((η (QuotientGroup.mk g) : ℂˣ) : ℂ)).sum =
          ∑ i : Fin (Nat.card (ConjClasses (G ⧸ N))),
            (mult i : ℂ) * (χ i (QuotientGroup.mk g) : ℂ) := by
      rw [Multiset.map_coe, Multiset.sum_coe]
      simp only [l, List.map_flatMap, list_sum_flatMap]
      rw [← List.sum_ofFn, List.ofFn_eq_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    rw [hsum_l]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, nsmul_eq_mul, hχ i]
  exact ⟨l, FDRep.nonempty_iso_of_character_eq Ψ (diagQuotientRep N l) hchar⟩

private theorem charpoly_of_iso {G : Type*} [Group G] {V W : FDRep ℂ G}
    (e : V ≅ W) (g : G) :
    LinearMap.charpoly (V.ρ g) = LinearMap.charpoly (W.ρ g) := by
  let le : V.V ≃ₗ[ℂ] W.V := FDRep.isoToLinearEquiv e
  have hconj : W.ρ g = le.conj (V.ρ g) := FDRep.Iso.conj_ρ e g
  rw [hconj, LinearEquiv.charpoly_conj]

private theorem finrank_eq_length_of_iso_diagQuotientRep {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] {Ψ : FDRep ℂ G} {l : List (QuotientDual N)} (e : Ψ ≅ diagQuotientRep N l) :
    Module.finrank ℂ Ψ = l.length := by
  let le : Ψ.V ≃ₗ[ℂ] (diagQuotientRep N l).V := FDRep.isoToLinearEquiv e
  rw [LinearEquiv.finrank_eq le]
  change Module.finrank ℂ (Fin l.length → ℂ) = l.length
  rw [Module.finrank_pi, Fintype.card_fin]

private theorem classFunction_mul_irrep_of_diagQuotientRep {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] {Ψ : FDRep ℂ G} {l : List (QuotientDual N)}
    (e : Ψ ≅ diagQuotientRep N l) (ρ : TauCeti.irreducibleCharacters ℂ G) :
    let f : TauCeti.ClassFunction ℂ G :=
      (l.map fun χ : QuotientDual N ↦ irrepClassFunction (χ • ρ)).sum
    f.1 = fun g ↦ Ψ.character g * ρ.1 g := by
  intro f
  have hchar : Ψ.character = (diagQuotientRep N l).character := FDRep.char_iso e
  funext g
  let eval : TauCeti.ClassFunction ℂ G →+ ℂ :=
    { toFun := fun h ↦ h.1 g
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have heval : f.1 g = ((l.map fun χ : QuotientDual N ↦ (χ • ρ).1 g)).sum := by
    change eval f = _
    rw [map_list_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun _ _ ↦ by simp [eval]
  rw [heval, hchar, character_diagQuotientRep, Multiset.map_coe, Multiset.sum_coe]
  have hmul :
      ((l.map fun χ : QuotientDual N ↦ ((χ (QuotientGroup.mk g) : ℂˣ) : ℂ)).sum) * ρ.1 g =
        (l.map fun χ : QuotientDual N ↦ (χ • ρ).1 g).sum := by
    clear e f hchar heval Ψ
    induction l with
    | nil => simp
    | cons χ t ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_mul, ih,
        smul_irreducibleCharacters_apply]
  exact hmul.symm

private theorem hermitianPairing_list_sum_left {G : Type*} [Group G] [Fintype G]
    (L : List (TauCeti.ClassFunction ℂ G)) (h : TauCeti.ClassFunction ℂ G) :
    hermitianPairing L.sum h = (L.map fun x ↦ hermitianPairing x h).sum := by
  induction L with
  | nil => simp
  | cons x t ih => simp [ih]

private theorem hermitianPairing_sub_left {G : Type*} [Group G] [Fintype G]
    (f₁ f₂ h : TauCeti.ClassFunction ℂ G) :
    hermitianPairing (f₁ - f₂) h = hermitianPairing f₁ h - hermitianPairing f₂ h := by
  rw [sub_eq_add_neg, hermitianPairing_add_left, ← neg_one_smul ℂ f₂,
    hermitianPairing_smul_left, neg_one_mul, ← sub_eq_add_neg]

private theorem multiset_rel_of_map_eq {α β : Type*} (f : α → β) {s₁ s₂ : Multiset α}
    (h : s₁.map f = s₂.map f) : Multiset.Rel (fun a₁ a₂ ↦ f a₁ = f a₂) s₁ s₂ := by
  classical
  induction s₁ using Multiset.induction_on generalizing s₂ with
  | empty =>
    rw [Multiset.map_zero] at h
    have hs₂ : s₂ = 0 := Multiset.map_eq_zero.mp h.symm
    subst hs₂
    exact Multiset.Rel.zero
  | @cons a s₁ ih =>
    have hmem : f a ∈ s₂.map f := by
      rw [← h]
      exact Multiset.mem_map_of_mem f (Multiset.mem_cons_self a s₁)
    obtain ⟨b, hb, hba⟩ := Multiset.mem_map.mp hmem
    have hs₂ : b ::ₘ s₂.erase b = s₂ := Multiset.cons_erase hb
    rw [← hs₂, Multiset.map_cons, Multiset.map_cons, hba] at h
    have hmap : s₁.map f = (s₂.erase b).map f := (Multiset.cons_inj_right (a := f a)).mp h
    rw [← hs₂]
    exact Multiset.Rel.cons hba.symm (ih hmap)

private theorem multiset_rel_map {α γ : Type*} {r : α → α → Prop} (r' : γ → γ → Prop)
    {s₁ s₂ : Multiset α} (h : Multiset.Rel r s₁ s₂) (f : α → γ)
    (hf : ∀ a₁ a₂, r a₁ a₂ → r' (f a₁) (f a₂)) :
    Multiset.Rel r' (s₁.map f) (s₂.map f) := by
  induction h with
  | zero => simp
  | cons hr _ ih => simpa using Multiset.Rel.cons (hf _ _ hr) ih

private theorem multiset_map_eq_of_rel {α β : Type*} (f : α → β) {s₁ s₂ : Multiset α}
    (h : Multiset.Rel (fun a₁ a₂ ↦ f a₁ = f a₂) s₁ s₂) :
    s₁.map f = s₂.map f := by
  induction h with
  | zero => simp
  | cons hr _ ih => simp [hr, ih]

end Helpers

/-! ### Corollary 9 (i): Decomposition over `QuotientDual N`-orbits -/

section PartOne

variable {G : Type*} [Group G]

/-- Every character `Θ` of `G` decomposes as `∑_[ρ] Ψ_ρ ⊗ ρ` over a chosen set of
`QuotientDual N`-orbit representatives, with `N ≤ ker Ψ_ρ` for every orbit `[ρ]`. -/
theorem exists_decomposition_coset_ker [Finite G] {N : Subgroup G} [N.Normal]
    [Fintype (IrrepOrbit G N)]
    (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G)
    (hu : ∀ o, (Quotient.mk'' (u o) : IrrepOrbit G N) = o) (Θ : FDRep ℂ G) :
    ∃ Ψ : IrrepOrbit G N → FDRep ℂ G,
      (∀ o, N ≤ (Ψ o).ρ.ker) ∧
        Θ.character = fun g ↦ ∑ o : IrrepOrbit G N, (Ψ o).character g * (u o).1 g := by
  classical
  have hG : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let τ : Fin (Nat.card (ConjClasses G)) → TauCeti.irreducibleCharacters ℂ G := fun i ↦
    ⟨TauCeti.irreducibleCharacter ℂ i, TauCeti.irreducibleCharacter_mem ℂ i⟩
  have hchi (i : Fin (Nat.card (ConjClasses G))) :
      ∃ χ : QuotientDual N, χ • u (Quotient.mk'' (τ i) : IrrepOrbit G N) = τ i := by
    have hmk : (Quotient.mk'' (u (Quotient.mk'' (τ i) : IrrepOrbit G N)) : IrrepOrbit G N) =
        Quotient.mk'' (τ i) :=
      hu _
    obtain ⟨χ, hχ⟩ := Quotient.exact' hmk
    dsimp only at hχ
    refine ⟨χ⁻¹, ?_⟩
    ext x
    simp [← hχ]
  choose χ hχ using hchi
  let mult : Fin (Nat.card (ConjClasses G)) → ℕ := fun i ↦
    Module.finrank ℂ (Representation.IntertwiningMap Θ.ρ (TauCeti.irreducibleRepresentation ℂ i))
  let l : IrrepOrbit G N → List (QuotientDual N) := fun o ↦
    (List.finRange (Nat.card (ConjClasses G))).flatMap fun i ↦
      if (Quotient.mk'' (τ i) : IrrepOrbit G N) = o then List.replicate (mult i) (χ i) else []
  let Ψ : IrrepOrbit G N → FDRep ℂ G := fun o ↦ diagQuotientRep N (l o)
  refine ⟨Ψ, fun o ↦ ker_le_diagQuotientRep N (l o), ?_⟩
  have hdec := TauCeti.character_eq_sum_nsmul_irreducibleCharacter Θ
  funext g
  rw [hdec, Finset.sum_apply]
  have hterm (o : IrrepOrbit G N) :
      (Ψ o).character g * (u o).1 g =
        ∑ i : Fin (Nat.card (ConjClasses G)),
          if (Quotient.mk'' (τ i) : IrrepOrbit G N) = o then
            (mult i : ℂ) * (τ i).1 g
          else 0 := by
    rw [character_diagQuotientRep, Multiset.map_coe, Multiset.sum_coe]
    have hflat :
        ((l o).map fun η : QuotientDual N ↦ ((η (QuotientGroup.mk g) : ℂˣ) : ℂ)).sum =
          ∑ i : Fin (Nat.card (ConjClasses G)),
            if (Quotient.mk'' (τ i) : IrrepOrbit G N) = o then
              (mult i : ℂ) * ((χ i (QuotientGroup.mk g) : ℂˣ) : ℂ)
            else 0 := by
      simp only [l, List.map_flatMap, list_sum_flatMap]
      rw [← List.sum_ofFn, List.ofFn_eq_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      split_ifs <;> simp [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    rw [hflat, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with ho
    · have hτ : (χ i • u o).1 g = (τ i).1 g := by
        rw [← ho, hχ i]
      rw [mul_assoc, ← smul_irreducibleCharacters_apply, hτ]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun o _ ↦ hterm o, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), Pi.smul_apply, nsmul_eq_mul]

end PartOne

/-! ### Uniqueness of `Ψ_ρ ⊗ ρ` and eigenvalue ambiguity -/

section PartTwo

variable {G : Type*} [Group G]

/-- When `G / N` is cyclic generated by `qN`, twisting `ρ` by `ψ₁` and `ψ₂` gives the same
character if and only if `(ψ₁ * ψ₂⁻¹)^{m_ρ} = 1`. -/
theorem smul_irrep_eq_iff_pow_stabCard_eq_one [Finite G] {N : Subgroup G} [N.Normal]
    {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤)
    (ρ : TauCeti.irreducibleCharacters ℂ G) (ψ₁ ψ₂ : QuotientDual N) :
    ψ₁ • ρ = ψ₂ • ρ ↔ (ψ₁ * ψ₂⁻¹) ^ stabCard N ρ = 1 := by
  classical
  have hmem_iff : ψ₁ • ρ = ψ₂ • ρ ↔
      ψ₁ * ψ₂⁻¹ ∈ MulAction.stabilizer (QuotientDual N) ρ := by
    rw [MulAction.mem_stabilizer_iff]
    constructor
    · intro h
      have heq : ψ₂⁻¹ • (ψ₁ • ρ) = ψ₂⁻¹ • (ψ₂ • ρ) := congrArg (ψ₂⁻¹ • ·) h
      have h1 : (ψ₁ * ψ₂⁻¹) • ρ = ψ₂⁻¹ • (ψ₁ • ρ) := by
        ext g
        simp [mul_comm, mul_assoc]
      have h2 : ψ₂⁻¹ • (ψ₂ • ρ) = ρ := by
        ext g
        simp
      rw [h1, heq, h2]
    · intro h
      have h1 : ψ₁ • ρ = ψ₂ • ((ψ₁ * ψ₂⁻¹) • ρ) := by
        ext g
        simp [mul_left_comm, mul_assoc]
      rw [h1, h]
  rw [hmem_iff]
  let S_stab : Finset (QuotientDual N) :=
    Finset.univ.filter (· ∈ MulAction.stabilizer (QuotientDual N) ρ)
  let S_pow : Finset (QuotientDual N) :=
    Finset.univ.filter (fun χ : QuotientDual N ↦ χ ^ stabCard N ρ = 1)
  let _ : Fintype (MulAction.stabilizer (QuotientDual N) ρ) := Fintype.ofFinite _
  have hsub : S_stab ⊆ S_pow := by
    intro χ hχ
    rw [Finset.mem_filter] at hχ ⊢
    refine ⟨Finset.mem_univ χ, ?_⟩
    have hord : (⟨χ, hχ.2⟩ : MulAction.stabilizer (QuotientDual N) ρ) ^ stabCard N ρ = 1 := by
      rw [stabCard_def, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    exact congrArg Subtype.val hord
  have hcard_stab : S_stab.card = stabCard N ρ := by
    rw [stabCard_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨χ, hχ⟩ ↦ ⟨χ, (Finset.mem_filter.mp hχ).2⟩
        invFun := fun ⟨χ, hχ⟩ ↦ ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hcard_pow : S_pow.card ≤ S_stab.card := by
    rw [hcard_stab]
    let evalQ : QuotientDual N → ℂ := fun χ ↦ ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ)
    have heval_inj : Function.Injective evalQ := by
      intro χ₁ χ₂ h
      have hgen : ∀ x : G ⧸ N, x ∈ Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) := fun x ↦
        hq ▸ Subgroup.mem_top x
      exact (MonoidHom.eq_iff_eq_on_generator hgen χ₁ χ₂).mpr (Units.ext h)
    have hmem_roots :
        ∀ χ ∈ S_pow,
          evalQ χ ∈ (Polynomial.nthRoots (stabCard N ρ) (1 : ℂ)).toFinset := by
      intro χ hχ
      have hpow : χ ^ stabCard N ρ = 1 := (Finset.mem_filter.mp hχ).2
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (stabCard_pos N ρ)]
      have hq_pow : (χ (QuotientGroup.mk q)) ^ stabCard N ρ = 1 := by
        rw [← MonoidHom.pow_apply, hpow, MonoidHom.one_apply]
      dsimp only [evalQ]
      rw [← Units.val_pow_eq_pow_val, hq_pow, Units.val_one]
    have hle := Finset.card_le_card_of_injOn evalQ hmem_roots fun χ₁ _ χ₂ _ h ↦ heval_inj h
    exact hle.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))
  have heq : S_stab = S_pow := Finset.eq_of_subset_of_card_le hsub hcard_pow
  have hmem_eq := Finset.ext_iff.mp heq (ψ₁ * ψ₂⁻¹)
  simpa [S_stab, S_pow] using hmem_eq

/-- Uniqueness of each orbit summand: in any decomposition of a class function as
`∑_[ρ] Ψ_ρ ⊗ ρ` with `N ≤ ker Ψ_ρ`, each component `Ψ_ρ ⊗ ρ` is uniquely determined. -/
theorem mul_irrep_eq_of_sum_eq [Finite G] {N : Subgroup G} [N.Normal] [IsMulCommutative (G ⧸ N)]
    [Fintype (IrrepOrbit G N)] {u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G}
    (hu : ∀ o, (Quotient.mk'' (u o) : IrrepOrbit G N) = o) {Ψ₁ Ψ₂ : IrrepOrbit G N → FDRep ℂ G}
    (hker₁ : ∀ o, N ≤ (Ψ₁ o).ρ.ker) (hker₂ : ∀ o, N ≤ (Ψ₂ o).ρ.ker)
    (hsum : (fun g ↦ ∑ o : IrrepOrbit G N, (Ψ₁ o).character g * (u o).1 g) =
      fun g ↦ ∑ o : IrrepOrbit G N, (Ψ₂ o).character g * (u o).1 g)
    (o : IrrepOrbit G N) :
    (fun g ↦ (Ψ₁ o).character g * (u o).1 g) = fun g ↦ (Ψ₂ o).character g * (u o).1 g := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  choose l₁ hl₁ using fun o' : IrrepOrbit G N ↦ exists_iso_diagQuotientRep N (Ψ₁ o') (hker₁ o')
  choose l₂ hl₂ using fun o' : IrrepOrbit G N ↦ exists_iso_diagQuotientRep N (Ψ₂ o') (hker₂ o')
  let f₁ : IrrepOrbit G N → TauCeti.ClassFunction ℂ G := fun o' ↦
    ((l₁ o').map fun χ : QuotientDual N ↦ irrepClassFunction (χ • u o')).sum
  let f₂ : IrrepOrbit G N → TauCeti.ClassFunction ℂ G := fun o' ↦
    ((l₂ o').map fun χ : QuotientDual N ↦ irrepClassFunction (χ • u o')).sum
  have hf₁ (o' : IrrepOrbit G N) :
      (f₁ o').1 = fun g ↦ (Ψ₁ o').character g * (u o').1 g :=
    classFunction_mul_irrep_of_diagQuotientRep N (Nonempty.some (hl₁ o')) (u o')
  have hf₂ (o' : IrrepOrbit G N) :
      (f₂ o').1 = fun g ↦ (Ψ₂ o').character g * (u o').1 g :=
    classFunction_mul_irrep_of_diagQuotientRep N (Nonempty.some (hl₂ o')) (u o')
  have hsum_cf : ∑ o' : IrrepOrbit G N, f₁ o' = ∑ o' : IrrepOrbit G N, f₂ o' := by
    ext g
    rw [Submodule.coe_sum, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
    have hlhs : ∑ o' : IrrepOrbit G N, (f₁ o').1 g =
        ∑ o' : IrrepOrbit G N, (Ψ₁ o').character g * (u o').1 g :=
      Finset.sum_congr rfl fun o' _ ↦ congrFun (hf₁ o') g
    have hrhs : ∑ o' : IrrepOrbit G N, (f₂ o').1 g =
        ∑ o' : IrrepOrbit G N, (Ψ₂ o').character g * (u o').1 g :=
      Finset.sum_congr rfl fun o' _ ↦ congrFun (hf₂ o') g
    rw [hlhs, hrhs]
    exact congrFun hsum g
  have hpair_ne (f : IrrepOrbit G N → TauCeti.ClassFunction ℂ G)
      (l : IrrepOrbit G N → List (QuotientDual N))
      (hfl : ∀ o', f o' = ((l o').map fun χ : QuotientDual N ↦ irrepClassFunction (χ • u o')).sum)
      {o' : IrrepOrbit G N} (hne : o' ≠ o) (χ : QuotientDual N) :
      hermitianPairing (f o') (irrepClassFunction (χ • u o)) = 0 := by
    rw [hfl o', hermitianPairing_list_sum_left, List.map_map]
    refine List.sum_eq_zero fun c hc ↦ ?_
    obtain ⟨η, -, rfl⟩ := List.mem_map.mp hc
    dsimp only [Function.comp_def]
    refine hermitianPairing_irrepClassFunction_of_ne fun heq ↦ hne ?_
    have hmk := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ G ↦
      (Quotient.mk'' τ : IrrepOrbit G N)) heq
    have h1 : (Quotient.mk'' (η • u o') : IrrepOrbit G N) = o' := by
      have hrel : (MulAction.orbitRel (QuotientDual N) _).r (η • u o') (u o') := ⟨η, rfl⟩
      exact (Quotient.sound' hrel).trans (hu o')
    have h2 : (Quotient.mk'' (χ • u o) : IrrepOrbit G N) = o := by
      have hrel : (MulAction.orbitRel (QuotientDual N) _).r (χ • u o) (u o) := ⟨χ, rfl⟩
      exact (Quotient.sound' hrel).trans (hu o)
    exact h1.symm.trans (hmk.trans h2)
  have hpair_diff (χ : QuotientDual N) :
      hermitianPairing (f₁ o - f₂ o) (irrepClassFunction (χ • u o)) = 0 := by
    have h1 : hermitianPairing (∑ o' : IrrepOrbit G N, f₁ o') (irrepClassFunction (χ • u o)) =
        hermitianPairing (f₁ o) (irrepClassFunction (χ • u o)) := by
      rw [hermitianPairing_sum_left]
      refine Finset.sum_eq_single o (fun o' _ hne ↦ hpair_ne f₁ l₁ (fun _ ↦ rfl) hne χ) fun h ↦ ?_
      exact absurd (Finset.mem_univ o) h
    have h2 : hermitianPairing (∑ o' : IrrepOrbit G N, f₂ o') (irrepClassFunction (χ • u o)) =
        hermitianPairing (f₂ o) (irrepClassFunction (χ • u o)) := by
      rw [hermitianPairing_sum_left]
      refine Finset.sum_eq_single o (fun o' _ hne ↦ hpair_ne f₂ l₂ (fun _ ↦ rfl) hne χ) fun h ↦ ?_
      exact absurd (Finset.mem_univ o) h
    rw [hermitianPairing_sub_left]
    have heq12 :
        hermitianPairing (f₁ o) (irrepClassFunction (χ • u o)) =
          hermitianPairing (f₂ o) (irrepClassFunction (χ • u o)) := by
      rw [← h1, ← h2, hsum_cf]
    rw [heq12, sub_self]
  have hself : hermitianPairing (f₁ o - f₂ o) (f₁ o - f₂ o) = 0 := by
    have hstar_diff (χ : QuotientDual N) :
        hermitianPairing (irrepClassFunction (χ • u o)) (f₁ o - f₂ o) = 0 := by
      rw [← hermitianPairing_conj_symm, hpair_diff χ, star_zero]
    have hleft1 : hermitianPairing (f₁ o) (f₁ o - f₂ o) = 0 := by
      change hermitianPairing
        ((l₁ o).map fun χ : QuotientDual N ↦ irrepClassFunction (χ • u o)).sum (f₁ o - f₂ o) = 0
      rw [hermitianPairing_list_sum_left, List.map_map]
      exact List.sum_eq_zero fun c hc ↦ by
        obtain ⟨χ, -, rfl⟩ := List.mem_map.mp hc
        exact hstar_diff χ
    have hleft2 : hermitianPairing (f₂ o) (f₁ o - f₂ o) = 0 := by
      change hermitianPairing
        ((l₂ o).map fun χ : QuotientDual N ↦ irrepClassFunction (χ • u o)).sum (f₁ o - f₂ o) = 0
      rw [hermitianPairing_list_sum_left, List.map_map]
      exact List.sum_eq_zero fun c hc ↦ by
        obtain ⟨χ, -, rfl⟩ := List.mem_map.mp hc
        exact hstar_diff χ
    rw [hermitianPairing_sub_left, hleft1, hleft2, sub_self]
  have hdiff0 : f₁ o - f₂ o = 0 := (hermitianPairing_self_eq_zero_iff _).mp hself
  have heq_cf : f₁ o = f₂ o := sub_eq_zero.mp hdiff0
  rw [← hf₁ o, ← hf₂ o, heq_cf]

/-- Eigenvalue ambiguity: when `G / N` is cyclic generated by `qN`, if two representations
`Ψ₁, Ψ₂` trivial on `N` give the same character `Ψ₁ ⊗ ρ = Ψ₂ ⊗ ρ`, then the eigenvalue
multisets of `Ψ₁(q)` and `Ψ₂(q)` match up to multiplication by `m_ρ`-th roots of unity. -/
theorem eigenvalues_rel_of_mul_irrep_eq [Finite G] {N : Subgroup G} [N.Normal]
    {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤)
    (ρ : TauCeti.irreducibleCharacters ℂ G) {Ψ₁ Ψ₂ : FDRep ℂ G}
    (hker₁ : N ≤ Ψ₁.ρ.ker) (hker₂ : N ≤ Ψ₂.ρ.ker)
    (heq : (fun g ↦ Ψ₁.character g * ρ.1 g) = fun g ↦ Ψ₂.character g * ρ.1 g) :
    Multiset.Rel (fun μ₁ μ₂ : ℂ ↦ ∃ ζ : ℂ, ζ ^ stabCard N ρ = 1 ∧ μ₁ = ζ * μ₂)
      (LinearMap.charpoly (Ψ₁.ρ q)).roots
      (LinearMap.charpoly (Ψ₂.ρ q)).roots := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have : IsMulCommutative (G ⧸ N) := isMulCommutative_of_zpowers_eq_top hq
  obtain ⟨l₁, ⟨e₁⟩⟩ := exists_iso_diagQuotientRep N Ψ₁ hker₁
  obtain ⟨l₂, ⟨e₂⟩⟩ := exists_iso_diagQuotientRep N Ψ₂ hker₂
  let f₁ : TauCeti.ClassFunction ℂ G :=
    (l₁.map fun χ : QuotientDual N ↦ irrepClassFunction (χ • ρ)).sum
  let f₂ : TauCeti.ClassFunction ℂ G :=
    (l₂.map fun χ : QuotientDual N ↦ irrepClassFunction (χ • ρ)).sum
  have hf₁ : f₁.1 = fun g ↦ Ψ₁.character g * ρ.1 g :=
    classFunction_mul_irrep_of_diagQuotientRep N e₁ ρ
  have hf₂ : f₂.1 = fun g ↦ Ψ₂.character g * ρ.1 g :=
    classFunction_mul_irrep_of_diagQuotientRep N e₂ ρ
  have hf_eq : f₁ = f₂ := Subtype.ext (hf₁.trans (heq.trans hf₂.symm))
  have hmult :
      (l₁ : Multiset (QuotientDual N)).map (· • ρ) =
        (l₂ : Multiset (QuotientDual N)).map (· • ρ) := by
    ext σ
    have hcount (l : List (QuotientDual N)) :
        (hermitianPairing (l.map fun χ : QuotientDual N ↦ irrepClassFunction (χ • ρ)).sum
          (irrepClassFunction σ)) =
          (((l : Multiset (QuotientDual N)).map (· • ρ)).count σ : ℂ) := by
      rw [hermitianPairing_list_sum_left, Multiset.map_coe]
      induction l with
      | nil => simp
      | cons χ t ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, hermitianPairing_irrepClassFunction, ih]
        change (if χ • ρ = σ then (1 : ℂ) else 0) + _ =
          (((χ • ρ ::ₘ (t.map (· • ρ) : Multiset _)).count σ : ℕ) : ℂ)
        rw [Multiset.count_cons]
        by_cases hσ : χ • ρ = σ
        · rw [ite_eq_left hσ, ite_eq_left hσ.symm, Nat.cast_add, Nat.cast_one, add_comm]
        · rw [ite_eq_right hσ, ite_eq_right (Ne.symm hσ), zero_add, Nat.cast_add, Nat.cast_zero,
            add_zero]
    have hpair :
        hermitianPairing f₁ (irrepClassFunction σ) =
          hermitianPairing f₂ (irrepClassFunction σ) := by
      rw [hf_eq]
    rw [hcount l₁, hcount l₂] at hpair
    exact Nat.cast_injective hpair
  have hrel_chi :
      Multiset.Rel (fun χ₁ χ₂ : QuotientDual N ↦ χ₁ • ρ = χ₂ • ρ) l₁ l₂ :=
    multiset_rel_of_map_eq (· • ρ) hmult
  have hrel_eig := multiset_rel_map
    (fun μ₁ μ₂ : ℂ ↦ ∃ ζ : ℂ, ζ ^ stabCard N ρ = 1 ∧ μ₁ = ζ * μ₂) hrel_chi
    (fun χ : QuotientDual N ↦ ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ)) fun χ₁ χ₂ hχ ↦ by
      have hpow := (smul_irrep_eq_iff_pow_stabCard_eq_one hq ρ χ₁ χ₂).mp hχ
      refine ⟨(((χ₁ * χ₂⁻¹) (QuotientGroup.mk q) : ℂˣ) : ℂ), ?_, ?_⟩
      · have h1 : (((χ₁ * χ₂⁻¹) (QuotientGroup.mk q) : ℂˣ) : ℂ) ^ stabCard N ρ =
            ((((χ₁ * χ₂⁻¹) ^ stabCard N ρ) (QuotientGroup.mk q) : ℂˣ) : ℂ) := by
          rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
        rw [h1, hpow, MonoidHom.one_apply, Units.val_one]
      · simp
  rw [charpoly_of_iso e₁ q, charpoly_of_iso e₂ q, roots_charpoly_diagQuotientRep,
    roots_charpoly_diagQuotientRep]
  exact hrel_eig

end PartTwo

/-! ### Inversion formula for `Ψ_ρ(q^{d m_ρ})` -/

section PartThree

variable {G : Type*} [Group G]

private theorem mem_cosetNonzeroOrbits_pow_stabCard [Finite G] {N : Subgroup G} [N.Normal]
    [IsMulCommutative (G ⧸ N)] {u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G}
    (hu : ∀ o, (Quotient.mk'' (u o) : IrrepOrbit G N) = o)
    (q : G) (o : IrrepOrbit G N) (d : ℕ) :
    o ∈ cosetNonzeroOrbits N (q ^ (d * stabCard N (u o))) := by
  rw [mem_cosetNonzeroOrbits_iff_mem_commonKer N _ (hu o), mem_commonKer_mk_iff]
  intro χ hχ
  let _ : Fintype (MulAction.stabilizer (QuotientDual N) (u o)) := Fintype.ofFinite _
  have hpow : (⟨χ, hχ⟩ : MulAction.stabilizer (QuotientDual N) (u o)) ^ stabCard N (u o) = 1 := by
    rw [show stabCard N (u o) = Fintype.card (MulAction.stabilizer (QuotientDual N) (u o)) from
      Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hχm : χ ^ stabCard N (u o) = 1 := congrArg Subtype.val hpow
  rw [QuotientGroup.mk_pow, map_pow, mul_comm d (stabCard N (u o)), pow_mul,
    ← MonoidHom.pow_apply, hχm, MonoidHom.one_apply, one_pow]

private noncomputable def starMulCharClassFun {N : Subgroup G} [N.Normal]
    (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G) (o : IrrepOrbit G N)
    (Θ : FDRep ℂ G) : TauCeti.ClassFunction ℂ G :=
  ⟨fun g ↦ star ((u o).1 g) * Θ.character g, TauCeti.ClassFunction.mem_iff.mpr fun g h ↦ by
    have hu_conj : (u o).1 (h * g * h⁻¹) = (u o).1 g := by
      rw [← irrepClassFunction_apply (u o), ← irrepClassFunction_apply (u o)]
      exact TauCeti.ClassFunction.mem_iff.mp (irrepClassFunction (u o)).2 g h
    have hΘ_conj : Θ.character (h * g * h⁻¹) = Θ.character g :=
      Representation.char_conj Θ.ρ g h
    rw [hu_conj, hΘ_conj]⟩

private theorem sum_subgroup_star_mul_char_eq_sum_cosetConjClasses {N : Subgroup G}
    [N.Normal] [Fintype N] [IsMulCommutative (G ⧸ N)]
    (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G) (Θ : FDRep ℂ G)
    (o : IrrepOrbit G N) (q : G) (j : ℕ) [Fintype (cosetConjClasses N (q ^ j))] :
    (∑ n : N, star ((u o).1 (q ^ j * n)) * Θ.character (q ^ j * n)) =
      ∑ C : cosetConjClasses N (q ^ j),
        (Nat.card C.1.carrier : ℂ) *
          TauCeti.ClassFunction.toConjClasses (starMulCharClassFun u o Θ) C.1 := by
  classical
  let mapToConj : N → cosetConjClasses N (q ^ j) := fun n ↦
    ⟨ConjClasses.mk (q ^ j * n), (mk_mem_cosetConjClasses_iff N (q ^ j) (q ^ j * n)).mpr <| by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (n : G)).mpr n.2, mul_one]⟩
  change ∑ n : N, (starMulCharClassFun u o Θ).1 (q ^ j * n) = _
  rw [← Finset.sum_fiberwise Finset.univ mapToConj]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hconst :
      ∀ n ∈ Finset.univ.filter (fun n : N ↦ mapToConj n = C),
        (starMulCharClassFun u o Θ).1 (q ^ j * n) =
          TauCeti.ClassFunction.toConjClasses (starMulCharClassFun u o Θ) C.1 := by
    intro n hn
    have hC : mapToConj n = C := (Finset.mem_filter.mp hn).2
    have hmk : ConjClasses.mk (q ^ j * n) = C.1 := congrArg Subtype.val hC
    rw [← hmk, TauCeti.ClassFunction.toConjClasses_mk]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have hequiv : {n : N // mapToConj n = C} ≃ C.1.carrier :=
    { toFun := fun ⟨n, hn⟩ ↦ ⟨q ^ j * (n : G), by
        have hmk : ConjClasses.mk (q ^ j * n) = C.1 := congrArg Subtype.val hn
        rw [ConjClasses.mem_carrier_iff_mk_eq, hmk]⟩
      invFun := fun ⟨g, hg⟩ ↦ by
        have hg_coset : g ∈ (q ^ j) • (N : Set G) :=
          (mem_cosetConjClasses_iff_subset N (q ^ j) C.1).mp C.2 hg
        have hn_mem : (q ^ j)⁻¹ * g ∈ N := by
          obtain ⟨n, hn, hgn⟩ := Set.mem_smul_set.mp hg_coset
          simpa [← hgn] using hn
        refine ⟨⟨(q ^ j)⁻¹ * g, hn_mem⟩, Subtype.ext ?_⟩
        change ConjClasses.mk (q ^ j * ((q ^ j)⁻¹ * g)) = C.1
        rw [mul_inv_cancel_left]
        exact ConjClasses.mem_carrier_iff_mk_eq.mp hg
      left_inv := fun ⟨n, _⟩ ↦ Subtype.ext (Subtype.ext (by
        dsimp only
        exact inv_mul_cancel_left _ (n : G)))
      right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by
        dsimp only
        exact mul_inv_cancel_left _ g) }
  rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  let eFilt :
      ↥(Finset.univ.filter (fun n : N ↦ mapToConj n = C)) ≃ {n : N // mapToConj n = C} :=
    { toFun := fun ⟨n, hn⟩ ↦ ⟨n, (Finset.mem_filter.mp hn).2⟩
      invFun := fun ⟨n, hn⟩ ↦ ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr eFilt

private theorem toConjClasses_starMulCharClassFun_eq {N : Subgroup G} [N.Normal]
    [Fintype (IrrepOrbit G N)] {u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G}
    (hu : ∀ o, (Quotient.mk'' (u o) : IrrepOrbit G N) = o) (Θ : FDRep ℂ G)
    {Ψ : IrrepOrbit G N → FDRep ℂ G} (hker : ∀ o, N ≤ (Ψ o).ρ.ker)
    (hdec : Θ.character = fun g ↦ ∑ o : IrrepOrbit G N, (Ψ o).character g * (u o).1 g)
    (o : IrrepOrbit G N) (q : G) (j : ℕ)
    [Fintype (cosetNonzeroOrbits N (q ^ j))] (C : cosetConjClasses N (q ^ j)) :
    TauCeti.ClassFunction.toConjClasses (starMulCharClassFun u o Θ) C.1 =
      ∑ x : cosetNonzeroOrbits N (q ^ j),
        TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u x.1)) C.1 *
          star (TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u o)) C.1) *
          (Ψ x.1).character (q ^ j) := by
  classical
  obtain ⟨g, hg⟩ := ConjClasses.exists_rep C.1
  have hC_eq : C.1 = ConjClasses.mk g := hg.symm
  have hg_coset : g ∈ (q ^ j) • (N : Set G) :=
    (mem_cosetConjClasses_iff_subset N (q ^ j) C.1).mp C.2 (hg ▸ ConjClasses.mem_carrier_mk)
  obtain ⟨n, hn, rfl⟩ := Set.mem_smul_set.mp hg_coset
  rw [hC_eq, TauCeti.ClassFunction.toConjClasses_mk]
  dsimp only [starMulCharClassFun, smul_eq_mul]
  rw [TauCeti.ClassFunction.toConjClasses_mk, irrepClassFunction_apply, hdec, Finset.mul_sum]
  have hsplit :
      (∑ o' : IrrepOrbit G N,
          star ((u o).1 (q ^ j * n)) * ((Ψ o').character (q ^ j * n) * (u o').1 (q ^ j * n))) =
        ∑ o' ∈ Finset.univ.filter (· ∈ cosetNonzeroOrbits N (q ^ j)),
          star ((u o).1 (q ^ j * n)) * ((Ψ o').character (q ^ j * n) * (u o').1 (q ^ j * n)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ cosetNonzeroOrbits N (q ^ j))]
    have hzero :
        (∑ o' ∈ Finset.univ.filter (· ∉ cosetNonzeroOrbits N (q ^ j)),
            star ((u o).1 (q ^ j * n)) *
              ((Ψ o').character (q ^ j * n) * (u o').1 (q ^ j * n))) = 0 := by
      refine Finset.sum_eq_zero fun o' ho' ↦ ?_
      have hnot : o' ∉ cosetNonzeroOrbits N (q ^ j) := (Finset.mem_filter.mp ho').2
      have hu0 : (u o').1 (q ^ j * n) = 0 := by
        by_contra hne
        apply hnot
        rw [← hu o', mk_mem_cosetNonzeroOrbits_iff]
        exact ⟨q ^ j * n, Set.mem_smul_set.mpr ⟨n, hn, rfl⟩, hne⟩
      rw [hu0, mul_zero, mul_zero]
    rw [hzero, add_zero]
  rw [hsplit]
  refine (Finset.sum_bij (fun x : cosetNonzeroOrbits N (q ^ j) ↦ fun _ ↦ x.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun o' ho' ↦ ⟨⟨o', (Finset.mem_filter.mp ho').2⟩, Finset.mem_univ _, rfl⟩)
    fun x _ ↦ ?_).symm
  have hΨ_const : (Ψ x.1).character (q ^ j * n) = (Ψ x.1).character (q ^ j) := by
    have hn1 : (Ψ x.1).ρ n = 1 := MonoidHom.mem_ker.mp (hker x.1 hn)
    change LinearMap.trace ℂ (Ψ x.1).V ((Ψ x.1).ρ (q ^ j * n)) =
      LinearMap.trace ℂ (Ψ x.1).V ((Ψ x.1).ρ (q ^ j))
    rw [map_mul, hn1, mul_one]
  rw [hΨ_const, TauCeti.ClassFunction.toConjClasses_mk, irrepClassFunction_apply]
  ring

private theorem coset_inversion_term_eq [Finite G] {N : Subgroup G} [N.Normal]
    (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G)
    (Θ : FDRep ℂ G) (Ψ : IrrepOrbit G N → FDRep ℂ G) (o : IrrepOrbit G N) (q : G) (j : ℕ)
    (ho_mem : o ∈ cosetNonzeroOrbits N (q ^ j)) [Fintype (cosetNonzeroOrbits N (q ^ j))]
    (hdecC : ∀ C : cosetConjClasses N (q ^ j),
      TauCeti.ClassFunction.toConjClasses (starMulCharClassFun u o Θ) C.1 =
        ∑ x : cosetNonzeroOrbits N (q ^ j),
          TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u x.1)) C.1 *
            star (TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u o)) C.1) *
            (Ψ x.1).character (q ^ j))
    (C : cosetConjClasses N (q ^ j)) :
    (orbitCard o : ℂ) * (Nat.card G : ℂ)⁻¹ *
        ((Nat.card C.1.carrier : ℂ) *
          TauCeti.ClassFunction.toConjClasses (starMulCharClassFun u o Θ) C.1) =
      ∑ x : cosetNonzeroOrbits N (q ^ j),
        (Real.sqrt (orbitCard o : ℝ) : ℂ) * (Real.sqrt (orbitCard x.1 : ℝ) : ℂ)⁻¹ *
          (cosetCharacterMatrix (q ^ j) (fun x ↦ u x.1) x C *
            (cosetCharacterMatrix (q ^ j) (fun x ↦ u x.1))ᴴ C ⟨o, ho_mem⟩) *
          (Ψ x.1).character (q ^ j) := by
  rw [hdecC C, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.conjTranspose_apply, cosetCharacterMatrix_apply, cosetCharacterMatrix_apply]
  have hC_nn : (0 : ℝ) ≤ Nat.card C.1.carrier := Nat.cast_nonneg _
  have hG_pos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have horb_o_pos : (0 : ℝ) < orbitCard o := Nat.cast_pos.mpr (orbitCard_pos o)
  have horb_x_pos : (0 : ℝ) < orbitCard x.1 := Nat.cast_pos.mpr (orbitCard_pos x.1)
  have hsqrt_x :
      (Real.sqrt (orbitCard x.1 : ℝ) : ℂ)⁻¹ *
          (Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard x.1 : ℝ)) / Nat.card G) : ℂ) =
        (Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) : ℂ) := by
    have hsq :
        (Real.sqrt (orbitCard x.1 : ℝ))⁻¹ *
            Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard x.1 : ℝ)) / Nat.card G) =
          Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) := by
      rw [show ((Nat.card C.1.carrier : ℝ) * (orbitCard x.1 : ℝ)) / Nat.card G =
          ((Nat.card C.1.carrier : ℝ) / Nat.card G) * (orbitCard x.1 : ℝ) from by ring,
        Real.sqrt_mul (div_nonneg hC_nn hG_pos.le)]
      have hne : Real.sqrt (orbitCard x.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr horb_x_pos).ne'
      rw [mul_comm (Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G)),
        ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    exact_mod_cast hsq
  have hsqrt_o :
      (Real.sqrt (orbitCard o : ℝ) : ℂ) *
          star (Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard o : ℝ)) / Nat.card G) : ℂ) =
        (orbitCard o : ℂ) * (Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) : ℂ) := by
    have hst :
        star (Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard o : ℝ)) / Nat.card G) : ℂ) =
          (Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard o : ℝ)) / Nat.card G) : ℂ) := by
      simp
    have hsq :
        Real.sqrt (orbitCard o : ℝ) *
            Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard o : ℝ)) / Nat.card G) =
          (orbitCard o : ℝ) * Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) := by
      rw [show ((Nat.card C.1.carrier : ℝ) * (orbitCard o : ℝ)) / Nat.card G =
          ((Nat.card C.1.carrier : ℝ) / Nat.card G) * (orbitCard o : ℝ) from by ring,
        Real.sqrt_mul (div_nonneg hC_nn hG_pos.le)]
      calc
        Real.sqrt (orbitCard o : ℝ) *
            (Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) *
              Real.sqrt (orbitCard o : ℝ)) =
            (Real.sqrt (orbitCard o : ℝ) * Real.sqrt (orbitCard o : ℝ)) *
              Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) := by ring
        _ = (orbitCard o : ℝ) * Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) := by
            rw [Real.mul_self_sqrt horb_o_pos.le]
    rw [hst]
    exact_mod_cast hsq
  have hsq_CG :
      (Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) : ℂ) *
          (Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) : ℂ) =
        (Nat.card G : ℂ)⁻¹ * (Nat.card C.1.carrier : ℂ) := by
    have hsq :
        Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) *
            Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) =
          (Nat.card G : ℝ)⁻¹ * (Nat.card C.1.carrier : ℝ) := by
      rw [Real.mul_self_sqrt (div_nonneg hC_nn hG_pos.le)]
      ring
    rw [← Complex.ofReal_mul, hsq]
    push_cast
    rfl
  calc
    (orbitCard o : ℂ) * (Nat.card G : ℂ)⁻¹ *
        ((Nat.card C.1.carrier : ℂ) *
          (TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u x.1)) C.1 *
            star (TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u o)) C.1) *
            (Ψ x.1).character (q ^ j))) =
        (orbitCard o : ℂ) * ((Nat.card G : ℂ)⁻¹ * (Nat.card C.1.carrier : ℂ)) *
          TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u x.1)) C.1 *
          star (TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u o)) C.1) *
          (Ψ x.1).character (q ^ j) := by ring
    _ = (Real.sqrt (orbitCard o : ℝ) : ℂ) * (Real.sqrt (orbitCard x.1 : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard x.1 : ℝ)) / Nat.card G) : ℂ) *
            TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u x.1)) C.1 *
            star ((Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard o : ℝ)) /
              Nat.card G) : ℂ) *
              TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u o)) C.1)) *
          (Ψ x.1).character (q ^ j) := by
      rw [star_mul']
      calc
        (orbitCard o : ℂ) * ((Nat.card G : ℂ)⁻¹ * (Nat.card C.1.carrier : ℂ)) *
            TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u x.1)) C.1 *
            star (TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u o)) C.1) *
            (Ψ x.1).character (q ^ j) =
            ((orbitCard o : ℂ) * (Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) : ℂ)) *
              (Real.sqrt ((Nat.card C.1.carrier : ℝ) / Nat.card G) : ℂ) *
              TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u x.1)) C.1 *
              star (TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u o)) C.1) *
              (Ψ x.1).character (q ^ j) := by rw [← hsq_CG]; ring
        _ = ((Real.sqrt (orbitCard o : ℝ) : ℂ) *
              star (Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard o : ℝ)) /
                Nat.card G) : ℂ)) *
              ((Real.sqrt (orbitCard x.1 : ℝ) : ℂ)⁻¹ *
                (Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard x.1 : ℝ)) /
                  Nat.card G) : ℂ)) *
              TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u x.1)) C.1 *
              star (TauCeti.ClassFunction.toConjClasses (irrepClassFunction (u o)) C.1) *
              (Ψ x.1).character (q ^ j) := by rw [hsqrt_o, hsqrt_x]
        _ = _ := by ring

/-- Subgroup-sum inversion formula: for `G / N` cyclic generated by `qN`, any orbit
representative decomposition `Θ = ∑_[ρ] Ψ_ρ ⊗ ρ`, and any `d : ℕ`,
`Ψ_ρ(q^{d m_ρ}) = (#N * m_ρ)⁻¹ * ∑_{n ∈ N} conj(ρ(q^{d m_ρ} n)) * Θ(q^{d m_ρ} n)`. -/
theorem inversion_formula_eval_pow_subgroup [Finite G] {N : Subgroup G} [N.Normal] [Fintype N]
    {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤)
    [Fintype (IrrepOrbit G N)] (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G)
    (hu : ∀ o, (Quotient.mk'' (u o) : IrrepOrbit G N) = o) (Θ : FDRep ℂ G)
    {Ψ : IrrepOrbit G N → FDRep ℂ G} (hker : ∀ o, N ≤ (Ψ o).ρ.ker)
    (hdec : Θ.character = fun g ↦ ∑ o : IrrepOrbit G N, (Ψ o).character g * (u o).1 g)
    (o : IrrepOrbit G N) (d : ℕ) :
    (Ψ o).character (q ^ (d * stabCard N (u o))) =
      ((Nat.card N : ℂ) * (stabCard N (u o) : ℂ))⁻¹ *
        ∑ n : N,
          star ((u o).1 (q ^ (d * stabCard N (u o)) * n)) *
            Θ.character (q ^ (d * stabCard N (u o)) * n) := by
  classical
  have : IsMulCommutative (G ⧸ N) := isMulCommutative_of_zpowers_eq_top hq
  let m := stabCard N (u o)
  let j := d * m
  have ho_mem : o ∈ cosetNonzeroOrbits N (q ^ j) :=
    mem_cosetNonzeroOrbits_pow_stabCard hu q o d
  let o₀ : cosetNonzeroOrbits N (q ^ j) := ⟨o, ho_mem⟩
  let rep : cosetNonzeroOrbits N (q ^ j) → TauCeti.irreducibleCharacters ℂ G := fun x ↦ u x.1
  have hrep : ∀ x, (Quotient.mk'' (rep x) : IrrepOrbit G N) = x.1 := fun x ↦ hu x.1
  let _ : Fintype (cosetConjClasses N (q ^ j)) := Fintype.ofFinite _
  let _ : Fintype (cosetNonzeroOrbits N (q ^ j)) := Fintype.ofFinite _
  have hprod_card :
      (Nat.card N : ℂ) * (m : ℂ) * (orbitCard o : ℂ) = (Nat.card G : ℂ) := by
    have h1 : orbitCard o * m = N.index := by
      simpa [m, hu o] using orbitCard_mul_stabCard (N := N) (u o)
    have h2 : Nat.card N * m * orbitCard o = Nat.card G := by
      calc
        Nat.card N * m * orbitCard o = Nat.card N * (orbitCard o * m) := by ring
        _ = Nat.card N * N.index := by rw [h1]
        _ = Nat.card G := Subgroup.card_mul_index N
    exact_mod_cast h2
  have hNm_ne : (Nat.card N : ℂ) * (m : ℂ) ≠ 0 := by
    have hm_pos : 0 < m := stabCard_pos N (u o)
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr hm_pos.ne')
  have horb_ne : (orbitCard o : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orbitCard_pos o).ne'
  have hinv_eq : ((Nat.card N : ℂ) * (m : ℂ))⁻¹ = (orbitCard o : ℂ) * (Nat.card G : ℂ)⁻¹ := by
    rw [← hprod_card]
    field_simp
  have hdecC (C : cosetConjClasses N (q ^ j)) :=
    toConjClasses_starMulCharClassFun_eq hu Θ hker hdec o q j C
  rw [sum_subgroup_star_mul_char_eq_sum_cosetConjClasses u Θ o q j, show stabCard N (u o) = m
    from rfl, hinv_eq, Finset.mul_sum,
    Finset.sum_congr rfl fun C _ ↦ coset_inversion_term_eq u Θ Ψ o q j ho_mem hdecC C,
    Finset.sum_comm]
  have hunitary := cosetCharacterMatrix_mul_conjTranspose N hrep (q := q ^ j)
  have hrow (x : cosetNonzeroOrbits N (q ^ j)) :
      (∑ C : cosetConjClasses N (q ^ j),
          (Real.sqrt (orbitCard o : ℝ) : ℂ) * (Real.sqrt (orbitCard x.1 : ℝ) : ℂ)⁻¹ *
            (cosetCharacterMatrix (q ^ j) rep x C *
              (cosetCharacterMatrix (q ^ j) rep)ᴴ C o₀) *
            (Ψ x.1).character (q ^ j)) =
        (Real.sqrt (orbitCard o : ℝ) : ℂ) * (Real.sqrt (orbitCard x.1 : ℝ) : ℂ)⁻¹ *
          (if x = o₀ then 1 else 0) * (Ψ x.1).character (q ^ j) := by
    have hent :
        (∑ C : cosetConjClasses N (q ^ j),
            cosetCharacterMatrix (q ^ j) rep x C * (cosetCharacterMatrix (q ^ j) rep)ᴴ C o₀) =
          if x = o₀ then 1 else 0 := by
      have hM := congrArg (fun M ↦ M x o₀) hunitary
      simpa [Matrix.mul_apply, Matrix.one_apply] using hM
    calc
      (∑ C : cosetConjClasses N (q ^ j),
          (Real.sqrt (orbitCard o : ℝ) : ℂ) * (Real.sqrt (orbitCard x.1 : ℝ) : ℂ)⁻¹ *
            (cosetCharacterMatrix (q ^ j) rep x C *
              (cosetCharacterMatrix (q ^ j) rep)ᴴ C o₀) *
            (Ψ x.1).character (q ^ j)) =
          (Real.sqrt (orbitCard o : ℝ) : ℂ) * (Real.sqrt (orbitCard x.1 : ℝ) : ℂ)⁻¹ *
            (∑ C : cosetConjClasses N (q ^ j),
              cosetCharacterMatrix (q ^ j) rep x C *
                (cosetCharacterMatrix (q ^ j) rep)ᴴ C o₀) *
            (Ψ x.1).character (q ^ j) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by rw [hent]
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x, Finset.sum_eq_single o₀]
  · simp only [↓reduceIte, mul_one]
    have hne : (Real.sqrt (orbitCard o : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (orbitCard_pos o))).ne'
    change (Ψ o).character (q ^ j) =
      (Real.sqrt (orbitCard o : ℝ) : ℂ) * (Real.sqrt (orbitCard o : ℝ) : ℂ)⁻¹ *
        (Ψ o).character (q ^ j)
    rw [mul_inv_cancel₀ hne, one_mul]
  · intro x _ hne
    rw [ite_eq_right hne, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ o₀) h

/-- Coset-filter inversion formula: for `G / N` cyclic generated by `qN`, any orbit
representative decomposition `Θ = ∑_[ρ] Ψ_ρ ⊗ ρ`, and any `d : ℕ`,
`Ψ_ρ(q^{d m_ρ}) = (#N * m_ρ)⁻¹ * ∑_{g ∈ q^{d m_ρ} N} conj(ρ(g)) * Θ(g)`. -/
theorem inversion_formula_eval_pow [Fintype G] {N : Subgroup G} [N.Normal]
    {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤)
    [Fintype (IrrepOrbit G N)] (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G)
    (hu : ∀ o, (Quotient.mk'' (u o) : IrrepOrbit G N) = o) (Θ : FDRep ℂ G)
    {Ψ : IrrepOrbit G N → FDRep ℂ G} (hker : ∀ o, N ≤ (Ψ o).ρ.ker)
    (hdec : Θ.character = fun g ↦ ∑ o : IrrepOrbit G N, (Ψ o).character g * (u o).1 g)
    (o : IrrepOrbit G N) (d : ℕ)
    [DecidablePred fun g : G ↦ g ∈ (q ^ (d * stabCard N (u o))) • (N : Set G)] :
    (Ψ o).character (q ^ (d * stabCard N (u o))) =
      ((Nat.card N : ℂ) * (stabCard N (u o) : ℂ))⁻¹ *
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∈ (q ^ (d * stabCard N (u o))) • (N : Set G)),
          star ((u o).1 g) * Θ.character g := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  rw [inversion_formula_eval_pow_subgroup hq u hu Θ hker hdec o d]
  congr 1
  refine Finset.sum_bij (fun n _ ↦ q ^ (d * stabCard N (u o)) * (n : G))
    (fun n _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Set.mem_smul_set.mpr ⟨n.1, n.2, rfl⟩⟩)
    (fun n₁ _ n₂ _ h ↦ Subtype.ext (mul_left_cancel h))
    (fun g hg ↦ by
      obtain ⟨n, hn, rfl⟩ := Set.mem_smul_set.mp (Finset.mem_filter.mp hg).2
      exact ⟨⟨n, hn⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

end PartThree

/-! ### Power-sum determination and root independence -/

section PartFour

variable {G : Type*} [Group G]

/-- Newton/Vandermonde power-sum uniqueness: a multiset of `ℂˣ` of cardinality at most `B` is
uniquely determined by its power sums `∑ λ^d` for `1 ≤ d ≤ B`. -/
theorem multiset_units_eq_of_sum_pow_eq {B : ℕ} {s₁ s₂ : Multiset ℂˣ}
    (hs₁ : s₁.card ≤ B) (hs₂ : s₂.card ≤ B)
    (hpow : ∀ d : ℕ, 1 ≤ d → d ≤ B →
      (s₁.map fun lam : ℂˣ ↦ (lam : ℂ) ^ d).sum =
        (s₂.map fun lam : ℂˣ ↦ (lam : ℂ) ^ d).sum) :
    s₁ = s₂ := by
  classical
  let l₁ := s₁.toList
  let l₂ := s₂.toList
  have hl₁ : l₁.length ≤ B := by simpa [l₁] using hs₁
  have hl₂ : l₂.length ≤ B := by simpa [l₂] using hs₂
  let pad (l : List ℂˣ) : Fin B → ℂ := fun i ↦
    if h : (i : ℕ) < l.length then (l[i] : ℂ) else 0
  let A₁ : Matrix (Fin B) (Fin B) ℂ := Matrix.diagonal (pad l₁)
  let A₂ : Matrix (Fin B) (Fin B) ℂ := Matrix.diagonal (pad l₂)
  have htrace (s : Multiset ℂˣ) (hs : s.toList.length ≤ B) {d : ℕ} (hd : 1 ≤ d) :
      ((Matrix.diagonal (pad s.toList)) ^ d).trace =
        (s.map fun lam : ℂˣ ↦ (lam : ℂ) ^ d).sum := by
    rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
    have hsum_range :
        (∑ i : Fin B, (pad s.toList ^ d) i) =
          ∑ i ∈ Finset.range B,
            if h : i < s.toList.length then (s.toList[i] : ℂ) ^ d else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.pow_apply]
      dsimp only [pad]
      split_ifs with hi
      · rfl
      · exact zero_pow (Nat.pos_iff_ne_zero.mp hd)
    have hsum_take :
        (∑ i ∈ Finset.range B,
            if h : i < s.toList.length then (s.toList[i] : ℂ) ^ d else 0) =
          ∑ i ∈ Finset.range s.toList.length,
            if h : i < s.toList.length then (s.toList[i] : ℂ) ^ d else 0 := by
      rw [← Finset.sum_range_add_sum_Ico _ hs]
      have hzero :
          (∑ i ∈ Finset.Ico s.toList.length B,
              if h : i < s.toList.length then (s.toList[i] : ℂ) ^ d else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [dite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1)]
      rw [hzero, add_zero]
    rw [hsum_range, hsum_take]
    have hsum_fin :
        (∑ i ∈ Finset.range s.toList.length,
            if h : i < s.toList.length then (s.toList[i] : ℂ) ^ d else 0) =
          ∑ i : Fin s.toList.length, (s.toList[i] : ℂ) ^ d := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ dite_eq_left i.isLt
    rw [hsum_fin, Fin.sum_univ_def, ← List.ofFn_eq_map]
    have hlist :
        (List.ofFn fun i : Fin s.toList.length ↦ (s.toList[i] : ℂ) ^ d) =
          s.toList.map fun lam : ℂˣ ↦ (lam : ℂ) ^ d := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp
    rw [hlist, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have hchar : A₁.charpoly = A₂.charpoly :=
    Matrix.charpoly_eq_of_trace_pow_eq (R := ℂ) rfl fun j hj hjB ↦ by
      rw [Fintype.card_fin] at hjB
      rw [htrace s₁ hl₁ hj, htrace s₂ hl₂ hj]
      exact hpow j hj hjB
  have hroots : A₁.charpoly.roots = A₂.charpoly.roots := congrArg Polynomial.roots hchar
  have hroots_eq (l : List ℂˣ) :
      (Matrix.diagonal (pad l)).charpoly.roots = ↑(List.ofFn (pad l)) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_def, ← List.ofFn_eq_map]
    have hcomp :
        (List.ofFn fun i : Fin B ↦ Polynomial.X - Polynomial.C (pad l i)) =
          (List.ofFn (pad l)).map fun a : ℂ ↦ Polynomial.X - Polynomial.C a := by
      rw [List.map_ofFn]
      rfl
    rw [hcomp, ← Multiset.prod_coe, ← Multiset.map_coe, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hroots_eq l₁, hroots_eq l₂] at hroots
  have hpad_list (l : List ℂˣ) (hl : l.length ≤ B) :
      List.ofFn (pad l) = l.map Units.val ++ List.replicate (B - l.length) (0 : ℂ) := by
    refine List.ext_getElem (by simp [hl]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_append]
    split_ifs with hlt
    · have hlt' : i < l.length := by simpa using hlt
      dsimp only [pad]
      rw [dite_eq_left hlt', List.getElem_map]
      rfl
    · have hge : ¬ i < l.length := by simpa using hlt
      dsimp only [pad]
      rw [dite_eq_right hge, List.getElem_replicate]
  have hfilt (s : Multiset ℂˣ) (hs : s.toList.length ≤ B) :
      Multiset.filter (· ≠ (0 : ℂ)) (↑(List.ofFn (pad s.toList)) : Multiset ℂ) =
        s.map Units.val := by
    rw [hpad_list s.toList hs, ← Multiset.coe_add, Multiset.filter_add]
    have hnz : Multiset.filter (· ≠ (0 : ℂ)) (s.toList.map Units.val : Multiset ℂ) =
        s.map Units.val := by
      rw [← Multiset.map_coe, Multiset.coe_toList]
      refine Multiset.filter_eq_self.mpr fun z hz ↦ ?_
      obtain ⟨lam, -, rfl⟩ := Multiset.mem_map.mp hz
      exact lam.ne_zero
    have hz : Multiset.filter (· ≠ (0 : ℂ))
        (List.replicate (B - s.toList.length) (0 : ℂ) : Multiset ℂ) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro x hx
      rw [Multiset.mem_coe, List.mem_replicate] at hx
      simp [hx.2]
    rw [hnz, hz, add_zero]
  have hfilt_eq := congrArg (Multiset.filter (· ≠ (0 : ℂ))) hroots
  rw [hfilt s₁ hl₁, hfilt s₂ hl₂] at hfilt_eq
  exact Multiset.map_injective Units.val_injective hfilt_eq

/-- Bounded power-sum determination: if `dim Ψ₁, dim Ψ₂ ≤ B` with `N ≤ ker Ψ₁, ker Ψ₂` and
`Ψ₁(q^{d m_ρ}) = Ψ₂(q^{d m_ρ})` for `1 ≤ d ≤ B`, then `Ψ₁ ⊗ ρ = Ψ₂ ⊗ ρ`. -/
theorem mul_irrep_eq_of_eval_pow_le [Finite G] {N : Subgroup G} [N.Normal]
    {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤)
    (ρ : TauCeti.irreducibleCharacters ℂ G) {Ψ₁ Ψ₂ : FDRep ℂ G}
    (hker₁ : N ≤ Ψ₁.ρ.ker) (hker₂ : N ≤ Ψ₂.ρ.ker)
    {B : ℕ} (hdim₁ : Module.finrank ℂ Ψ₁ ≤ B) (hdim₂ : Module.finrank ℂ Ψ₂ ≤ B)
    (hpow : ∀ d : ℕ, 1 ≤ d → d ≤ B →
      Ψ₁.character (q ^ (d * stabCard N ρ)) = Ψ₂.character (q ^ (d * stabCard N ρ))) :
    (fun g ↦ Ψ₁.character g * ρ.1 g) = fun g ↦ Ψ₂.character g * ρ.1 g := by
  classical
  have : IsMulCommutative (G ⧸ N) := isMulCommutative_of_zpowers_eq_top hq
  obtain ⟨l₁, ⟨e₁⟩⟩ := exists_iso_diagQuotientRep N Ψ₁ hker₁
  obtain ⟨l₂, ⟨e₂⟩⟩ := exists_iso_diagQuotientRep N Ψ₂ hker₂
  let m := stabCard N ρ
  let s₁ : Multiset ℂˣ :=
    (l₁ : Multiset (QuotientDual N)).map fun χ ↦ (χ (QuotientGroup.mk q)) ^ m
  let s₂ : Multiset ℂˣ :=
    (l₂ : Multiset (QuotientDual N)).map fun χ ↦ (χ (QuotientGroup.mk q)) ^ m
  have hs₁ : s₁.card ≤ B := by
    simpa [s₁, finrank_eq_length_of_iso_diagQuotientRep N e₁] using hdim₁
  have hs₂ : s₂.card ≤ B := by
    simpa [s₂, finrank_eq_length_of_iso_diagQuotientRep N e₂] using hdim₂
  have hs_eval (l : List (QuotientDual N)) {Ψ : FDRep ℂ G} (e : Ψ ≅ diagQuotientRep N l)
      (d : ℕ) :
      (((l : Multiset (QuotientDual N)).map
          (fun χ ↦ (χ (QuotientGroup.mk q)) ^ m)).map fun lam : ℂˣ ↦ (lam : ℂ) ^ d).sum =
        Ψ.character (q ^ (d * m)) := by
    rw [FDRep.char_iso e, character_diagQuotientRep, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun χ _ ↦ ?_
    simp only [Function.comp_def, QuotientGroup.mk_pow, map_pow, Units.val_pow_eq_pow_val]
    rw [← pow_mul, mul_comm m d]
  have hs_eq : s₁ = s₂ := by
    refine multiset_units_eq_of_sum_pow_eq hs₁ hs₂ fun d hd hdB ↦ ?_
    rw [hs_eval l₁ e₁ d, hs_eval l₂ e₂ d]
    exact hpow d hd hdB
  have hrel_pow := multiset_rel_of_map_eq
    (fun χ : QuotientDual N ↦ (χ (QuotientGroup.mk q)) ^ m) hs_eq
  have hrel_smul :
      Multiset.Rel (fun χ₁ χ₂ : QuotientDual N ↦ χ₁ • ρ = χ₂ • ρ) l₁ l₂ := by
    refine hrel_pow.mono fun χ₁ _ χ₂ _ hχ ↦ ?_
    rw [smul_irrep_eq_iff_pow_stabCard_eq_one hq ρ]
    have hgen : ∀ x : G ⧸ N, x ∈ Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) := fun x ↦
      hq ▸ Subgroup.mem_top x
    refine (MonoidHom.eq_iff_eq_on_generator hgen ((χ₁ * χ₂⁻¹) ^ stabCard N ρ) 1).mpr ?_
    rw [MonoidHom.pow_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply,
      mul_pow, inv_pow, mul_inv_eq_one]
    exact hχ
  have hmap_smul := multiset_map_eq_of_rel (· • ρ) hrel_smul
  have hf₁ := classFunction_mul_irrep_of_diagQuotientRep N e₁ ρ
  have hf₂ := classFunction_mul_irrep_of_diagQuotientRep N e₂ ρ
  rw [← hf₁, ← hf₂]
  funext g
  let eval : TauCeti.ClassFunction ℂ G →+ ℂ :=
    { toFun := fun h ↦ h.1 g
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change eval ((l₁.map fun χ : QuotientDual N ↦ irrepClassFunction (χ • ρ)).sum) =
    eval ((l₂.map fun χ : QuotientDual N ↦ irrepClassFunction (χ • ρ)).sum)
  rw [map_list_sum, map_list_sum]
  have heval_list (l : List (QuotientDual N)) :
      ((l.map fun χ : QuotientDual N ↦ irrepClassFunction (χ • ρ)).map eval).sum =
        (((l : Multiset (QuotientDual N)).map (· • ρ)).map
          fun τ : TauCeti.irreducibleCharacters ℂ G ↦ τ.1 g).sum := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, ← Multiset.map_coe, Multiset.map_map,
      Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun χ _ ↦ ?_
    simp [eval]
  rw [heval_list l₁, heval_list l₂, hmap_smul]

/-- Unbounded power-sum determination: `Ψ_ρ ⊗ ρ` is uniquely determined by the character values
`Ψ_ρ(q^{d m_ρ})` for `d ≥ 0`. -/
theorem mul_irrep_eq_of_eval_pow_eq [Finite G] {N : Subgroup G} [N.Normal]
    {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤)
    (ρ : TauCeti.irreducibleCharacters ℂ G) {Ψ₁ Ψ₂ : FDRep ℂ G}
    (hker₁ : N ≤ Ψ₁.ρ.ker) (hker₂ : N ≤ Ψ₂.ρ.ker)
    (hpow : ∀ d : ℕ,
      Ψ₁.character (q ^ (d * stabCard N ρ)) = Ψ₂.character (q ^ (d * stabCard N ρ))) :
    (fun g ↦ Ψ₁.character g * ρ.1 g) = fun g ↦ Ψ₂.character g * ρ.1 g :=
  mul_irrep_eq_of_eval_pow_le hq ρ hker₁ hker₂
    (le_max_left (Module.finrank ℂ Ψ₁) (Module.finrank ℂ Ψ₂))
    (le_max_right (Module.finrank ℂ Ψ₁) (Module.finrank ℂ Ψ₂))
    fun d _ _ ↦ hpow d

/-- Unique eigenvalue `m_ρ`-th power multiset: whenever `dim Ψ ≤ B` and `N ≤ ker Ψ`, there is a
unique multiset `s : Multiset ℂˣ` with `s.card ≤ B` satisfying
`∑_{λ ∈ s} λ^d = Ψ(q^{d m_ρ})` for `1 ≤ d ≤ B`. -/
theorem existsUnique_eigenvalue_pow_multiset [Finite G] {N : Subgroup G} [N.Normal]
    {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤)
    (ρ : TauCeti.irreducibleCharacters ℂ G) {Ψ : FDRep ℂ G} (hker : N ≤ Ψ.ρ.ker)
    {B : ℕ} (hdim : Module.finrank ℂ Ψ ≤ B) :
    ∃! s : Multiset ℂˣ, s.card ≤ B ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ B →
        (s.map fun lam : ℂˣ ↦ (lam : ℂ) ^ d).sum = Ψ.character (q ^ (d * stabCard N ρ)) := by
  classical
  have : IsMulCommutative (G ⧸ N) := isMulCommutative_of_zpowers_eq_top hq
  obtain ⟨l, ⟨e⟩⟩ := exists_iso_diagQuotientRep N Ψ hker
  let s : Multiset ℂˣ :=
    (l : Multiset (QuotientDual N)).map fun χ ↦ (χ (QuotientGroup.mk q)) ^ stabCard N ρ
  refine ⟨s, ⟨?_, fun d _ _ ↦ ?_⟩, fun s' ⟨hs'_card, hs'_sum⟩ ↦ ?_⟩
  · simpa [s, finrank_eq_length_of_iso_diagQuotientRep N e] using hdim
  · rw [FDRep.char_iso e, character_diagQuotientRep, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun χ _ ↦ ?_
    simp only [Function.comp_def, QuotientGroup.mk_pow, map_pow, Units.val_pow_eq_pow_val]
    rw [← pow_mul, mul_comm (stabCard N ρ) d]
  · refine multiset_units_eq_of_sum_pow_eq hs'_card
      (by simpa [s, finrank_eq_length_of_iso_diagQuotientRep N e] using hdim)
      fun d hd hdB ↦ ?_
    rw [hs'_sum d hd hdB, FDRep.char_iso e, character_diagQuotientRep, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun χ _ ↦ ?_
    simp only [Function.comp_def, QuotientGroup.mk_pow, map_pow, Units.val_pow_eq_pow_val]
    rw [← pow_mul, mul_comm (stabCard N ρ) d]

/-- Root-sum formula: for the unique `s : Multiset ℂˣ` satisfying the power-sum system for `Ψ`,
there exists a multiset `μs : Multiset ℂˣ` of `m_ρ`-th roots of `s` whose sum equals `Ψ(q)`. -/
theorem exists_roots_sum_eq_character_apply [Finite G] {N : Subgroup G} [N.Normal]
    {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤)
    (ρ : TauCeti.irreducibleCharacters ℂ G) {Ψ : FDRep ℂ G} (hker : N ≤ Ψ.ρ.ker)
    {B : ℕ} (hdim : Module.finrank ℂ Ψ ≤ B) {s : Multiset ℂˣ} (hs_card : s.card ≤ B)
    (hs_sum : ∀ d : ℕ, 1 ≤ d → d ≤ B →
      (s.map fun lam : ℂˣ ↦ (lam : ℂ) ^ d).sum = Ψ.character (q ^ (d * stabCard N ρ))) :
    ∃ μs : Multiset ℂˣ,
      μs.map (· ^ stabCard N ρ) = s ∧
        (μs.map fun μ : ℂˣ ↦ (μ : ℂ)).sum = Ψ.character q := by
  classical
  have : IsMulCommutative (G ⧸ N) := isMulCommutative_of_zpowers_eq_top hq
  obtain ⟨l, ⟨e⟩⟩ := exists_iso_diagQuotientRep N Ψ hker
  obtain ⟨s₀, -, hs₀_uniq⟩ := existsUnique_eigenvalue_pow_multiset hq ρ hker hdim
  let μs : Multiset ℂˣ := (l : Multiset (QuotientDual N)).map fun χ ↦ χ (QuotientGroup.mk q)
  have hs_l : μs.map (· ^ stabCard N ρ) = s₀ := by
    refine hs₀_uniq _ ⟨?_, fun d _ _ ↦ ?_⟩
    · simpa [μs, finrank_eq_length_of_iso_diagQuotientRep N e] using hdim
    · rw [FDRep.char_iso e, character_diagQuotientRep, Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun χ _ ↦ ?_
      simp only [Function.comp_def, QuotientGroup.mk_pow, map_pow, Units.val_pow_eq_pow_val]
      rw [← pow_mul, mul_comm (stabCard N ρ) d]
  have hs_eq : s = s₀ := hs₀_uniq s ⟨hs_card, hs_sum⟩
  refine ⟨μs, hs_eq ▸ hs_l, ?_⟩
  rw [FDRep.char_iso e, character_diagQuotientRep, Multiset.map_map]
  rfl

/-- Root independence (eigenvalue-multiset form): any two representations `Ψ₁, Ψ₂` trivial on `N`
whose `charpoly` root multisets at `q` have the same `m_ρ`-th powers satisfy `Ψ₁ ⊗ ρ = Ψ₂ ⊗ ρ`. -/
theorem mul_irrep_eq_of_charpoly_roots_pow_eq [Finite G] {N : Subgroup G} [N.Normal]
    {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤)
    (ρ : TauCeti.irreducibleCharacters ℂ G) {Ψ₁ Ψ₂ : FDRep ℂ G}
    (hker₁ : N ≤ Ψ₁.ρ.ker) (hker₂ : N ≤ Ψ₂.ρ.ker)
    (hroots :
      (LinearMap.charpoly (Ψ₁.ρ q)).roots.map (· ^ stabCard N ρ) =
        (LinearMap.charpoly (Ψ₂.ρ q)).roots.map (· ^ stabCard N ρ)) :
    (fun g ↦ Ψ₁.character g * ρ.1 g) = fun g ↦ Ψ₂.character g * ρ.1 g := by
  classical
  have : IsMulCommutative (G ⧸ N) := isMulCommutative_of_zpowers_eq_top hq
  obtain ⟨l₁, ⟨e₁⟩⟩ := exists_iso_diagQuotientRep N Ψ₁ hker₁
  obtain ⟨l₂, ⟨e₂⟩⟩ := exists_iso_diagQuotientRep N Ψ₂ hker₂
  rw [charpoly_of_iso e₁ q, charpoly_of_iso e₂ q, roots_charpoly_diagQuotientRep,
    roots_charpoly_diagQuotientRep] at hroots
  have hroots' :
      ((l₁ : Multiset (QuotientDual N)).map
          fun χ : QuotientDual N ↦ ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ) ^ stabCard N ρ) =
        ((l₂ : Multiset (QuotientDual N)).map
          fun χ : QuotientDual N ↦ ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ) ^ stabCard N ρ) := by
    simpa only [Multiset.map_map, Function.comp_def] using hroots
  have hrel_val := multiset_rel_of_map_eq
    (fun χ : QuotientDual N ↦ ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ) ^ stabCard N ρ) hroots'
  have hrel_smul :
      Multiset.Rel (fun χ₁ χ₂ : QuotientDual N ↦ χ₁ • ρ = χ₂ • ρ) l₁ l₂ := by
    refine hrel_val.mono fun χ₁ _ χ₂ _ hχ ↦ ?_
    rw [smul_irrep_eq_iff_pow_stabCard_eq_one hq ρ]
    have hgen : ∀ x : G ⧸ N, x ∈ Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) := fun x ↦
      hq ▸ Subgroup.mem_top x
    refine (MonoidHom.eq_iff_eq_on_generator hgen ((χ₁ * χ₂⁻¹) ^ stabCard N ρ) 1).mpr ?_
    have hχu : (χ₁ (QuotientGroup.mk q)) ^ stabCard N ρ =
        (χ₂ (QuotientGroup.mk q)) ^ stabCard N ρ := Units.ext (by
      simpa only [Units.val_pow_eq_pow_val] using hχ)
    rw [MonoidHom.pow_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply,
      mul_pow, inv_pow, mul_inv_eq_one]
    exact hχu
  have hmap_smul := multiset_map_eq_of_rel (· • ρ) hrel_smul
  have hf₁ := classFunction_mul_irrep_of_diagQuotientRep N e₁ ρ
  have hf₂ := classFunction_mul_irrep_of_diagQuotientRep N e₂ ρ
  rw [← hf₁, ← hf₂]
  funext g
  let eval : TauCeti.ClassFunction ℂ G →+ ℂ :=
    { toFun := fun h ↦ h.1 g
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change eval ((l₁.map fun χ : QuotientDual N ↦ irrepClassFunction (χ • ρ)).sum) =
    eval ((l₂.map fun χ : QuotientDual N ↦ irrepClassFunction (χ • ρ)).sum)
  rw [map_list_sum, map_list_sum]
  have heval_list (l : List (QuotientDual N)) :
      ((l.map fun χ : QuotientDual N ↦ irrepClassFunction (χ • ρ)).map eval).sum =
        (((l : Multiset (QuotientDual N)).map (· • ρ)).map
          fun τ : TauCeti.irreducibleCharacters ℂ G ↦ τ.1 g).sum := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, ← Multiset.map_coe, Multiset.map_map,
      Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun χ _ ↦ ?_
    simp [eval]
  rw [heval_list l₁, heval_list l₂, hmap_smul]

/-- Constructive independence from root choices: for any `s : Multiset ℂˣ` solving the
power-sum system for `Ψ`, every choice `μs : Multiset ℂˣ` of `m_ρ`-th roots of `s` realizes a
representation `Ψ'` with `N ≤ ker Ψ'`, eigenvalues `μs` at `q`, `Ψ'(q) = ∑ μ`, and the same
twisted character `Ψ' ⊗ ρ = Ψ ⊗ ρ`. -/
theorem mul_irrep_independent_of_roots_choice [Finite G] {N : Subgroup G} [N.Normal]
    {q : G} (hq : Subgroup.zpowers (QuotientGroup.mk q : G ⧸ N) = ⊤)
    (ρ : TauCeti.irreducibleCharacters ℂ G) {Ψ : FDRep ℂ G} (hker : N ≤ Ψ.ρ.ker)
    {B : ℕ} (hdim : Module.finrank ℂ Ψ ≤ B) {s : Multiset ℂˣ} (hs_card : s.card ≤ B)
    (hs_sum : ∀ d : ℕ, 1 ≤ d → d ≤ B →
      (s.map fun lam : ℂˣ ↦ (lam : ℂ) ^ d).sum = Ψ.character (q ^ (d * stabCard N ρ)))
    {μs : Multiset ℂˣ} (hμs : μs.map (· ^ stabCard N ρ) = s) :
    ∃ Ψ' : FDRep ℂ G,
      N ≤ Ψ'.ρ.ker ∧
        (LinearMap.charpoly (Ψ'.ρ q)).roots = μs.map Units.val ∧
        Ψ'.character q = (μs.map fun μ : ℂˣ ↦ (μ : ℂ)).sum ∧
        (fun g ↦ Ψ'.character g * ρ.1 g) = fun g ↦ Ψ.character g * ρ.1 g := by
  classical
  have : IsMulCommutative (G ⧸ N) := isMulCommutative_of_zpowers_eq_top hq
  obtain ⟨l₀, ⟨e₀⟩⟩ := exists_iso_diagQuotientRep N Ψ hker
  obtain ⟨s₀, -, hs₀_uniq⟩ := existsUnique_eigenvalue_pow_multiset hq ρ hker hdim
  have hs_l₀ :
      ((l₀ : Multiset (QuotientDual N)).map fun χ ↦ (χ (QuotientGroup.mk q)) ^ stabCard N ρ) = s₀ :=
    hs₀_uniq _ ⟨by simpa [finrank_eq_length_of_iso_diagQuotientRep N e₀] using hdim,
      fun d _ _ ↦ by
        rw [FDRep.char_iso e₀, character_diagQuotientRep, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun χ _ ↦ ?_
        simp only [Function.comp_def, QuotientGroup.mk_pow, map_pow, Units.val_pow_eq_pow_val]
        rw [← pow_mul, mul_comm (stabCard N ρ) d]⟩
  have hs_eq : s = s₀ := hs₀_uniq s ⟨hs_card, hs_sum⟩
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  have hmem_pow (μ : ℂˣ) (hμ : μ ∈ μs) : μ ^ N.index = 1 := by
    have hlam : μ ^ stabCard N ρ ∈ s₀ := by
      rw [← hs_eq, ← hμs]
      exact Multiset.mem_map_of_mem _ hμ
    rw [← hs_l₀, Multiset.mem_map] at hlam
    obtain ⟨χ, -, hχ⟩ := hlam
    have hq_ind : (χ (QuotientGroup.mk q)) ^ N.index = 1 := by
      have h1 : χ ^ Nat.card (G ⧸ N) = 1 := MonoidHom.ext fun x ↦ by
        rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, Nat.card_eq_fintype_card,
          pow_card_eq_one, map_one]
      rw [← Subgroup.index_eq_card] at h1
      rw [← MonoidHom.pow_apply]
      exact DFunLike.congr_fun h1 (QuotientGroup.mk q)
    have hmul_idx := orbitCard_mul_stabCard (N := N) ρ
    rw [← hmul_idx, mul_comm (orbitCard _), pow_mul] at hq_ind ⊢
    rw [← hχ]
    exact hq_ind
  let μl := μs.toList
  have hμ_mem (μ : ℂˣ) (hμ : μ ∈ μl) : μ ^ N.index = 1 := hmem_pow μ (Multiset.mem_toList.mp hμ)
  let l' : List (QuotientDual N) :=
    μl.attach.map fun ⟨μ, hμ⟩ ↦ cyclicQuotientChar N hq μ (hμ_mem μ hμ)
  have hmap_l' :
      l'.map (fun χ : QuotientDual N ↦ ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ)) =
        μl.map Units.val := by
    refine List.ext_getElem (by simp [l']) fun i hi₁ hi₂ ↦ ?_
    simp only [l', List.getElem_map, List.getElem_attach, cyclicQuotientChar_apply_mk]
  let Ψ' := diagQuotientRep N l'
  have hroots' : (LinearMap.charpoly (Ψ'.ρ q)).roots = μs.map Units.val := by
    rw [roots_charpoly_diagQuotientRep, Multiset.map_coe, hmap_l', ← Multiset.map_coe,
      Multiset.coe_toList]
  refine ⟨Ψ', ker_le_diagQuotientRep N l', hroots', ?_, ?_⟩
  · rw [character_diagQuotientRep, Multiset.map_coe, Multiset.sum_coe, hmap_l',
      ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
  · refine mul_irrep_eq_of_charpoly_roots_pow_eq hq ρ (ker_le_diagQuotientRep N l') hker ?_
    rw [hroots', charpoly_of_iso e₀ q, roots_charpoly_diagQuotientRep, Multiset.map_map,
      Multiset.map_map]
    have hlhs :
        (μs.map ((fun x : ℂ ↦ x ^ stabCard N ρ) ∘ Units.val)) = s₀.map Units.val := by
      rw [← hs_eq, ← hμs, Multiset.map_map]
      refine Multiset.map_congr rfl fun μ _ ↦ ?_
      simp [Units.val_pow_eq_pow_val]
    have hrhs :
        ((l₀ : Multiset (QuotientDual N)).map
            ((fun x : ℂ ↦ x ^ stabCard N ρ) ∘ fun χ : QuotientDual N ↦
              ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ))) = s₀.map Units.val := by
      rw [← hs_l₀, Multiset.map_map]
      refine Multiset.map_congr rfl fun χ _ ↦ ?_
      simp [Units.val_pow_eq_pow_val]
    exact hlhs.trans hrhs.symm

end PartFour

end Papers.arxiv_2105_07247

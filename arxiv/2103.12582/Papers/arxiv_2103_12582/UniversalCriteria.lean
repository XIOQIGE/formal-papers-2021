module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Algebras
   describing pseudocomplemented, relatively pseudocomplemented and sectionally
   pseudocomplemented posets", arXiv:2103.12582, https://arxiv.org/abs/2103.12582. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Universal.FactorCongruence
public import PaperLib.Algebra.Universal.Modularity.Basic

/-!
# Universal-Algebraic Congruence Criteria and Fraser–Horn Product Decomposition

Single-structure universal-algebraic congruence properties, Maltsev/majority/Csákány term criteria,
projection-kernel factor-pair extraction, and Fraser–Horn direct-product congruence decomposability
supporting Section 6 and Section 7 of `arXiv:2103.12582v1`.

## Main declarations

- `IsCongruencePermutable`, `IsArithmetical`, `IsWeaklyRegularAt`,
  `isCongruenceModular_of_isCongruencePermutable`, `isFactorPair_ker_prod_of_equiv`.
- `IsMaltsevTermOn`, `isCongruencePermutable_of_maltsevOp`,
  `isCongruencePermutable_of_isMaltsevTermOn`, `isCongruenceModular_of_isMaltsevTermOn`.
- `IsMajorityTermOn`, `isCongruenceDistributive_of_majorityOp`,
  `isCongruenceDistributive_of_isMajorityTermOn`,
  `isArithmetical_of_isMaltsevTermOn_of_isMajorityTermOn`.
- `IsWeakRegularityTermSeqOn`, `isWeaklyRegularAt_of_termSeq`, `isWeaklyRegularAt_of_pos_termSeq`,
  `isWeaklyRegularAt_of_two_ops`.
- `congruence_map_prod_fst`, `congruence_map_prod_snd`, `congruence_prod_injective`,
  `exists_congruence_prod_eq_of_isCongruenceDistributive`, `congruenceProdOrderIso`.
- Concrete witnesses on `BoolXor`, `BoolMaj`, `BoolXor × BoolXor`, and `Fin 3`.
-/

public section

namespace Papers.arxiv_2103_12582

universe u v w w' w₁ w₂

open FirstOrder FirstOrder.Language
open PaperLib (IsDistribLattice)

/-! ### 1. Congruence Permutability, Arithmeticity, and Weak Regularity -/

section PermutableArithmeticalWeaklyRegular

/-- An `L`-structure `M` is *congruence-permutable* if every pair of congruences
`θ, φ : L.Congruence M` permutes under relational composition (`θ.Permutes φ`). -/
def IsCongruencePermutable (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ θ φ : L.Congruence M, θ.Permutes φ

/-- Pointwise characterization of `IsCongruencePermutable L M`. -/
@[simp, grind =] theorem isCongruencePermutable_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : IsCongruencePermutable L M ↔ ∀ θ φ : L.Congruence M, θ.Permutes φ := Iff.rfl

/-- Definitional unfolding of `IsCongruencePermutable L M`. -/
theorem isCongruencePermutable_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsCongruencePermutable L M = ∀ θ φ : L.Congruence M, θ.Permutes φ :=
  propext isCongruencePermutable_iff

/-- **Birkhoff's Congruence Modularity Lemma**: every congruence-permutable `L`-structure has a
modular congruence lattice (`IsCongruenceModular L M`). -/
theorem isCongruenceModular_of_isCongruencePermutable {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hM : IsCongruencePermutable L M) : IsCongruenceModular L M := by
  refine isCongruenceModular_iff.mpr ⟨fun {α} β {γ} hαγ x z ⟨hαβ, hγxz⟩ ↦ ?_⟩
  obtain ⟨y, hαxy, hβyz⟩ := (Congruence.permutes_iff_sup_eq_relComp.mp (hM α β) x z).mp hαβ
  have hγyz : γ y z := γ.trans (γ.symm (hαγ hαxy)) hγxz
  exact (α ⊔ β ⊓ γ).trans (le_sup_left (a := α) hαxy) (le_sup_right (b := β ⊓ γ) ⟨hβyz, hγyz⟩)

/-- An `L`-structure `M` is *arithmetical* if it is both congruence-permutable and
congruence-distributive. -/
def IsArithmetical (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  IsCongruencePermutable L M ∧ IsCongruenceDistributive L M

/-- Characterization of `IsArithmetical L M`. -/
@[simp, grind =] theorem isArithmetical_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsArithmetical L M ↔ IsCongruencePermutable L M ∧ IsCongruenceDistributive L M := Iff.rfl

/-- Definitional unfolding of `IsArithmetical L M`. -/
theorem isArithmetical_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsArithmetical L M = (IsCongruencePermutable L M ∧ IsCongruenceDistributive L M) :=
  propext isArithmetical_iff

/-- An `L`-structure `M` is *weakly congruence-regular* at `c : M` if every congruence `θ` on `M`
is uniquely determined by its congruence class `{x : M | θ x c}` at `c`. -/
def IsWeaklyRegularAt (L : Language.{u, v}) (M : Type w) [L.Structure M] (c : M) : Prop :=
  ∀ θ φ : L.Congruence M, {x : M | θ x c} = {x : M | φ x c} → θ = φ

/-- Definitional unfolding of `IsWeaklyRegularAt L M c`. -/
theorem isWeaklyRegularAt_def (L : Language.{u, v}) (M : Type w) [L.Structure M] (c : M) :
    IsWeaklyRegularAt L M c =
      ∀ θ φ : L.Congruence M, {x : M | θ x c} = {x : M | φ x c} → θ = φ :=
  propext Iff.rfl

/-- Elementwise characterization of `IsWeaklyRegularAt L M c`. -/
@[grind =] theorem isWeaklyRegularAt_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {c : M} : IsWeaklyRegularAt L M c ↔
      ∀ θ φ : L.Congruence M, (∀ x : M, θ x c ↔ φ x c) → θ = φ := by
  simp only [isWeaklyRegularAt_def, Set.ext_iff, Set.mem_ofPred]

section Transfer

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

private lemma relComp_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ)
    (hM : IsCongruencePermutable L M) {θ ψ : L.Congruence N} {u z : N}
    (huz : θ.relComp ψ u z) : ψ.relComp θ u z := by
  obtain ⟨v, huv, hvz⟩ := Congruence.relComp_iff.mp huz
  obtain ⟨x, rfl⟩ := hφ u; obtain ⟨y, rfl⟩ := hφ v; obtain ⟨w, rfl⟩ := hφ z
  have hxy : θ.comap φ x y := by rwa [Congruence.comap_rel]
  have hyw : ψ.comap φ y w := by rwa [Congruence.comap_rel]
  have hcomp : (θ.comap φ).relComp (ψ.comap φ) x w := Congruence.relComp_iff.mpr ⟨y, hxy, hyw⟩
  obtain ⟨m, hxm, hmw⟩ := Congruence.relComp_iff.mp
    ((Congruence.permutes_iff.mp (hM (θ.comap φ) (ψ.comap φ)) x w).mp hcomp)
  rw [Congruence.comap_rel] at hxm hmw
  exact Congruence.relComp_iff.mpr ⟨φ m, hxm, hmw⟩

/-- Congruence permutability descends along surjective `L`-homomorphisms. -/
theorem isCongruencePermutable_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ)
    (hM : IsCongruencePermutable L M) : IsCongruencePermutable L N :=
  fun θ ψ ↦ Congruence.permutes_iff.mpr fun u z ↦
    ⟨relComp_of_surjective hφ hM (θ := θ) (ψ := ψ) (u := u) (z := z),
     relComp_of_surjective hφ hM (θ := ψ) (ψ := θ) (u := u) (z := z)⟩

/-- Congruence permutability is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem isCongruencePermutable_iff_of_equiv (e : M ≃[L] N) :
    IsCongruencePermutable L M ↔ IsCongruencePermutable L N :=
  ⟨isCongruencePermutable_of_surjective (φ := e.toHom) e.surjective,
   isCongruencePermutable_of_surjective (φ := e.symm.toHom) e.symm.surjective⟩

/-- Arithmeticity descends along surjective `L`-homomorphisms. -/
theorem isArithmetical_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ)
    (hM : IsArithmetical L M) : IsArithmetical L N :=
  ⟨isCongruencePermutable_of_surjective hφ hM.1, IsCongruenceDistributive.of_surjective hφ hM.2⟩

/-- Arithmeticity is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem isArithmetical_iff_of_equiv (e : M ≃[L] N) : IsArithmetical L M ↔ IsArithmetical L N :=
  ⟨isArithmetical_of_surjective (φ := e.toHom) e.surjective,
   isArithmetical_of_surjective (φ := e.symm.toHom) e.symm.surjective⟩

/-- Weak congruence regularity descends along surjective `L`-homomorphisms. -/
theorem isWeaklyRegularAt_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ) {c : M}
    (hM : IsWeaklyRegularAt L M c) : IsWeaklyRegularAt L N (φ c) := by
  rw [isWeaklyRegularAt_iff] at hM ⊢
  intro θ ψ hcl
  exact Congruence.comap_injective_of_surjective hφ <| hM (θ.comap φ) (ψ.comap φ) fun x ↦ by
    simpa only [Congruence.comap_rel] using hcl (φ x)

/-- Weak congruence regularity at `c : M` transports to `e c : N` along `e : M ≃[L] N`. -/
theorem isWeaklyRegularAt_iff_of_equiv (e : M ≃[L] N) (c : M) :
    IsWeaklyRegularAt L M c ↔ IsWeaklyRegularAt L N (e c) :=
  ⟨isWeaklyRegularAt_of_surjective (φ := e.toHom) e.surjective,
   fun hN ↦ e.symm_apply_apply c ▸
     isWeaklyRegularAt_of_surjective (φ := e.symm.toHom) e.symm.surjective hN⟩

end Transfer

/-- Along any product isomorphism `e : M ≃[L] B₁ × B₂`, the projection kernels form a factor
congruence pair `(θ₁, θ₂)` on `M` with `θ₁ ⊓ θ₂ = ⊥`, `θ₁ ⊔ θ₂ = ⊤`, and `θ₁.Permutes θ₂`. -/
theorem isFactorPair_ker_prod_of_equiv {L : Language.{u, v}} {M : Type w}
    {B₁ : Type w₁} {B₂ : Type w₂} [L.Structure M] [L.Structure B₁] [L.Structure B₂]
    (e : M ≃[L] B₁ × B₂) :
    Congruence.IsFactorPair
      (Congruence.ker ((Hom.fst L B₁ B₂).comp e.toHom))
      (Congruence.ker ((Hom.snd L B₁ B₂).comp e.toHom)) := by
  refine ⟨?_, fun x y ↦ ⟨e.symm ((e x).1, (e y).2), ?_, ?_⟩⟩
  · ext x y
    simp only [Congruence.inf_rel, Congruence.ker_rel, Hom.comp_apply, Hom.fst_apply,
      Hom.snd_apply, Equiv.coe_toHom, Congruence.bot_rel]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ e.injective (Prod.ext h₁ h₂), fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
  · simp [Congruence.ker_rel]
  · simp [Congruence.ker_rel]

end PermutableArithmeticalWeaklyRegular

/-! ### 2. Single-Algebra Maltsev Term Criterion -/

section MaltsevTerm

/-- A ternary term `p : L.Term (Fin 3)` is a *Maltsev term* on `M` if `p(x, x, y) = y` and
`p(y, x, x) = y` hold for all `x, y : M`. -/
def IsMaltsevTermOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (p : L.Term (Fin 3)) : Prop :=
  (∀ x y : M, p.realize ![x, x, y] = y) ∧ (∀ x y : M, p.realize ![y, x, x] = y)

/-- Equational characterization of `IsMaltsevTermOn L M p`. -/
@[grind =] theorem isMaltsevTermOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {p : L.Term (Fin 3)} : IsMaltsevTermOn L M p ↔
      (∀ x y : M, p.realize ![x, x, y] = y) ∧ (∀ x y : M, p.realize ![y, x, x] = y) := Iff.rfl

/-- Definitional unfolding of `IsMaltsevTermOn L M p`. -/
theorem isMaltsevTermOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (p : L.Term (Fin 3)) : IsMaltsevTermOn L M p =
      ((∀ x y : M, p.realize ![x, x, y] = y) ∧ (∀ x y : M, p.realize ![y, x, x] = y)) :=
  propext isMaltsevTermOn_iff

/-- **Single-Algebra Maltsev Operation Criterion**: any `L`-structure `M` admitting a congruence-
compatible ternary operation `p : M → M → M → M` with `p x x y = y` and `p y x x = y` is
congruence-permutable. -/
theorem isCongruencePermutable_of_maltsevOp {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (p : M → M → M → M)
    (hcompat : ∀ (θ : L.Congruence M) {a₁ a₂ b₁ b₂ c₁ c₂ : M},
      θ a₁ a₂ → θ b₁ b₂ → θ c₁ c₂ → θ (p a₁ b₁ c₁) (p a₂ b₂ c₂))
    (hleft : ∀ x y : M, p x x y = y) (hright : ∀ x y : M, p y x x = y) :
    IsCongruencePermutable L M := by
  have hswap : ∀ {α β : L.Congruence M} {x z : M}, α.relComp β x z → β.relComp α x z := by
    intro α β x z hxz
    obtain ⟨y, hxy, hyz⟩ := Congruence.relComp_iff.mp hxz
    have hβ : β x (p x y z) := by
      have h := hcompat β (β.refl x) (β.refl y) hyz; rwa [hright y x] at h
    have hα : α (p x y z) z := by
      have h := hcompat α hxy (α.refl y) (α.refl z); rwa [hleft y z] at h
    exact Congruence.relComp_iff.mpr ⟨p x y z, hβ, hα⟩
  exact fun θ φ ↦ Congruence.permutes_iff.mpr fun u z ↦
    ⟨hswap (α := θ) (β := φ) (x := u) (z := z), hswap (α := φ) (β := θ) (x := u) (z := z)⟩

/-- **Maltsev's Single-Algebra Congruence Permutability Theorem**: any `L`-structure `M` admitting
a Maltsev term `p : L.Term (Fin 3)` is congruence-permutable. -/
theorem isCongruencePermutable_of_isMaltsevTermOn {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {p : L.Term (Fin 3)} (hp : IsMaltsevTermOn L M p) :
    IsCongruencePermutable L M :=
  isCongruencePermutable_of_maltsevOp (fun a b c ↦ p.realize ![a, b, c])
    (fun θ {a₁ a₂ b₁ b₂ c₁ c₂} ha hb hc ↦ θ.realize_term_equiv p
      (v₁ := ![a₁, b₁, c₁]) (v₂ := ![a₂, b₂, c₂]) fun i ↦ by fin_cases i; exacts [ha, hb, hc])
    hp.1 hp.2

/-- Every `L`-structure `M` admitting a Maltsev term is congruence-modular. -/
theorem isCongruenceModular_of_isMaltsevTermOn {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {p : L.Term (Fin 3)} (hp : IsMaltsevTermOn L M p) :
    IsCongruenceModular L M :=
  isCongruenceModular_of_isCongruencePermutable (isCongruencePermutable_of_isMaltsevTermOn hp)

end MaltsevTerm

/-! ### 3. Single-Algebra Majority Term Criterion -/

section MajorityTerm

/-- A ternary term `m : L.Term (Fin 3)` is a *majority term* on `M` if `m(x, x, y) = x`,
`m(x, y, x) = x`, and `m(y, x, x) = x` hold for all `x, y : M`. -/
def IsMajorityTermOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (m : L.Term (Fin 3)) : Prop :=
  (∀ x y : M, m.realize ![x, x, y] = x) ∧
  (∀ x y : M, m.realize ![x, y, x] = x) ∧
  (∀ x y : M, m.realize ![y, x, x] = x)

/-- Equational characterization of `IsMajorityTermOn L M m`. -/
@[grind =] theorem isMajorityTermOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {m : L.Term (Fin 3)} : IsMajorityTermOn L M m ↔
      (∀ x y : M, m.realize ![x, x, y] = x) ∧
      (∀ x y : M, m.realize ![x, y, x] = x) ∧
      (∀ x y : M, m.realize ![y, x, x] = x) := Iff.rfl

/-- Definitional unfolding of `IsMajorityTermOn L M m`. -/
theorem isMajorityTermOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (m : L.Term (Fin 3)) : IsMajorityTermOn L M m =
      ((∀ x y : M, m.realize ![x, x, y] = x) ∧
       (∀ x y : M, m.realize ![x, y, x] = x) ∧
       (∀ x y : M, m.realize ![y, x, x] = x)) :=
  propext isMajorityTermOn_iff

/-- **Single-Algebra Majority Operation Criterion**: any `L`-structure `M` admitting a congruence-
compatible ternary majority operation `m : M → M → M → M` is congruence-distributive. -/
theorem isCongruenceDistributive_of_majorityOp {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (m : M → M → M → M)
    (hcompat : ∀ (θ : L.Congruence M) {a₁ a₂ b₁ b₂ c₁ c₂ : M},
      θ a₁ a₂ → θ b₁ b₂ → θ c₁ c₂ → θ (m a₁ b₁ c₁) (m a₂ b₂ c₂))
    (h₁ : ∀ x y : M, m x x y = x) (h₂ : ∀ x y : M, m x y x = x) (h₃ : ∀ x y : M, m y x x = x) :
    IsCongruenceDistributive L M := by
  refine isCongruenceDistributive_iff.mpr <|
    IsDistribLattice.of_inf_sup_le fun α β γ x z ⟨hα, hβγ⟩ ↦ ?_
  let δ : L.Congruence M := (α ⊓ β) ⊔ (α ⊓ γ)
  have hα_mid (u : M) : α (m x u z) x := by
    have hc := hcompat α (α.refl x) (α.refl u) (α.symm hα)
    rwa [h₂ x u] at hc
  suffices hgoal : ∀ w : M, Relation.ReflTransGen (fun u v ↦ β u v ∨ γ u v) x w → δ x (m x w z) from
    h₃ z x ▸ hgoal z (Congruence.sup_rel_iff_reflTransGen.mp hβγ)
  intro w hw
  induction hw with
  | refl => rw [h₁ x z]; exact δ.refl x
  | @tail u v _ huv ih =>
    have hα_uv : α (m x u z) (m x v z) := α.trans (hα_mid u) (α.symm (hα_mid v))
    rcases huv with hβ | hγ
    · exact δ.trans ih (le_sup_left (a := α ⊓ β) ⟨hα_uv, hcompat β (β.refl x) hβ (β.refl z)⟩)
    · exact δ.trans ih (le_sup_right (b := α ⊓ γ) ⟨hα_uv, hcompat γ (γ.refl x) hγ (γ.refl z)⟩)

/-- **Single-Algebra Majority Distributivity Theorem**: any `L`-structure `M` admitting a majority
term `m : L.Term (Fin 3)` is congruence-distributive. -/
theorem isCongruenceDistributive_of_isMajorityTermOn {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {m : L.Term (Fin 3)} (hm : IsMajorityTermOn L M m) :
    IsCongruenceDistributive L M :=
  isCongruenceDistributive_of_majorityOp (fun a b c ↦ m.realize ![a, b, c])
    (fun θ {a₁ a₂ b₁ b₂ c₁ c₂} ha hb hc ↦ θ.realize_term_equiv m
      (v₁ := ![a₁, b₁, c₁]) (v₂ := ![a₂, b₂, c₂]) fun i ↦ by fin_cases i; exacts [ha, hb, hc])
    hm.1 hm.2.1 hm.2.2

/-- Any `L`-structure `M` admitting both a Maltsev term and a majority term is arithmetical. -/
theorem isArithmetical_of_isMaltsevTermOn_of_isMajorityTermOn {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {p m : L.Term (Fin 3)} (hp : IsMaltsevTermOn L M p)
    (hm : IsMajorityTermOn L M m) : IsArithmetical L M :=
  ⟨isCongruencePermutable_of_isMaltsevTermOn hp, isCongruenceDistributive_of_isMajorityTermOn hm⟩

end MajorityTerm

/-! ### 4. Csákány–Fichtner–Chajda–Eigenthaler–Länger Weak Regularity Criterion -/

section WeakRegularityTerms

/-- `(t, s)` forms a *weak-regularity term sequence* on `M` at `c : M` of index `n` (`n + 1` steps)
if `t_i(x, x) = c`, `s_0(t_0(x, y), c, x, y) = x`,
`s_i(c, t_i(x, y), x, y) = s_{i+1}(t_{i+1}(x, y), c, x, y)`, and `s_n(c, t_n(x, y), x, y) = y`. -/
def IsWeakRegularityTermSeqOn (L : Language.{u, v}) (M : Type w) [L.Structure M] (c : M) {n : ℕ}
    (t : Fin (n + 1) → L.Term (Fin 2)) (s : Fin (n + 1) → L.Term (Fin 4)) : Prop :=
  (∀ (i : Fin (n + 1)) (x : M), (t i).realize ![x, x] = c) ∧
  (∀ x y : M, (s 0).realize ![(t 0).realize ![x, y], c, x, y] = x) ∧
  (∀ (i : Fin n) (x y : M),
    (s i.castSucc).realize ![c, (t i.castSucc).realize ![x, y], x, y] =
      (s i.succ).realize ![(t i.succ).realize ![x, y], c, x, y]) ∧
  (∀ x y : M, (s (Fin.last n)).realize ![c, (t (Fin.last n)).realize ![x, y], x, y] = y)

/-- Equational characterization of `IsWeakRegularityTermSeqOn L M c t s`. -/
@[grind =] theorem isWeakRegularityTermSeqOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {c : M} {n : ℕ} {t : Fin (n + 1) → L.Term (Fin 2)} {s : Fin (n + 1) → L.Term (Fin 4)} :
    IsWeakRegularityTermSeqOn L M c t s ↔
      (∀ (i : Fin (n + 1)) (x : M), (t i).realize ![x, x] = c) ∧
      (∀ x y : M, (s 0).realize ![(t 0).realize ![x, y], c, x, y] = x) ∧
      (∀ (i : Fin n) (x y : M),
        (s i.castSucc).realize ![c, (t i.castSucc).realize ![x, y], x, y] =
          (s i.succ).realize ![(t i.succ).realize ![x, y], c, x, y]) ∧
      (∀ x y : M, (s (Fin.last n)).realize ![c, (t (Fin.last n)).realize ![x, y], x, y] = y) :=
  Iff.rfl

/-- Definitional unfolding of `IsWeakRegularityTermSeqOn L M c t s`. -/
theorem isWeakRegularityTermSeqOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M] (c : M)
    {n : ℕ} (t : Fin (n + 1) → L.Term (Fin 2)) (s : Fin (n + 1) → L.Term (Fin 4)) :
    IsWeakRegularityTermSeqOn L M c t s =
      ((∀ (i : Fin (n + 1)) (x : M), (t i).realize ![x, x] = c) ∧
       (∀ x y : M, (s 0).realize ![(t 0).realize ![x, y], c, x, y] = x) ∧
       (∀ (i : Fin n) (x y : M),
         (s i.castSucc).realize ![c, (t i.castSucc).realize ![x, y], x, y] =
           (s i.succ).realize ![(t i.succ).realize ![x, y], c, x, y]) ∧
       (∀ x y : M,
         (s (Fin.last n)).realize ![c, (t (Fin.last n)).realize ![x, y], x, y] = y)) :=
  propext isWeakRegularityTermSeqOn_iff

private lemma isWeaklyRegularAt_of_opSeq {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {c : M} {n : ℕ} (t : Fin (n + 1) → M → M → M) (s : Fin (n + 1) → M → M → M → M → M)
    (ht_compat : ∀ (i : Fin (n + 1)) (θ : L.Congruence M) {a₁ a₂ b₁ b₂ : M},
      θ a₁ a₂ → θ b₁ b₂ → θ (t i a₁ b₁) (t i a₂ b₂))
    (hs_compat : ∀ (i : Fin (n + 1)) (θ : L.Congruence M) {a₁ a₂ b₁ b₂ d₁ d₂ e₁ e₂ : M},
      θ a₁ a₂ → θ b₁ b₂ → θ d₁ d₂ → θ e₁ e₂ → θ (s i a₁ b₁ d₁ e₁) (s i a₂ b₂ d₂ e₂))
    (ht_diag : ∀ (i : Fin (n + 1)) (x : M), t i x x = c)
    (hs_zero : ∀ x y : M, s 0 (t 0 x y) c x y = x)
    (hs_step : ∀ (i : Fin n) (x y : M),
      s i.castSucc c (t i.castSucc x y) x y = s i.succ (t i.succ x y) c x y)
    (hs_last : ∀ x y : M, s (Fin.last n) c (t (Fin.last n) x y) x y = y) :
    IsWeaklyRegularAt L M c := by
  have hle : ∀ {θ φ : L.Congruence M}, (∀ z : M, θ z c → φ z c) → θ ≤ φ := by
    intro θ φ hcl x y hxy
    have hφ_t (i : Fin (n + 1)) : φ (t i x y) c :=
      hcl (t i x y) (by have h := ht_compat i θ hxy (θ.refl y); rwa [ht_diag i y] at h)
    have hφ_s (i : Fin (n + 1)) : φ (s i (t i x y) c x y) (s i c (t i x y) x y) :=
      hs_compat i φ (hφ_t i) (φ.symm (hφ_t i)) (φ.refl x) (φ.refl y)
    have hchain : ∀ k : Fin (n + 1), φ x (s k c (t k x y) x y) :=
      Fin.induction
        (by have h0 := hφ_s 0; rwa [hs_zero x y] at h0)
        (fun i ih ↦ by rw [hs_step i x y] at ih; exact φ.trans ih (hφ_s i.succ))
    have hfin := hchain (Fin.last n)
    rwa [hs_last x y] at hfin
  exact isWeaklyRegularAt_iff.mpr fun θ φ hcl ↦
    le_antisymm (hle fun z ↦ (hcl z).mp) (hle fun z ↦ (hcl z).mpr)

/-- **Csákány–Fichtner–Chajda–Eigenthaler–Länger Sufficiency Theorem**: any `L`-structure `M`
with a weak-regularity term sequence `(t, s)` at `c : M` satisfies `IsWeaklyRegularAt L M c`. -/
theorem isWeaklyRegularAt_of_termSeq {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {c : M} {n : ℕ} {t : Fin (n + 1) → L.Term (Fin 2)} {s : Fin (n + 1) → L.Term (Fin 4)}
    (h : IsWeakRegularityTermSeqOn L M c t s) : IsWeaklyRegularAt L M c :=
  isWeaklyRegularAt_of_opSeq
    (fun i a b ↦ (t i).realize ![a, b])
    (fun i a b d e ↦ (s i).realize ![a, b, d, e])
    (fun i θ {a₁ a₂ b₁ b₂} ha hb ↦ θ.realize_term_equiv (t i)
      (v₁ := ![a₁, b₁]) (v₂ := ![a₂, b₂]) fun j ↦ by fin_cases j; exacts [ha, hb])
    (fun i θ {a₁ a₂ b₁ b₂ d₁ d₂ e₁ e₂} ha hb hd he ↦ θ.realize_term_equiv (s i)
      (v₁ := ![a₁, b₁, d₁, e₁]) (v₂ := ![a₂, b₂, d₂, e₂]) fun j ↦ by
        fin_cases j; exacts [ha, hb, hd, he])
    h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Positive-length (`0 < n`) term-sequence sufficiency criterion for `IsWeaklyRegularAt L M c`. -/
theorem isWeaklyRegularAt_of_pos_termSeq {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {c : M} (n : ℕ) (hn : 0 < n) (t : Fin n → L.Term (Fin 2)) (s : Fin n → L.Term (Fin 4))
    (ht_diag : ∀ (i : Fin n) (x : M), (t i).realize ![x, x] = c)
    (hs_zero : ∀ x y : M, (s ⟨0, hn⟩).realize ![(t ⟨0, hn⟩).realize ![x, y], c, x, y] = x)
    (hs_step : ∀ (k : ℕ) (hk : k + 1 < n) (x y : M),
      (s ⟨k, Nat.lt_of_succ_lt hk⟩).realize
          ![c, (t ⟨k, Nat.lt_of_succ_lt hk⟩).realize ![x, y], x, y] =
        (s ⟨k + 1, hk⟩).realize ![(t ⟨k + 1, hk⟩).realize ![x, y], c, x, y])
    (hs_last : ∀ x y : M,
      (s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).realize
        ![c, (t ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).realize ![x, y], x, y] = y) :
    IsWeaklyRegularAt L M c := by
  have hm : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  let t' : Fin ((n - 1) + 1) → L.Term (Fin 2) := fun i ↦ t (i.cast hm)
  let s' : Fin ((n - 1) + 1) → L.Term (Fin 4) := fun i ↦ s (i.cast hm)
  exact isWeaklyRegularAt_of_termSeq (t := t') (s := s')
    ⟨fun i x ↦ ht_diag (i.cast hm) x, hs_zero, fun i x y ↦ hs_step i.1 (by omega) x y, hs_last⟩

/-- Two-step congruence-compatible operation criterion for `IsWeaklyRegularAt L M c`. -/
theorem isWeaklyRegularAt_of_two_ops {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {c : M} (t₁ t₂ : M → M → M) (s₁ s₂ : M → M → M → M → M)
    (ht₁ : ∀ (θ : L.Congruence M) {a₁ a₂ b₁ b₂ : M}, θ a₁ a₂ → θ b₁ b₂ → θ (t₁ a₁ b₁) (t₁ a₂ b₂))
    (ht₂ : ∀ (θ : L.Congruence M) {a₁ a₂ b₁ b₂ : M}, θ a₁ a₂ → θ b₁ b₂ → θ (t₂ a₁ b₁) (t₂ a₂ b₂))
    (hs₁ : ∀ (θ : L.Congruence M) {a₁ a₂ b₁ b₂ d₁ d₂ e₁ e₂ : M},
      θ a₁ a₂ → θ b₁ b₂ → θ d₁ d₂ → θ e₁ e₂ → θ (s₁ a₁ b₁ d₁ e₁) (s₁ a₂ b₂ d₂ e₂))
    (hs₂ : ∀ (θ : L.Congruence M) {a₁ a₂ b₁ b₂ d₁ d₂ e₁ e₂ : M},
      θ a₁ a₂ → θ b₁ b₂ → θ d₁ d₂ → θ e₁ e₂ → θ (s₂ a₁ b₁ d₁ e₁) (s₂ a₂ b₂ d₂ e₂))
    (hdiag₁ : ∀ x : M, t₁ x x = c) (hdiag₂ : ∀ x : M, t₂ x x = c)
    (hzero : ∀ x y : M, s₁ (t₁ x y) c x y = x)
    (hmid : ∀ x y : M, s₁ c (t₁ x y) x y = s₂ (t₂ x y) c x y)
    (hlast : ∀ x y : M, s₂ c (t₂ x y) x y = y) :
    IsWeaklyRegularAt L M c :=
  isWeaklyRegularAt_of_opSeq (n := 1) ![t₁, t₂] ![s₁, s₂]
    (fun i ↦ by fin_cases i; exacts [ht₁, ht₂])
    (fun i ↦ by fin_cases i; exacts [hs₁, hs₂])
    (fun i ↦ by fin_cases i; exacts [hdiag₁, hdiag₂])
    hzero (fun i ↦ by fin_cases i; exact hmid) hlast

end WeakRegularityTerms

/-! ### 5. Fraser–Horn Direct-Product Congruence Decomposability -/

section FraserHorn

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

private lemma fst_surjective [hne : Nonempty N] : Function.Surjective (Hom.fst L M N) :=
  let ⟨y₀⟩ := hne; fun x ↦ ⟨(x, y₀), rfl⟩

private lemma snd_surjective [hne : Nonempty M] : Function.Surjective (Hom.snd L M N) :=
  let ⟨x₀⟩ := hne; fun y ↦ ⟨(x₀, y), rfl⟩

/-- Pushing `α.prod β` forward along `Hom.fst L M N` recovers `α` when `N` is nonempty. -/
@[simp] theorem congruence_map_prod_fst [hne : Nonempty N] (α : L.Congruence M)
    (β : L.Congruence N) : (α.prod β).map (Hom.fst L M N) = α := by
  rcases hne with ⟨y₀⟩
  refine le_antisymm (Congruence.map_le_iff.mpr fun p q hpq ↦
    ((Congruence.prod_rel α β).mp hpq).1) fun a b hab ↦ ?_
  exact Congruence.rel_map_of_rel (φ := Hom.fst L M N) (x := (a, y₀)) (y := (b, y₀))
    ((Congruence.prod_rel α β).mpr ⟨hab, β.refl y₀⟩)

/-- Pushing `α.prod β` forward along `Hom.snd L M N` recovers `β` when `M` is nonempty. -/
@[simp] theorem congruence_map_prod_snd [hne : Nonempty M] (α : L.Congruence M)
    (β : L.Congruence N) : (α.prod β).map (Hom.snd L M N) = β := by
  rcases hne with ⟨x₀⟩
  refine le_antisymm (Congruence.map_le_iff.mpr fun p q hpq ↦
    ((Congruence.prod_rel α β).mp hpq).2) fun a b hab ↦ ?_
  exact Congruence.rel_map_of_rel (φ := Hom.snd L M N) (x := (x₀, a)) (y := (x₀, b))
    ((Congruence.prod_rel α β).mpr ⟨α.refl x₀, hab⟩)

/-- On nonempty factors `M` and `N`, `Congruence.prod` preserves and reflects inclusion. -/
theorem congruence_prod_le_prod_iff [Nonempty M] [Nonempty N] {α₁ α₂ : L.Congruence M}
    {β₁ β₂ : L.Congruence N} : α₁.prod β₁ ≤ α₂.prod β₂ ↔ α₁ ≤ α₂ ∧ β₁ ≤ β₂ :=
  ⟨fun h ↦ ⟨by
              rw [← congruence_map_prod_fst α₁ β₁, ← congruence_map_prod_fst α₂ β₂]
              exact Congruence.map_mono _ h,
            by
              rw [← congruence_map_prod_snd α₁ β₁, ← congruence_map_prod_snd α₂ β₂]
              exact Congruence.map_mono _ h⟩,
   fun ⟨hα, hβ⟩ _ _ hpq ↦ (Congruence.prod_rel α₂ β₂).mpr
     ⟨hα ((Congruence.prod_rel α₁ β₁).mp hpq).1, hβ ((Congruence.prod_rel α₁ β₁).mp hpq).2⟩⟩

/-- On nonempty factors `M` and `N`, `Congruence.prod` is jointly injective in both arguments. -/
theorem congruence_prod_injective [Nonempty M] [Nonempty N] :
    Function.Injective2 (Congruence.prod (L := L) (M := M) (N := N)) :=
  fun _ _ _ _ h ↦
    ⟨le_antisymm (congruence_prod_le_prod_iff.mp h.le).1 (congruence_prod_le_prod_iff.mp h.ge).1,
     le_antisymm (congruence_prod_le_prod_iff.mp h.le).2 (congruence_prod_le_prod_iff.mp h.ge).2⟩

/-- On nonempty factors `M` and `N`, two product congruences coincide iff both factors match. -/
@[simp] theorem congruence_prod_eq_prod_iff [Nonempty M] [Nonempty N] {α₁ α₂ : L.Congruence M}
    {β₁ β₂ : L.Congruence N} : α₁.prod β₁ = α₂.prod β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ :=
  congruence_prod_injective.eq_iff

/-- Explicit coordinate-pushforward decomposition of any congruence `θ` on a congruence-distributive
direct product `M × N` of nonempty `L`-structures. -/
theorem congruence_map_fst_prod_map_snd_of_isCongruenceDistributive [Nonempty M] [Nonempty N]
    (hD : IsCongruenceDistributive L (M × N)) (θ : L.Congruence (M × N)) :
    (θ.map (Hom.fst L M N)).prod (θ.map (Hom.snd L M N)) = θ := by
  let _ : IsDistribLattice (L.Congruence (M × N)) := isCongruenceDistributive_iff.mp hD
  rw [Congruence.prod_def, Congruence.comap_map_of_surjective fst_surjective,
    Congruence.comap_map_of_surjective snd_surjective,
    ← Congruence.fstKer_def, ← Congruence.sndKer_def, ← IsDistribLattice.sup_inf_left,
    (Congruence.isFactorPair_iff.mp (Congruence.isFactorPair_fstKer_sndKer L M N)).1, sup_bot_eq]

/-- **Fraser–Horn Direct-Product Congruence Decomposability Theorem**: if a binary direct product
`M × N` of `L`-structures is congruence-distributive, then every congruence `θ` on `M × N` factors
as `θ₁.prod θ₂` for congruences `θ₁` on `M` and `θ₂` on `N`. -/
theorem exists_congruence_prod_eq_of_isCongruenceDistributive
    (hD : IsCongruenceDistributive L (M × N)) (θ : L.Congruence (M × N)) :
    ∃ (θ₁ : L.Congruence M) (θ₂ : L.Congruence N), θ₁.prod θ₂ = θ := by
  by_cases hM : Nonempty M
  · by_cases hN : Nonempty N
    · exact ⟨θ.map (Hom.fst L M N), θ.map (Hom.snd L M N),
        congruence_map_fst_prod_map_snd_of_isCongruenceDistributive hD θ⟩
    · have : IsEmpty N := not_nonempty_iff.mp hN
      exact ⟨⊥, ⊥, Congruence.ext fun p ↦ isEmptyElim p.2⟩
  · have : IsEmpty M := not_nonempty_iff.mp hM
    exact ⟨⊥, ⊥, Congruence.ext fun p ↦ isEmptyElim p.1⟩

/-- Canonical congruence lattice order isomorphism `L.Congruence M × L.Congruence N ≃o
L.Congruence (M × N)` on a congruence-distributive direct product of nonempty `L`-structures. -/
@[expose] def congruenceProdOrderIso [Nonempty M] [Nonempty N]
    (hD : IsCongruenceDistributive L (M × N)) :
    L.Congruence M × L.Congruence N ≃o L.Congruence (M × N) where
  toFun p := p.1.prod p.2
  invFun θ := (θ.map (Hom.fst L M N), θ.map (Hom.snd L M N))
  left_inv p := Prod.ext (congruence_map_prod_fst p.1 p.2) (congruence_map_prod_snd p.1 p.2)
  right_inv θ := congruence_map_fst_prod_map_snd_of_isCongruenceDistributive hD θ
  map_rel_iff' := congruence_prod_le_prod_iff

/-- Forward evaluation of `congruenceProdOrderIso`. -/
@[simp, grind =] theorem congruenceProdOrderIso_apply [Nonempty M] [Nonempty N]
    (hD : IsCongruenceDistributive L (M × N)) (p : L.Congruence M × L.Congruence N) :
    congruenceProdOrderIso hD p = p.1.prod p.2 := rfl

/-- Inverse evaluation of `congruenceProdOrderIso`. -/
@[simp, grind =] theorem congruenceProdOrderIso_symm_apply [Nonempty M] [Nonempty N]
    (hD : IsCongruenceDistributive L (M × N)) (θ : L.Congruence (M × N)) :
    (congruenceProdOrderIso hD).symm θ = (θ.map (Hom.fst L M N), θ.map (Hom.snd L M N)) := rfl

end FraserHorn

/-! ### 6. Concrete Positive and Negative Separation Witnesses -/

section SeparationWitnesses

/-- Syntactic Maltsev term `(x ⊕ y) ⊕ z` over `binLanguage`. -/
def boolXorMaltsevTerm : binLanguage.Term (Fin 3) :=
  Term.func binOp ![Term.func binOp ![Term.var 0, Term.var 1], Term.var 2]

/-- `boolXorMaltsevTerm` is a Maltsev term on `BoolXor`. -/
theorem isMaltsevTermOn_boolXor : IsMaltsevTermOn binLanguage BoolXor boolXorMaltsevTerm :=
  ⟨fun x y ↦ BoolXor.ext ((by decide : ∀ a b : Bool, ((a != a) != b) = b) x.toBool y.toBool),
   fun x y ↦ BoolXor.ext ((by decide : ∀ a b : Bool, ((b != a) != a) = b) x.toBool y.toBool)⟩

/-- Positive witness: `BoolXor` is congruence-permutable. -/
theorem isCongruencePermutable_boolXor : IsCongruencePermutable binLanguage BoolXor :=
  isCongruencePermutable_of_isMaltsevTermOn isMaltsevTermOn_boolXor

/-- Single-step binary term `t_0(x, y) = x ⊕ y` witnessing weak regularity of `BoolXor` at
`⟨false⟩`. -/
def boolXorWeakRegBinTerms : Fin 1 → binLanguage.Term (Fin 2) :=
  fun _ ↦ Term.func binOp ![Term.var 0, Term.var 1]

/-- Single-step quaternary term `s_0(u, v, x, y) = u ⊕ y` witnessing weak regularity of `BoolXor`
at `⟨false⟩`. -/
def boolXorWeakRegQuatTerms : Fin 1 → binLanguage.Term (Fin 4) :=
  fun _ ↦ Term.func binOp ![Term.var 0, Term.var 3]

/-- Positive witness: `BoolXor` is weakly congruence-regular at `⟨false⟩`. -/
theorem isWeaklyRegularAt_boolXor_false : IsWeaklyRegularAt binLanguage BoolXor ⟨false⟩ :=
  isWeaklyRegularAt_of_termSeq (t := boolXorWeakRegBinTerms) (s := boolXorWeakRegQuatTerms)
    ⟨fun _ x ↦ BoolXor.ext ((by decide : ∀ a : Bool, (a != a) = false) x.toBool),
     fun x y ↦ BoolXor.ext ((by decide : ∀ a b : Bool, ((a != b) != b) = a) x.toBool y.toBool),
     fun i ↦ i.elim0,
     fun _ y ↦ BoolXor.ext ((by decide : ∀ b : Bool, (false != b) = b) y.toBool)⟩

/-- Syntactic majority term `majOp(x, y, z)` over `majorityLanguage`. -/
def boolMajMajorityTerm : majorityLanguage.Term (Fin 3) :=
  Term.func majOp ![Term.var 0, Term.var 1, Term.var 2]

/-- Positive witness: `BoolMaj` is congruence-distributive. -/
theorem isCongruenceDistributive_boolMaj : IsCongruenceDistributive majorityLanguage BoolMaj :=
  isCongruenceDistributive_of_isMajorityTermOn (m := boolMajMajorityTerm)
    ⟨fun x y ↦ BoolMaj.ext
       ((by decide : ∀ a b : Bool, ((a && a) || (a && b) || (b && a)) = a) x.toBool y.toBool),
     fun x y ↦ BoolMaj.ext
       ((by decide : ∀ a b : Bool, ((a && b) || (b && a) || (a && a)) = a) x.toBool y.toBool),
     fun x y ↦ BoolMaj.ext
       ((by decide : ∀ a b : Bool, ((b && a) || (a && a) || (a && b)) = a) x.toBool y.toBool)⟩

/-- Negative sharpness witness: on `BoolXor × BoolXor`, the kernel congruence
`Congruence.ker boolXorAddHom` does not decompose as `θ₁.prod θ₂`, refuting arithmeticity. -/
theorem not_isArithmetical_boolXor_prod : ¬ IsArithmetical binLanguage (BoolXor × BoolXor) := by
  intro h
  obtain ⟨θ₁, θ₂, hprod⟩ :=
    exists_congruence_prod_eq_of_isCongruenceDistributive h.2 (Congruence.ker boolXorAddHom)
  have h11 : (θ₁.prod θ₂) (⟨false⟩, ⟨false⟩) (⟨true⟩, ⟨true⟩) := by
    rw [hprod, Congruence.ker_rel]; rfl
  have h01 : Congruence.ker boolXorAddHom (⟨false⟩, ⟨false⟩) (⟨false⟩, ⟨true⟩) := by
    rw [← hprod, Congruence.prod_rel]
    exact ⟨θ₁.refl _, ((Congruence.prod_rel θ₁ θ₂).mp h11).2⟩
  rw [Congruence.ker_rel, boolXorAddHom_apply, boolXorAddHom_apply] at h01
  exact Bool.false_ne_true (congrArg BoolXor.toBool h01)

private def emptyFin3Hom (inst : Language.empty.Structure (Fin 3)) (f : Fin 3 → Fin 3) :
    @Language.Hom Language.empty (Fin 3) (Fin 3) inst inst :=
  ⟨f, fun g _ ↦ Empty.elim g, fun r _ ↦ Empty.elim r⟩

private lemma emptyFin3Hom_apply (inst : Language.empty.Structure (Fin 3))
    (f : Fin 3 → Fin 3) (x : Fin 3) :
    (emptyFin3Hom inst f : Fin 3 → Fin 3) x = f x := rfl

/-- Negative witness: `Fin 3` over `Language.empty` is not congruence-permutable, not
congruence-distributive, and not weakly congruence-regular at any `c : Fin 3`. -/
theorem not_congruence_props_empty_fin3 (c : Fin 3) :
    let _ : Language.empty.Structure (Fin 3) :=
      ⟨fun f _ ↦ Empty.elim f, fun r _ ↦ Empty.elim r⟩
    ¬ IsCongruencePermutable Language.empty (Fin 3) ∧
      ¬ IsCongruenceDistributive Language.empty (Fin 3) ∧
      ¬ IsWeaklyRegularAt Language.empty (Fin 3) c := by
  let inst : Language.empty.Structure (Fin 3) :=
    ⟨fun f _ ↦ Empty.elim f, fun r _ ↦ Empty.elim r⟩
  let _ := inst
  let θ₀₁ := Congruence.ker (emptyFin3Hom inst ![0, 0, 2])
  let θ₁₂ := Congruence.ker (emptyFin3Hom inst ![0, 1, 1])
  let θ₀₂ := Congruence.ker (emptyFin3Hom inst ![0, 1, 0])
  refine ⟨?_, ?_, ?_⟩
  · intro hperm
    have h02 : θ₀₁.relComp θ₁₂ 0 2 :=
      Congruence.relComp_iff.mpr
        ⟨1, (Congruence.ker_rel _).mpr rfl, (Congruence.ker_rel _).mpr rfl⟩
    obtain ⟨y, h₁, h₂⟩ :=
      Congruence.relComp_iff.mp ((Congruence.permutes_iff.mp (hperm θ₀₁ θ₁₂) 0 2).mp h02)
    have hy₁ : (![0, 1, 1] : Fin 3 → Fin 3) 0 = (![0, 1, 1] : Fin 3 → Fin 3) y :=
      (Congruence.ker_rel _).mp h₁
    have hy₂ : (![0, 0, 2] : Fin 3 → Fin 3) y = (![0, 0, 2] : Fin 3 → Fin 3) 2 :=
      (Congruence.ker_rel _).mp h₂
    exact (by decide : ∀ y : Fin 3,
      (![0, 1, 1] : Fin 3 → Fin 3) 0 = (![0, 1, 1] : Fin 3 → Fin 3) y →
      (![0, 0, 2] : Fin 3 → Fin 3) y = (![0, 0, 2] : Fin 3 → Fin 3) 2 → False) y hy₁ hy₂
  · intro hdist
    let _ : IsDistribLattice (Language.empty.Congruence (Fin 3)) :=
      isCongruenceDistributive_iff.mp hdist
    have hmem : (θ₀₂ ⊓ (θ₀₁ ⊔ θ₁₂)) 0 2 :=
      ⟨(Congruence.ker_rel _).mpr rfl,
       (θ₀₁ ⊔ θ₁₂).trans
         (le_sup_left (a := θ₀₁) (x := 0) (y := 1) ((Congruence.ker_rel _).mpr rfl))
         (le_sup_right (b := θ₁₂) (x := 1) (y := 2) ((Congruence.ker_rel _).mpr rfl))⟩
    rw [IsDistribLattice.inf_sup_left] at hmem
    have hbot : θ₀₂ ⊓ θ₀₁ ⊔ θ₀₂ ⊓ θ₁₂ ≤ ⊥ :=
      sup_le
        (fun x y h ↦ by
          simp only [Congruence.inf_rel, θ₀₂, θ₀₁, Congruence.ker_rel, Congruence.bot_rel,
            emptyFin3Hom_apply] at h ⊢
          exact (by decide : ∀ a b : Fin 3,
            ((![0, 1, 0] : Fin 3 → Fin 3) a = (![0, 1, 0] : Fin 3 → Fin 3) b ∧
             (![0, 0, 2] : Fin 3 → Fin 3) a = (![0, 0, 2] : Fin 3 → Fin 3) b) → a = b) x y h)
        (fun x y h ↦ by
          simp only [Congruence.inf_rel, θ₀₂, θ₁₂, Congruence.ker_rel, Congruence.bot_rel,
            emptyFin3Hom_apply] at h ⊢
          exact (by decide : ∀ a b : Fin 3,
            ((![0, 1, 0] : Fin 3 → Fin 3) a = (![0, 1, 0] : Fin 3 → Fin 3) b ∧
             (![0, 1, 1] : Fin 3 → Fin 3) a = (![0, 1, 1] : Fin 3 → Fin 3) b) → a = b) x y h)
    exact (by decide : (0 : Fin 3) ≠ 2) (Congruence.bot_rel.mp (hbot hmem))
  · intro hreg
    let θ := Congruence.ker (emptyFin3Hom inst fun x ↦ if x = c then c else c + 1)
    have heq : (⊥ : Language.empty.Congruence (Fin 3)) = θ := by
      refine isWeaklyRegularAt_iff.mp hreg ⊥ θ fun x ↦ ?_
      simp only [Congruence.bot_rel, θ, Congruence.ker_rel, emptyFin3Hom_apply]
      exact (by decide : ∀ a b : Fin 3, b = a ↔ (if b = a then a else a + 1) = a) c x
    have hrel : (⊥ : Language.empty.Congruence (Fin 3)) (c + 1) (c + 2) := by
      rw [heq]
      refine (Congruence.ker_rel _).mpr ?_
      simp only [emptyFin3Hom_apply]
      exact (by decide : ∀ a : Fin 3,
        (if a + 1 = a then a else a + 1) = (if a + 2 = a then a else a + 1)) c
    exact ((by decide : ∀ a : Fin 3, a + 1 ≠ a + 2) c) (Congruence.bot_rel.mp hrel)

end SeparationWitnesses

end Papers.arxiv_2103_12582

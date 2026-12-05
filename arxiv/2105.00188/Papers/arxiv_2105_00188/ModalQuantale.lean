module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00188.Defs

/-!
# Modal Quantales, Domain Algebras, Opposition Duality, and Boolean Quantales

Modal semirings, domain/codomain quantales, modal prequantales, weakly local and modal quantales,
domain frames, opposition duality, and Boolean modal quantales (`arXiv:2105.00188v1`).

## Main declarations
- `Papers.arxiv_2105_00188.QuantaleOp`: multiplicative opposite witnessing `DomainQuantale` ↔
  `CodomainQuantale` duality and self-duality of modal prequantales and modal quantales.
- `Papers.arxiv_2105_00188.DomainSemiring.add_idem`, `DomainQuantale.dom_export`,
  `WeaklyLocalModalQuantale.dom_mul_le`, `ModalQuantale.ofDomainCodomain`: modal laws.
- `Papers.arxiv_2105_00188.DomElem`, `SubidElem`, `DomainQuantale.ofBooleanAdjunction`, `adom`,
  `acod`: domain frame, Boolean subidentities, Boolean adjunction, and antidomain laws.

## Source correspondence
- `chantale.tex` (`arXiv:2105.00188v1`): 955–969, 1191–1330,
  1832–1844, and 3198–3240.

## Formalization Notes
- `chantale.tex` (`arXiv:2105.00188v1`), 1223–1225: automatic `sSup`-preservation holds in Boolean
  quantales (`FinitaryDomainQuantale.toDomainQuantaleOfBoolean`).
- `chantale.tex` (`arXiv:2105.00188v1`), 1277–1284: the adjunction `d(a) ≤ ρ ↔ a ≤ ρ * ⊤` (`ρ ≤ 1`)
  implies weak locality `d(a * b) ≤ d(a * d(b))` (`booleanPredomain_weakLocality`), yet the
  adjunction plus weak locality does not imply full locality
  (`exists_booleanAdjunction_weakLocality_not_domainLocality`); `DomainQuantale.ofBooleanAdjunction`
  uses `d(a * d(b)) ≤ d(a * b)`.
-/

public section
namespace Papers.arxiv_2105_00188
universe u

/-! ### 1. Multiplicative Opposition Duality (`QuantaleOp`) -/
/-- Multiplicative opposite wrapper preserving the underlying order while reversing `*`. -/
@[ext] structure QuantaleOp (Q : Type u) : Type u where
  /-- Wrap an element into `QuantaleOp Q`. -/ op ::
  /-- Unwrap an element from `QuantaleOp Q`. -/ unop : Q

namespace QuantaleOp
variable {Q : Type u}
/-- Canonical equivalence `Q ≃ QuantaleOp Q`. -/
@[expose] def opEquiv : Q ≃ QuantaleOp Q := ⟨op, unop, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Multiplicative identity on `QuantaleOp Q`. -/
instance instOne [One Q] : One (QuantaleOp Q) := ⟨⟨1⟩⟩
/-- Reversed multiplication `x * y = op (y.unop * x.unop)` on `QuantaleOp Q`. -/
instance instMul [Mul Q] : Mul (QuantaleOp Q) := ⟨fun x y ↦ ⟨y.unop * x.unop⟩⟩
/-- `MulOneClass` on `QuantaleOp Q`. -/
instance instMulOneClass [MulOneClass Q] : MulOneClass (QuantaleOp Q) where
  one_mul x := QuantaleOp.ext (mul_one x.unop); mul_one x := QuantaleOp.ext (one_mul x.unop)
/-- `Monoid` on `QuantaleOp Q`. -/
instance instMonoid [Monoid Q] : Monoid (QuantaleOp Q) where
  mul_assoc x y z := QuantaleOp.ext (mul_assoc z.unop y.unop x.unop).symm
  one_mul := one_mul; mul_one := mul_one
/-- Complete lattice structure on `QuantaleOp Q`. -/
instance instCompleteLattice [CompleteLattice Q] : CompleteLattice (QuantaleOp Q) :=
  opEquiv.symm.completeLattice
/-- Complete Boolean algebra structure on `QuantaleOp Q`. -/
instance instCompleteBooleanAlgebra [CompleteBooleanAlgebra Q] :
    CompleteBooleanAlgebra (QuantaleOp Q) := opEquiv.symm.completeBooleanAlgebra
private def unopIso [CompleteLattice Q] : QuantaleOp Q ≃o Q := ⟨opEquiv.symm, Iff.rfl⟩
private lemma unop_sSup [CompleteLattice Q] (s : Set (QuantaleOp Q)) :
    (sSup s).unop = sSup (unop '' s) := (unopIso.map_sSup s).trans sSup_image.symm
private lemma unop_sInf [CompleteLattice Q] (s : Set (QuantaleOp Q)) :
    (sInf s).unop = sInf (unop '' s) := (unopIso.map_sInf s).trans sInf_image.symm
private lemma unop_biSup [CompleteLattice Q] {s : Set (QuantaleOp Q)} (f : QuantaleOp Q → Q) :
    (⨆ a ∈ s, (⟨f a⟩ : QuantaleOp Q)).unop = ⨆ a ∈ s, f a := unopIso.map_iSup₂ _
private lemma unop_biInf [CompleteLattice Q] {s : Set (QuantaleOp Q)} (f : QuantaleOp Q → Q) :
    (⨅ a ∈ s, (⟨f a⟩ : QuantaleOp Q)).unop = ⨅ a ∈ s, f a := unopIso.map_iInf₂ _
/-- `NonUnitalPrequantale` is closed under multiplicative opposition. -/
instance instNonUnitalPrequantale [CompleteLattice Q] [NonUnitalPrequantale Q] :
    NonUnitalPrequantale (QuantaleOp Q) where
  mul_sSup_distrib x s := QuantaleOp.ext <| by
    change (sSup s).unop * x.unop = (⨆ y ∈ s, (⟨y.unop * x.unop⟩ : QuantaleOp Q)).unop
    rw [unop_sSup, NonUnitalPrequantale.sSup_mul_distrib, iSup_image, unop_biSup]
  sSup_mul_distrib s y := QuantaleOp.ext <| by
    change y.unop * (sSup s).unop = (⨆ x ∈ s, (⟨y.unop * x.unop⟩ : QuantaleOp Q)).unop
    rw [unop_sSup, NonUnitalPrequantale.mul_sSup_distrib, iSup_image, unop_biSup]
/-- `Prequantale` is closed under multiplicative opposition. -/
instance instPrequantale [CompleteLattice Q] [Prequantale Q] : Prequantale (QuantaleOp Q) where
  mul_sSup_distrib := NonUnitalPrequantale.mul_sSup_distrib
  sSup_mul_distrib := NonUnitalPrequantale.sSup_mul_distrib
/-- `UnitalQuantale` is closed under multiplicative opposition. -/
instance instUnitalQuantale [CompleteLattice Q] [UnitalQuantale Q] :
    UnitalQuantale (QuantaleOp Q) where
  mul_sSup_distrib := NonUnitalPrequantale.mul_sSup_distrib
  sSup_mul_distrib := NonUnitalPrequantale.sSup_mul_distrib
/-- The opposite of a domain quantale is a codomain quantale. -/
instance instCodomainQuantale [CompleteLattice Q] [DomainQuantale Q] :
    CodomainQuantale (QuantaleOp Q) where
  cod x := ⟨DomainQuantale.dom x.unop⟩; le_mul_cod x := DomainQuantale.le_dom_mul x.unop
  cod_le_one x := DomainQuantale.dom_le_one x.unop
  cod_cod_mul x y := QuantaleOp.ext (DomainQuantale.dom_mul_dom y.unop x.unop)
  cod_sSup s := QuantaleOp.ext <| by rw [unop_sSup, DomainQuantale.dom_sSup, iSup_image, unop_biSup]
/-- The opposite of a codomain quantale is a domain quantale. -/
instance instDomainQuantale [CompleteLattice Q] [CodomainQuantale Q] :
    DomainQuantale (QuantaleOp Q) where
  dom x := ⟨CodomainQuantale.cod x.unop⟩; le_dom_mul x := CodomainQuantale.le_mul_cod x.unop
  dom_le_one x := CodomainQuantale.cod_le_one x.unop
  dom_mul_dom x y := QuantaleOp.ext (CodomainQuantale.cod_cod_mul y.unop x.unop)
  dom_sSup s := QuantaleOp.ext <| by
    rw [unop_sSup, CodomainQuantale.cod_sSup, iSup_image, unop_biSup]
/-- Self-duality of `ModalPrequantale` under multiplicative opposition (`dom` and `cod` swap). -/
instance instModalPrequantale [CompleteLattice Q] [ModalPrequantale Q] :
    ModalPrequantale (QuantaleOp Q) where
  dom x := ⟨ModalPrequantale.cod x.unop⟩; cod x := ⟨ModalPrequantale.dom x.unop⟩
  le_dom_mul x := ModalPrequantale.le_mul_cod x.unop
  dom_le_one x := ModalPrequantale.cod_le_one x.unop
  dom_export x y := QuantaleOp.ext (ModalPrequantale.cod_export y.unop x.unop)
  dom_sSup s := QuantaleOp.ext <| by
    rw [unop_sSup, ModalPrequantale.cod_sSup, iSup_image, unop_biSup]
  le_mul_cod x := ModalPrequantale.le_dom_mul x.unop
  cod_le_one x := ModalPrequantale.dom_le_one x.unop
  cod_export x y := QuantaleOp.ext (ModalPrequantale.dom_export y.unop x.unop)
  cod_sSup s := QuantaleOp.ext <| by
    rw [unop_sSup, ModalPrequantale.dom_sSup, iSup_image, unop_biSup]
  dom_cod x := QuantaleOp.ext (ModalPrequantale.cod_dom x.unop)
  cod_dom x := QuantaleOp.ext (ModalPrequantale.dom_cod x.unop)
/-- Self-duality of `WeaklyLocalModalQuantale` under multiplicative opposition. -/
instance instWeaklyLocalModalQuantale [CompleteLattice Q] [WeaklyLocalModalQuantale Q] :
    WeaklyLocalModalQuantale (QuantaleOp Q) where
/-- Self-duality of `ModalQuantale` under multiplicative opposition. -/
instance instModalQuantale [CompleteLattice Q] [ModalQuantale Q] :
    ModalQuantale (QuantaleOp Q) where
  dom_locality x y := QuantaleOp.ext (ModalQuantale.cod_locality y.unop x.unop)
  cod_locality x y := QuantaleOp.ext (ModalQuantale.dom_locality y.unop x.unop)
end QuantaleOp

private abbrev qop {Q : Type u} (a : Q) : QuantaleOp Q := ⟨a⟩
private lemma op_eq {Q : Type u} {x y : Q} (h : qop x = qop y) : x = y := congrArg QuantaleOp.unop h
private lemma op_image_sSup {Q : Type u} [CompleteLattice Q] (s : Set Q) :
    sSup (QuantaleOp.op '' s) = qop (sSup s) := by
  apply QuantaleOp.ext; rw [QuantaleOp.unop_sSup, Set.image_image, Set.image_id']
/-- Recover a `DomainQuantale` on `Q` from a `CodomainQuantale` on `QuantaleOp Q`. -/
@[instance_reducible] def DomainQuantale.ofQuantaleOp {Q : Type u} [CompleteLattice Q]
    [UnitalQuantale Q] (h : CodomainQuantale (QuantaleOp Q))
    (hU : h.toUnitalQuantale = QuantaleOp.instUnitalQuantale := by rfl) : DomainQuantale Q := by
  cases h with | mk c hc1 hc2 hc3 hc4 =>
  dsimp at hU hc1 hc2 hc3 hc4; subst hU
  refine { dom := fun a ↦ (c (qop a)).unop, le_dom_mul := fun a ↦ hc1 (qop a),
           dom_le_one := fun a ↦ hc3 (qop a), dom_mul_dom := fun a b ↦ op_eq (hc2 (qop b) (qop a)),
           dom_sSup := fun s ↦ ?_ }
  have hs := congrArg QuantaleOp.unop (hc4 (QuantaleOp.op '' s))
  rwa [op_image_sSup, QuantaleOp.unop_biSup, iSup_image] at hs
/-- Recover a `CodomainQuantale` on `Q` from a `DomainQuantale` on `QuantaleOp Q`. -/
@[instance_reducible] def CodomainQuantale.ofQuantaleOp {Q : Type u} [CompleteLattice Q]
    [UnitalQuantale Q] (h : DomainQuantale (QuantaleOp Q))
    (hU : h.toUnitalQuantale = QuantaleOp.instUnitalQuantale := by rfl) : CodomainQuantale Q := by
  cases h with | mk d hd1 hd2 hd3 hd4 =>
  dsimp at hU hd1 hd2 hd3 hd4; subst hU
  refine { cod := fun a ↦ (d (qop a)).unop, le_mul_cod := fun a ↦ hd1 (qop a),
           cod_le_one := fun a ↦ hd3 (qop a), cod_cod_mul := fun a b ↦ op_eq (hd2 (qop b) (qop a)),
           cod_sSup := fun s ↦ ?_ }
  have hs := congrArg QuantaleOp.unop (hd4 (QuantaleOp.op '' s))
  rwa [op_image_sSup, QuantaleOp.unop_biSup, iSup_image] at hs

/-! ### 2. Domain Semirings, Codomain Semirings, and Modal Semirings -/
namespace DomainSemiring
variable {S : Type u} [DomainSemiring S]
/-- `dom(1) = 1` in any domain semiring. -/
@[simp] theorem dom_one : dom (1 : S) = 1 := by
  have h1 : (1 : S) + dom 1 = dom 1 := by simpa using add_dom_mul (1 : S)
  rw [← h1, add_comm, dom_add_one]
/-- Every domain semiring is automatically additively idempotent (`a + a = a`). -/
theorem add_idem (a : S) : a + a = a := by
  have h1 : (1 : S) + 1 = 1 := by simpa using dom_add_one (1 : S)
  rw [← one_mul a, ← add_mul, h1, one_mul]
/-- Canonical idempotent semiring (dioid) structure induced by a domain semiring. -/
scoped instance toIdemSemiring : IdemSemiring S := IdemSemiring.ofSemiring add_idem
/-- Subidentity bound `dom(a) ≤ 1` in a domain semiring. -/
theorem dom_le_one (a : S) : dom a ≤ 1 := by exact add_eq_right_iff_le.mp (dom_add_one a)
/-- Strong left absorption `dom(a) * a = a` in a domain semiring. -/
@[simp] theorem dom_mul_self (a : S) : dom a * a = a := by
  exact le_antisymm ((mul_le_mul_left (dom_le_one a) a).trans_eq (one_mul a))
    (add_eq_right_iff_le.mp (add_dom_mul a))
/-- Idempotence `dom(dom(a)) = dom(a)` in a domain semiring. -/
@[simp] theorem dom_dom (a : S) : dom (dom a) = dom a := by simpa using dom_mul_dom (1 : S) a
/-- Multiplicative idempotence `dom(a) * dom(a) = dom(a)` in a domain semiring. -/
@[simp] theorem dom_mul_self_dom (a : S) : dom a * dom a = dom a := by
  simpa using dom_mul_self (dom a)
/-- Order preservation `a ≤ b → dom(a) ≤ dom(b)` in a domain semiring. -/
theorem dom_mono {a b : S} (h : a ≤ b) : dom a ≤ dom b := by
  rw [← add_eq_right_iff_le] at h ⊢; rw [← dom_add, h]
/-- Export law `dom(dom(a) * b) = dom(a) * dom(b)` in a domain semiring. -/
theorem dom_export (a b : S) : dom (dom a * b) = dom a * dom b := by
  rw [← dom_mul_dom (dom a) b]; set u := dom (dom a * dom b)
  have hu_a : u ≤ dom a := (dom_mono (mul_le_mul_right (dom_le_one b) _)).trans_eq
    (by rw [mul_one, dom_dom])
  have hu_b : u ≤ dom b := (dom_mono (mul_le_mul_left (dom_le_one a) _)).trans_eq
    (by rw [one_mul, dom_dom])
  have hle1 : dom a * dom b ≤ 1 := ((mul_le_mul_right (dom_le_one b) _).trans_eq
    (mul_one _)).trans (dom_le_one a)
  exact le_antisymm ((dom_mul_self_dom _).symm.le.trans
    ((mul_le_mul_right hu_b u).trans (mul_le_mul_left hu_a _)))
    ((dom_mul_self _).symm.le.trans ((mul_le_mul_right hle1 u).trans_eq (mul_one u)))
/-- Greatest-lower-bound property of multiplication on `dom`-fixed elements in a domain semiring. -/
theorem isGLB_dom_mul {ρ σ : S} (hρ : dom ρ = ρ) (hσ : dom σ = σ) :
    dom (ρ * σ) = ρ * σ ∧ ρ * σ ≤ ρ ∧ ρ * σ ≤ σ ∧
      ∀ ⦃τ : S⦄, dom τ = τ → τ ≤ ρ → τ ≤ σ → τ ≤ ρ * σ := by
  refine ⟨by rw [← hρ, dom_export, hρ, hσ],
    (mul_le_mul_right (hσ ▸ dom_le_one σ) ρ).trans_eq (mul_one ρ),
    (mul_le_mul_left (hρ ▸ dom_le_one ρ) σ).trans_eq (one_mul σ), fun τ hτ hτρ hτσ ↦ ?_⟩
  exact (by rw [← hτ, dom_mul_self_dom] : τ = τ * τ).le.trans
    ((mul_le_mul_right hτσ τ).trans (mul_le_mul_left hτρ σ))
/-- Domain elements commute under multiplication in a domain semiring. -/
theorem dom_mul_comm (a b : S) : dom a * dom b = dom b * dom a := by
  obtain ⟨h1, h2, h3, hab⟩ := isGLB_dom_mul (dom_dom a) (dom_dom b)
  obtain ⟨h4, h5, h6, hba⟩ := isGLB_dom_mul (dom_dom b) (dom_dom a)
  exact le_antisymm (hba h1 h3 h2) (hab h4 h6 h5)
/-- Weak twisted law `a * dom(b) ≤ dom(a * b) * a` in a domain semiring. -/
theorem mul_dom_le (a b : S) : a * dom b ≤ dom (a * b) * a := by
  refine (dom_mul_self (a * dom b)).symm.le.trans ?_
  rw [dom_mul_dom, ← mul_assoc]; exact (mul_le_mul_right (dom_le_one b) _).trans_eq (mul_one _)
/-- Least left absorption `dom(a) ≤ ρ ↔ a ≤ ρ * a` for `dom`-fixed `ρ` in a domain semiring. -/
theorem dom_le_iff {a ρ : S} (hρ : dom ρ = ρ) : dom a ≤ ρ ↔ a ≤ ρ * a := by
  refine ⟨fun h ↦ (dom_mul_self a).symm.le.trans (mul_le_mul_left h a), fun h ↦ ?_⟩
  exact (dom_mono h).trans ((by rw [← hρ, dom_export, hρ] : dom (ρ * a) = ρ * dom a).le.trans
    ((mul_le_mul_right (dom_le_one a) ρ).trans_eq (mul_one ρ)))
/-- Zero strictness characterization `dom(a) = 0 ↔ a = 0` in a domain semiring. -/
@[simp] theorem dom_eq_zero_iff {a : S} : dom a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, dom_zero]⟩; rw [← dom_mul_self a, h, zero_mul]
end DomainSemiring

namespace CodomainSemiring
variable {S : Type u} [CodomainSemiring S]
/-- Every codomain semiring is automatically additively idempotent (`a + a = a`). -/
theorem add_idem (a : S) : a + a = a := by
  have hc1 : (1 : S) + cod 1 = cod 1 := by simpa using add_mul_cod (1 : S)
  have hc : cod (1 : S) = 1 := by rw [← hc1, add_comm, cod_add_one]
  have h1 : (1 : S) + 1 = 1 := by simpa [hc] using cod_add_one (1 : S)
  rw [← one_mul a, ← add_mul, h1, one_mul]
/-- Canonical idempotent semiring (dioid) structure induced by a codomain semiring. -/
scoped instance toIdemSemiring : IdemSemiring S := IdemSemiring.ofSemiring add_idem
end CodomainSemiring

/-! ### 3. Domain, Codomain, Weakly Local, and Modal Quantale Laws -/
private structure DOps {Q : Type u} [CompleteLattice Q] [Prequantale Q] (d : Q → Q) : Prop where
  le_mul : ∀ a, a ≤ d a * a
  le_one : ∀ a, d a ≤ 1
  map_bot : d ⊥ = ⊥
  map_sup : ∀ a b, d (a ⊔ b) = d a ⊔ d b
  export_law : ∀ a b, d (d a * b) = d a * d b

section DOpsHelpers
variable {Q : Type u} [CompleteLattice Q]
open FinitaryDomainQuantale NonUnitalPrequantale
private lemma absDom_mono {d : Q → Q} (hs : ∀ a b, d (a ⊔ b) = d a ⊔ d b) : Monotone d :=
  fun _ _ h ↦ by rw [← sup_eq_right] at h ⊢; rw [← hs, h]
private lemma DOps.mul_self [Prequantale Q] {d : Q → Q} (h : DOps d) (a : Q) : d a * a = a :=
  le_antisymm ((mul_mono_left (h.le_one a) a).trans_eq (one_mul a)) (h.le_mul a)
private lemma DOps.one [Prequantale Q] {d : Q → Q} (h : DOps d) : d 1 = 1 :=
  le_antisymm (h.le_one 1) (by simpa using h.le_mul 1)
private lemma DOps.mono [Prequantale Q] {d : Q → Q} (h : DOps d) {a b : Q} (hab : a ≤ b) :
    d a ≤ d b := absDom_mono h.map_sup hab
private lemma DOps.top [Prequantale Q] {d : Q → Q} (h : DOps d) : d ⊤ = 1 :=
  le_antisymm (h.le_one ⊤) (h.one.symm.le.trans (h.mono le_top))
private lemma DOps.eq_bot_iff [Prequantale Q] {d : Q → Q} (h : DOps d) {a : Q} : d a = ⊥ ↔ a = ⊥ :=
  ⟨fun ha ↦ by rw [← h.mul_self a, ha, bot_mul], fun ha ↦ ha ▸ h.map_bot⟩
private lemma DOps.le_iff [Prequantale Q] {d : Q → Q} (h : DOps d) {a ρ : Q} (hρ : d ρ = ρ) :
    d a ≤ ρ ↔ a ≤ ρ * a :=
  ⟨fun ha ↦ (h.mul_self a).symm.le.trans (mul_mono_left ha a), fun ha ↦ (h.mono ha).trans
    ((by rw [← hρ, h.export_law, hρ] : d (ρ * a) = ρ * d a).le.trans
      ((mul_mono_right ρ (h.le_one a)).trans_eq (mul_one ρ)))⟩
private lemma DOps.le_iff_top [Prequantale Q] {d : Q → Q} (h : DOps d) {a ρ : Q} (hρ : d ρ = ρ) :
    d a ≤ ρ ↔ a ≤ ρ * ⊤ :=
  ⟨fun ha ↦ (h.mul_self a).symm.le.trans ((mul_mono_left ha a).trans (mul_mono_right ρ le_top)),
    fun ha ↦ (h.mono ha).trans_eq (by rw [← hρ, h.export_law, hρ, h.top, mul_one])⟩
private lemma DOps.mul_sInf [Prequantale Q] {d : Q → Q} (h : DOps d) (a : Q) {A : Set Q}
    (hA : A.Nonempty) : d a * sInf A = ⨅ x ∈ A, d a * x := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ mul_mono_right _ (sInf_le hx)) ?_
  set m := ⨅ x ∈ A, d a * x; obtain ⟨x₀, hx₀⟩ := hA
  have hm : m ≤ sInf A := le_sInf fun x hx ↦ (biInf_le _ hx).trans <|
    (mul_mono_left (h.le_one a) x).trans_eq (one_mul x)
  have hdm : d m ≤ d a := (h.mono (biInf_le _ hx₀)).trans <| by
    rw [h.export_law]; exact (mul_mono_right _ (h.le_one x₀)).trans_eq (mul_one _)
  exact (h.mul_self m).symm.le.trans ((mul_mono_left hdm m).trans (mul_mono_right _ hm))
private lemma fin_mul_self [FinitaryDomainQuantale Q] (a : Q) : dom a * a = a :=
  le_antisymm ((mul_mono_left (dom_le_one a) a).trans_eq (one_mul a)) (le_dom_mul a)
private lemma fin_dom_dom [FinitaryDomainQuantale Q] (a : Q) : dom (dom a) = dom a := by
  simpa using dom_mul_dom (1 : Q) a
private lemma finDOps [FinitaryDomainQuantale Q] : DOps (dom (Q := Q)) := by
  refine ⟨le_dom_mul, dom_le_one, dom_bot, dom_sup, fun a b ↦ ?_⟩
  have hmo := absDom_mono (dom_sup (Q := Q))
  rw [← dom_mul_dom (dom a) b]; set u := dom (dom a * dom b)
  have hu_a : u ≤ dom a :=
    (hmo (mul_mono_right _ (dom_le_one b))).trans_eq (by rw [mul_one, fin_dom_dom])
  have hu_b : u ≤ dom b :=
    (hmo (mul_mono_left (dom_le_one a) _)).trans_eq (by rw [one_mul, fin_dom_dom])
  have hu2 : u * u = u := by have h := fin_mul_self u; rwa [fin_dom_dom] at h
  have hle1 : dom a * dom b ≤ 1 :=
    ((mul_mono_right _ (dom_le_one b)).trans_eq (mul_one _)).trans (dom_le_one a)
  exact le_antisymm (hu2.symm.le.trans ((mul_mono_right u hu_b).trans (mul_mono_left hu_a _)))
    ((fin_mul_self _).symm.le.trans ((mul_mono_right u hle1).trans_eq (mul_one u)))
end DOpsHelpers

namespace DomainQuantale
variable {Q : Type u} [CompleteLattice Q] [DomainQuantale Q]
open NonUnitalPrequantale
/-- Strong left absorption `dom(a) * a = a` in a domain quantale. -/
@[simp] theorem dom_mul_self (a : Q) : dom a * a = a := by exact finDOps.mul_self a
/-- `dom(1) = 1` in a domain quantale. -/
@[simp] theorem dom_one : dom (1 : Q) = 1 := by exact finDOps.one
/-- Idempotence `dom(dom(a)) = dom(a)` in a domain quantale. -/
@[simp] theorem dom_dom (a : Q) : dom (dom a) = dom a := by exact fin_dom_dom a
/-- Monotonicity `a ≤ b → dom(a) ≤ dom(b)` in a domain quantale. -/
theorem dom_mono {a b : Q} (h : a ≤ b) : dom a ≤ dom b := by exact finDOps.mono h
/-- Export law `dom(dom(a) * b) = dom(a) * dom(b)` in a domain quantale. -/
theorem dom_export (a b : Q) : dom (dom a * b) = dom a * dom b := by exact finDOps.export_law a b
/-- Weak twisted law `a * dom(b) ≤ dom(a * b) * a` in a domain quantale. -/
theorem mul_dom_le (a b : Q) : a * dom b ≤ dom (a * b) * a := by
  refine (dom_mul_self (a * dom b)).symm.le.trans ?_
  rw [dom_mul_dom, ← mul_assoc]; exact (mul_mono_right _ (dom_le_one b)).trans_eq (mul_one _)
/-- Least left absorption `dom(a) ≤ ρ ↔ a ≤ ρ * a` for `dom`-fixed `ρ` in a domain quantale. -/
theorem dom_le_iff {a ρ : Q} (hρ : dom ρ = ρ) : dom a ≤ ρ ↔ a ≤ ρ * a := by exact finDOps.le_iff hρ
/-- Top adjunction `dom(a) ≤ ρ ↔ a ≤ ρ * ⊤` for `dom`-fixed `ρ` in a domain quantale. -/
theorem dom_le_iff_le_mul_top {a ρ : Q} (hρ : dom ρ = ρ) : dom a ≤ ρ ↔ a ≤ ρ * ⊤ := by
  exact finDOps.le_iff_top hρ
/-- `dom(⊤) = 1` in a domain quantale. -/
@[simp] theorem dom_top : dom (⊤ : Q) = 1 := by exact finDOps.top
/-- Strictness equivalence `dom(a) = ⊥ ↔ a = ⊥` in a domain quantale. -/
@[simp] theorem dom_eq_bot_iff {a : Q} : dom a = ⊥ ↔ a = ⊥ := by exact finDOps.eq_bot_iff
/-- Weak infimum distribution `dom(sInf A) ≤ ⨅ a ∈ A, dom(a)` in a domain quantale. -/
theorem dom_sInf_le (A : Set Q) : dom (sInf A) ≤ ⨅ a ∈ A, dom a := by
  exact le_iInf₂ fun _ ha ↦ dom_mono (sInf_le ha)
/-- Left distributivity of `dom(a)` over nonempty infima in a domain quantale. -/
theorem dom_mul_sInf (a : Q) {A : Set Q} (hA : A.Nonempty) :
    dom a * sInf A = ⨅ x ∈ A, dom a * x := by exact finDOps.mul_sInf a hA
end DomainQuantale

namespace CodomainQuantale
variable {Q : Type u} [CompleteLattice Q] [CodomainQuantale Q]
/-- Strong right absorption `a * cod(a) = a` in a codomain quantale. -/
@[simp] theorem mul_cod_self (a : Q) : a * cod a = a := by
  exact op_eq (DomainQuantale.dom_mul_self (qop a))
/-- Export law `cod(a * cod(b)) = cod(a) * cod(b)` in a codomain quantale. -/
theorem cod_export (a b : Q) : cod (a * cod b) = cod a * cod b := by
  exact op_eq (DomainQuantale.dom_export (qop b) (qop a))
/-- Dual weak twisted law `cod(a) * b ≤ b * cod(a * b)` in a codomain quantale. -/
theorem cod_mul_le (a b : Q) : cod a * b ≤ b * cod (a * b) := by
  exact DomainQuantale.mul_dom_le (qop b) (qop a)
end CodomainQuantale

namespace ModalPrequantale
variable {Q : Type u} [CompleteLattice Q] [ModalPrequantale Q]
private lemma mDOps : DOps (dom (Q := Q)) := ⟨le_dom_mul, dom_le_one, dom_bot, dom_sup, dom_export⟩
/-- Strong left absorption `dom(a) * a = a` in a modal prequantale. -/
@[simp] theorem dom_mul_self (a : Q) : dom a * a = a := by exact mDOps.mul_self a
/-- Strong right absorption `a * cod(a) = a` in a modal prequantale. -/
@[simp] theorem mul_cod_self (a : Q) : a * cod a = a := by exact op_eq (dom_mul_self (qop a))
/-- `dom(1) = 1` in a modal prequantale. -/
@[simp] theorem dom_one : dom (1 : Q) = 1 := by exact mDOps.one
/-- `cod(1) = 1` in a modal prequantale. -/
@[simp] theorem cod_one : cod (1 : Q) = 1 := by exact op_eq (dom_one (Q := QuantaleOp Q))
/-- Idempotence `dom(dom(a)) = dom(a)` in a modal prequantale. -/
@[simp] theorem dom_dom (a : Q) : dom (dom a) = dom a := by rw [← cod_dom a, dom_cod]
/-- Idempotence `cod(cod(a)) = cod(a)` in a modal prequantale. -/
@[simp] theorem cod_cod (a : Q) : cod (cod a) = cod a := by rw [← dom_cod a, cod_dom]
/-- Monotonicity `a ≤ b → dom(a) ≤ dom(b)` in a modal prequantale. -/
theorem dom_mono {a b : Q} (h : a ≤ b) : dom a ≤ dom b := by exact mDOps.mono h
/-- Monotonicity `a ≤ b → cod(a) ≤ cod(b)` in a modal prequantale. -/
theorem cod_mono {a b : Q} (h : a ≤ b) : cod a ≤ cod b := by
  exact dom_mono (Q := QuantaleOp Q) (a := qop a) (b := qop b) h
/-- `dom(⊤) = 1` in a modal prequantale. -/
@[simp] theorem dom_top : dom (⊤ : Q) = 1 := by exact mDOps.top
/-- `cod(⊤) = 1` in a modal prequantale. -/
@[simp] theorem cod_top : cod (⊤ : Q) = 1 := by exact op_eq (dom_top (Q := QuantaleOp Q))
/-- Strictness equivalence `dom(a) = ⊥ ↔ a = ⊥` in a modal prequantale. -/
@[simp] theorem dom_eq_bot_iff {a : Q} : dom a = ⊥ ↔ a = ⊥ := by exact mDOps.eq_bot_iff
/-- Strictness equivalence `cod(a) = ⊥ ↔ a = ⊥` in a modal prequantale. -/
@[simp] theorem cod_eq_bot_iff {a : Q} : cod a = ⊥ ↔ a = ⊥ := by
  have h := dom_eq_bot_iff (Q := QuantaleOp Q) (a := qop a)
  exact ⟨fun ha ↦ op_eq (h.mp (QuantaleOp.ext ha)), fun ha ↦ op_eq (h.mpr (QuantaleOp.ext ha))⟩
/-- Weak infimum distribution `dom(sInf A) ≤ ⨅ a ∈ A, dom(a)` in a modal prequantale. -/
theorem dom_sInf_le (A : Set Q) : dom (sInf A) ≤ ⨅ a ∈ A, dom a := by
  exact le_iInf₂ fun _ ha ↦ dom_mono (sInf_le ha)
/-- Weak infimum distribution `cod(sInf A) ≤ ⨅ a ∈ A, cod(a)` in a modal prequantale. -/
theorem cod_sInf_le (A : Set Q) : cod (sInf A) ≤ ⨅ a ∈ A, cod a := by
  exact le_iInf₂ fun _ ha ↦ cod_mono (sInf_le ha)
/-- Least left absorption `dom(a) ≤ ρ ↔ a ≤ ρ * a` for `ρ ∈ domElements Q`. -/
theorem dom_le_iff {a ρ : Q} (hρ : ρ ∈ domElements Q) : dom a ≤ ρ ↔ a ≤ ρ * a := by
  exact mDOps.le_iff (mem_domElements_iff.mp hρ)
/-- Top adjunction `dom(a) ≤ ρ ↔ a ≤ ρ * ⊤` for `ρ ∈ domElements Q`. -/
theorem dom_le_iff_le_mul_top {a ρ : Q} (hρ : ρ ∈ domElements Q) : dom a ≤ ρ ↔ a ≤ ρ * ⊤ := by
  exact mDOps.le_iff_top (mem_domElements_iff.mp hρ)
/-- Left distributivity of `dom(a)` over nonempty infima in a modal prequantale. -/
theorem dom_mul_sInf (a : Q) {A : Set Q} (hA : A.Nonempty) :
    dom a * sInf A = ⨅ x ∈ A, dom a * x := by exact mDOps.mul_sInf a hA
/-- Right distributivity of `cod(a)` over nonempty infima in a modal prequantale. -/
theorem sInf_mul_cod (a : Q) {A : Set Q} (hA : A.Nonempty) :
    sInf A * cod a = ⨅ x ∈ A, x * cod a := by
  have h := op_eq (dom_mul_sInf (qop a) (A := QuantaleOp.op '' A) (hA.image _))
  change (sInf (QuantaleOp.op '' A)).unop * cod a =
    (⨅ x ∈ QuantaleOp.op '' A, qop (x.unop * cod a)).unop at h
  rwa [QuantaleOp.unop_sInf, Set.image_image, Set.image_id', QuantaleOp.unop_biInf, iInf_image] at h
end ModalPrequantale

section DomElementsLaws
variable {Q : Type u} [CompleteLattice Q] [ModalPrequantale Q]
open ModalPrequantale NonUnitalPrequantale
/-- `domElements Q` equals `Set.range dom`. -/
theorem domElements_eq_range_dom : domElements Q = Set.range (dom (Q := Q)) := by
  ext a; exact ⟨fun h ↦ ⟨a, mem_domElements_iff.mp h⟩,
    fun ⟨b, hb⟩ ↦ mem_domElements_iff.mpr (hb ▸ dom_dom b)⟩
/-- `codElements Q` equals `Set.range cod`. -/
theorem codElements_eq_range_cod : codElements Q = Set.range (cod (Q := Q)) := by
  ext a; exact ⟨fun h ↦ ⟨a, mem_codElements_iff.mp h⟩,
    fun ⟨b, hb⟩ ↦ mem_codElements_iff.mpr (hb ▸ cod_cod b)⟩
/-- `Set.range dom` and `Set.range cod` coincide in any modal prequantale. -/
theorem range_dom_eq_range_cod : Set.range (dom (Q := Q)) = Set.range (cod (Q := Q)) := by
  ext a; exact ⟨fun ⟨b, hb⟩ ↦ ⟨dom b, (cod_dom b).trans hb⟩,
    fun ⟨b, hb⟩ ↦ ⟨cod b, (dom_cod b).trans hb⟩⟩
/-- Domain elements and codomain elements coincide in any modal prequantale. -/
theorem domElements_eq_codElements : domElements Q = codElements Q := by
  rw [domElements_eq_range_dom, range_dom_eq_range_cod, codElements_eq_range_cod]
/-- Least right absorption `cod(a) ≤ ρ ↔ a ≤ a * ρ` for `ρ ∈ domElements Q`. -/
theorem ModalPrequantale.cod_le_iff {a ρ : Q} (hρ : ρ ∈ domElements Q) : cod a ≤ ρ ↔ a ≤ a * ρ := by
  rw [domElements_eq_codElements, mem_codElements_iff] at hρ
  exact dom_le_iff (Q := QuantaleOp Q) (a := qop a) (mem_domElements_iff.mpr (QuantaleOp.ext hρ))
/-- Dual top adjunction `cod(a) ≤ ρ ↔ a ≤ ⊤ * ρ` for `ρ ∈ domElements Q`. -/
theorem ModalPrequantale.cod_le_iff_le_top_mul {a ρ : Q} (hρ : ρ ∈ domElements Q) :
    cod a ≤ ρ ↔ a ≤ ⊤ * ρ := by
  rw [domElements_eq_codElements, mem_codElements_iff] at hρ
  exact dom_le_iff_le_mul_top (Q := QuantaleOp Q) (a := qop a)
    (mem_domElements_iff.mpr (QuantaleOp.ext hρ))
/-- Every domain element is a subidentity (`domElements Q ⊆ subidentities Q`). -/
theorem domElements_subset_subidentities : domElements Q ⊆ subidentities Q := by
  intro a ha; rw [mem_subidentities_iff, ← mem_domElements_iff.mp ha]; exact dom_le_one a
/-- Domain elements are closed under multiplication in any modal prequantale. -/
theorem domElements_mul_mem {ρ σ : Q} (hρ : ρ ∈ domElements Q) (hσ : σ ∈ domElements Q) :
    ρ * σ ∈ domElements Q := by
  rw [mem_domElements_iff] at hρ hσ ⊢; rw [← hρ, dom_export, hρ, hσ]
/-- Multiplicative idempotence `ρ * ρ = ρ` of domain elements in any modal prequantale. -/
theorem domElements_mul_self {ρ : Q} (hρ : ρ ∈ domElements Q) : ρ * ρ = ρ := by
  simpa [mem_domElements_iff.mp hρ] using dom_mul_self ρ
/-- Greatest-lower-bound property of `ρ * σ` in `domElements Q`. -/
theorem domElements_isGLB_mul {ρ σ : Q} (hρ : ρ ∈ domElements Q) (hσ : σ ∈ domElements Q) :
    ρ * σ ≤ ρ ∧ ρ * σ ≤ σ ∧ ∀ ⦃τ : Q⦄, τ ∈ domElements Q → τ ≤ ρ → τ ≤ σ → τ ≤ ρ * σ := by
  have hρ1 := mem_subidentities_iff.mp (domElements_subset_subidentities hρ)
  have hσ1 := mem_subidentities_iff.mp (domElements_subset_subidentities hσ)
  refine ⟨(mul_mono_right ρ hσ1).trans_eq (mul_one ρ),
    (mul_mono_left hρ1 σ).trans_eq (one_mul σ), fun τ hτ hτρ hτσ ↦ ?_⟩
  exact (domElements_mul_self hτ).symm.le.trans ((mul_mono_right τ hτσ).trans (mul_mono_left hτρ σ))
/-- Domain elements commute under multiplication in any modal prequantale. -/
theorem domElements_mul_comm {ρ σ : Q} (hρ : ρ ∈ domElements Q) (hσ : σ ∈ domElements Q) :
    ρ * σ = σ * ρ := by
  obtain ⟨h1, h2, hrs⟩ := domElements_isGLB_mul hρ hσ
  obtain ⟨h3, h4, hsr⟩ := domElements_isGLB_mul hσ hρ
  exact le_antisymm (hsr (domElements_mul_mem hρ hσ) h2 h1) (hrs (domElements_mul_mem hσ hρ) h4 h3)
end DomElementsLaws

section WeaklyLocalAndModalQuantaleLaws
variable {Q : Type u} [CompleteLattice Q]
open ModalPrequantale NonUnitalPrequantale
/-- Weak domain locality `dom(a * b) ≤ dom(a * dom(b))` in a weakly local modal quantale. -/
theorem WeaklyLocalModalQuantale.dom_mul_le [WeaklyLocalModalQuantale Q] (a b : Q) :
    dom (a * b) ≤ dom (a * dom b) := by
  set ρ := dom (a * dom b); rw [dom_le_iff (mem_domElements_iff.mpr (dom_dom _))]
  calc a * b = (a * dom b) * b := by rw [mul_assoc, dom_mul_self]
    _ ≤ (ρ * (a * dom b)) * b := mul_mono_left (le_dom_mul _) b
    _ = ρ * (a * b) := by rw [mul_assoc, mul_assoc, dom_mul_self]
/-- Weak codomain locality `cod(a * b) ≤ cod(cod(a) * b)` in a weakly local modal quantale. -/
theorem WeaklyLocalModalQuantale.cod_mul_le [WeaklyLocalModalQuantale Q] (a b : Q) :
    cod (a * b) ≤ cod (cod a * b) := by exact WeaklyLocalModalQuantale.dom_mul_le (qop b) (qop a)
/-- Weak twisted law `a * dom(b) ≤ dom(a * b) * a` in a modal quantale. -/
theorem ModalQuantale.mul_dom_le [ModalQuantale Q] (a b : Q) : a * dom b ≤ dom (a * b) * a := by
  exact DomainQuantale.mul_dom_le a b
/-- Dual weak twisted law `cod(a) * b ≤ b * cod(a * b)` in a modal quantale. -/
theorem ModalQuantale.cod_mul_le [ModalQuantale Q] (a b : Q) : cod a * b ≤ b * cod (a * b) := by
  exact CodomainQuantale.cod_mul_le a b
/-- Construct a `ModalQuantale` from compatible `DomainQuantale` and `CodomainQuantale` structures
sharing the same underlying `UnitalQuantale` (deriving the export axioms automatically). -/
@[instance_reducible] def ModalQuantale.ofDomainCodomain (hD : DomainQuantale Q)
    (hC : CodomainQuantale Q) (dom_cod : ∀ a : Q, hD.dom (hC.cod a) = hC.cod a)
    (cod_dom : ∀ a : Q, hC.cod (hD.dom a) = hD.dom a)
    (hEq : hD.toUnitalQuantale = hC.toUnitalQuantale := by rfl) : ModalQuantale Q := by
  have hexpD := @DomainQuantale.dom_export Q _ hD; have hexpC := @CodomainQuantale.cod_export Q _ hC
  cases hD with | mk d hd1 hd2 hd3 hd4 =>
  cases hC with | mk c hc1 hc2 hc3 hc4 =>
  dsimp at hEq dom_cod cod_dom hexpD hexpC; subst hEq
  exact { dom := d, cod := c, le_dom_mul := hd1, dom_export := hexpD, dom_le_one := hd3,
          dom_sSup := hd4, le_mul_cod := hc1, cod_export := hexpC, cod_le_one := hc3,
          cod_sSup := hc4, dom_cod := dom_cod, cod_dom := cod_dom,
          dom_locality := hd2, cod_locality := hc2 }
end WeaklyLocalAndModalQuantaleLaws

/-! ### 4. Domain Algebra `DomElem Q` -/
/-- The domain algebra `Q_dom = {a : Q // a ∈ domElements Q}` of a modal prequantale. -/
@[expose] def DomElem (Q : Type u) [CompleteLattice Q] [ModalPrequantale Q] : Type u :=
  {a : Q // a ∈ domElements Q}

namespace DomElem
variable {Q : Type u} [CompleteLattice Q] [ModalPrequantale Q]
open ModalPrequantale
/-- Coercion from `DomElem Q` to `Q`. -/
instance instCoeOut : CoeOut (DomElem Q) Q := ⟨Subtype.val⟩
/-- Extensionality for `DomElem Q`. -/
@[ext] theorem ext {ρ σ : DomElem Q} (h : ρ.val = σ.val) : ρ = σ := by exact Subtype.ext h
/-- Closure of `domElements Q` under arbitrary suprema of `DomElem Q` subsets. -/
theorem sSup_val_mem (S : Set (DomElem Q)) : sSup (Subtype.val '' S) ∈ domElements Q := by
  rw [mem_domElements_iff, dom_sSup]
  refine le_antisymm (iSup₂_le fun a ⟨ρ, hρ, ha⟩ ↦ ?_) (sSup_le fun a ⟨ρ, hρ, ha⟩ ↦ ?_)
  · exact (ha ▸ (mem_domElements_iff.mp ρ.prop).le).trans
      (ha ▸ le_sSup (Set.mem_image_of_mem Subtype.val hρ))
  · exact (ha ▸ (mem_domElements_iff.mp ρ.prop).ge).trans (le_biSup dom ⟨ρ, hρ, ha⟩)
/-- Complete lattice structure on the domain algebra `DomElem Q`. -/
instance instCompleteLattice : CompleteLattice (DomElem Q) where
  __ := (inferInstance : PartialOrder {a : Q // a ∈ domElements Q})
  top := ⟨1, mem_domElements_iff.mpr dom_one⟩; bot := ⟨⊥, mem_domElements_iff.mpr dom_bot⟩
  sup ρ σ := ⟨ρ.val ⊔ σ.val, mem_domElements_iff.mpr <| by
    rw [dom_sup, mem_domElements_iff.mp ρ.prop, mem_domElements_iff.mp σ.prop]⟩
  inf ρ σ := ⟨ρ.val * σ.val, domElements_mul_mem ρ.prop σ.prop⟩
  sSup S := ⟨sSup (Subtype.val '' S), sSup_val_mem S⟩
  sInf S := ⟨sSup (Subtype.val '' {τ : DomElem Q | ∀ ρ ∈ S, τ.val ≤ ρ.val}), sSup_val_mem _⟩
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right; sup_le _ _ _ := sup_le
  inf_le_left ρ σ := (domElements_isGLB_mul ρ.prop σ.prop).1
  inf_le_right ρ σ := (domElements_isGLB_mul ρ.prop σ.prop).2.1
  le_inf τ ρ σ := (domElements_isGLB_mul ρ.prop σ.prop).2.2 τ.prop
  isLUB_sSup _ := ⟨fun _ hρ ↦ le_sSup (Set.mem_image_of_mem Subtype.val hρ),
    fun _ h ↦ sSup_le fun _ ⟨_, hσ, hv⟩ ↦ hv ▸ h hσ⟩
  isGLB_sInf _ := ⟨fun ρ hρ ↦ sSup_le fun _ ⟨_, hτ, hv⟩ ↦ hv ▸ hτ ρ hρ,
    fun _ h ↦ le_sSup (Set.mem_image_of_mem Subtype.val fun _ hρ ↦ h hρ)⟩
  le_top ρ := mem_subidentities_iff.mp (domElements_subset_subidentities ρ.prop); bot_le _ := bot_le
@[simp] lemma val_le_val {ρ σ : DomElem Q} : ρ.val ≤ σ.val ↔ ρ ≤ σ := by rfl
@[simp] lemma val_top : (⊤ : DomElem Q).val = 1 := by rfl
@[simp] lemma val_bot : (⊥ : DomElem Q).val = ⊥ := by rfl
@[simp] lemma val_sup (ρ σ : DomElem Q) : (ρ ⊔ σ).val = ρ.val ⊔ σ.val := by rfl
@[simp] lemma val_inf (ρ σ : DomElem Q) : (ρ ⊓ σ).val = ρ.val * σ.val := by rfl
@[simp] lemma val_sSup (S : Set (DomElem Q)) : (sSup S).val = sSup (Subtype.val '' S) := by rfl
/-- Frame (complete Heyting / distributive lattice) structure on `DomElem Q`. -/
instance instFrame : Order.Frame (DomElem Q) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun ρ S ↦ by
        rw [← val_le_val, val_inf, val_sSup, Prequantale.mul_sSup_distrib]
        exact iSup₂_le fun a ⟨σ, hσ, ha⟩ ↦
          (ha ▸ le_rfl : ρ.val * a ≤ (ρ ⊓ σ).val).trans (le_biSup (fun τ ↦ ρ ⊓ τ) hσ) }
end DomElem

/-! ### 5. Boolean Quantales and Boolean Modal Quantales -/
/-- Subidentity subtype `Q_1 = {x : Q // x ∈ subidentities Q}`. -/
@[expose] def SubidElem (Q : Type u) [CompleteLattice Q] [Prequantale Q] : Type u :=
  {x : Q // x ∈ subidentities Q}

section BooleanSubidHelpers
variable {Q : Type u} [CompleteBooleanAlgebra Q] [Prequantale Q]
open NonUnitalPrequantale
/-- Multiplicative idempotence `x * x = x` of subidentities in a Boolean prequantale. -/
theorem mul_self_of_le_one {x : Q} (hx : x ≤ 1) : x * x = x := by
  have h0 : x * (1 \ x) ≤ ⊥ := (le_inf ((mul_mono_right x sdiff_le).trans_eq (mul_one x))
    ((mul_mono_left hx _).trans_eq (one_mul _))).trans_eq inf_sdiff_self_right
  refine le_antisymm ((mul_mono_right x hx).trans_eq (mul_one x)) ?_
  conv_lhs => rw [← mul_one x, ← sup_sdiff_cancel_right hx, mul_sup_distrib]
  exact sup_le le_rfl (h0.trans bot_le)
/-- In a Boolean prequantale, multiplication of subidentities coincides with binary meet. -/
theorem mul_eq_inf_of_le_one {x y : Q} (hx : x ≤ 1) (hy : y ≤ 1) : x * y = x ⊓ y := by
  exact le_antisymm (le_inf ((mul_mono_right x hy).trans_eq (mul_one x))
    ((mul_mono_left hx y).trans_eq (one_mul y))) <|
    (mul_self_of_le_one (inf_le_left.trans hx)).symm.le.trans
      ((mul_mono_right _ inf_le_right).trans (mul_mono_left inf_le_left y))
/-- Relative complement `1 \ x` in the subidentity algebra of a Boolean prequantale. -/
@[expose] def subidCompl (x : Q) : Q := 1 \ x
@[simp] lemma subidCompl_apply (x : Q) : subidCompl x = 1 \ x := by rfl
end BooleanSubidHelpers

namespace SubidElem
variable {Q : Type u} [CompleteBooleanAlgebra Q] [Prequantale Q]
open NonUnitalPrequantale
lemma le_one (x : SubidElem Q) : x.val ≤ 1 := by exact mem_subidentities_iff.mp x.prop
/-- Coercion from `SubidElem Q` to `Q`. -/
instance instCoeOut : CoeOut (SubidElem Q) Q := ⟨Subtype.val⟩
/-- Extensionality for `SubidElem Q`. -/
@[ext] theorem ext {x y : SubidElem Q} (h : x.val = y.val) : x = y := by exact Subtype.ext h
/-- Multiplicative unit `1` on `SubidElem Q`. -/
instance instOne : One (SubidElem Q) := ⟨⟨1, mem_subidentities_iff.mpr le_rfl⟩⟩
/-- Subidentity multiplication `(x * y).val = x.val * y.val` on `SubidElem Q`. -/
instance instMul : Mul (SubidElem Q) where
  mul x y := ⟨x.val * y.val, mem_subidentities_iff.mpr <|
    (mul_mono_right x.val (le_one y)).trans ((mul_one x.val).trans_le (le_one x))⟩
/-- Complete Boolean algebra structure on the subidentity algebra `SubidElem Q`. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (SubidElem Q) where
  __ := (inferInstance : PartialOrder {x : Q // x ∈ subidentities Q})
  top := 1; bot := ⟨⊥, mem_subidentities_iff.mpr bot_le⟩; inf x y := x * y
  sup x y := ⟨x.val ⊔ y.val, mem_subidentities_iff.mpr (sup_le (le_one x) (le_one y))⟩
  compl x := ⟨subidCompl x.val, mem_subidentities_iff.mpr sdiff_le⟩
  sdiff x y := ⟨x.val \ y.val, mem_subidentities_iff.mpr (sdiff_le.trans (le_one x))⟩
  himp x y := ⟨subidCompl x.val ⊔ y.val, mem_subidentities_iff.mpr (sup_le sdiff_le (le_one y))⟩
  sSup S := ⟨sSup (Subtype.val '' S),
    mem_subidentities_iff.mpr (sSup_le fun _ ⟨x, _, hx⟩ ↦ hx ▸ le_one x)⟩
  sInf S := ⟨1 ⊓ sInf (Subtype.val '' S), mem_subidentities_iff.mpr inf_le_left⟩
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right; sup_le _ _ _ := sup_le
  inf_le_left x y := (mul_eq_inf_of_le_one (le_one x) (le_one y)).le.trans inf_le_left
  inf_le_right x y := (mul_eq_inf_of_le_one (le_one x) (le_one y)).le.trans inf_le_right
  le_inf _ x y h1 h2 := (le_inf h1 h2).trans_eq (mul_eq_inf_of_le_one (le_one x) (le_one y)).symm
  le_sup_inf x y z := (mul_eq_inf_of_le_one (sup_le (le_one x) (le_one y))
    (sup_le (le_one x) (le_one z))).le.trans <| le_sup_inf.trans_eq
    (congrArg (x.val ⊔ ·) (mul_eq_inf_of_le_one (le_one y) (le_one z)).symm)
  isLUB_sSup _ := ⟨fun _ hx ↦ le_sSup (Set.mem_image_of_mem Subtype.val hx),
    fun _ h ↦ sSup_le fun _ ⟨_, hy, hv⟩ ↦ hv ▸ h hy⟩
  isGLB_sInf _ := ⟨fun _ hx ↦ inf_le_right.trans (sInf_le (Set.mem_image_of_mem Subtype.val hx)),
    fun y h ↦ le_inf (le_one y) (le_sInf fun _ ⟨_, hx, hv⟩ ↦ hv ▸ h hx)⟩
  le_top x := le_one x; bot_le _ := bot_le
  inf_compl_le_bot x := (mul_eq_inf_of_le_one x.le_one sdiff_le).le.trans inf_sdiff_self_right.le
  top_le_sup_compl x := (sup_sdiff_cancel_right x.le_one).symm.le
  sdiff_eq x y := ext <| by
    change x.val \ y.val = x.val * (1 \ y.val)
    rw [mul_eq_inf_of_le_one x.le_one sdiff_le, sdiff_eq, sdiff_eq, ← inf_assoc,
      inf_of_le_left x.le_one]
  himp_eq x y := ext (sup_comm (subidCompl x.val) y.val)
@[simp] lemma val_top : (⊤ : SubidElem Q).val = 1 := by rfl
@[simp] lemma val_bot : (⊥ : SubidElem Q).val = ⊥ := by rfl
@[simp] lemma val_compl (x : SubidElem Q) : (xᶜ).val = subidCompl x.val := by rfl
@[simp] lemma inf_eq_mul (x y : SubidElem Q) : x ⊓ y = x * y := by rfl
end SubidElem

private lemma map_sSup_of_adj {Q : Type u} [CompleteBooleanAlgebra Q] [Prequantale Q] {d : Q → Q}
    (hd1 : ∀ a, d a ≤ 1) (hadj : ∀ (a ρ : Q), ρ ≤ 1 → (d a ≤ ρ ↔ a ≤ ρ * ⊤)) (s : Set Q) :
    d (sSup s) = ⨆ a ∈ s, d a := by
  have h2 : (⨆ a ∈ s, d a) ≤ 1 := iSup₂_le fun a _ ↦ hd1 a
  have hiff : ∀ ρ : Q, ρ ≤ 1 → (d (sSup s) ≤ ρ ↔ (⨆ a ∈ s, d a) ≤ ρ) := fun ρ hρ ↦ by
    rw [hadj _ ρ hρ, sSup_le_iff, iSup₂_le_iff]; exact forall₂_congr fun a _ ↦ (hadj a ρ hρ).symm
  exact le_antisymm ((hiff _ h2).mpr le_rfl) ((hiff _ (hd1 _)).mp le_rfl)
namespace FinitaryDomainQuantale
variable {Q : Type u} [CompleteBooleanAlgebra Q] [FinitaryDomainQuantale Q]
open NonUnitalPrequantale
/-- In a Boolean finitary domain quantale, `dom` fixes every subidentity `ρ ≤ 1`. -/
theorem dom_eq_self_of_le_one {ρ : Q} (hρ : ρ ≤ 1) : dom ρ = ρ := by
  refine le_antisymm ?_ ((fin_mul_self ρ).symm.le.trans
    ((mul_mono_right _ hρ).trans_eq (mul_one _)))
  have h0 : dom ((1 \ ρ) * dom ρ) = ⊥ := by
    rw [dom_mul_dom, mul_eq_inf_of_le_one sdiff_le hρ, inf_comm, inf_sdiff_self_right, dom_bot]
  have hinf : dom ρ ⊓ (1 \ ρ) = ⊥ := by
    rw [inf_comm, ← mul_eq_inf_of_le_one sdiff_le (dom_le_one ρ), ← fin_mul_self ((1 \ ρ) * _), h0,
      bot_mul]
  calc dom ρ = (dom ρ ⊓ ρ) ⊔ (dom ρ ⊓ (1 \ ρ)) := by
        rw [← inf_sup_left, sup_sdiff_cancel_right hρ, inf_of_le_left (dom_le_one ρ)]
    _ ≤ ρ := by rw [hinf, sup_bot_eq]; exact inf_le_right
/-- Top adjunction `dom(a) ≤ ρ ↔ a ≤ ρ * ⊤` (`ρ ≤ 1`) in a Boolean finitary domain quantale. -/
theorem dom_le_iff_le_mul_top_of_le_one (a : Q) {ρ : Q} (hρ : ρ ≤ 1) : dom a ≤ ρ ↔ a ≤ ρ * ⊤ := by
  exact finDOps.le_iff_top (dom_eq_self_of_le_one hρ)
/-- Automatic `sSup`-preservation of `dom` in any Boolean finitary domain quantale. -/
theorem dom_sSup_of_boolean (s : Set Q) : dom (sSup s) = ⨆ a ∈ s, dom a := by
  exact map_sSup_of_adj dom_le_one (fun a _ hρ ↦ dom_le_iff_le_mul_top_of_le_one a hρ) s
/-- Every Boolean `FinitaryDomainQuantale` automatically upgrades to a full `DomainQuantale`. -/
@[instance_reducible] def toDomainQuantaleOfBoolean : DomainQuantale Q where
  dom := dom; le_dom_mul := le_dom_mul; dom_mul_dom := dom_mul_dom; dom_le_one := dom_le_one
  dom_sSup := dom_sSup_of_boolean
end FinitaryDomainQuantale

section BooleanModalLaws
variable {Q : Type u} [CompleteBooleanAlgebra Q]
open ModalPrequantale ModalQuantale NonUnitalPrequantale
/-- In a Boolean modal quantale, domain elements coincide with all subidentities. -/
theorem domElements_eq_subidentities [ModalQuantale Q] : domElements Q = subidentities Q := by
  exact Set.Subset.antisymm domElements_subset_subidentities fun _ hρ ↦
    mem_domElements_iff.mpr (FinitaryDomainQuantale.dom_eq_self_of_le_one
      (mem_subidentities_iff.mp hρ))
/-- In a Boolean quantale, any map `d : Q → Q` with `d a ≤ 1` and `d a ≤ ρ ↔ a ≤ ρ * ⊤` (`ρ ≤ 1`)
automatically satisfies weak locality `d (a * b) ≤ d (a * d b)`. -/
theorem booleanPredomain_weakLocality [UnitalQuantale Q] {d : Q → Q} (hd_le_one : ∀ a : Q, d a ≤ 1)
    (hd_adj : ∀ (a ρ : Q), ρ ≤ 1 → (d a ≤ ρ ↔ a ≤ ρ * ⊤)) (a b : Q) : d (a * b) ≤ d (a * d b) := by
  rw [hd_adj (a * b) (d (a * d b)) (hd_le_one _)]
  have hb := (hd_adj b (d b) (hd_le_one b)).mp le_rfl
  have hab := (hd_adj (a * d b) (d (a * d b)) (hd_le_one _)).mp le_rfl
  calc a * b ≤ (a * d b) * ⊤ := by rw [mul_assoc]; exact mul_mono_right a hb
    _ ≤ d (a * d b) * (⊤ * ⊤) := by rw [← mul_assoc]; exact mul_mono_left hab ⊤
    _ ≤ d (a * d b) * ⊤ := mul_mono_right _ le_top
/-- Converse Boolean characterization of domain quantales: on a Boolean unital quantale, any
`d : Q → Q` bounded by `1`, satisfying `d a ≤ ρ ↔ a ≤ ρ * ⊤` (`ρ ≤ 1`) and
`d (a * d b) ≤ d (a * b)`, defines a `DomainQuantale Q`. -/
@[instance_reducible] def DomainQuantale.ofBooleanAdjunction [UnitalQuantale Q] (d : Q → Q)
    (hd_le_one : ∀ a : Q, d a ≤ 1) (hd_adj : ∀ (a ρ : Q), ρ ≤ 1 → (d a ≤ ρ ↔ a ≤ ρ * ⊤))
    (hd_loc : ∀ a b : Q, d (a * d b) ≤ d (a * b)) : DomainQuantale Q where
  dom := d; dom_le_one := hd_le_one
  le_dom_mul a := by
    have ha_top := (hd_adj a (d a) (hd_le_one a)).mp le_rfl
    have hkill : (1 \ d a) * a ≤ ⊥ := ((by rw [mul_assoc]; exact mul_mono_right _ ha_top :
      (1 \ d a) * a ≤ ((1 \ d a) * d a) * ⊤)).trans_eq
      (by rw [mul_eq_inf_of_le_one sdiff_le (hd_le_one a), inf_comm, inf_sdiff_self_right, bot_mul])
    conv_lhs => rw [← one_mul a, ← sup_sdiff_cancel_right (hd_le_one a), sup_mul_distrib]
    exact sup_le le_rfl (hkill.trans bot_le)
  dom_mul_dom a b := le_antisymm (hd_loc a b) (booleanPredomain_weakLocality hd_le_one hd_adj a b)
  dom_sSup s := map_sSup_of_adj hd_le_one hd_adj s

/-- Non-degenerate concrete witness for `DomainQuantale.ofBooleanAdjunction` on relational
subsets `Set (Bool × Bool)`: non-commutative multiplication, `d a ≤ 1`, the top adjunction
`d a ≤ ρ ↔ a ≤ ρ * ⊤` (`ρ ≤ 1`), domain locality `d (a * d b) ≤ d (a * b)`, and `d ≠ id`. -/
theorem domainQuantale_ofBooleanAdjunction_nondegenerate_witness :
    ∃ (Q : Type) (_ : CompleteBooleanAlgebra Q) (_ : UnitalQuantale Q) (d : Q → Q)
      (hd1 : ∀ a : Q, d a ≤ 1) (hadj : ∀ (a ρ : Q), ρ ≤ 1 → (d a ≤ ρ ↔ a ≤ ρ * ⊤))
      (hloc : ∀ a b : Q, d (a * d b) ≤ d (a * b)),
      (∃ a b : Q, a * b ≠ b * a) ∧ (∃ a : Q, d a ≠ a) ∧
        (DomainQuantale.ofBooleanAdjunction d hd1 hadj hloc).dom = d := by
  let mulR (R S : Set (Bool × Bool)) : Set (Bool × Bool) :=
    {p | ∃ b : Bool, (p.1, b) ∈ R ∧ (b, p.2) ∈ S}
  let oneR : Set (Bool × Bool) := {p | p.1 = p.2}
  let uq : UnitalQuantale (Set (Bool × Bool)) :=
    { mul := mulR, one := oneR
      mul_assoc R S T := Set.ext fun ⟨x, y⟩ ↦
        ⟨fun ⟨c, ⟨b, h1, h2⟩, h3⟩ ↦ ⟨b, h1, c, h2, h3⟩,
         fun ⟨b, h1, c, h2, h3⟩ ↦ ⟨c, ⟨b, h1, h2⟩, h3⟩⟩
      one_mul R := Set.ext fun ⟨x, y⟩ ↦
        ⟨fun ⟨b, h1, h2⟩ ↦ by change x = b at h1; exact h1 ▸ h2, fun h ↦ ⟨x, rfl, h⟩⟩
      mul_one R := Set.ext fun ⟨x, y⟩ ↦
        ⟨fun ⟨b, h1, h2⟩ ↦ by change b = y at h2; exact h2 ▸ h1, fun h ↦ ⟨y, h, rfl⟩⟩
      mul_sSup_distrib R 𝒮 := Set.ext fun ⟨x, y⟩ ↦ by
        change (∃ b : Bool, (x, b) ∈ R ∧ (b, y) ∈ sSup 𝒮) ↔
          (x, y) ∈ ⨆ S ∈ 𝒮, mulR R S
        simp only [sSup_eq_iSup, Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop, mulR]
        exact ⟨fun ⟨b, hb, S, hS, hby⟩ ↦ ⟨S, hS, b, hb, hby⟩,
          fun ⟨S, hS, b, hb, hby⟩ ↦ ⟨b, hb, S, hS, hby⟩⟩
      sSup_mul_distrib 𝒮 S := Set.ext fun ⟨x, y⟩ ↦ by
        change (∃ b : Bool, (x, b) ∈ sSup 𝒮 ∧ (b, y) ∈ S) ↔
          (x, y) ∈ ⨆ R ∈ 𝒮, mulR R S
        simp only [sSup_eq_iSup, Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop, mulR]
        exact ⟨fun ⟨b, ⟨R, hR, hxb⟩, hb⟩ ↦ ⟨R, hR, b, hxb, hb⟩,
          fun ⟨R, hR, b, hxb, hb⟩ ↦ ⟨b, ⟨R, hR, hxb⟩, hb⟩⟩ }
  let d : Set (Bool × Bool) → Set (Bool × Bool) := fun R ↦
    {p | p.1 = p.2 ∧ ∃ b : Bool, (p.1, b) ∈ R}
  have hd1 : ∀ R : Set (Bool × Bool), d R ≤ uq.one := fun _ _ h ↦ h.1
  have hadj : ∀ (R ρ : Set (Bool × Bool)), ρ ≤ uq.one →
      (d R ≤ ρ ↔ R ≤ uq.mul ρ ⊤) := fun R ρ hρ ↦ by
    refine ⟨fun h ⟨x, y⟩ hxy ↦ ⟨x, h ⟨rfl, y, hxy⟩, trivial⟩,
      fun h ⟨x, y⟩ ⟨hxy, b, hxb⟩ ↦ ?_⟩
    rcases h hxb with ⟨c, hxc, _⟩
    have hxy' : x = y := hxy
    have hce' : x = c := hρ hxc
    subst hxy' hce'
    exact hxc
  have hloc : ∀ R S : Set (Bool × Bool),
      d (uq.mul R (d S)) ≤ d (uq.mul R S) := by
    rintro R S ⟨x, y⟩ ⟨hxy, b, c, hxc, hcb, w, hcw⟩
    have hcb' : c = b := hcb
    exact ⟨hxy, w, c, hxc, hcb' ▸ hcw⟩
  refine ⟨Set (Bool × Bool), inferInstance, uq, d, hd1, hadj, hloc,
    ⟨{(false, true)}, {(true, false)}, fun h ↦ ?_⟩,
    ⟨{(false, true)}, fun h ↦ ?_⟩, rfl⟩
  · have h' : mulR {(false, true)} {(true, false)} =
        mulR {(true, false)} {(false, true)} := h
    have hm : (false, false) ∈ mulR {(false, true)} {(true, false)} :=
      ⟨true, rfl, rfl⟩
    rw [h'] at hm
    rcases hm with ⟨b, h1, _⟩
    simp at h1
  · have hm : (false, false) ∈ d {(false, true)} := ⟨rfl, true, rfl⟩
    rw [h] at hm
    simp at hm
end BooleanModalLaws

section AntidomainLaws
variable {Q : Type u} [CompleteBooleanAlgebra Q]
open ModalPrequantale ModalQuantale NonUnitalPrequantale
/-- Boolean antidomain operator `adom(a) = 1 \ dom(a)`. -/
def adom [ModalPrequantale Q] (a : Q) : Q := 1 \ dom a
lemma adom_apply [ModalPrequantale Q] (a : Q) : adom a = 1 \ dom a := by rfl
/-- Boolean anticodomain operator `acod(a) = 1 \ cod(a)`. -/
def acod [ModalPrequantale Q] (a : Q) : Q := 1 \ cod a
lemma acod_apply [ModalPrequantale Q] (a : Q) : acod a = 1 \ cod a := by rfl
/-- Exhaustiveness `adom(a) ⊔ dom(a) = 1` in a Boolean modal prequantale. -/
@[simp] theorem adom_sup_dom [ModalPrequantale Q] (a : Q) : adom a ⊔ dom a = 1 := by
  rw [adom_apply, sdiff_sup_cancel (dom_le_one a)]
/-- Dual exhaustiveness `acod(a) ⊔ cod(a) = 1` in a Boolean modal prequantale. -/
@[simp] theorem acod_sup_cod [ModalPrequantale Q] (a : Q) : acod a ⊔ cod a = 1 := by
  rw [acod_apply, sdiff_sup_cancel (cod_le_one a)]
/-- De Morgan law `adom(a ⊔ b) = adom(a) * adom(b)` in a Boolean modal prequantale. -/
theorem adom_sup [ModalPrequantale Q] (a b : Q) : adom (a ⊔ b) = adom a * adom b := by
  rw [adom_apply, adom_apply, adom_apply, dom_sup,
    mul_eq_inf_of_le_one sdiff_le sdiff_le, sdiff_sup]
/-- Dual De Morgan law `acod(a ⊔ b) = acod(a) * acod(b)` in a Boolean modal prequantale. -/
theorem acod_sup [ModalPrequantale Q] (a b : Q) : acod (a ⊔ b) = acod a * acod b := by
  rw [acod_apply, acod_apply, acod_apply, cod_sup,
    mul_eq_inf_of_le_one sdiff_le sdiff_le, sdiff_sup]
/-- Left annihilation `adom(a) * a = ⊥` in a Boolean weakly local modal quantale. -/
@[simp] theorem adom_mul_self [WeaklyLocalModalQuantale Q] (a : Q) : adom a * a = ⊥ := by
  calc adom a * a = (adom a * dom a) * a := by rw [mul_assoc, dom_mul_self]
    _ = ⊥ := by
      rw [adom_apply, mul_eq_inf_of_le_one sdiff_le (dom_le_one a), inf_comm,
        inf_sdiff_self_right, bot_mul]
/-- Right annihilation `a * acod(a) = ⊥` in a Boolean weakly local modal quantale. -/
@[simp] theorem mul_acod_self [WeaklyLocalModalQuantale Q] (a : Q) : a * acod a = ⊥ := by
  exact op_eq (adom_mul_self (qop a))
/-- Double antidomain identity `dom(a) = adom(adom(a))` in a Boolean modal quantale. -/
theorem dom_eq_adom_adom [ModalQuantale Q] (a : Q) : dom a = adom (adom a) := by
  have hadom : dom (1 \ dom a) = 1 \ dom a := FinitaryDomainQuantale.dom_eq_self_of_le_one sdiff_le
  rw [adom_apply, adom_apply, hadom, sdiff_sdiff_right_self, inf_of_le_right (dom_le_one a)]
/-- Double anticodomain identity `cod(a) = acod(acod(a))` in a Boolean modal quantale. -/
theorem cod_eq_acod_acod [ModalQuantale Q] (a : Q) : cod a = acod (acod a) := by
  exact op_eq (dom_eq_adom_adom (qop a))
/-- Antidomain locality `adom(a * b) = adom(a * adom(adom(b)))` in a Boolean modal quantale. -/
theorem adom_mul_adom_adom [ModalQuantale Q] (a b : Q) : adom (a * b) = adom (a * adom (adom b)) :=
  by rw [← dom_eq_adom_adom b, adom_apply, adom_apply, dom_locality]
/-- Anticodomain locality `acod(a * b) = acod(acod(acod(a)) * b)` in a Boolean modal quantale. -/
theorem acod_acod_acod_mul [ModalQuantale Q] (a b : Q) : acod (a * b) = acod (acod (acod a) * b) :=
  by rw [← cod_eq_acod_acod a, acod_apply, acod_apply, cod_locality]
end AntidomainLaws

/-- Counterexample showing that in a Boolean unital quantale, `d a ≤ 1`, the adjunction
`d a ≤ ρ ↔ a ≤ ρ * ⊤` (`ρ ≤ 1`), and weak locality `d (a * b) ≤ d (a * d b)` do not imply full
domain locality `d (a * d b) = d (a * b)`. -/
theorem exists_booleanAdjunction_weakLocality_not_domainLocality :
    ∃ (Q : Type) (_ : CompleteBooleanAlgebra Q) (_ : UnitalQuantale Q) (d : Q → Q),
      (∀ a : Q, d a ≤ 1) ∧ (∀ (a ρ : Q), ρ ≤ 1 → (d a ≤ ρ ↔ a ≤ ρ * ⊤)) ∧
      (∀ a b : Q, d (a * b) ≤ d (a * d b)) ∧ ∃ a b : Q, d (a * d b) ≠ d (a * b) := by
  let mulP (x y : Prop × Prop) : Prop × Prop := (x.1 ∧ y.1, (x.1 ∧ y.2) ∨ (x.2 ∧ y.1))
  let uq : UnitalQuantale (Prop × Prop) :=
    { mul := mulP, one := (True, False)
      mul_assoc x y z := by change mulP (mulP x y) z = mulP x (mulP y z); ext <;> tauto
      one_mul x := by change mulP (True, False) x = x; ext <;> simp [mulP]
      mul_one x := by change mulP x (True, False) = x; ext <;> simp [mulP]
      mul_sSup_distrib x s := by
        change mulP x (sSup s) = ⨆ y ∈ s, mulP x y
        ext <;> simp only [mulP, sSup_eq_iSup, Prod.fst_iSup, Prod.snd_iSup, iSup_Prop_eq] <;> grind
      sSup_mul_distrib s y := by
        change mulP (sSup s) y = ⨆ x ∈ s, mulP x y
        ext <;> simp only [mulP, sSup_eq_iSup, Prod.fst_iSup, Prod.snd_iSup, iSup_Prop_eq] <;>
          grind }
  let d : Prop × Prop → Prop × Prop := fun a ↦ (a.1 ∨ a.2, False)
  have hd1 : ∀ a : Prop × Prop, d a ≤ (True, False) := fun _ ↦ ⟨fun _ ↦ trivial, False.elim⟩
  have hadj : ∀ (a ρ : Prop × Prop), ρ ≤ (True, False) → (d a ≤ ρ ↔ a ≤ mulP ρ (True, True)) := by
    intro a ρ hρ; have hρ2 : ¬ ρ.2 := hρ.2
    change ((a.1 ∨ a.2 → ρ.1) ∧ (False → ρ.2)) ↔
      ((a.1 → ρ.1 ∧ True) ∧ (a.2 → (ρ.1 ∧ True) ∨ (ρ.2 ∧ True)))
    simp [hρ2]; tauto
  refine ⟨Prop × Prop, inferInstance, uq, d, hd1, hadj,
    @booleanPredomain_weakLocality (Prop × Prop) _ uq d hd1 hadj, (False, True), (False, True),
    fun h ↦ ?_⟩
  have h1 : d (mulP (False, True) (d (False, True))) = d (mulP (False, True) (False, True)) := h
  have h2 := congrArg Prod.fst h1; simp [d, mulP] at h2

end Papers.arxiv_2105_00188

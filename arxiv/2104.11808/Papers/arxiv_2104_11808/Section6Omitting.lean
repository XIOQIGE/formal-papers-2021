module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Libor Barto, Zarathustra Brady, Andrei
   Bulatov, Marcin Kozik, Dmitriy Zhuk, "Unifying the Three Algebraic Approaches to the CSP via
   Minimal Taylor Algebras", arXiv:2104.11808, https://arxiv.org/abs/2104.11808, DOI:
   https://doi.org/10.46298/theoretics.24.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11808.Defs
import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.AppendixA
import Papers.arxiv_2104_11808.Section4Connected
import Papers.arxiv_2104_11808.Section4Abs
import Papers.arxiv_2104_11808.CyclicTerms
import Papers.arxiv_2104_11808.Section5General
import Papers.arxiv_2104_11808.Section5MajClone
import Papers.arxiv_2104_11808.Section5Center
import Papers.arxiv_2104_11808.Section5EdgeQuotients
import Papers.arxiv_2104_11808.Section5Edges
import Papers.arxiv_2104_11808.Section5BinStable
import Papers.arxiv_2104_11808.Section5AbsStable
import Papers.arxiv_2104_11808.Section5Unified
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Section 6 (Part 1): Omitting Edge Types, `m`-Free, and Binary Commutative Operations

This module defines the edge-type omission predicates (`IsAFree`, `IsSFree`, `IsMFree`, `IsZ2Free`,
`IsSMFree`, `IsASFree`), proves their transfer to subalgebras and quotients, and establishes:
- `thm_m_free` (Theorem 6.3): characterization of `m`-free minimal Taylor algebras via equivalence
  of 3-absorption and 2-absorption on subalgebras and uniqueness of minimal 3-absorbing
  subuniverses;
- `prop_commutative` (Proposition D.1) and `thm_m2_free` (Theorem 6.4): characterization of
  `m`-free minimal Taylor algebras without `ℤ/2`-edges via binary commutative operations and
  generation by binary operations.
-/

namespace Papers.arxiv_2104_11808

universe u v w

public section

/-! ### Edge-Type Omission Predicates (Section 6) -/

namespace FinAlg

/-- Section 6: `𝒜` is `a`-free if it has no abelian edges. -/
@[expose] def IsAFree {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∀ a b : A, ¬ 𝒜.IsAbelianEdge a b

/-- Section 6: `𝒜` is `s`-free if it has no semilattice edges. -/
@[expose] def IsSFree {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∀ a b : A, ¬ 𝒜.IsSemilatticeEdge a b

/-- Section 6: `𝒜` is `m`-free if it has no majority edges. -/
@[expose] def IsMFree {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∀ a b : A, ¬ 𝒜.IsMajorityEdge a b

/-- Section 6: `𝒜` has no `ℤ/2`-edges. -/
@[expose] def IsZ2Free {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∀ a b : A, ¬ 𝒜.IsZ2Edge a b

/-- Section 6: `𝒜` is `sm`-free if it has neither semilattice nor majority edges. -/
@[expose] def IsSMFree {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  𝒜.IsSFree ∧ 𝒜.IsMFree

/-- Section 6: `𝒜` is `as`-free if it has neither abelian nor semilattice edges. -/
@[expose] def IsASFree {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  𝒜.IsAFree ∧ 𝒜.IsSFree

end FinAlg

/-! ### Transfer of Edge-Omission Properties to Subalgebras and Quotients -/

private theorem clone_mapEquiv_trans {A : Type u} {B : Type v} {C : Type w}
    (c : Clone A) (e₁ : A ≃ B) (e₂ : B ≃ C) :
    (c.mapEquiv e₁).mapEquiv e₂ = c.mapEquiv (e₁.trans e₂) := by
  ext n f
  change (fun x => e₁.symm (e₂.symm (f (fun i => e₂ (e₁ (x i)))))) ∈ c.ops n ↔
    (fun x => e₁.symm (e₂.symm (f (fun i => e₂ (e₁ (x i)))))) ∈ c.ops n
  rfl

private theorem clone_mapEquiv_of_iso {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (e : FinAlg.Iso 𝒜 ℬ) :
    𝒜.clone.mapEquiv e.toEquiv = ℬ.clone := by
  have hfwd : ∀ {n} {f : (Fin n → A) → A}, 𝒜.TermOp n f →
      ℬ.TermOp n (fun x => e.toEquiv (f (fun i => e.toEquiv.symm (x i)))) := by
    intro n f hf
    induction hf with
    | proj i =>
      convert FinAlg.TermOp.proj i using 1; funext x; exact e.toEquiv.apply_symm_apply (x i)
    | @comp s m hm gs _ ih =>
      convert FinAlg.TermOp.comp s hm ih using 1
      funext x; rw [e.map_interp]
  have hbwd : ∀ {n} {g : (Fin n → B) → B}, ℬ.TermOp n g →
      𝒜.TermOp n (fun x => e.toEquiv.symm (g (fun i => e.toEquiv (x i)))) := by
    intro n g hg
    induction hg with
    | proj i =>
      convert FinAlg.TermOp.proj i using 1; funext x; exact e.toEquiv.symm_apply_apply (x i)
    | @comp s m hm gs _ ih =>
      convert FinAlg.TermOp.comp s hm ih using 1
      funext x; apply e.toEquiv.injective
      rw [e.toEquiv.apply_symm_apply, e.map_interp]
      change ℬ.interp s (fun r => gs r (fun i => e.toEquiv (x i))) =
        ℬ.interp s (fun r => e.toEquiv (e.toEquiv.symm (gs r (fun i => e.toEquiv (x i)))))
      congr 1; funext r; exact (e.toEquiv.apply_symm_apply _).symm
  ext n g
  constructor
  · intro hg
    have ht := hfwd (FinAlg.mem_clone_iff.mp hg)
    refine FinAlg.mem_clone_iff.mpr ?_
    convert ht using 1; funext x; simp
  · intro hg
    exact FinAlg.mem_clone_iff.mpr (hbwd (FinAlg.mem_clone_iff.mp hg))

/-- Canonical equivalence between `Sg_ℬ(a, b)` (for `ℬ = 𝒜|_B`) and `Sg_𝒜(a.1, b.1)`. -/
private noncomputable def sgPairRestrictEquiv {σ : AlgSignature.{u}} {A : Type v}
    {𝒜 : FinAlg σ A} {B : Set A} (hB : 𝒜.IsSubuniverse B) (a b : B) :
    (𝒜.restrict B hB).sgPair a b ≃ 𝒜.sgPair a.1 b.1 :=
  have hle : 𝒜.sgPair a.1 b.1 ⊆ B :=
    𝒜.sg_min hB (by
      rintro z (hz | hz)
      · rw [hz]; exact a.2
      · rw [hz]; exact b.2)
  { toFun := fun z => ⟨z.1.1, by
      have hS : (𝒜.restrict B hB).IsSubuniverse {w : B | w.1 ∈ 𝒜.sgPair a.1 b.1} :=
        fun s ws hws => (𝒜.sg_isSubuniverse {a.1, b.1}) s (fun i => (ws i).1) hws
      exact (𝒜.restrict B hB).sg_min hS (by
        rintro w (hw | hw)
        · rw [hw]; exact 𝒜.left_mem_sgPair a.1 b.1
        · rw [hw]; exact 𝒜.right_mem_sgPair a.1 b.1) z.2⟩
    invFun := fun z => ⟨⟨z.1, hle z.2⟩, by
      let S' : Set A := Subtype.val '' ((𝒜.restrict B hB).sgPair a b)
      have hS' : 𝒜.IsSubuniverse S' := fun s xs hxs => by
        choose zs hzs hzE using hxs
        refine ⟨(𝒜.restrict B hB).interp s zs, ((𝒜.restrict B hB).sg_isSubuniverse _) s zs hzs, ?_⟩
        change 𝒜.interp s (fun i => (zs i).1) = 𝒜.interp s xs
        congr 1; funext i; exact hzE i
      have hgen : ({a.1, b.1} : Set A) ⊆ S' := by
        rintro w (hw | hw)
        · rw [hw]; exact ⟨a, (𝒜.restrict B hB).left_mem_sgPair a b, rfl⟩
        · rw [hw]; exact ⟨b, (𝒜.restrict B hB).right_mem_sgPair a b, rfl⟩
      obtain ⟨z', hz', hwE⟩ := 𝒜.sg_min hS' hgen z.2
      have hze : z' = ⟨z.1, hle z.2⟩ := Subtype.ext hwE; rwa [← hze]⟩
    left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ => Subtype.ext rfl }

/-- Pull back a congruence on `Sg_{𝒜|_B}(a, b)` to `Sg_𝒜(a, b)` via `sgPairRestrictEquiv`. -/
private noncomputable def sgPairRestrictPullbackCong {σ : AlgSignature.{u}} {A : Type v}
    {𝒜 : FinAlg σ A} {B : Set A} (hB : 𝒜.IsSubuniverse B) {a b : B}
    (θ : ((𝒜.restrict B hB).sgPairAlg a b).Congruence) :
    (𝒜.sgPairAlg a.1 b.1).Congruence :=
  let e := sgPairRestrictEquiv hB a b
  { rel := fun u v => θ.rel (e.symm u) (e.symm v)
    iseqv := ⟨fun _ => θ.iseqv.1 _, fun h => θ.iseqv.2 h, fun h1 h2 => θ.iseqv.3 h1 h2⟩
    compat := fun s us vs huv => θ.compat s (fun i => e.symm (us i)) (fun i => e.symm (vs i)) huv }

private theorem sgPairRestrictPullbackCong_isProper {σ : AlgSignature.{u}} {A : Type v}
    {𝒜 : FinAlg σ A} {B : Set A} (hB : 𝒜.IsSubuniverse B) {a b : B}
    {θ : ((𝒜.restrict B hB).sgPairAlg a b).Congruence} (hθprop : θ.IsProper) :
    (sgPairRestrictPullbackCong hB θ).IsProper := fun htop => hθprop (by
  let e := sgPairRestrictEquiv hB a b
  ext u v
  have h : (sgPairRestrictPullbackCong hB θ).rel (e u) (e v) := by rw [htop]; trivial
  exact ⟨fun _ => trivial, fun _ => by simpa [sgPairRestrictPullbackCong, e] using h⟩)

/-- `IsMFree` passes to subalgebras. -/
theorem isMFree_restrict {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsSubuniverse B) (hM : 𝒜.IsMFree) :
    (𝒜.restrict B hB).IsMFree := by
  rintro a b ⟨θ, hθprop, mB, hmB_clo, hmB_maj⟩
  let e := sgPairRestrictEquiv hB a b
  let θA := sgPairRestrictPullbackCong hB θ
  obtain ⟨m, hm_term, hm_eq⟩ := FinAlg.termOp_of_restrict hB (FinAlg.mem_clone_iff.mp hmB_clo)
  refine hM a.1 b.1 ⟨θA, sgPairRestrictPullbackCong_isProper hB hθprop,
    m, FinAlg.mem_clone_iff.mpr hm_term, fun x y hx hy => ?_⟩
  have h1 := hmB_maj (e.symm x) (e.symm y)
    (hx.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h))
    (hy.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h))
  have hmk : ∀ u v w : 𝒜.sgPair a.1 b.1,
      e.symm ⟨m ![u.1, v.1, w.1],
        (𝒜.sg_isSubuniverse {a.1, b.1}).termOp hm_term
          (fun i => by fin_cases i; exacts [u.2, v.2, w.2])⟩ =
      ⟨mB ![(e.symm u).1, (e.symm v).1, (e.symm w).1],
        ((𝒜.restrict B hB).sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hmB_clo)
          (fun i => by fin_cases i; exacts [(e.symm u).2, (e.symm v).2, (e.symm w).2])⟩ :=
    fun u v w => Subtype.ext (Subtype.ext (by
      have h := (hm_eq ![(e.symm u).1, (e.symm v).1, (e.symm w).1]).symm
      change m (fun i => (![(e.symm u).1, (e.symm v).1, (e.symm w).1] i).1) =
        (mB ![(e.symm u).1, (e.symm v).1, (e.symm w).1]).1 at h
      change m ![u.1, v.1, w.1] = (mB ![(e.symm u).1, (e.symm v).1, (e.symm w).1]).1
      rw [← h]; congr 1; funext i; fin_cases i <;> rfl))
  refine ⟨?_, ?_, ?_⟩
  · change θ.rel (e.symm _) (e.symm x); rw [hmk x x y]; exact h1.1
  · change θ.rel (e.symm _) (e.symm x); rw [hmk x y x]; exact h1.2.1
  · change θ.rel (e.symm _) (e.symm x); rw [hmk y x x]; exact h1.2.2

/-- `IsSFree` passes to subalgebras. -/
theorem isSFree_restrict {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsSubuniverse B) (hS : 𝒜.IsSFree) :
    (𝒜.restrict B hB).IsSFree := by
  rintro a b ⟨θ, hθprop, fB, hfB_clo, h1, h2, h3, h4⟩
  let e := sgPairRestrictEquiv hB a b
  let θA := sgPairRestrictPullbackCong hB θ
  obtain ⟨f, hf_term, hf_eq⟩ := FinAlg.termOp_of_restrict hB (FinAlg.mem_clone_iff.mp hfB_clo)
  have hmk : ∀ u v : 𝒜.sgPair a.1 b.1,
      e.symm ⟨f ![u.1, v.1],
        (𝒜.sg_isSubuniverse {a.1, b.1}).termOp hf_term
          (fun i => by fin_cases i; exacts [u.2, v.2])⟩ =
      ⟨fB ![(e.symm u).1, (e.symm v).1],
        ((𝒜.restrict B hB).sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hfB_clo)
          (fun i => by fin_cases i; exacts [(e.symm u).2, (e.symm v).2])⟩ := fun u v => by
    apply Subtype.ext; apply Subtype.ext
    have h := (hf_eq ![(e.symm u).1, (e.symm v).1]).symm
    change f (fun i => (![(e.symm u).1, (e.symm v).1] i).1) =
      (fB ![(e.symm u).1, (e.symm v).1]).1 at h
    change f ![u.1, v.1] = (fB ![(e.symm u).1, (e.symm v).1]).1
    rw [← h]; congr 1; funext i; fin_cases i <;> rfl
  refine hS a.1 b.1 ⟨θA, sgPairRestrictPullbackCong_isProper hB hθprop,
    f, FinAlg.mem_clone_iff.mpr hf_term, ?_, ?_, ?_, ?_⟩
  · change θ.rel (e.symm _) (e.symm _)
    rw [hmk ⟨a.1, 𝒜.left_mem_sgPair a.1 b.1⟩ ⟨a.1, 𝒜.left_mem_sgPair a.1 b.1⟩]; exact h1
  · change θ.rel (e.symm _) (e.symm _)
    rw [hmk ⟨a.1, 𝒜.left_mem_sgPair a.1 b.1⟩ ⟨b.1, 𝒜.right_mem_sgPair a.1 b.1⟩]; exact h2
  · change θ.rel (e.symm _) (e.symm _)
    rw [hmk ⟨b.1, 𝒜.right_mem_sgPair a.1 b.1⟩ ⟨a.1, 𝒜.left_mem_sgPair a.1 b.1⟩]; exact h3
  · change θ.rel (e.symm _) (e.symm _)
    rw [hmk ⟨b.1, 𝒜.right_mem_sgPair a.1 b.1⟩ ⟨b.1, 𝒜.right_mem_sgPair a.1 b.1⟩]; exact h4

/-- `IsZ2Free` passes to subalgebras. -/
theorem isZ2Free_restrict {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsSubuniverse B) (hZ : 𝒜.IsZ2Free) :
    (𝒜.restrict B hB).IsZ2Free := by
  rintro a b ⟨θ, ⟨hθprop, hθab⟩, eZ, heZc⟩
  let e := sgPairRestrictEquiv hB a b
  let θA := sgPairRestrictPullbackCong hB θ
  let qe : Quotient θA.toSetoid ≃ Quotient θ.toSetoid :=
    { toFun := Quotient.lift (fun u => Quotient.mk θ.toSetoid (e.symm u))
        (fun _ _ h => Quotient.sound h)
      invFun := Quotient.lift (fun u => Quotient.mk θA.toSetoid (e u))
        (fun u v h => Quotient.sound (show θ.rel (e.symm (e u)) (e.symm (e v)) by
          rw [e.symm_apply_apply, e.symm_apply_apply]; exact h))
      left_inv := fun q => by induction q using Quotient.ind with | _ u => simp
      right_inv := fun q => by induction q using Quotient.ind with | _ u => simp }
  have hqe_hom : ∀ (s : σ.Sym) (ws : Fin (σ.arity s) → Quotient θA.toSetoid),
      qe (((𝒜.sgPairAlg a.1 b.1).quotient θA).interp s ws) =
        (((𝒜.restrict B hB).sgPairAlg a b).quotient θ).interp s (fun i => qe (ws i)) := by
    intro s ws
    choose us hus using fun i => Quotient.exists_rep (ws i)
    rw [show ws = fun i => Quotient.mk θA.toSetoid (us i) from funext fun i => (hus i).symm,
      FinAlg.quotient_interp_mk]
    change Quotient.mk θ.toSetoid (e.symm ((𝒜.sgPairAlg a.1 b.1).interp s us)) =
      (((𝒜.restrict B hB).sgPairAlg a b).quotient θ).interp s
        (fun i => Quotient.mk θ.toSetoid (e.symm (us i)))
    rw [FinAlg.quotient_interp_mk]
    rfl
  have hθA_ab : ((𝒜.sgPairAlg a.1 b.1).quotient θA).IsAbelian := by
    obtain ⟨η, hηd, hηo⟩ := hθab
    refine ⟨{
      rel := fun p q => η.rel (qe p.1, qe p.2) (qe q.1, qe q.2)
      iseqv := ⟨fun _ => η.iseqv.1 _, fun h => η.iseqv.2 h, fun h1 h2 => η.iseqv.3 h1 h2⟩
      compat := fun s ps qs hpq => by
        have hc := η.compat s (fun i => (qe (ps i).1, qe (ps i).2))
          (fun i => (qe (qs i).1, qe (qs i).2)) hpq
        change η.rel (qe (((𝒜.sgPairAlg a.1 b.1).quotient θA).interp s (fun i => (ps i).1)),
          qe (((𝒜.sgPairAlg a.1 b.1).quotient θA).interp s (fun i => (ps i).2)))
          (qe (((𝒜.sgPairAlg a.1 b.1).quotient θA).interp s (fun i => (qs i).1)),
          qe (((𝒜.sgPairAlg a.1 b.1).quotient θA).interp s (fun i => (qs i).2)))
        rw [hqe_hom, hqe_hom, hqe_hom, hqe_hom]; exact hc },
      fun p q => hηd (qe p) (qe q),
      fun p q r h => qe.injective (hηo (qe p) (qe q) (qe r) h)⟩
  have hclo_eq : (((𝒜.sgPairAlg a.1 b.1).quotient θA).clone.mapEquiv qe) =
      (((𝒜.restrict B hB).sgPairAlg a b).quotient θ).clone := by
    let hiso : FinAlg.Iso ((𝒜.sgPairAlg a.1 b.1).quotient θA)
        (((𝒜.restrict B hB).sgPairAlg a b).quotient θ) :=
      { toEquiv := qe, map_interp := hqe_hom }
    exact clone_mapEquiv_of_iso hiso
  refine hZ a.1 b.1 ⟨θA, ⟨sgPairRestrictPullbackCong_isProper hB hθprop, hθA_ab⟩,
    qe.trans eZ, ?_⟩
  rw [← clone_mapEquiv_trans, hclo_eq, heZc]

/-- `IsMFree` passes to quotients. -/
theorem isMFree_quotient {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) (hM : 𝒜.IsMFree) : (𝒜.quotient θ).IsMFree := by
  rintro qa qb ⟨η, hηprop, mQ, hmQ_clo, hmQ_maj⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep qa
  obtain ⟨b, rfl⟩ := Quotient.exists_rep qb
  have hmap : ∀ x : 𝒜.sgPair a b,
      Quotient.mk θ.toSetoid x.1 ∈ (𝒜.quotient θ).sgPair (Quotient.mk θ.toSetoid a)
        (Quotient.mk θ.toSetoid b) := by
    have hpre : 𝒜.IsSubuniverse {z : A | Quotient.mk θ.toSetoid z ∈
        (𝒜.quotient θ).sgPair (Quotient.mk θ.toSetoid a) (Quotient.mk θ.toSetoid b)} :=
      fun s zs hzs => by
        change Quotient.mk θ.toSetoid (𝒜.interp s zs) ∈
          (𝒜.quotient θ).sgPair (Quotient.mk θ.toSetoid a) (Quotient.mk θ.toSetoid b)
        rw [← FinAlg.quotient_interp_mk]
        exact ((𝒜.quotient θ).sg_isSubuniverse _) s (fun i => Quotient.mk θ.toSetoid (zs i)) hzs
    intro x
    exact 𝒜.sg_min hpre (by
      rintro z (rfl | rfl)
      · exact (𝒜.quotient θ).left_mem_sgPair _ _
      · exact (𝒜.quotient θ).right_mem_sgPair _ _) x.2
  have hsurj : ∀ y : (𝒜.quotient θ).sgPair (Quotient.mk θ.toSetoid a)
      (Quotient.mk θ.toSetoid b),
      ∃ x : 𝒜.sgPair a b, Quotient.mk θ.toSetoid x.1 = y.1 := by
    have hsub : (𝒜.quotient θ).IsSubuniverse
        {q : Quotient θ.toSetoid | ∃ x : 𝒜.sgPair a b, Quotient.mk θ.toSetoid x.1 = q} := by
      intro s qs hqs
      choose xs hxs using hqs
      refine ⟨(𝒜.sgPairAlg a b).interp s xs, ?_⟩
      change Quotient.mk θ.toSetoid (𝒜.interp s (fun i => (xs i).1)) = _
      rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hxs i
    intro y
    exact (𝒜.quotient θ).sg_min hsub (by
      rintro q (rfl | rfl)
      · exact ⟨⟨a, 𝒜.left_mem_sgPair a b⟩, rfl⟩
      · exact ⟨⟨b, 𝒜.right_mem_sgPair a b⟩, rfl⟩) y.2
  let φ : 𝒜.sgPair a b → (𝒜.quotient θ).sgPair (Quotient.mk θ.toSetoid a)
      (Quotient.mk θ.toSetoid b) := fun x => ⟨Quotient.mk θ.toSetoid x.1, hmap x⟩
  let ηA : (𝒜.sgPairAlg a b).Congruence :=
    { rel := fun u v => η.rel (φ u) (φ v)
      iseqv := ⟨fun _ => η.iseqv.1 _, fun h => η.iseqv.2 h, fun h1 h2 => η.iseqv.3 h1 h2⟩
      compat := fun s us vs huv => by
        have hc := η.compat s (fun i => φ (us i)) (fun i => φ (vs i)) huv
        have h1 : φ ((𝒜.sgPairAlg a b).interp s us) =
            ((𝒜.quotient θ).sgPairAlg (Quotient.mk θ.toSetoid a)
              (Quotient.mk θ.toSetoid b)).interp s (fun i => φ (us i)) := by
          apply Subtype.ext; change Quotient.mk θ.toSetoid (𝒜.interp s (fun i => (us i).1)) =
            (𝒜.quotient θ).interp s (fun i => Quotient.mk θ.toSetoid (us i).1)
          rw [FinAlg.quotient_interp_mk]
        have h2 : φ ((𝒜.sgPairAlg a b).interp s vs) =
            ((𝒜.quotient θ).sgPairAlg (Quotient.mk θ.toSetoid a)
              (Quotient.mk θ.toSetoid b)).interp s (fun i => φ (vs i)) := by
          apply Subtype.ext; change Quotient.mk θ.toSetoid (𝒜.interp s (fun i => (vs i).1)) =
            (𝒜.quotient θ).interp s (fun i => Quotient.mk θ.toSetoid (vs i).1)
          rw [FinAlg.quotient_interp_mk]
        rw [h1, h2]; exact hc }
  obtain ⟨m, hm_term, hm_eq⟩ := (FinAlg.termOp_quotient_iff θ).mp (FinAlg.mem_clone_iff.mp hmQ_clo)
  refine hM a b ⟨ηA, fun htop => hηprop (by
      ext u v; obtain ⟨x, hx⟩ := hsurj u; obtain ⟨y, hy⟩ := hsurj v
      have h : ηA.rel x y := by rw [htop]; trivial
      have hux : φ x = u := Subtype.ext hx
      have hvy : φ y = v := Subtype.ext hy
      exact ⟨fun _ => trivial, fun _ => hux ▸ hvy ▸ h⟩),
    m, FinAlg.mem_clone_iff.mpr hm_term, fun x y hx hy => ?_⟩
  have h1 := hmQ_maj (φ x) (φ y)
    (hx.imp (fun h => by dsimp [φ]; rw [h]) (fun h => by dsimp [φ]; rw [h]))
    (hy.imp (fun h => by dsimp [φ]; rw [h]) (fun h => by dsimp [φ]; rw [h]))
  have hmk : ∀ u v w : 𝒜.sgPair a b,
      φ ⟨m ![u.1, v.1, w.1],
        (𝒜.sg_isSubuniverse {a, b}).termOp hm_term
          (fun i => by fin_cases i; exacts [u.2, v.2, w.2])⟩ =
      ⟨mQ ![(φ u).1, (φ v).1, (φ w).1],
        ((𝒜.quotient θ).sg_isSubuniverse _).termOp (FinAlg.mem_clone_iff.mp hmQ_clo)
          (fun i => by fin_cases i; exacts [(φ u).2, (φ v).2, (φ w).2])⟩ := fun u v w => by
    apply Subtype.ext
    have h := (hm_eq ![u.1, v.1, w.1]).symm
    change Quotient.mk θ.toSetoid (m ![u.1, v.1, w.1]) =
      mQ (fun i => Quotient.mk θ.toSetoid (![u.1, v.1, w.1] i)) at h
    exact h.trans (by congr 1; funext i; fin_cases i <;> rfl)
  refine ⟨?_, ?_, ?_⟩
  · change η.rel (φ _) (φ x); rw [hmk x x y]; exact h1.1
  · change η.rel (φ _) (φ x); rw [hmk x y x]; exact h1.2.1
  · change η.rel (φ _) (φ x); rw [hmk y x x]; exact h1.2.2

/-- `IsZ2Free` passes to quotients. -/
theorem isZ2Free_quotient {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) (hZ : 𝒜.IsZ2Free) : (𝒜.quotient θ).IsZ2Free := by
  rintro qa qb ⟨η, ⟨hηprop, hηab⟩, eZ, heZc⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep qa
  obtain ⟨b, rfl⟩ := Quotient.exists_rep qb
  have hmap : ∀ x : 𝒜.sgPair a b,
      Quotient.mk θ.toSetoid x.1 ∈ (𝒜.quotient θ).sgPair (Quotient.mk θ.toSetoid a)
        (Quotient.mk θ.toSetoid b) := by
    have hpre : 𝒜.IsSubuniverse {z : A | Quotient.mk θ.toSetoid z ∈
        (𝒜.quotient θ).sgPair (Quotient.mk θ.toSetoid a) (Quotient.mk θ.toSetoid b)} :=
      fun s zs hzs => by
        change Quotient.mk θ.toSetoid (𝒜.interp s zs) ∈
          (𝒜.quotient θ).sgPair (Quotient.mk θ.toSetoid a) (Quotient.mk θ.toSetoid b)
        rw [← FinAlg.quotient_interp_mk]
        exact ((𝒜.quotient θ).sg_isSubuniverse _) s (fun i => Quotient.mk θ.toSetoid (zs i)) hzs
    intro x; exact 𝒜.sg_min hpre (by
      rintro z (rfl | rfl)
      · exact (𝒜.quotient θ).left_mem_sgPair _ _
      · exact (𝒜.quotient θ).right_mem_sgPair _ _) x.2
  have hsurj : ∀ y : (𝒜.quotient θ).sgPair (Quotient.mk θ.toSetoid a)
      (Quotient.mk θ.toSetoid b),
      ∃ x : 𝒜.sgPair a b, Quotient.mk θ.toSetoid x.1 = y.1 := by
    have hsub : (𝒜.quotient θ).IsSubuniverse
        {q : Quotient θ.toSetoid | ∃ x : 𝒜.sgPair a b, Quotient.mk θ.toSetoid x.1 = q} := by
      intro s qs hqs
      choose xs hxs using hqs
      refine ⟨(𝒜.sgPairAlg a b).interp s xs, ?_⟩
      change Quotient.mk θ.toSetoid (𝒜.interp s (fun i => (xs i).1)) = _
      rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hxs i
    intro y; exact (𝒜.quotient θ).sg_min hsub (by
      rintro q (rfl | rfl)
      · exact ⟨⟨a, 𝒜.left_mem_sgPair a b⟩, rfl⟩
      · exact ⟨⟨b, 𝒜.right_mem_sgPair a b⟩, rfl⟩) y.2
  let φ : 𝒜.sgPair a b → (𝒜.quotient θ).sgPair (Quotient.mk θ.toSetoid a)
      (Quotient.mk θ.toSetoid b) := fun x => ⟨Quotient.mk θ.toSetoid x.1, hmap x⟩
  let ηA : (𝒜.sgPairAlg a b).Congruence :=
    { rel := fun u v => η.rel (φ u) (φ v)
      iseqv := ⟨fun _ => η.iseqv.1 _, fun h => η.iseqv.2 h, fun h1 h2 => η.iseqv.3 h1 h2⟩
      compat := fun s us vs huv => by
        have hc := η.compat s (fun i => φ (us i)) (fun i => φ (vs i)) huv
        have h1 : φ ((𝒜.sgPairAlg a b).interp s us) =
            ((𝒜.quotient θ).sgPairAlg (Quotient.mk θ.toSetoid a)
              (Quotient.mk θ.toSetoid b)).interp s (fun i => φ (us i)) := by
          apply Subtype.ext; change Quotient.mk θ.toSetoid (𝒜.interp s (fun i => (us i).1)) =
            (𝒜.quotient θ).interp s (fun i => Quotient.mk θ.toSetoid (us i).1)
          rw [FinAlg.quotient_interp_mk]
        have h2 : φ ((𝒜.sgPairAlg a b).interp s vs) =
            ((𝒜.quotient θ).sgPairAlg (Quotient.mk θ.toSetoid a)
              (Quotient.mk θ.toSetoid b)).interp s (fun i => φ (vs i)) := by
          apply Subtype.ext; change Quotient.mk θ.toSetoid (𝒜.interp s (fun i => (vs i).1)) =
            (𝒜.quotient θ).interp s (fun i => Quotient.mk θ.toSetoid (vs i).1)
          rw [FinAlg.quotient_interp_mk]
        rw [h1, h2]; exact hc }
  let qmap : Quotient ηA.toSetoid → Quotient η.toSetoid :=
    Quotient.lift (fun u => Quotient.mk η.toSetoid (φ u)) (fun _ _ h => Quotient.sound h)
  have hqbij : Function.Bijective qmap := by
    refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
    · induction q₁ using Quotient.ind with | _ u₁ =>
      induction q₂ using Quotient.ind with | _ u₂ =>
      exact Quotient.sound (show ηA.rel u₁ u₂ from Quotient.exact h)
    · induction q using Quotient.ind with | _ y =>
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨Quotient.mk ηA.toSetoid x, congrArg (Quotient.mk η.toSetoid) (Subtype.ext hx)⟩
  let qe : Quotient ηA.toSetoid ≃ Quotient η.toSetoid := Equiv.ofBijective qmap hqbij
  have hqe_hom : ∀ (s : σ.Sym) (ws : Fin (σ.arity s) → Quotient ηA.toSetoid),
      qe (((𝒜.sgPairAlg a b).quotient ηA).interp s ws) =
        (((𝒜.quotient θ).sgPairAlg (Quotient.mk θ.toSetoid a)
          (Quotient.mk θ.toSetoid b)).quotient η).interp s (fun i => qe (ws i)) := by
    intro s ws
    choose us hus using fun i => Quotient.exists_rep (ws i)
    rw [show ws = fun i => Quotient.mk ηA.toSetoid (us i) from funext fun i => (hus i).symm,
      FinAlg.quotient_interp_mk]
    change Quotient.mk η.toSetoid (φ ((𝒜.sgPairAlg a b).interp s us)) = _
    rw [show (fun i => qe (Quotient.mk ηA.toSetoid (us i))) =
        fun i => Quotient.mk η.toSetoid (φ (us i)) from rfl,
      FinAlg.quotient_interp_mk]
    congr 1; apply Subtype.ext
    change Quotient.mk θ.toSetoid (𝒜.interp s (fun i => (us i).1)) =
      (𝒜.quotient θ).interp s (fun i => Quotient.mk θ.toSetoid (us i).1)
    rw [FinAlg.quotient_interp_mk]
  let hiso : FinAlg.Iso ((𝒜.sgPairAlg a b).quotient ηA)
      (((𝒜.quotient θ).sgPairAlg (Quotient.mk θ.toSetoid a)
        (Quotient.mk θ.toSetoid b)).quotient η) :=
    { toEquiv := qe, map_interp := hqe_hom }
  have hηA_ab : ((𝒜.sgPairAlg a b).quotient ηA).IsAbelian := by
    obtain ⟨ξ, hξd, hξo⟩ := hηab
    refine ⟨{
      rel := fun p q => ξ.rel (qe p.1, qe p.2) (qe q.1, qe q.2)
      iseqv := ⟨fun _ => ξ.iseqv.1 _, fun h => ξ.iseqv.2 h, fun h1 h2 => ξ.iseqv.3 h1 h2⟩
      compat := fun s ps qs hpq => by
        have hc := ξ.compat s (fun i => (qe (ps i).1, qe (ps i).2))
          (fun i => (qe (qs i).1, qe (qs i).2)) hpq
        change ξ.rel (qe (((𝒜.sgPairAlg a b).quotient ηA).interp s (fun i => (ps i).1)),
          qe (((𝒜.sgPairAlg a b).quotient ηA).interp s (fun i => (ps i).2)))
          (qe (((𝒜.sgPairAlg a b).quotient ηA).interp s (fun i => (qs i).1)),
          qe (((𝒜.sgPairAlg a b).quotient ηA).interp s (fun i => (qs i).2)))
        rw [hqe_hom, hqe_hom, hqe_hom, hqe_hom]; exact hc },
      fun p q => hξd (qe p) (qe q),
      fun p q r h => qe.injective (hξo (qe p) (qe q) (qe r) h)⟩
  refine hZ a b ⟨ηA, ⟨fun htop => hηprop (by
      ext u v; obtain ⟨x, hx⟩ := hsurj u; obtain ⟨y, hy⟩ := hsurj v
      have h : ηA.rel x y := by rw [htop]; trivial
      have hux : φ x = u := Subtype.ext hx; have hvy : φ y = v := Subtype.ext hy
      exact ⟨fun _ => trivial, fun _ => hux ▸ hvy ▸ h⟩), hηA_ab⟩,
    qe.trans eZ, ?_⟩
  rw [← clone_mapEquiv_trans, clone_mapEquiv_of_iso hiso, heZc]

/-! ### Theorem 6.3 (`thm:m-free`) -/

/-- Theorem 6.3 (`thm:m-free`): for any finite idempotent minimal Taylor algebra `𝒜`, the following
are equivalent:
(i) `𝒜` is `m`-free;
(ii) every 3-absorbing subuniverse (equivalently center) of every subalgebra `ℬ ≤ 𝒜` 2-absorbs `ℬ`;
(ii') every nonempty subalgebra `ℬ ≤ 𝒜` has a unique minimal nonempty 3-absorbing subuniverse. -/
theorem thm_m_free {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor) :
    (𝒜.IsMFree ↔
      ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
        (𝒜.restrict B hB).Absorbs 3 C → (𝒜.restrict B hB).Absorbs 2 C) ∧
    ((∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
        (𝒜.restrict B hB).Absorbs 3 C → (𝒜.restrict B hB).Absorbs 2 C) ↔
      ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B), B.Nonempty →
        ∃! C : Set B, C.Nonempty ∧ (𝒜.restrict B hB).Absorbs 3 C ∧
          ∀ D : Set B, D.Nonempty → (𝒜.restrict B hB).Absorbs 3 D → D ⊆ C → D = C) := by
  have hi_to_ii : 𝒜.IsMFree →
      ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
        (𝒜.restrict B hB).Absorbs 3 C → (𝒜.restrict B hB).Absorbs 2 C := by
    intro hM B hB C hC3
    let ℬ := 𝒜.restrict B hB
    have hℬid : ℬ.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
    have hℬMT : ℬ.IsMinimalTaylor := prop_MinimalVariety_restrict hid hMT hB
    have hℬM : ℬ.IsMFree := isMFree_restrict hB hM
    refine (thm_bin_abs_stable hℬid hℬMT C).mpr fun x y θ hθ => ?_
    rcases hθ with hsem | hmaj | hab
    · exact (thm_abs_stable hℬid hℬMT).1 C ⟨hC3.1, 3, hC3.2⟩ x y θ (Or.inl hsem)
    · exact (hℬM x y ⟨θ, hmaj⟩).elim
    · exact (thm_abs_stable hℬid hℬMT).1 C ⟨hC3.1, 3, hC3.2⟩ x y θ (Or.inr hab)
  have hii_to_iip :
      (∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
        (𝒜.restrict B hB).Absorbs 3 C → (𝒜.restrict B hB).Absorbs 2 C) →
      ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B), B.Nonempty →
        ∃! C : Set B, C.Nonempty ∧ (𝒜.restrict B hB).Absorbs 3 C ∧
          ∀ D : Set B, D.Nonempty → (𝒜.restrict B hB).Absorbs 3 D → D ⊆ C → D = C := by
    intro hii B hB ⟨b₀, hb₀⟩
    let ℬ := 𝒜.restrict B hB
    have : Nonempty B := ⟨⟨b₀, hb₀⟩⟩
    have hℬid : ℬ.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
    have hℬMT : ℬ.IsMinimalTaylor := prop_MinimalVariety_restrict hid hMT hB
    obtain ⟨M, hMne, hM2, hMle, _⟩ := prop_bin_abs_min_subalg hℬid hℬMT
    refine ⟨M, ⟨hMne, absorbs_mono_arity (by decide : 0 < 2) (by decide : 2 ≤ 3) hM2,
      fun D hDne hD3 hDM => Set.Subset.antisymm hDM (hMle D hDne (hii B hB D hD3))⟩,
      fun C ⟨hCne, hC3, hCmin⟩ => ?_⟩
    have hMC : M ⊆ C := hMle C hCne (hii B hB C hC3)
    exact (hCmin M hMne (absorbs_mono_arity (by decide : 0 < 2) (by decide : 2 ≤ 3) hM2) hMC).symm
  have hiip_to_i :
      (∀ (B : Set A) (hB : 𝒜.IsSubuniverse B), B.Nonempty →
        ∃! C : Set B, C.Nonempty ∧ (𝒜.restrict B hB).Absorbs 3 C ∧
          ∀ D : Set B, D.Nonempty → (𝒜.restrict B hB).Absorbs 3 D → D ⊆ C → D = C) →
      𝒜.IsMFree := by
    classical
    intro hiip a b ⟨θ, hθmaj⟩
    let ℰ := 𝒜.sgPairAlg a b
    have hℰid : ℰ.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
    have hℰMT : ℰ.IsMinimalTaylor :=
      prop_MinimalVariety_restrict hid hMT (𝒜.sg_isSubuniverse {a, b})
    obtain ⟨⟨e, hea, heb, hec⟩, _, _⟩ := thm_minimaledgesquotients_majority hid hMT hθmaj
    -- Two disjoint nonempty 3-absorbing subuniverses `B0 = {x | e(x/θ) = false}` and `B1 = {x |
    -- e(x/θ) = true}`!
    have hblk3 : ∀ val : Bool,
        ∃ Bv : Set (𝒜.sgPair a b), Bv = {x | e (Quotient.mk θ.toSetoid x) = val} ∧
          Bv.Nonempty ∧ ℰ.Absorbs 3 Bv := by
      intro val
      let Bv : Set (𝒜.sgPair a b) := {x | e (Quotient.mk θ.toSetoid x) = val}
      have hne : Bv.Nonempty := by
        cases val
        · exact ⟨⟨a, 𝒜.left_mem_sgPair a b⟩, hea⟩
        · exact ⟨⟨b, 𝒜.right_mem_sgPair a b⟩, heb⟩
      have hmajQ : (fun u : Fin 3 → Quotient θ.toSetoid =>
          e.symm (FinAlg.majBoolOp (fun i => e (u i)))) ∈ (ℰ.quotient θ).clone.ops 3 := by
        change FinAlg.majBoolOp ∈ ((ℰ.quotient θ).clone.mapEquiv e).ops 3
        rw [hec]
        exact (FinAlg.ofOp (by decide : 0 < 3) FinAlg.majBoolOp).interp_mem_clone PUnit.unit
      obtain ⟨gE, hgE_term, hgE_eq⟩ :=
        (FinAlg.termOp_quotient_iff θ).mp (FinAlg.mem_clone_iff.mp hmajQ)
      have hBvsub : ℰ.IsSubuniverse Bv := fun s xs hxs => by
        change e (Quotient.mk θ.toSetoid (ℰ.interp s xs)) = val
        rw [← FinAlg.quotient_interp_mk]
        have hconst : (fun i => Quotient.mk θ.toSetoid (xs i)) = fun _ => e.symm val :=
          funext fun i => e.injective (by rw [e.apply_symm_apply]; exact hxs i)
        rw [hconst, (FinAlg.quotient_idempotent hℰid θ) s, e.apply_symm_apply]
      refine ⟨Bv, rfl, hne, hBvsub, gE, FinAlg.mem_clone_iff.mpr hgE_term, fun u hu => ?_⟩
      change e (Quotient.mk θ.toSetoid (gE u)) = val
      rw [← hgE_eq u, e.apply_symm_apply]
      rcases hu 0 1 (by decide) with h0 | h1
      · rcases hu 1 2 (by decide) with h1' | h2
        · rw [FinAlg.majBoolOp_eq, h0,
          h1']; cases val <;> cases e (Quotient.mk θ.toSetoid (u 2)) <;> rfl
        · rw [FinAlg.majBoolOp_eq, h0,
          h2]; cases val <;> cases e (Quotient.mk θ.toSetoid (u 1)) <;> rfl
      · rcases hu 0 2 (by decide) with h0 | h2
        · rw [FinAlg.majBoolOp_eq, h0,
          h1]; cases val <;> cases e (Quotient.mk θ.toSetoid (u 2)) <;> rfl
        · rw [FinAlg.majBoolOp_eq, h1,
          h2]; cases val <;> cases e (Quotient.mk θ.toSetoid (u 0)) <;> rfl
    obtain ⟨B0, hB0eq, hB0ne, hB03⟩ := hblk3 false
    obtain ⟨B1, hB1eq, hB1ne, hB13⟩ := hblk3 true
    -- Inside each of `B0` and `B1`, pick a minimal nonempty 3-absorbing subuniverse of `ℰ`!
    have hex_min : ∀ Bv : Set (𝒜.sgPair a b), Bv.Nonempty → ℰ.Absorbs 3 Bv →
        ∃ M : Set (𝒜.sgPair a b), M ⊆ Bv ∧ M.Nonempty ∧ ℰ.Absorbs 3 M ∧
          ∀ D : Set (𝒜.sgPair a b), D.Nonempty → ℰ.Absorbs 3 D → D ⊆ M → D = M := by
      intro Bv hne h3
      have : Fintype (𝒜.sgPair a b) := Fintype.ofFinite _
      let Fam : Finset (Set (𝒜.sgPair a b)) :=
        Finset.univ.filter fun D => D ⊆ Bv ∧ D.Nonempty ∧ ℰ.Absorbs 3 D
      have hneF : Fam.Nonempty :=
        ⟨Bv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.Subset.rfl, hne, h3⟩⟩
      obtain ⟨M, hMmem, hMmin⟩ := Finset.exists_min_image Fam (fun D => Nat.card D) hneF
      obtain ⟨hMBv, hMne, hM3⟩ := (Finset.mem_filter.mp hMmem).2
      refine ⟨M, hMBv, hMne, hM3, fun D hDne hD3 hDM => ?_⟩
      have hDmem : D ∈ Fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDM.trans hMBv, hDne, hD3⟩
      have hcard_le := hMmin D hDmem
      have : Fintype D := Fintype.ofFinite _; have : Fintype M := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype] at hcard_le
      have hfs_sub : Finset.univ.filter (· ∈ D) ⊆ Finset.univ.filter (· ∈ M) :=
        fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDM (Finset.mem_filter.mp hz).2⟩
      have hfs_eq := Finset.eq_of_subset_of_card_le hfs_sub hcard_le
      ext z; simpa using Finset.ext_iff.mp hfs_eq z
    obtain ⟨M0, hM0le, hM0ne, hM03, hM0min⟩ := hex_min B0 hB0ne hB03
    obtain ⟨M1, hM1le, hM1ne, hM13, hM1min⟩ := hex_min B1 hB1ne hB13
    obtain ⟨U, _, hUuniq⟩ :=
      hiip (𝒜.sgPair a b) (𝒜.sg_isSubuniverse {a, b}) ⟨a, 𝒜.left_mem_sgPair a b⟩
    have hM0eq : M0 = M1 := (hUuniq M0 ⟨hM0ne, hM03, hM0min⟩).trans
      (hUuniq M1 ⟨hM1ne, hM13, hM1min⟩).symm
    obtain ⟨x, hx0⟩ := hM0ne
    have h0 : e (Quotient.mk θ.toSetoid x) = false := by
      have hxB0 : x ∈ B0 := hM0le hx0; rwa [hB0eq] at hxB0
    have h1 : e (Quotient.mk θ.toSetoid x) = true := by
      have hxB1 : x ∈ B1 := hM1le (hM0eq ▸ hx0); rwa [hB1eq] at hxB1
    exact Bool.noConfusion (h0.symm.trans h1)
  exact ⟨⟨hi_to_ii, fun h => hiip_to_i (hii_to_iip h)⟩,
    ⟨hii_to_iip, fun h => hi_to_ii (hiip_to_i h)⟩⟩

/-! ### Proposition D.1 (`prop:commutative`) and Theorem 6.4 (`thm:m2-free`) -/

/-- Barto–Kozik (2012) Lemma 4.4: if every pair `(a, b)` in a finite idempotent algebra `𝒜` has a
binary term operation `f` with `f(a, b) = f(b, a)`, then `𝒜` has a binary commutative term op. -/
private theorem exists_binary_comm_of_forall_pair {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A}
    (hpair : ∀ a b : A, ∃ f : (Fin 2 → A) → A, f ∈ 𝒜.clone.ops 2 ∧ f ![a, b] = f ![b, a]) :
    ∃ g : (Fin 2 → A) → A, g ∈ 𝒜.clone.ops 2 ∧ IsBinaryCommutative g := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hind : ∀ S : Finset (A × A),
      ∃ g : (Fin 2 → A) → A, g ∈ 𝒜.clone.ops 2 ∧ ∀ p ∈ S, g ![p.1, p.2] = g ![p.2, p.1] := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun u => u 0, 𝒜.clone.proj 0, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | insert q S hqS ih =>
      obtain ⟨g, hg_clo, hg_comm⟩ := ih
      obtain ⟨h, hh_clo, hh_eq⟩ := hpair (g ![q.1, q.2]) (g ![q.2, q.1])
      let g' : (Fin 2 → A) → A := fun u => h ![g ![u 0, u 1], g ![u 1, u 0]]
      have hg'_clo : g' ∈ 𝒜.clone.ops 2 := by
        have hg1 : (fun u : Fin 2 → A => g ![u 0, u 1]) ∈ 𝒜.clone.ops 2 := by
          convert hg_clo using 1; funext u; congr 1; funext i; fin_cases i <;> rfl
        have hg2 : (fun u : Fin 2 → A => g ![u 1, u 0]) ∈ 𝒜.clone.ops 2 := by
          convert 𝒜.clone.minor (by decide : 0 < 2) (by decide : 0 < 2) hg_clo ![1, 0] using 1
          funext u; congr 1; funext i; fin_cases i <;> rfl
        convert 𝒜.clone.comp (by decide : 0 < 2) (by decide : 0 < 2) hh_clo
          (g := ![fun u => g ![u 0, u 1], fun u => g ![u 1, u 0]])
          (fun i => by fin_cases i; exacts [hg1, hg2]) using 1
        funext u; dsimp only [g']; congr 1; funext i; fin_cases i <;> rfl
      refine ⟨g', hg'_clo, fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact hh_eq
      · change h ![g ![p.1, p.2], g ![p.2, p.1]] = h ![g ![p.2, p.1], g ![p.1, p.2]]
        rw [hg_comm p hpS]
  obtain ⟨g, hg_clo, hg_all⟩ := hind Finset.univ
  exact ⟨g, hg_clo, fun x y => hg_all (x, y) (Finset.mem_univ _)⟩

/-- Proposition D.1 (`prop:commutative`): every finite idempotent minimal Taylor algebra without
majority edges and without `ℤ/2`-edges has a binary commutative term operation. -/
theorem prop_commutative {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor) (hM : 𝒜.IsMFree) (hZ2 : 𝒜.IsZ2Free) :
    ∃ f : (Fin 2 → A) → A, f ∈ 𝒜.clone.ops 2 ∧ IsBinaryCommutative f := by
  classical
  have hind : ∀ n : ℕ, ∀ {X : Type v} [Finite X] {𝒳 : FinAlg σ X},
      Nat.card X ≤ n → 𝒳.IsIdempotent → 𝒳.IsMinimalTaylor → 𝒳.IsMFree → 𝒳.IsZ2Free →
      ∃ f : (Fin 2 → X) → X, f ∈ 𝒳.clone.ops 2 ∧ IsBinaryCommutative f := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X _ 𝒳 hcard hXid hXMT hXM hXZ2
      refine exists_binary_comm_of_forall_pair fun a b => ?_
      by_contra hno
      let S : Set (X × X) := (𝒳.prod 𝒳).Sg {(a, b), (b, a)}
      have hSsub : (𝒳.prod 𝒳).IsSubuniverse S := (𝒳.prod 𝒳).sg_isSubuniverse _
      have habS : (a, b) ∈ S := (𝒳.prod 𝒳).subset_sg _ (Or.inl rfl)
      have hbaS : (b, a) ∈ S := (𝒳.prod 𝒳).subset_sg _ (Or.inr rfl)
      have hSsym : ∀ x y : X, (x, y) ∈ S → (y, x) ∈ S := by
        have hsub : (𝒳.prod 𝒳).IsSubuniverse {p : X × X | (p.2, p.1) ∈ S} := fun s ps hps =>
          hSsub s (fun r => ((ps r).2, (ps r).1)) hps
        intro x y hxy; exact (𝒳.prod 𝒳).sg_min hsub (by
          rintro p (rfl | rfl); exacts [hbaS, habS]) hxy
      have hS_no_diag : ∀ c : X, (c, c) ∉ S := fun c hcc => by
        let T : Set (X × X) := {p | ∃ f : (Fin 2 → X) → X, f ∈ 𝒳.clone.ops 2 ∧
          f ![a, b] = p.1 ∧ f ![b, a] = p.2}
        have hTsub : (𝒳.prod 𝒳).IsSubuniverse T := fun s ps hps => by
          choose fs hfs_clo h1 h2 using hps
          exact ⟨fun u => 𝒳.interp s (fun r => fs r u),
            𝒳.clone.comp (σ.arity_pos s) (by decide : 0 < 2) (𝒳.interp_mem_clone s) hfs_clo,
            by change 𝒳.interp s (fun r => fs r ![a, b]) = 𝒳.interp s (fun r => (ps r).1)
               congr 1; funext r; exact h1 r,
            by change 𝒳.interp s (fun r => fs r ![b, a]) = 𝒳.interp s (fun r => (ps r).2)
               congr 1; funext r; exact h2 r⟩
        have hTgen : ({(a, b), (b, a)} : Set (X × X)) ⊆ T := by
          rintro p (rfl | rfl)
          · exact ⟨fun u => u 0, 𝒳.clone.proj 0, rfl, rfl⟩
          · exact ⟨fun u => u 1, 𝒳.clone.proj 1, rfl, rfl⟩
        obtain ⟨f, hf_clo, h1, h2⟩ := (𝒳.prod 𝒳).sg_min hTsub hTgen hcc
        exact hno ⟨f, hf_clo, h1.trans h2.symm⟩
      have hprod_t : ∀ {k} {g : (Fin k → X) → X}, 𝒳.TermOp k g →
          (𝒳.prod 𝒳).TermOp k (fun p => (g (fun i => (p i).1), g (fun i => (p i).2))) := by
        intro k g hg; induction hg with
        | proj i => exact FinAlg.TermOp.proj i
        | comp s hn _ ih => exact FinAlg.TermOp.comp s hn ih
      -- Helper: no proper subuniverse `U ⊂ X` contains a pair `(c, d) ∈ S`!
      have hno_sub : ∀ (U : Set X), 𝒳.IsSubuniverse U → U ≠ Set.univ →
          ∀ c d : X, c ∈ U → d ∈ U → (c, d) ∉ S := by
        intro U hU hUprop c d hcU hdU hcdS
        have hUcard : Nat.card U < n := by
          have : Fintype X := Fintype.ofFinite _; have : Fintype U := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card] at hcard ⊢; rw [Fintype.card_subtype]
          have hne : Finset.univ.filter (· ∈ U) ≠ Finset.univ := fun h => hUprop (by
            ext z; simpa using Finset.ext_iff.mp h z)
          have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
          rw [Finset.card_univ] at hlt; omega
        obtain ⟨fU, hfU_clo, hfU_comm⟩ := ih (Nat.card U) hUcard le_rfl
          (fun s x => Subtype.ext (hXid s x.1)) (prop_MinimalVariety_restrict hXid hXMT hU)
          (isMFree_restrict hU hXM) (isZ2Free_restrict hU hXZ2)
        obtain ⟨f, hf_term, hf_eq⟩ := FinAlg.termOp_of_restrict hU (FinAlg.mem_clone_iff.mp hfU_clo)
        have hfcd : f ![c, d] = f ![d, c] := by
          have h1 := congrArg Subtype.val (hfU_comm ⟨c, hcU⟩ ⟨d, hdU⟩)
          rw [hf_eq, hf_eq] at h1
          convert h1 using 1
          · congr 1; ext i; fin_cases i <;> rfl
          · congr 1; ext i; fin_cases i <;> rfl
        have hmem := hSsub.termOp (hprod_t hf_term)
          (x := ![(c, d), (d, c)]) (fun i => by fin_cases i; exacts [hcdS, hSsym c d hcdS])
        have hpair : (f ![c, d], f ![d, c]) ∈ S := by
          convert hmem using 2
          · congr 1; funext i; fin_cases i <;> rfl
          · congr 1; funext i; fin_cases i <;> rfl
        rw [hfcd] at hpair
        exact hS_no_diag (f ![d, c]) hpair
      have hXgen : 𝒳.sgPair a b = Set.univ := by
        by_contra hprop
        exact hno_sub (𝒳.sgPair a b) (𝒳.sg_isSubuniverse {a, b}) hprop a b
          (𝒳.left_mem_sgPair a b) (𝒳.right_mem_sgPair a b) habS
      have hab_ne : a ≠ b := fun heq => hS_no_diag a (heq ▸ habS)
      -- `𝒳` must be simple!
      have hXsimp : 𝒳.IsSimple := by
        refine ⟨⟨a, b, hab_ne⟩, fun θ => ?_⟩
        by_cases hbot : θ = FinAlg.Congruence.bot 𝒳
        · exact Or.inl hbot
        · by_cases htop : θ = FinAlg.Congruence.top 𝒳
          · exact Or.inr htop
          · exfalso
            have hQcard : Nat.card (Quotient θ.toSetoid) < n := by
              have : Fintype X := Fintype.ofFinite _
              have : Fintype (Quotient θ.toSetoid) := Fintype.ofFinite _
              rw [Nat.card_eq_fintype_card] at hcard ⊢
              have hex_rel : ∃ x y : X, x ≠ y ∧ θ.rel x y := by
                by_contra hno_r; push Not at hno_r
                exact hbot (by ext x y; exact ⟨fun h => by_contra fun hne => hno_r x y hne h,
                  fun h => h ▸ θ.iseqv.refl _⟩)
              obtain ⟨x, y, hxy_ne, hxy_rel⟩ := hex_rel
              have hlt := Fintype.card_lt_of_surjective_not_injective
                (Quotient.mk θ.toSetoid) Quotient.exists_rep fun hinj =>
                  hxy_ne (hinj (Quotient.sound hxy_rel))
              omega
            obtain ⟨fQ, hfQ_clo, hfQ_comm⟩ := ih (Nat.card (Quotient θ.toSetoid)) hQcard le_rfl
              (FinAlg.quotient_idempotent hXid θ) (prop_MinimalVariety_quotient hXid hXMT θ)
              (isMFree_quotient θ hXM) (isZ2Free_quotient θ hXZ2)
            obtain ⟨f, hf_term, hf_eq⟩ :=
              (FinAlg.termOp_quotient_iff θ).mp (FinAlg.mem_clone_iff.mp hfQ_clo)
            let c := f ![a, b]; let d := f ![b, a]
            have hcdS : (c, d) ∈ S := by
              have hmem := hSsub.termOp (hprod_t hf_term)
                (x := ![(a, b), (b, a)]) (fun i => by fin_cases i; exacts [habS, hbaS])
              dsimp only [c, d]
              convert hmem using 2
              · congr 1; funext i; fin_cases i <;> rfl
              · congr 1; funext i; fin_cases i <;> rfl
            have hcd_θ : θ.rel c d := by
              refine @Quotient.exact _ θ.toSetoid c d ?_
              have h1 := hf_eq ![a, b]; have h2 := hf_eq ![b, a]
              have h3 := hfQ_comm (Quotient.mk θ.toSetoid a) (Quotient.mk θ.toSetoid b)
              rw [← h1, ← h2]
              convert h3 using 1
              · congr 1; ext i; fin_cases i <;> rfl
              · congr 1; ext i; fin_cases i <;> rfl
            have hblk_prop : θ.block c ≠ Set.univ := fun hall => htop (by
              ext u v
              have hu : θ.rel c u := show u ∈ θ.block c from hall ▸ Set.mem_univ u
              have hv : θ.rel c v := show v ∈ θ.block c from hall ▸ Set.mem_univ v
              exact ⟨fun _ => trivial, fun _ => θ.iseqv.trans (θ.iseqv.symm hu) hv⟩)
            exact hno_sub (θ.block c) (θ.block_isSubuniverse hXid c) hblk_prop c d
              (θ.iseqv.refl c) hcd_θ hcdS
      -- `𝒳` has no nontrivial 3-absorbing subuniverse `B`!
      have hno3 : ∀ B : Set X, IsNontrivial B → ¬ 𝒳.Absorbs 3 B := by
        intro B ⟨hBne, hBprop⟩ hB3
        have hSsd : IsSubdirect₂ S := by
          have hsub1 : 𝒳.IsSubuniverse (Prod.fst '' S) := fun s xs hxs => by
            choose ps hps hpx using hxs
            exact ⟨(𝒳.interp s (fun r => (ps r).1), 𝒳.interp s (fun r => (ps r).2)),
              hSsub s ps hps, by change 𝒳.interp s (fun r => (ps r).1) = 𝒳.interp s xs
                                 congr 1; funext r; exact hpx r⟩
          have h1 : Prod.fst '' S = Set.univ := Set.Subset.antisymm (Set.subset_univ _) fun z _ =>
            𝒳.sg_min hsub1 (by
              rintro w (hw | hw)
              · rw [hw]; exact ⟨(a, b), habS, rfl⟩
              · rw [hw]; exact ⟨(b, a), hbaS, rfl⟩)
              (show z ∈ 𝒳.sgPair a b from hXgen ▸ Set.mem_univ z)
          refine ⟨fun x => let ⟨p, hp, hpx⟩ := h1 ▸ Set.mem_univ x; ⟨p.2, hpx ▸ hp⟩,
            fun y => let ⟨p, hp, hpy⟩ := h1 ▸ Set.mem_univ y; ⟨p.2, hSsym _ _ (hpy ▸ hp)⟩⟩
        let B' : Set X := setImage B S
        have hB'ne : B'.Nonempty := by
          obtain ⟨b₀, hb₀⟩ := hBne; obtain ⟨c₀, hbc⟩ := hSsd.1 b₀; exact ⟨c₀, b₀, hb₀, hbc⟩
        have hB'3 : 𝒳.Absorbs 3 B' := by
          obtain ⟨hBsub, t, ht_clo, ht_abs⟩ := hB3
          refine ⟨isSubuniverse_setImage hBsub hSsub, t, ht_clo, fun u hu => ?_⟩
          have hex_pre : ∀ i : Fin 3, ∃ w : X, (w, u i) ∈ S ∧ (u i ∈ B' → w ∈ B) := fun i => by
            by_cases hi : u i ∈ B'
            · obtain ⟨w, hwB, hwu⟩ := hi; exact ⟨w, hwu, fun _ => hwB⟩
            · obtain ⟨w, hwu⟩ := hSsd.2 (u i); exact ⟨w, hwu, fun h => (hi h).elim⟩
          choose w hwS hwB using hex_pre
          refine ⟨t w, ht_abs w fun i j hij => ?_, ?_⟩
          · rcases hu i j hij with hi | hj
            · exact Or.inl (hwB i hi)
            · exact Or.inr (hwB j hj)
          · exact hSsub.termOp (hprod_t (FinAlg.mem_clone_iff.mp ht_clo))
              (x := fun i => (w i, u i)) hwS
        by_cases hinter : (B ∩ B').Nonempty
        · obtain ⟨d, hdB, c, hcB, hcdS⟩ := hinter
          exact hno_sub B hB3.1 hBprop c d hcB hdB hcdS
        · -- `B ∩ B' = ∅`: by `prop_3_abs_intersect`, `B ∪ B'` is a subuniverse, and any
          -- `x ∈ B, y ∈ B'` gives a majority edge `(x, y)` via the partition `{B, B'}`!
          have hdisj : Disjoint B B' := Set.disjoint_iff_inter_eq_empty.mpr
            (Set.not_nonempty_iff_eq_empty.mp hinter)
          have hEsub : 𝒳.IsSubuniverse (B ∪ B') := (prop_3_abs_intersect hXid hXMT hB3 hB'3).1
          obtain ⟨x₀, hx₀B⟩ := hBne
          obtain ⟨y₀, hy₀B'⟩ := hB'ne
          have hsg_le : 𝒳.sgPair x₀ y₀ ⊆ B ∪ B' :=
            𝒳.sg_min hEsub (by rintro z (rfl | rfl); exacts [Or.inl hx₀B, Or.inr hy₀B'])
          obtain ⟨t, ht_clo, _, _, _, ht3, _⟩ := thm_unifiededges hXid hXMT
          have htB := ht3 B hB3
          have htB' := ht3 B' hB'3
          -- Partition `Sg_𝒳(x₀, y₀)` into `B` and `B'` is a congruence!
          -- (Check: every basic op `s` of `𝒳` satisfies `s ~_B g` and `s ~_{B'} g` for the SAME
          -- monotone self-dual `g ∈ majClone` via `thm_tomajclone`!)
          obtain ⟨Φ, hΦmaj, hΦsim, _⟩ := thm_tomajclone hXid hXMT
          let θ : (𝒳.sgPairAlg x₀ y₀).Congruence :=
            { rel := fun u v => (u.1 ∈ B ↔ v.1 ∈ B)
              iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
              compat := fun s us vs huv => by
                let g := Φ (σ.arity s) (𝒳.interp s)
                have hg_sd : FinAlg.IsSelfDualBool g :=
                  (mem_majClone_iff.mp (hΦmaj _ _ (𝒳.interp_mem_clone s))).2.2
                have hsimB := hΦsim _ _ (𝒳.interp_mem_clone s) B hB3
                have hsimB' := hΦsim _ _ (𝒳.interp_mem_clone s) B' hB'3
                let χ : Fin (σ.arity s) → Bool := fun i => decide ((us i).1 ∈ B)
                have hχu : ∀ i, χ i = true ↔ (us i).1 ∈ B := fun i => by simp [χ]
                have hχv : ∀ i, χ i = true ↔ (vs i).1 ∈ B := fun i => by simp [χ, huv i]
                have hnotχu : ∀ i, !(χ i) = true ↔ (us i).1 ∈ B' := fun i => by
                  by_cases hB' : (us i).1 ∈ B
                  · simp [χ, hB', Set.disjoint_left.mp hdisj hB']
                  · simp [χ, hB', (hsg_le (us i).2).resolve_left hB']
                have hnotχv : ∀ i, !(χ i) = true ↔ (vs i).1 ∈ B' := fun i => by
                  by_cases hB' : (vs i).1 ∈ B
                  · have hBu : (us i).1 ∈ B := (huv i).mpr hB'
                    simp [χ, hBu, Set.disjoint_left.mp hdisj hB']
                  · have hBu : (us i).1 ∉ B := fun h => hB' ((huv i).mp h)
                    simp [χ, hBu, (hsg_le (vs i).2).resolve_left hB']
                cases hgval : g χ
                · have hnot_t : g (fun i => !(χ i)) = true := by rw [hg_sd χ, hgval]; rfl
                  have huB' : 𝒳.interp s (fun i => (us i).1) ∈ B' := hsimB' _ _ hnotχu hnot_t
                  have hvB' : 𝒳.interp s (fun i => (vs i).1) ∈ B' := hsimB' _ _ hnotχv hnot_t
                  exact ⟨fun h => (Set.disjoint_left.mp hdisj h huB').elim,
                    fun h => (Set.disjoint_left.mp hdisj h hvB').elim⟩
                · have huB : 𝒳.interp s (fun i => (us i).1) ∈ B := hsimB _ _ hχu hgval
                  have hvB : 𝒳.interp s (fun i => (vs i).1) ∈ B := hsimB _ _ hχv hgval
                  exact ⟨fun _ => hvB, fun _ => huB⟩ }
          have hθprop : θ.IsProper := fun htop => by
            have h : θ.rel ⟨x₀, 𝒳.left_mem_sgPair x₀ y₀⟩ ⟨y₀, 𝒳.right_mem_sgPair x₀ y₀⟩ := by
              rw [htop]; trivial
            exact Set.disjoint_left.mp hdisj (h.mp hx₀B) hy₀B'
          refine hXM x₀ y₀ ⟨θ, hθprop, t, ht_clo, fun u v hu hv => ?_⟩
          have hstep : ∀ w₁ w₂ w₃ : 𝒳.sgPair x₀ y₀,
              (w₁.1 ∈ B ∧ w₂.1 ∈ B) ∨ (w₁.1 ∈ B' ∧ w₂.1 ∈ B') →
              (t ![w₁.1, w₂.1, w₃.1] ∈ B ↔ w₁.1 ∈ B) ∧
              (t ![w₁.1, w₃.1, w₂.1] ∈ B ↔ w₁.1 ∈ B) ∧
              (t ![w₃.1, w₁.1, w₂.1] ∈ B ↔ w₁.1 ∈ B) := by
            rintro w₁ w₂ w₃ (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have hA : t ![w₁.1, w₂.1, w₃.1] ∈ B := htB.2 ![w₁.1, w₂.1, w₃.1] fun i j hij => by
                fin_cases i <;> fin_cases j
                · exact (hij rfl).elim
                · exact Or.inl h1
                · exact Or.inl h1
                · exact Or.inl h2
                · exact (hij rfl).elim
                · exact Or.inl h2
                · exact Or.inr h1
                · exact Or.inr h2
                · exact (hij rfl).elim
              have hB1 : t ![w₁.1, w₃.1, w₂.1] ∈ B := htB.2 ![w₁.1, w₃.1, w₂.1] fun i j hij => by
                fin_cases i <;> fin_cases j
                · exact (hij rfl).elim
                · exact Or.inl h1
                · exact Or.inl h1
                · exact Or.inr h1
                · exact (hij rfl).elim
                · exact Or.inr h2
                · exact Or.inl h2
                · exact Or.inl h2
                · exact (hij rfl).elim
              have hC : t ![w₃.1, w₁.1, w₂.1] ∈ B := htB.2 ![w₃.1, w₁.1, w₂.1] fun i j hij => by
                fin_cases i <;> fin_cases j
                · exact (hij rfl).elim
                · exact Or.inr h1
                · exact Or.inr h2
                · exact Or.inl h1
                · exact (hij rfl).elim
                · exact Or.inl h1
                · exact Or.inl h2
                · exact Or.inl h2
                · exact (hij rfl).elim
              exact ⟨⟨fun _ => h1, fun _ => hA⟩, ⟨fun _ => h1, fun _ => hB1⟩,
                ⟨fun _ => h1, fun _ => hC⟩⟩
            · have h1not : w₁.1 ∉ B := fun h => Set.disjoint_left.mp hdisj h h1
              have hA : t ![w₁.1, w₂.1, w₃.1] ∈ B' := htB'.2 ![w₁.1, w₂.1, w₃.1] fun i j hij => by
                fin_cases i <;> fin_cases j
                · exact (hij rfl).elim
                · exact Or.inl h1
                · exact Or.inl h1
                · exact Or.inl h2
                · exact (hij rfl).elim
                · exact Or.inl h2
                · exact Or.inr h1
                · exact Or.inr h2
                · exact (hij rfl).elim
              have hB1 : t ![w₁.1, w₃.1, w₂.1] ∈ B' := htB'.2 ![w₁.1, w₃.1, w₂.1] fun i j hij => by
                fin_cases i <;> fin_cases j
                · exact (hij rfl).elim
                · exact Or.inl h1
                · exact Or.inl h1
                · exact Or.inr h1
                · exact (hij rfl).elim
                · exact Or.inr h2
                · exact Or.inl h2
                · exact Or.inl h2
                · exact (hij rfl).elim
              have hC : t ![w₃.1, w₁.1, w₂.1] ∈ B' := htB'.2 ![w₃.1, w₁.1, w₂.1] fun i j hij => by
                fin_cases i <;> fin_cases j
                · exact (hij rfl).elim
                · exact Or.inr h1
                · exact Or.inr h2
                · exact Or.inl h1
                · exact (hij rfl).elim
                · exact Or.inl h1
                · exact Or.inl h2
                · exact Or.inl h2
                · exact (hij rfl).elim
              exact ⟨⟨fun h => (Set.disjoint_left.mp hdisj h hA).elim, fun h => (h1not h).elim⟩,
                ⟨fun h => (Set.disjoint_left.mp hdisj h hB1).elim, fun h => (h1not h).elim⟩,
                ⟨fun h => (Set.disjoint_left.mp hdisj h hC).elim, fun h => (h1not h).elim⟩⟩
          have huBB' : (u.1 ∈ B ∧ u.1 ∈ B) ∨ (u.1 ∈ B' ∧ u.1 ∈ B') := by
            rcases hsg_le u.2 with h | h; exacts [Or.inl ⟨h, h⟩, Or.inr ⟨h, h⟩]
          exact hstep u u v huBB'
      -- Now `𝒳 = Sg(a, b)` is simple with no nontrivial 3-absorbing subuniverse!
      -- By Lemma C.13 (`lem_baby_existence_of_ternary_absorption`), `𝒳` has a nontrivial abelian
      -- quotient `θ`; since `𝒳` is simple, `θ = ⊥`, so `𝒳 ≃ (ZMod p; x - y + z)` for prime `p ≥ 3`!
      rcases lem_baby_existence_of_ternary_absorption hXid hXMT hab_ne hXgen with
        ⟨θ, hθprop, hθab⟩ | ⟨C, hCnt, hC3⟩
      · have hθbot : θ = FinAlg.Congruence.bot 𝒳 := (hXsimp.2 θ).resolve_right hθprop
        let θE : (𝒳.sgPairAlg a b).Congruence := FinAlg.Congruence.bot (𝒳.sgPairAlg a b)
        let eX : X ≃ 𝒳.sgPair a b :=
          ⟨fun x => ⟨x, hXgen ▸ Set.mem_univ x⟩, Subtype.val, fun _ => rfl,
            fun _ => Subtype.ext rfl⟩
        let qE : Quotient θE.toSetoid ≃ Quotient θ.toSetoid :=
          { toFun := Quotient.lift (fun u => Quotient.mk θ.toSetoid u.1)
              (fun _ _ h => Quotient.sound (by rw [hθbot]; exact congrArg Subtype.val h))
            invFun := Quotient.lift (fun x => Quotient.mk θE.toSetoid (eX x))
              (fun _ _ h => Quotient.sound (by rw [hθbot] at h; exact Subtype.ext h))
            left_inv := fun q => by induction q using Quotient.ind with | _ u => rfl
            right_inv := fun q => by induction q using Quotient.ind with | _ x => rfl }
        have hqE_hom : ∀ (s : σ.Sym) (ws : Fin (σ.arity s) → Quotient θE.toSetoid),
            qE (((𝒳.sgPairAlg a b).quotient θE).interp s ws) =
              (𝒳.quotient θ).interp s (fun i => qE (ws i)) := by
          intro s ws; choose us hus using fun i => Quotient.exists_rep (ws i)
          rw [show ws = fun i => Quotient.mk θE.toSetoid (us i) from funext fun i => (hus i).symm,
            FinAlg.quotient_interp_mk]
          change Quotient.mk θ.toSetoid (𝒳.interp s (fun i => (us i).1)) =
            (𝒳.quotient θ).interp s (fun i => Quotient.mk θ.toSetoid (us i).1)
          rw [FinAlg.quotient_interp_mk]
        have hθE_ab : ((𝒳.sgPairAlg a b).quotient θE).IsAbelian := by
          obtain ⟨η, hηd, hηo⟩ := hθab
          refine ⟨{
            rel := fun p q => η.rel (qE p.1, qE p.2) (qE q.1, qE q.2)
            iseqv := ⟨fun _ => η.iseqv.1 _, fun h => η.iseqv.2 h, fun h1 h2 => η.iseqv.3 h1 h2⟩
            compat := fun s ps qs hpq => by
              have hc := η.compat s (fun i => (qE (ps i).1, qE (ps i).2))
                (fun i => (qE (qs i).1, qE (qs i).2)) hpq
              change η.rel (qE (((𝒳.sgPairAlg a b).quotient θE).interp s (fun i => (ps i).1)),
                qE (((𝒳.sgPairAlg a b).quotient θE).interp s (fun i => (ps i).2)))
                (qE (((𝒳.sgPairAlg a b).quotient θE).interp s (fun i => (qs i).1)),
                qE (((𝒳.sgPairAlg a b).quotient θE).interp s (fun i => (qs i).2)))
              rw [hqE_hom, hqE_hom, hqE_hom, hqE_hom]; exact hc },
            fun p q => hηd (qE p) (qE q),
            fun p q r h => qE.injective (hηo (qE p) (qE q) (qE r) h)⟩
        have hθE_wit : 𝒳.IsAbelianEdgeWitness a b θE :=
          ⟨fun htop => hab_ne (congrArg Subtype.val (show θE.rel ⟨a, 𝒳.left_mem_sgPair a b⟩
            ⟨b, 𝒳.right_mem_sgPair a b⟩ by rw [htop]; trivial)), hθE_ab⟩
        have hθE_max : θE.IsMaximal := by
          refine ⟨hθE_wit.1, fun δ hδlt => ?_⟩
          let δX : 𝒳.Congruence :=
            { rel := fun x y => δ.rel (eX x) (eX y)
              iseqv := ⟨fun _ => δ.iseqv.1 _, fun h => δ.iseqv.2 h, fun h1 h2 => δ.iseqv.3 h1 h2⟩
              compat := fun s xs ys hxy => δ.compat s (fun i => eX (xs i))
                (fun i => eX (ys i)) hxy }
          have hδX_ne_bot : δX ≠ FinAlg.Congruence.bot 𝒳 := fun hbot => hδlt.2 fun u v huv => by
            have hrel : δX.rel u.1 v.1 := huv
            rw [hbot] at hrel; exact Subtype.ext hrel
          have hδX_top : δX = FinAlg.Congruence.top 𝒳 := (hXsimp.2 δX).resolve_left hδX_ne_bot
          ext u v
          have h : δX.rel u.1 v.1 := by rw [hδX_top]; trivial
          exact ⟨fun _ => trivial, fun _ => h⟩
        obtain ⟨p, hp, eZ, heZc⟩ :=
          thm_minimaledgesquotients_abelian_maximal hXid hXMT hθE_wit hθE_max
        have hp_ne2 : p ≠ 2 := fun hp2 => by
          subst hp2; exact hXZ2 a b ⟨θE, hθE_wit, eZ, heZc⟩
        have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp_ne2)
        -- On `ZMod p` with `p` odd, `((p + 1) / 2) • x + (1 - (p + 1) / 2) • y` is commutative!
        let ℳ := FinAlg.ofOp (n :=
          3) (by decide : 0 < 3) (fun u : Fin 3 → ZMod p => u 0 - u 1 + u 2)
        let iterM : ℕ → (Fin 2 → ZMod p) → ZMod p :=
          Nat.rec (fun u => u 1) (fun _ rec u => rec u - u 1 + u 0)
        have hiterM_clo : ∀ k : ℕ, iterM k ∈ ℳ.clone.ops 2 := fun k => by
          induction k with
          | zero => exact ℳ.clone.proj 1
          | succ k ih =>
            convert ℳ.clone.comp (by decide : 0 < 3) (by decide : 0 < 2)
              (ℳ.interp_mem_clone PUnit.unit) (g := ![iterM k, fun u => u 1, fun u => u 0])
              (fun r => by fin_cases r; exacts [ih, ℳ.clone.proj 1, ℳ.clone.proj 0]) using 1
            funext u; dsimp only [iterM]; rfl
        have hiterM_eq : ∀ (k : ℕ) (x y : ZMod p),
            iterM k ![x, y] = (k : ZMod p) * x + (1 - (k : ZMod p)) * y := fun k x y => by
          induction k with
          | zero => simp [iterM]
          | succ k ih =>
            change iterM k ![x, y] - y + x = _; rw [ih]; push_cast; ring
        let k := (p + 1) / 2
        have hcommZ : IsBinaryCommutative (iterM k) := fun x y => by
          rw [hiterM_eq, hiterM_eq]
          have h2k : (2 * k : ℕ) = p + 1 := by dsimp [k]; omega
          have h2kZ : ((2 * k : ℕ) : ZMod p) = (1 : ZMod p) := by
            rw [h2k, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
          have h1mk : (1 : ZMod p) - (k : ZMod p) = (k : ZMod p) := by
            have h2k' : (k : ZMod p) + (k : ZMod p) = 1 := by
              have h := h2kZ; rw [Nat.cast_mul, Nat.cast_ofNat, two_mul] at h; exact h
            exact sub_eq_of_eq_add h2k'.symm
          rw [h1mk]; ring
        -- Lift `iterM k` back to `𝒳`!
        have hiterQ : (fun u : Fin 2 → Quotient θE.toSetoid =>
            eZ.symm (iterM k (fun i => eZ (u i)))) ∈
            ((𝒳.sgPairAlg a b).quotient θE).clone.ops 2 := by
          change iterM k ∈ (((𝒳.sgPairAlg a b).quotient θE).clone.mapEquiv eZ).ops 2
          rw [heZc]; exact hiterM_clo k
        obtain ⟨fE, hfE_term, hfE_eq⟩ :=
          (FinAlg.termOp_quotient_iff θE).mp (FinAlg.mem_clone_iff.mp hiterQ)
        obtain ⟨f, hf_term, hf_eq⟩ :=
          FinAlg.termOp_of_restrict (𝒳.sg_isSubuniverse {a, b}) hfE_term
        have hfab : f ![a, b] = f ![b, a] := by
          have h1 := hfE_eq ![⟨a, 𝒳.left_mem_sgPair a b⟩, ⟨b, 𝒳.right_mem_sgPair a b⟩]
          have h2 := hfE_eq ![⟨b, 𝒳.right_mem_sgPair a b⟩, ⟨a, 𝒳.left_mem_sgPair a b⟩]
          have h3 : iterM k (fun i => eZ (Quotient.mk θE.toSetoid
              (![⟨a, 𝒳.left_mem_sgPair a b⟩, ⟨b, 𝒳.right_mem_sgPair a b⟩] i))) =
            iterM k (fun i => eZ (Quotient.mk θE.toSetoid
              (![⟨b, 𝒳.right_mem_sgPair a b⟩, ⟨a, 𝒳.left_mem_sgPair a b⟩] i))) := by
            have hl : (fun i : Fin 2 => eZ (Quotient.mk θE.toSetoid
                (![⟨a, 𝒳.left_mem_sgPair a b⟩, ⟨b, 𝒳.right_mem_sgPair a b⟩] i))) =
                ![eZ (𝒳.sgPairLeft a b θE), eZ (𝒳.sgPairRight a b θE)] := by
              ext i; fin_cases i <;> rfl
            have hr : (fun i : Fin 2 => eZ (Quotient.mk θE.toSetoid
                (![⟨b, 𝒳.right_mem_sgPair a b⟩, ⟨a, 𝒳.left_mem_sgPair a b⟩] i))) =
                ![eZ (𝒳.sgPairRight a b θE), eZ (𝒳.sgPairLeft a b θE)] := by
              ext i; fin_cases i <;> rfl
            rw [hl, hr]; exact hcommZ _ _
          have hqeq : Quotient.mk θE.toSetoid (fE ![⟨a, 𝒳.left_mem_sgPair a b⟩,
              ⟨b, 𝒳.right_mem_sgPair a b⟩]) =
            Quotient.mk θE.toSetoid (fE ![⟨b, 𝒳.right_mem_sgPair a b⟩,
              ⟨a, 𝒳.left_mem_sgPair a b⟩]) := h1.symm.trans ((congrArg eZ.symm h3).trans h2)
          have hsub_eq := (hf_eq _).symm.trans
            ((congrArg Subtype.val (Quotient.exact hqeq)).trans (hf_eq _))
          convert hsub_eq using 1
          · congr 1; ext i; fin_cases i <;> rfl
          · congr 1; ext i; fin_cases i <;> rfl
        exact hno ⟨f, FinAlg.mem_clone_iff.mpr hf_term, hfab⟩
      · exact hno3 C hCnt hC3
  exact hind (Nat.card A) le_rfl hid hMT hM hZ2

/-- Theorem 6.4 (`thm:m2-free`): for any finite idempotent minimal Taylor algebra `𝒜`, the
following are equivalent:
(i) `𝒜` is `m`-free and has no `ℤ/2`-edges;
(iii) `𝒜` has a binary commutative term operation;
(iii') `Clo(𝒜)` is generated by a collection of binary operations. -/
theorem thm_m2_free {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor) :
    ((𝒜.IsMFree ∧ 𝒜.IsZ2Free) ↔
      ∃ f : (Fin 2 → A) → A, f ∈ 𝒜.clone.ops 2 ∧ IsBinaryCommutative f) ∧
    ((∃ f : (Fin 2 → A) → A, f ∈ 𝒜.clone.ops 2 ∧ IsBinaryCommutative f) ↔
      ∃ (τ : AlgSignature.{v}) (𝒢 : FinAlg τ A),
        (∀ s : τ.Sym, τ.arity s = 2) ∧ 𝒢.clone = 𝒜.clone) := by
  have hi_to_iii : (𝒜.IsMFree ∧ 𝒜.IsZ2Free) →
      ∃ f : (Fin 2 → A) → A, f ∈ 𝒜.clone.ops 2 ∧ IsBinaryCommutative f := fun ⟨hM, hZ2⟩ =>
    prop_commutative hid hMT hM hZ2
  have hiii_to_iiip :
      (∃ f : (Fin 2 → A) → A, f ∈ 𝒜.clone.ops 2 ∧ IsBinaryCommutative f) →
      ∃ (τ : AlgSignature.{v}) (𝒢 : FinAlg τ A),
        (∀ s : τ.Sym, τ.arity s = 2) ∧ 𝒢.clone = 𝒜.clone := by
    rintro ⟨f, hf_clo, hf_comm⟩
    let 𝒢 := FinAlg.ofOp (n := 2) (by decide : 0 < 2) f
    have hle : 𝒢.clone ≤ 𝒜.clone := FinAlg.clone_le_iff.mpr fun _ => hf_clo
    have h𝒢id : 𝒢.IsIdempotent := fun _ a =>
      (FinAlg.mem_clone_iff.mp hf_clo).idempotent hid a
    -- `𝒢` is Taylor (no 2-element projection quotient can satisfy `f(x, y) = f(y, x)`!)
    have h𝒢T : 𝒢.IsTaylor := by
      rw [isTaylor_iff_no_subalg_quotient_proj h𝒢id]
      rintro B hB θ ⟨⟨e⟩, hproj⟩
      let s₀ : (AlgSignature.single 2 (by decide : 0 < 2)).Sym := PUnit.unit
      obtain ⟨j, hj⟩ := hproj s₀
      let x₀ := Quotient.out (e.symm false)
      let x₁ := Quotient.out (e.symm true)
      have hne : Quotient.mk θ.toSetoid x₀ ≠ Quotient.mk θ.toSetoid x₁ := fun h => by
        simp only [x₀, x₁, Quotient.out_eq] at h
        exact Bool.noConfusion (e.symm.injective h)
      let u01 : Fin ((AlgSignature.single 2 (by decide : 0 < 2)).arity s₀) → B :=
        ![x₀, x₁]
      let u10 : Fin ((AlgSignature.single 2 (by decide : 0 < 2)).arity s₀) → B :=
        ![x₁, x₀]
      have hcomm_q : ((𝒢.restrict B hB).quotient θ).interp s₀
          (fun i => Quotient.mk θ.toSetoid (u01 i)) =
        ((𝒢.restrict B hB).quotient θ).interp s₀
          (fun i => Quotient.mk θ.toSetoid (u10 i)) := by
        rw [FinAlg.quotient_interp_mk, FinAlg.quotient_interp_mk]
        congr 1; apply Subtype.ext
        change f (fun i => (u01 i).1) = f (fun i => (u10 i).1)
        convert hf_comm x₀.1 x₁.1 using 1 <;> (congr 1; funext i; fin_cases i <;> rfl)
      have hq : Quotient.mk θ.toSetoid (u01 j) = Quotient.mk θ.toSetoid (u10 j) :=
        (hj (fun i => Quotient.mk θ.toSetoid (u01 i))).symm.trans
          (hcomm_q.trans (hj (fun i => Quotient.mk θ.toSetoid (u10 i))))
      fin_cases j
      · exact hne hq
      · exact hne hq.symm
    have heq : 𝒢.clone = 𝒜.clone := by
      by_contra hne
      have hlt : 𝒢.clone < 𝒜.clone := lt_of_le_of_ne hle hne
      exact hMT.2 𝒢.clone hlt
        ((FinAlg.isTaylor_congr_clone (FinAlg.toFinAlg_clone 𝒢.clone).symm).mp h𝒢T)
    let τ₂ : AlgSignature.{v} := ⟨ULift.{v} PUnit, fun _ => 2, fun _ => by decide⟩
    let 𝒢₂ : FinAlg τ₂ A := ⟨fun _ => f⟩
    have h𝒢₂_eq : 𝒢₂.clone = 𝒢.clone := le_antisymm
      (FinAlg.clone_le_iff.mpr fun _ => 𝒢.interp_mem_clone PUnit.unit)
      (FinAlg.clone_le_iff.mpr fun _ => 𝒢₂.interp_mem_clone (ULift.up PUnit.unit))
    exact ⟨τ₂, 𝒢₂, fun _ => rfl, h𝒢₂_eq.trans heq⟩
  have hiiip_to_i :
      (∃ (τ : AlgSignature.{v}) (𝒢 : FinAlg τ A),
        (∀ s : τ.Sym, τ.arity s = 2) ∧ 𝒢.clone = 𝒜.clone) →
      𝒜.IsMFree ∧ 𝒜.IsZ2Free := by
    rintro ⟨τ, 𝒢, har2, hclo_eq⟩
    have hproj_clone : ∀ {X : Type v} {𝒞 : FinAlg τ X},
        (∀ s : τ.Sym, ∃ i : Fin (τ.arity s), ∀ u, 𝒞.interp s u = u i) →
        ∀ {n} {g : (Fin n → X) → X}, g ∈ 𝒞.clone.ops n → ∃ i : Fin n, ∀ u, g u = u i := by
      intro X 𝒞 hproj n g hg
      have ht := FinAlg.mem_clone_iff.mp hg
      clear hg
      induction ht with
      | proj i => exact ⟨i, fun _ => rfl⟩
      | @comp s _ _ gs _ ih =>
        obtain ⟨r₀, hr₀⟩ := hproj s
        obtain ⟨i₀, hi₀⟩ := ih r₀
        exact ⟨i₀, fun u => (hr₀ _).trans (hi₀ u)⟩
    refine ⟨?_, ?_⟩
    · -- `𝒜.IsMFree`: on a majority edge quotient `≃ (Bool; maj)`, every binary op is a projection!
      rintro a b ⟨θ, hθmaj⟩
      obtain ⟨⟨e, hea, heb, hec⟩, _, _⟩ := thm_minimaledgesquotients_majority hid hMT hθmaj
      let ℰ := 𝒜.sgPairAlg a b
      let 𝒬 := ℰ.quotient θ
      have hG_mem : ∀ s : τ.Sym, 𝒢.interp s ∈ 𝒜.clone.ops (τ.arity s) := fun s =>
        hclo_eq ▸ 𝒢.interp_mem_clone s
      -- Induce a `τ`-algebra `𝒬τ` on `Quotient θ` with the SAME clone as `𝒬`!
      have hex_q : ∀ s : τ.Sym, ∃ opQ : (Fin (τ.arity s) → Quotient θ.toSetoid) →
        Quotient θ.toSetoid,
          opQ ∈ 𝒬.clone.ops (τ.arity s) ∧
          ∀ x : Fin (τ.arity s) → 𝒜.sgPair a b,
            Quotient.mk θ.toSetoid ⟨𝒢.interp s (fun i => (x i).1),
              (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp (hG_mem s))
                (fun i => (x i).2)⟩ = opQ (fun i => Quotient.mk θ.toSetoid (x i)) := fun s => by
        obtain ⟨fE, hfE_term, hfE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b})
          (FinAlg.mem_clone_iff.mp (hG_mem s))
        obtain ⟨fQ, hfQ_term, hfQ_eq⟩ := (ℰ.quotientHom θ).map_termOp hfE_term
        exact ⟨fQ, FinAlg.mem_clone_iff.mpr hfQ_term, fun x =>
          (congrArg (Quotient.mk θ.toSetoid) (Subtype.ext (hfE_eq x).symm)).trans (hfQ_eq x)⟩
      choose opQ hopQ_clo hopQ_eq using hex_q
      let 𝒬τ : FinAlg τ (Quotient θ.toSetoid) := { interp := opQ }
      have h𝒬τ_proj : ∀ s : τ.Sym, ∃ i : Fin (τ.arity s), ∀ u, 𝒬τ.interp s u = u i := fun s => by
        have h2 := har2 s
        let fB : (Fin 2 → Bool) → Bool := fun u =>
          e (opQ s (fun i => e.symm (u (Fin.cast h2 i))))
        have hfB_in : fB ∈ majClone.ops 2 := by
          rw [← hec]
          change (fun q => e.symm (fB (fun i => e (q i)))) ∈ 𝒬.clone.ops 2
          convert 𝒬.clone.minor (τ.arity_pos s) (by decide : 0 < 2) (hopQ_clo s) (Fin.cast h2)
            using 1
          funext q; dsimp only [fB]; simp; rfl
        rcases majClone_binary_eq_proj hfB_in with h0 | h1
        · refine ⟨Fin.cast h2.symm 0, fun u => e.injective ?_⟩
          have h := congrFun h0 (fun j => e (u (Fin.cast h2.symm j)))
          dsimp only [fB] at h
          convert h using 1; congr 1; congr 1; funext i; simp
        · refine ⟨Fin.cast h2.symm 1, fun u => e.injective ?_⟩
          have h := congrFun h1 (fun j => e (u (Fin.cast h2.symm j)))
          dsimp only [fB] at h
          convert h using 1; congr 1; congr 1; funext i; simp
      -- Since `𝒬.clone ≤ 𝒬τ.clone` (every `𝒜`-op is a `𝒢`-term!), `majBoolOp` would be a
      -- projection!
      have hmajQ : (fun u : Fin 3 → Quotient θ.toSetoid =>
          e.symm (FinAlg.majBoolOp (fun i => e (u i)))) ∈ 𝒬.clone.ops 3 := by
        change FinAlg.majBoolOp ∈ (𝒬.clone.mapEquiv e).ops 3
        rw [hec]
        exact (FinAlg.ofOp (by decide : 0 < 3) FinAlg.majBoolOp).interp_mem_clone PUnit.unit
      obtain ⟨mE, hmE_term, hmE_eq⟩ :=
        (FinAlg.termOp_quotient_iff θ).mp (FinAlg.mem_clone_iff.mp hmajQ)
      obtain ⟨m, hm_term, hm_eq⟩ :=
        FinAlg.termOp_of_restrict (𝒜.sg_isSubuniverse {a, b}) hmE_term
      have hm_G : 𝒢.TermOp 3 m :=
        FinAlg.mem_clone_iff.mp (hclo_eq.symm ▸ FinAlg.mem_clone_iff.mpr hm_term)
      have hlift_G : ∀ {k : ℕ} {h : (Fin k → A) → A} (hh : 𝒢.TermOp k h),
          ∃ hQ : (Fin k → Quotient θ.toSetoid) → Quotient θ.toSetoid,
            hQ ∈ 𝒬τ.clone.ops k ∧
            ∀ xs : Fin k → 𝒜.sgPair a b,
              Quotient.mk θ.toSetoid ⟨h (fun i => (xs i).1),
                (𝒜.sg_isSubuniverse {a, b}).termOp
                  (FinAlg.mem_clone_iff.mp (hclo_eq ▸ FinAlg.mem_clone_iff.mpr hh))
                  (fun i => (xs i).2)⟩ = hQ (fun i => Quotient.mk θ.toSetoid (xs i)) := by
        intro k h hh
        induction hh with
        | proj i => exact ⟨fun u => u i, 𝒬τ.clone.proj i, fun _ => rfl⟩
        | @comp s n hn gs hgs ih =>
          choose hs hhs_clo hhs_eq using ih
          refine ⟨fun u => 𝒬τ.interp s (fun r => hs r u),
            𝒬τ.clone.comp (τ.arity_pos s) hn (𝒬τ.interp_mem_clone s) hhs_clo, fun xs => ?_⟩
          have h1 := hopQ_eq s (fun r => ⟨gs r (fun i => (xs i).1),
            (𝒜.sg_isSubuniverse {a, b}).termOp
              (FinAlg.mem_clone_iff.mp (hclo_eq ▸ FinAlg.mem_clone_iff.mpr (hgs r)))
              (fun i => (xs i).2)⟩)
          rw [h1]; congr 1; funext r; exact hhs_eq r xs
      obtain ⟨mQ', hmQ'_clo, hmQ'_eq⟩ := hlift_G hm_G
      obtain ⟨j, hj⟩ := hproj_clone h𝒬τ_proj hmQ'_clo
      have hmaj_eq_mQ' : ∀ u : Fin 3 → Quotient θ.toSetoid,
          e.symm (FinAlg.majBoolOp (fun i => e (u i))) = mQ' u := fun u => by
        choose xs hxs using fun i => Quotient.exists_rep (u i)
        rw [show u = fun i => Quotient.mk θ.toSetoid (xs i) from funext fun i => (hxs i).symm]
        exact (hmE_eq xs).trans ((congrArg (Quotient.mk θ.toSetoid) (Subtype.ext (hm_eq xs))).trans
          (hmQ'_eq xs))
      let q0 := e.symm false; let q1 := e.symm true
      have hne : q0 ≠ q1 := fun h => Bool.noConfusion (e.symm.injective h)
      fin_cases j
      · have h := (hmaj_eq_mQ' ![q0, q1, q1]).trans (hj ![q0, q1, q1])
        have hl : e.symm (FinAlg.majBoolOp (fun i => e (![q0, q1, q1] i))) = q1 := by
          apply e.injective; simp [q0, q1, FinAlg.majBoolOp_eq]
        dsimp at h; exact hne (h.symm.trans hl)
      · have h := (hmaj_eq_mQ' ![q1, q0, q1]).trans (hj ![q1, q0, q1])
        have hl : e.symm (FinAlg.majBoolOp (fun i => e (![q1, q0, q1] i))) = q1 := by
          apply e.injective; simp [q0, q1, FinAlg.majBoolOp_eq]
        dsimp at h; exact hne (h.symm.trans hl)
      · have h := (hmaj_eq_mQ' ![q1, q1, q0]).trans (hj ![q1, q1, q0])
        have hl : e.symm (FinAlg.majBoolOp (fun i => e (![q1, q1, q0] i))) = q1 := by
          apply e.injective; simp [q0, q1, FinAlg.majBoolOp_eq]
        dsimp at h; exact hne (h.symm.trans hl)
    · -- `𝒜.IsZ2Free`: on `(ZMod 2; x - y + z)`, every binary affine op is a projection!
      rintro a b ⟨θ, hθab, eZ, heZc⟩
      let ℰ := 𝒜.sgPairAlg a b
      let 𝒬 := ℰ.quotient θ
      have hG_mem : ∀ s : τ.Sym, 𝒢.interp s ∈ 𝒜.clone.ops (τ.arity s) := fun s =>
        hclo_eq ▸ 𝒢.interp_mem_clone s
      have hex_q : ∀ s : τ.Sym, ∃ opQ : (Fin (τ.arity s) → Quotient θ.toSetoid) →
        Quotient θ.toSetoid,
          opQ ∈ 𝒬.clone.ops (τ.arity s) ∧
          ∀ x : Fin (τ.arity s) → 𝒜.sgPair a b,
            Quotient.mk θ.toSetoid ⟨𝒢.interp s (fun i => (x i).1),
              (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp (hG_mem s))
                (fun i => (x i).2)⟩ = opQ (fun i => Quotient.mk θ.toSetoid (x i)) := fun s => by
        obtain ⟨fE, hfE_term, hfE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b})
          (FinAlg.mem_clone_iff.mp (hG_mem s))
        obtain ⟨fQ, hfQ_term, hfQ_eq⟩ := (ℰ.quotientHom θ).map_termOp hfE_term
        exact ⟨fQ, FinAlg.mem_clone_iff.mpr hfQ_term, fun x =>
          (congrArg (Quotient.mk θ.toSetoid) (Subtype.ext (hfE_eq x).symm)).trans (hfQ_eq x)⟩
      choose opQ hopQ_clo hopQ_eq using hex_q
      let 𝒬τ : FinAlg τ (Quotient θ.toSetoid) := { interp := opQ }
      have h𝒬τ_proj : ∀ s : τ.Sym, ∃ i : Fin (τ.arity s), ∀ u, 𝒬τ.interp s u = u i := fun s => by
        have h2 := har2 s
        let fZ : (Fin 2 → ZMod 2) → ZMod 2 := fun u =>
          eZ (opQ s (fun i => eZ.symm (u (Fin.cast h2 i))))
        have hfZ_in : fZ ∈ (FinAlg.ofOp (n := 3) (by decide)
            (fun u : Fin 3 → ZMod 2 => u 0 - u 1 + u 2)).clone.ops 2 := by
          rw [← heZc]
          change (fun q => eZ.symm (fZ (fun i => eZ (q i)))) ∈ 𝒬.clone.ops 2
          convert 𝒬.clone.minor (τ.arity_pos s) (by decide : 0 < 2) (hopQ_clo s) (Fin.cast h2)
            using 1
          funext q; dsimp only [fZ]; simp; rfl
        obtain ⟨cInt, hcSum, hfZ_eq⟩ := mem_affineMalcev_clone_exists_coeffs hfZ_in
        have hcs : (cInt 0 : ZMod 2) + (cInt 1 : ZMod 2) = 1 := by
          have := congrArg (Int.cast : ℤ → ZMod 2) hcSum
          simpa [Fin.sum_univ_two] using this
        have hfZ_c : ∀ u : Fin 2 → ZMod 2,
            fZ u = (cInt 0 : ZMod 2) * u 0 + (cInt 1 : ZMod 2) * u 1 := fun u => by
          rw [hfZ_eq u, Fin.sum_univ_two]; simp [zsmul_eq_mul]
        have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
          fin_cases x; exacts [Or.inl rfl, Or.inr rfl]
        generalize hc0 : (cInt 0 : ZMod 2) = c0 at hcs hfZ_c
        generalize hc1 : (cInt 1 : ZMod 2) = c1 at hcs hfZ_c
        rcases hz2 c0 with rfl | rfl <;> rcases hz2 c1 with rfl | rfl
        · exact ((by decide : (0 : ZMod 2) + 0 ≠ 1) hcs).elim
        · refine ⟨Fin.cast h2.symm 1, fun u => eZ.injective ?_⟩
          have h := hfZ_c (fun j => eZ (u (Fin.cast h2.symm j)))
          dsimp only [fZ] at h; rw [zero_mul, one_mul, zero_add] at h
          convert h using 1; congr 1; congr 1; funext i; simp
        · refine ⟨Fin.cast h2.symm 0, fun u => eZ.injective ?_⟩
          have h := hfZ_c (fun j => eZ (u (Fin.cast h2.symm j)))
          dsimp only [fZ] at h; rw [one_mul, zero_mul, add_zero] at h
          convert h using 1; congr 1; congr 1; funext i; simp
        · exact ((by decide : (1 : ZMod 2) + 1 ≠ 1) hcs).elim
      have hmalQ : (fun u : Fin 3 → Quotient θ.toSetoid =>
          eZ.symm (eZ (u 0) - eZ (u 1) + eZ (u 2))) ∈ 𝒬.clone.ops 3 := by
        change (fun u : Fin 3 → ZMod 2 => u 0 - u 1 + u 2) ∈ (𝒬.clone.mapEquiv eZ).ops 3
        rw [heZc]
        exact (FinAlg.ofOp (n := 3) (by decide)
          (fun u : Fin 3 → ZMod 2 => u 0 - u 1 + u 2)).interp_mem_clone PUnit.unit
      obtain ⟨pE, hpE_term, hpE_eq⟩ :=
        (FinAlg.termOp_quotient_iff θ).mp (FinAlg.mem_clone_iff.mp hmalQ)
      obtain ⟨p, hp_term, hp_eq⟩ :=
        FinAlg.termOp_of_restrict (𝒜.sg_isSubuniverse {a, b}) hpE_term
      have hp_G : 𝒢.TermOp 3 p :=
        FinAlg.mem_clone_iff.mp (hclo_eq.symm ▸ FinAlg.mem_clone_iff.mpr hp_term)
      have hlift_G : ∀ {k : ℕ} {h : (Fin k → A) → A} (hh : 𝒢.TermOp k h),
          ∃ hQ : (Fin k → Quotient θ.toSetoid) → Quotient θ.toSetoid,
            hQ ∈ 𝒬τ.clone.ops k ∧
            ∀ xs : Fin k → 𝒜.sgPair a b,
              Quotient.mk θ.toSetoid ⟨h (fun i => (xs i).1),
                (𝒜.sg_isSubuniverse {a, b}).termOp
                  (FinAlg.mem_clone_iff.mp (hclo_eq ▸ FinAlg.mem_clone_iff.mpr hh))
                  (fun i => (xs i).2)⟩ = hQ (fun i => Quotient.mk θ.toSetoid (xs i)) := by
        intro k h hh
        induction hh with
        | proj i => exact ⟨fun u => u i, 𝒬τ.clone.proj i, fun _ => rfl⟩
        | @comp s n hn gs hgs ih =>
          choose hs hhs_clo hhs_eq using ih
          refine ⟨fun u => 𝒬τ.interp s (fun r => hs r u),
            𝒬τ.clone.comp (τ.arity_pos s) hn (𝒬τ.interp_mem_clone s) hhs_clo, fun xs => ?_⟩
          have h1 := hopQ_eq s (fun r => ⟨gs r (fun i => (xs i).1),
            (𝒜.sg_isSubuniverse {a, b}).termOp
              (FinAlg.mem_clone_iff.mp (hclo_eq ▸ FinAlg.mem_clone_iff.mpr (hgs r)))
              (fun i => (xs i).2)⟩)
          rw [h1]; congr 1; funext r; exact hhs_eq r xs
      obtain ⟨pQ', hpQ'_clo, hpQ'_eq⟩ := hlift_G hp_G
      obtain ⟨j, hj⟩ := hproj_clone h𝒬τ_proj hpQ'_clo
      have hmal_eq : ∀ u : Fin 3 → Quotient θ.toSetoid,
          eZ.symm (eZ (u 0) - eZ (u 1) + eZ (u 2)) = pQ' u := fun u => by
        choose xs hxs using fun i => Quotient.exists_rep (u i)
        rw [show u = fun i => Quotient.mk θ.toSetoid (xs i) from funext fun i => (hxs i).symm]
        exact (hpE_eq xs).trans ((congrArg (Quotient.mk θ.toSetoid) (Subtype.ext (hp_eq xs))).trans
          (hpQ'_eq xs))
      let q0 := eZ.symm 0; let q1 := eZ.symm 1
      have hne : q0 ≠ q1 := fun h => (by decide : (0 : ZMod 2) ≠ 1) (eZ.symm.injective h)
      fin_cases j
      · have h := (hmal_eq ![q0, q0, q1]).trans (hj ![q0, q0, q1])
        have hl : eZ.symm (eZ q0 - eZ q0 + eZ q1) = q1 := by simp [q0, q1]
        dsimp at h; exact hne (h.symm.trans hl)
      · have h := (hmal_eq ![q1, q0, q0]).trans (hj ![q1, q0, q0])
        have hl : eZ.symm (eZ q1 - eZ q0 + eZ q0) = q1 := by simp [q0, q1]
        dsimp at h; exact hne (h.symm.trans hl)
      · have h := (hmal_eq ![q1, q0, q0]).trans (hj ![q1, q0, q0])
        have hl : eZ.symm (eZ q1 - eZ q0 + eZ q0) = q1 := by simp [q0, q1]
        dsimp at h; exact hne (h.symm.trans hl)
  exact ⟨⟨hi_to_iii, fun h => hiiip_to_i (hiii_to_iiip h)⟩,
    ⟨hiii_to_iiip, fun h => hi_to_iii (hiiip_to_i h)⟩⟩

end

end Papers.arxiv_2104_11808

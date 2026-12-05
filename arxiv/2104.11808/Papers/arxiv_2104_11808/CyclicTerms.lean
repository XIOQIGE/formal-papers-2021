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
import Papers.arxiv_2104_11808.Section4Subdirect
import Papers.arxiv_2104_11808.Section4Edges
import Papers.arxiv_2104_11808.Section4Abs
import Papers.arxiv_2104_11808.AbelianFTA
import Papers.arxiv_2104_11808.SimpleAbelian
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith

/-!
# Bulatov's Criterion, Cyclic Terms Theorem, and FTA

This module proves:
- `isTaylor_iff_no_subalg_quotient_proj` (Bulatov 2001): powers can be dropped from the definition
  of a Taylor algebra for finite idempotent algebras;
- `thm_cyclic` (Theorem 3.2, Barto–Kozik 2012): equivalence of Taylorness, existence of a cyclic
  term operation of arity `> 1`, and existence of a `p`-ary cyclic term for every prime `p > |A|`;
- `thm_FTA` (Theorem 3.4, Hobby–McKenzie 1988 / Barto–Kozik 2012): every finite idempotent abelian
  Taylor algebra is an affine module.
-/

namespace Papers.arxiv_2104_11808

universe u v

public section

/-! ### Bulatov (2001): Powers Can Be Dropped from the Definition of Taylor Algebra -/

/-- Bulatov (2001): a finite idempotent algebra is Taylor iff no quotient of a subalgebra (without
taking powers) is a two-element projection algebra. -/
theorem isTaylor_iff_no_subalg_quotient_proj {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) :
    𝒜.IsTaylor ↔
      ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (θ : (𝒜.restrict B hB).Congruence),
        ¬ (Nonempty (Quotient θ.toSetoid ≃ Bool) ∧
          ((𝒜.restrict B hB).quotient θ).IsProjectionAlg) := by
  classical
  constructor
  · intro hT B hB θ ⟨heq, hproj⟩
    let S : Set (Fin 1 → A) := {x | x 0 ∈ B}
    have hS : (𝒜.pow (Fin 1)).IsSubuniverse S := fun s x hx => hB s (fun i => x i 0) hx
    let e : S ≃ B :=
      { toFun := fun x => ⟨x.1 0, x.2⟩
        invFun := fun b => ⟨fun _ => b.1, b.2⟩
        left_inv := fun x => Subtype.ext (funext fun i => by fin_cases i; rfl)
        right_inv := fun _ => rfl }
    let θ' : ((𝒜.pow (Fin 1)).restrict S hS).Congruence :=
      { rel := fun x y => θ.rel (e x) (e y)
        iseqv := ⟨fun _ => θ.iseqv.1 _, fun h => θ.iseqv.2 h, fun h1 h2 => θ.iseqv.3 h1 h2⟩
        compat := fun s x y hxy => θ.compat s (fun i => e (x i)) (fun i => e (y i)) hxy }
    let qe : Quotient θ'.toSetoid ≃ Quotient θ.toSetoid :=
      { toFun := Quotient.lift (fun x => Quotient.mk θ.toSetoid (e x))
          (fun _ _ h => Quotient.sound h)
        invFun := Quotient.lift (fun b => Quotient.mk θ'.toSetoid (e.symm b))
          (fun a b h => Quotient.sound (by
            change θ.rel (e (e.symm a)) (e (e.symm b))
            rwa [e.apply_symm_apply, e.apply_symm_apply]))
        left_inv := fun q => by
          induction q using Quotient.ind with
          | _ x => change Quotient.mk θ'.toSetoid (e.symm (e x)) = _; rw [e.symm_apply_apply]
        right_inv := fun q => by
          induction q using Quotient.ind with
          | _ b => change Quotient.mk θ.toSetoid (e (e.symm b)) = _; rw [e.apply_symm_apply] }
    have hproj' : (((𝒜.pow (Fin 1)).restrict S hS).quotient θ').IsProjectionAlg := by
      intro s
      obtain ⟨i, hi⟩ := hproj s
      refine ⟨i, fun q => ?_⟩
      apply qe.injective
      have hqfun : q = fun k => Quotient.mk θ'.toSetoid (Quotient.out (q k)) :=
        funext fun k => (Quotient.out_eq (q k)).symm
      rw [hqfun, FinAlg.quotient_interp_mk]
      change Quotient.mk θ.toSetoid (e (((𝒜.pow (Fin 1)).restrict S hS).interp s _)) = _
      have heval : e (((𝒜.pow (Fin 1)).restrict S hS).interp s
          (fun k => Quotient.out (q k))) =
          (𝒜.restrict B hB).interp s (fun k => e (Quotient.out (q k))) := rfl
      rw [heval, ← FinAlg.quotient_interp_mk]
      exact hi (fun k => qe (Quotient.mk θ'.toSetoid (Quotient.out (q k))))
    exact hT 1 S hS θ' ⟨⟨qe.trans heq.some⟩, hproj'⟩
  · intro hno
    by_contra hnotT
    have hnotT' : ∃ (n : ℕ) (S : Set (Fin n → A)) (hS : (𝒜.pow (Fin n)).IsSubuniverse S)
        (θ : ((𝒜.pow (Fin n)).restrict S hS).Congruence),
        Nonempty (Quotient θ.toSetoid ≃ Bool) ∧
          (((𝒜.pow (Fin n)).restrict S hS).quotient θ).IsProjectionAlg := by
      by_contra hall; push Not at hall
      exact hnotT fun n S hS θ h => hall n S hS θ h.1 h.2
    have hnotT := hnotT'
    have hex_card : ∃ k : ℕ, ∃ (n : ℕ) (S : Set (Fin n → A)) (hS : (𝒜.pow (Fin n)).IsSubuniverse S)
        (θ : ((𝒜.pow (Fin n)).restrict S hS).Congruence),
        Nat.card S = k ∧ Nonempty (Quotient θ.toSetoid ≃ Bool) ∧
          (((𝒜.pow (Fin n)).restrict S hS).quotient θ).IsProjectionAlg := by
      obtain ⟨n, S, hS, θ, heq, hproj⟩ := hnotT
      exact ⟨Nat.card S, n, S, hS, θ, rfl, heq, hproj⟩
    let k₀ := @Nat.find _ (Classical.decPred _) hex_card
    obtain ⟨n, S, hS, θ, hcardS, ⟨eqB⟩, hproj⟩ :=
      @Nat.find_spec _ (Classical.decPred _) hex_card
    have : Fintype A := Fintype.ofFinite A
    have : Fintype S := Fintype.ofFinite S
    let 𝒮 := (𝒜.pow (Fin n)).restrict S hS
    have hSid : 𝒮.IsIdempotent := fun s x => Subtype.ext (funext fun i => hid s (x.1 i))
    let φ : S → Bool := fun x => eqB (Quotient.mk θ.toSetoid x)
    have hφ_surj : Function.Surjective φ := fun b => by
      obtain ⟨x, hx⟩ := Quotient.exists_rep (eqB.symm b)
      exact ⟨x, by dsimp only [φ]; rw [hx, eqB.apply_symm_apply]⟩
    have hφ_ker : ∀ x y : S, φ x = φ y ↔ θ.rel x y := fun x y => by
      constructor
      · intro h; exact @Quotient.exact _ θ.toSetoid x y (eqB.injective h)
      · intro h; exact congrArg eqB (Quotient.sound h)
    -- Claim 1: every proper subuniverse `T ⊊ S` has `φ` constant on `T`.
    have hT_const : ∀ (T : Set S), 𝒮.IsSubuniverse T → T ≠ Set.univ →
        ∀ x ∈ T, ∀ y ∈ T, φ x = φ y := by
      intro T hTsub hTprop x hx y hy
      by_contra hne
      let T' : Set (Fin n → A) := {z | ∃ h : z ∈ S, (⟨z, h⟩ : S) ∈ T}
      have hT'sub : (𝒜.pow (Fin n)).IsSubuniverse T' := by
        intro s xs hxs
        have hxsS : ∀ i, xs i ∈ S := fun i => (hxs i).1
        refine ⟨hS s xs hxsS, ?_⟩
        exact hTsub s (fun i => ⟨xs i, hxsS i⟩) (fun i => (hxs i).2)
      let eT : T' ≃ T :=
        { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
          invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let θT : ((𝒜.pow (Fin n)).restrict T' hT'sub).Congruence :=
        { rel := fun a b => θ.rel (eT a).1 (eT b).1
          iseqv := ⟨fun _ => θ.iseqv.1 _, fun h => θ.iseqv.2 h, fun h1 h2 => θ.iseqv.3 h1 h2⟩
          compat := fun s a b hab => θ.compat s (fun i => (eT (a i)).1)
            (fun i => (eT (b i)).1) hab }
      let toB : Quotient θT.toSetoid → Bool :=
        Quotient.lift (fun a => φ (eT a).1) (fun a b h => (hφ_ker _ _).mpr h)
      have htoB_bij : Function.Bijective toB := by
        constructor
        · intro q₁ q₂ hq
          induction q₁ using Quotient.ind with | _ a =>
          induction q₂ using Quotient.ind with | _ b =>
          exact Quotient.sound ((hφ_ker _ _).mp hq)
        · intro b
          rcases Bool.eq_false_or_eq_true (φ x) with hfx | hfx
          · have hfy : φ y = false := by
              rcases Bool.eq_false_or_eq_true (φ y) with h | h
              · exact absurd (hfx.trans h.symm) hne
              · exact h
            cases b
            · exact ⟨Quotient.mk θT.toSetoid (eT.symm ⟨y, hy⟩), by simp [toB, hfy]⟩
            · exact ⟨Quotient.mk θT.toSetoid (eT.symm ⟨x, hx⟩), by simp [toB, hfx]⟩
          · have hfy : φ y = true := by
              rcases Bool.eq_false_or_eq_true (φ y) with h | h
              · exact h
              · exact absurd (hfx.trans h.symm) hne
            cases b
            · exact ⟨Quotient.mk θT.toSetoid (eT.symm ⟨x, hx⟩), by simp [toB, hfx]⟩
            · exact ⟨Quotient.mk θT.toSetoid (eT.symm ⟨y, hy⟩), by simp [toB, hfy]⟩
      have hprojT : (((𝒜.pow (Fin n)).restrict T' hT'sub).quotient θT).IsProjectionAlg := by
        intro s
        obtain ⟨i, hi⟩ := hproj s
        refine ⟨i, fun q => ?_⟩
        apply htoB_bij.1
        have hqfun : q = fun k => Quotient.mk θT.toSetoid (Quotient.out (q k)) :=
          funext fun k => (Quotient.out_eq (q k)).symm
        rw [hqfun, FinAlg.quotient_interp_mk]
        change φ (𝒮.interp s (fun k => (eT (Quotient.out (q k))).1)) =
          toB (Quotient.mk θT.toSetoid (Quotient.out (q i)))
        dsimp only [φ]
        rw [← FinAlg.quotient_interp_mk,
          hi (fun k => Quotient.mk θ.toSetoid (eT (Quotient.out (q k))).1)]
        rfl
      have hcard_lt : Nat.card T' < k₀ := by
        dsimp only [k₀]
        rw [← hcardS, Nat.card_congr eT, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        rw [Fintype.card_subtype]
        have hne_u : Finset.univ.filter (· ∈ T) ≠ Finset.univ := by
          intro h
          apply hTprop
          ext z
          have := Finset.ext_iff.mp h z
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ] using this
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
      exact @Nat.find_min _ (Classical.decPred _) hex_card (Nat.card T') hcard_lt
        ⟨n, T', hT'sub, θT, rfl, ⟨Equiv.ofBijective toB htoB_bij⟩, hprojT⟩
    -- Claim 2: every proper congruence `β < ⊤` on `𝒮` satisfies `β.rel x y → φ x = φ y`.
    have hcong_le : ∀ (β : 𝒮.Congruence), β.IsProper → ∀ x y : S, β.rel x y → φ x = φ y := by
      intro β hβprop x y hxy
      have hblk_sub : 𝒮.IsSubuniverse (β.block x) := β.block_isSubuniverse hSid x
      have hblk_prop : β.block x ≠ Set.univ := by
        intro hall
        apply hβprop
        ext a b
        have ha : β.rel x a := show a ∈ β.block x from hall ▸ Set.mem_univ a
        have hb : β.rel x b := show b ∈ β.block x from hall ▸ Set.mem_univ b
        exact ⟨fun _ => trivial, fun _ => β.iseqv.trans (β.iseqv.symm ha) hb⟩
      exact hT_const (β.block x) hblk_sub hblk_prop x (β.iseqv.refl x) y hxy
    -- Pick `u, v ∈ S` with `φ u ≠ φ v`, find coordinate `i` with `u i ≠ v i`.
    obtain ⟨u, hu⟩ := hφ_surj false
    obtain ⟨v, hv⟩ := hφ_surj true
    have huv_ne : u.1 ≠ v.1 := fun h => by
      have : u = v := Subtype.ext h
      rw [this, hv] at hu; exact Bool.false_ne_true hu.symm
    have hex_i : ∃ i : Fin n, u.1 i ≠ v.1 i := by
      by_contra hall; push Not at hall; exact huv_ne (funext hall)
    obtain ⟨i, hi⟩ := hex_i
    let βi : 𝒮.Congruence :=
      { rel := fun x y => x.1 i = y.1 i
        iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
        compat := fun s xs ys hxy => by
          change 𝒜.interp s (fun r => (xs r).1 i) = 𝒜.interp s (fun r => (ys r).1 i)
          congr 1; funext r; exact hxy r }
    have hβi_prop : βi.IsProper := fun htop => hi (by
      have h : βi.rel u v := by rw [htop]; trivial
      exact h)
    have hfactor : ∀ x y : S, x.1 i = y.1 i → φ x = φ y := hcong_le βi hβi_prop
    -- Project onto coordinate `i`: `B = π_i(S) ≤ 𝒜` has a 2-element projection quotient!
    let B : Set A := {a | ∃ x : S, x.1 i = a}
    have hBsub : 𝒜.IsSubuniverse B := by
      intro s as has
      choose xs hxs using has
      refine ⟨𝒮.interp s xs, ?_⟩
      change 𝒜.interp s (fun r => (xs r).1 i) = 𝒜.interp s as
      congr 1; funext r; exact hxs r
    let ψ : B → Bool := fun b => φ b.2.choose
    have hψ_eq : ∀ x : S, ψ ⟨x.1 i, ⟨x, rfl⟩⟩ = φ x := fun x =>
      hfactor _ x (⟨x, rfl⟩ : ∃ y : S, y.1 i = x.1 i).choose_spec
    let η : (𝒜.restrict B hBsub).Congruence :=
      { rel := fun a b => ψ a = ψ b
        iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
        compat := fun s as bs hab => by
          obtain ⟨k, hk⟩ := hproj s
          have hmap : ∀ cs : Fin (σ.arity s) → B,
              ψ ((𝒜.restrict B hBsub).interp s cs) = ψ (cs k) := by
            intro cs
            let xs : Fin (σ.arity s) → S := fun r => (cs r).2.choose
            have hxsi : ∀ r, (xs r).1 i = (cs r).1 := fun r => (cs r).2.choose_spec
            have hval : (𝒜.restrict B hBsub).interp s cs =
                ⟨(𝒮.interp s xs).1 i, ⟨𝒮.interp s xs, rfl⟩⟩ := by
              apply Subtype.ext
              change 𝒜.interp s (fun r => (cs r).1) = 𝒜.interp s (fun r => (xs r).1 i)
              congr 1; funext r; exact (hxsi r).symm
            rw [hval, hψ_eq]
            dsimp only [φ]
            rw [← FinAlg.quotient_interp_mk, hk (fun r => Quotient.mk θ.toSetoid (xs r))]
          rw [hmap as, hmap bs, hab k] }
    let toBη : Quotient η.toSetoid → Bool := Quotient.lift ψ (fun _ _ h => h)
    have htoBη_bij : Function.Bijective toBη := by
      constructor
      · intro q₁ q₂ hq
        induction q₁ using Quotient.ind with | _ a =>
        induction q₂ using Quotient.ind with | _ b =>
        exact Quotient.sound hq
      · intro b
        obtain ⟨x, hxb⟩ := hφ_surj b
        exact ⟨Quotient.mk η.toSetoid ⟨x.1 i, ⟨x, rfl⟩⟩, (hψ_eq x).trans hxb⟩
    have hprojη : ((𝒜.restrict B hBsub).quotient η).IsProjectionAlg := by
      intro s
      obtain ⟨k, hk⟩ := hproj s
      refine ⟨k, fun q => ?_⟩
      apply htoBη_bij.1
      have hqfun : q = fun r => Quotient.mk η.toSetoid (Quotient.out (q r)) :=
        funext fun r => (Quotient.out_eq (q r)).symm
      rw [hqfun, FinAlg.quotient_interp_mk]
      change ψ ((𝒜.restrict B hBsub).interp s (fun r => Quotient.out (q r))) =
        ψ (Quotient.out (q k))
      let xs : Fin (σ.arity s) → S := fun r => (Quotient.out (q r)).2.choose
      have hxsi : ∀ r, (xs r).1 i = (Quotient.out (q r)).1 :=
        fun r => (Quotient.out (q r)).2.choose_spec
      have hval : (𝒜.restrict B hBsub).interp s (fun r => Quotient.out (q r)) =
          ⟨(𝒮.interp s xs).1 i, ⟨𝒮.interp s xs, rfl⟩⟩ := by
        apply Subtype.ext
        change 𝒜.interp s (fun r => (Quotient.out (q r)).1) = 𝒜.interp s (fun r => (xs r).1 i)
        congr 1; funext r; exact (hxsi r).symm
      rw [hval, hψ_eq]
      dsimp only [φ]
      rw [← FinAlg.quotient_interp_mk, hk (fun r => Quotient.mk θ.toSetoid (xs r))]
    exact hno B hBsub η ⟨⟨Equiv.ofBijective toBη htoBη_bij⟩, hprojη⟩

/-! ### 3-Absorption Ramsey Theorem and Cyclic Subpower Constant-Tuple Theorem -/

/-- 3-Absorption Ramsey Theorem: if `C` is 3-absorbed by `t` and a subpower `R ≤ 𝒜^p` meets `C × C`
on every pair of coordinates `(i, j)`, then `R ∩ C^p ≠ ∅`. -/
theorem exists_mem_pow_of_absorbs3_pairs {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {p : ℕ} (hp : 0 < p) {R : Set (Fin p → A)} (hR : 𝒜.IsSubpower R)
    {C : Set A} {t : (Fin 3 → A) → A} (ht : 𝒜.AbsorbsBy C t)
    (hpairs : ∀ i j : Fin p, ∃ x ∈ R, x i ∈ C ∧ x j ∈ C) :
    ∃ x ∈ R, ∀ i : Fin p, x i ∈ C := by
  have hind : ∀ (k : ℕ) (I : Finset (Fin p)), I.card ≤ k →
      ∃ x ∈ R, ∀ i ∈ I, x i ∈ C := by
    intro k
    induction k with
    | zero =>
      intro I hcard
      obtain ⟨x, hxR, _, _⟩ := hpairs ⟨0, hp⟩ ⟨0, hp⟩
      exact ⟨x, hxR, fun i hi => by
        have h0 : I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        rw [h0] at hi; exact (Finset.notMem_empty i hi).elim⟩
    | succ k ih =>
      intro I hcard
      by_cases hle2 : I.card ≤ 2
      · by_cases h0 : I.card = 0
        · obtain ⟨x, hxR, _, _⟩ := hpairs ⟨0, hp⟩ ⟨0, hp⟩
          exact ⟨x, hxR, fun i hi => by
            rw [Finset.card_eq_zero.mp h0] at hi; exact (Finset.notMem_empty i hi).elim⟩
        · by_cases h1 : I.card = 1
          · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
            obtain ⟨x, hxR, hxa, _⟩ := hpairs a a
            exact ⟨x, hxR, fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hxa⟩
          · have h2 : I.card = 2 := by omega
            obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
            obtain ⟨x, hxR, hxa, hxb⟩ := hpairs a b
            refine ⟨x, hxR, fun i hi => ?_⟩
            rcases Finset.mem_insert.mp hi with rfl | hb
            · exact hxa
            · rw [Finset.mem_singleton.mp hb]; exact hxb
      · have hgt2 : 2 < I.card := by omega
        obtain ⟨a, haI, b, hbI, c, hcI, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt2
        obtain ⟨x, hxR, hx⟩ := ih (I.erase a) (by rw [Finset.card_erase_of_mem haI]; omega)
        obtain ⟨y, hyR, hy⟩ := ih (I.erase b) (by rw [Finset.card_erase_of_mem hbI]; omega)
        obtain ⟨z, hzR, hz⟩ := ih (I.erase c) (by rw [Finset.card_erase_of_mem hcI]; omega)
        let w : Fin p → A := fun i => t ![x i, y i, z i]
        have hwR : w ∈ R := by
          convert hR.isPolymorphism_termOp (FinAlg.mem_clone_iff.mp ht.1) ![x, y, z]
            (fun r => by fin_cases r; exacts [hxR, hyR, hzR]) using 1
          funext i; dsimp only [w]; congr 1; funext r; fin_cases r <;> rfl
        refine ⟨w, hwR, fun i hi => ht.2 ![x i, y i, z i] fun r₁ r₂ hne => ?_⟩
        by_cases hia : i = a
        · subst hia
          have hyi : y i ∈ C := hy i (Finset.mem_erase.mpr ⟨hab, hi⟩)
          have hzi : z i ∈ C := hz i (Finset.mem_erase.mpr ⟨hac, hi⟩)
          fin_cases r₁ <;> fin_cases r₂ <;> simp_all
        · by_cases hib : i = b
          · subst hib
            have hxi : x i ∈ C := hx i (Finset.mem_erase.mpr ⟨hab.symm, hi⟩)
            have hzi : z i ∈ C := hz i (Finset.mem_erase.mpr ⟨hbc, hi⟩)
            fin_cases r₁ <;> fin_cases r₂ <;> simp_all
          · have hxi : x i ∈ C := hx i (Finset.mem_erase.mpr ⟨hia, hi⟩)
            have hyi : y i ∈ C := hy i (Finset.mem_erase.mpr ⟨hib, hi⟩)
            fin_cases r₁ <;> fin_cases r₂ <;> simp_all
  obtain ⟨x, hxR, hx⟩ := hind p Finset.univ (by rw [Finset.card_univ, Fintype.card_fin])
  exact ⟨x, hxR, fun i => hx i (Finset.mem_univ i)⟩

/-- A `p`-ary relation `R` is cyclic if it is closed under the cyclic coordinate shift. -/
private def IsCyclicRel {A : Type v} {p : ℕ} (R : Set (Fin p → A)) : Prop :=
  ∀ x ∈ R, (fun i => x (cycShift i)) ∈ R

private theorem isCyclicRel_shift_add {A : Type v} {p : ℕ} (hp : 0 < p) {R : Set (Fin p → A)}
    (hcyc : IsCyclicRel R) (k : ℕ) {x : Fin p → A} (hx : x ∈ R) :
    (fun i : Fin p => x ⟨(i.1 + k) % p, Nat.mod_lt _ hp⟩) ∈ R := by
  induction k with
  | zero =>
    convert hx using 1
    funext i; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    have h1 := hcyc _ ih
    convert h1 using 1
    funext i; congr 1; apply Fin.ext
    dsimp only
    rw [cycShift_val, Nat.mod_add_mod]
    congr 1; omega

/-- Key cyclic 3-absorption step: if `R ≤_sd 𝒜^p` is cyclic with every binary projection `E_k`
(`k ≠ 0`) linked, and `𝒜` has a nontrivial 3-absorbing subuniverse `B₀ ◁_3 𝒜`, then some
nonempty proper 3-absorbing subuniverse `C < A` satisfies `R ∩ C^p ≠ ∅`. -/
private theorem exists_mem_pow_of_cyclic_absorbs3_linked {σ : AlgSignature.{u}} {A : Type v}
    {𝒜 : FinAlg σ A} {p : ℕ} (hp : 0 < p) {R : Set (Fin p → A)}
    (hRsub : 𝒜.IsSubpower R) (hRsd : IsSubdirect R) (hRcyc : IsCyclicRel R)
    (hlink : ∀ k : Fin p, k.1 ≠ 0 →
      IsLinked {q : A × A | ∃ x ∈ R, x ⟨0, hp⟩ = q.1 ∧ x k = q.2})
    {B₀ : Set A} (hB₀nt : IsNontrivial B₀) (hB₀3 : 𝒜.Absorbs 3 B₀) :
    ∃ C : Set A, C.Nonempty ∧ IsProper C ∧ 𝒜.IsSubuniverse C ∧ ∃ x ∈ R, ∀ i : Fin p, x i ∈ C := by
  classical
  obtain ⟨hB₀sub, t, ht_mem, ht_abs⟩ := hB₀3
  have ht₀ : 𝒜.AbsorbsBy B₀ t := ⟨ht_mem, ht_abs⟩
  let E : Fin p → Set (A × A) := fun k => {q | ∃ x ∈ R, x ⟨0, hp⟩ = q.1 ∧ x k = q.2}
  have hE_sub : ∀ k : Fin p, (𝒜.prod 𝒜).IsSubuniverse (E k) := by
    intro k s ps hps
    choose xs hxsR hxs0 hxsk using hps
    refine ⟨fun i => 𝒜.interp s (fun r => xs r i), hRsub s xs hxsR, ?_, ?_⟩
    · change 𝒜.interp s (fun r => xs r ⟨0, hp⟩) = 𝒜.interp s (fun r => (ps r).1)
      congr 1; funext r; exact hxs0 r
    · change 𝒜.interp s (fun r => xs r k) = 𝒜.interp s (fun r => (ps r).2)
      congr 1; funext r; exact hxsk r
  have hE_sd : ∀ k : Fin p, IsSubdirect₂ (E k) := by
    intro k
    constructor
    · intro a
      obtain ⟨x, hxR, hx0⟩ := hRsd ⟨0, hp⟩ a
      exact ⟨x k, x, hxR, hx0, rfl⟩
    · intro b
      obtain ⟨x, hxR, hxk⟩ := hRsd k b
      exact ⟨x ⟨0, hp⟩, x, hxR, rfl, hxk⟩
  let Good : Set A → Finset (Fin p) := fun B =>
    Finset.univ.filter fun k => k.1 ≠ 0 ∧ ∃ a ∈ B, ∃ b ∈ B, (a, b) ∈ E k
  have hGood_mono : ∀ {B B' : Set A}, B ⊆ B' → Good B ⊆ Good B' := by
    intro B B' hsub k hk
    obtain ⟨hk0, a, haB, b, hbB, hab⟩ := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, a, hsub haB, b, hsub hbB, hab⟩
  have hGood_img : ∀ (B : Set A) (j : Fin p), Good B ⊆ Good (setImage B (E j)) := by
    intro B j k hk
    obtain ⟨hk0, a, haB, b, hbB, x, hxR, hx0, hxk⟩ := (Finset.mem_filter.mp hk).2
    let a' : A := x j
    let b' : A := x ⟨(k.1 + j.1) % p, Nat.mod_lt _ hp⟩
    have ha' : a' ∈ setImage B (E j) := ⟨a, haB, x, hxR, hx0, rfl⟩
    have hb' : b' ∈ setImage B (E j) := by
      let y : Fin p → A := fun i => x ⟨(i.1 + k.1) % p, Nat.mod_lt _ hp⟩
      have hyR : y ∈ R := isCyclicRel_shift_add hp hRcyc k.1 hxR
      refine ⟨b, hbB, y, hyR, ?_, ?_⟩
      · dsimp only [y]
        have h0 : (⟨(0 + k.1) % p, Nat.mod_lt _ hp⟩ : Fin p) = k :=
          Fin.ext (by simp [Nat.mod_eq_of_lt k.2])
        rw [h0, hxk]
      · dsimp only [y, b']; congr 1; apply Fin.ext; rw [Nat.add_comm]
    have hab' : (a', b') ∈ E k := by
      let z : Fin p → A := fun i => x ⟨(i.1 + j.1) % p, Nat.mod_lt _ hp⟩
      have hzR : z ∈ R := isCyclicRel_shift_add hp hRcyc j.1 hxR
      refine ⟨z, hzR, ?_, ?_⟩
      · dsimp only [z, a']
        congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt j.2]
      · rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, a', ha', b', hb', hab'⟩
  -- Growing lemma: if `j ≠ 0` and `j ∉ Good B`, we can find nonempty proper `t`-absorbing `C` with
  -- `Good B ⊆ Good C` and `j ∈ Good C`.
  have hgrow : ∀ (B : Set A), B.Nonempty → IsProper B → 𝒜.IsSubuniverse B → 𝒜.AbsorbsBy B t →
      ∀ (j : Fin p), j.1 ≠ 0 → j ∉ Good B →
        ∃ C : Set A, C.Nonempty ∧ IsProper C ∧ 𝒜.IsSubuniverse C ∧ 𝒜.AbsorbsBy C t ∧
          Good B ⊆ Good C ∧ j ∈ Good C := by
    intro B hBne hBprop hBsub hBabs j hj0 _
    let S : Set (A × A) := relSub (E j) (E j)
    have hSsub : (𝒜.prod 𝒜).IsSubuniverse S := isSubuniverse_relSub (hE_sub j) (hE_sub j)
    have hSsd : IsSubdirect₂ S :=
      ⟨fun a => by obtain ⟨y, hay⟩ := (hE_sd j).1 a; exact ⟨a, y, hay, hay⟩,
       fun a => by obtain ⟨y, hay⟩ := (hE_sd j).1 a; exact ⟨a, y, hay, hay⟩⟩
    let seqB : ℕ → Set A := fun r => Nat.rec B (fun _ X => setImage X S) r
    have hseq_sub : ∀ r, 𝒜.IsSubuniverse (seqB r) := by
      intro r; induction r with
      | zero => exact hBsub
      | succ r ih => exact isSubuniverse_setImage ih hSsub
    have hseq_abs : ∀ r, 𝒜.AbsorbsBy (seqB r) t := by
      intro r; induction r with
      | zero => exact hBabs
      | succ r ih => exact absorbsBy_setImage hSsub hSsd ih
    have hseq_mono : ∀ r, B ⊆ seqB r := by
      intro r; induction r with
      | zero => exact Set.Subset.rfl
      | succ r ih =>
        intro a ha
        obtain ⟨y, hay⟩ := (hE_sd j).1 a
        exact ⟨a, ih ha, y, hay, hay⟩
    have hseq_iter : ∀ r, seqB (r + 1) = setImage B (relIterComp S r) := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        change setImage (seqB (r + 1)) S = setImage B (relIterComp S (r + 1))
        rw [ih]; ext z
        rw [relIterComp_succ_eq]
        simp only [mem_setImage_iff, mem_relComp_iff]
        constructor
        · rintro ⟨y, ⟨x, hx, hxy⟩, hyz⟩; exact ⟨x, hx, y, hxy, hyz⟩
        · rintro ⟨x, hx, y, hxy, hyz⟩; exact ⟨y, ⟨x, hx, hxy⟩, hyz⟩
    obtain ⟨N, hN⟩ := hlink j hj0
    have hfst : Prod.fst '' (E j) = Set.univ := by
      ext a
      simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_univ,
        iff_true]
      exact (hE_sd j).1 a
    have hSN : relIterComp S N = Set.univ := by
      change relIterComp (relSub (E j) (E j)) N = Set.univ
      rw [hN, hfst, Set.univ_prod_univ]
    have hseq_univ : seqB (N + 1) = Set.univ := by
      rw [hseq_iter N, hSN]
      ext a; simp only [mem_setImage_iff, Set.mem_univ, iff_true]
      obtain ⟨b₀, hb₀⟩ := hBne; exact ⟨b₀, hb₀, trivial⟩
    have hex_u : ∃ r, seqB r = Set.univ := ⟨N + 1, hseq_univ⟩
    let r₁ := @Nat.find (fun r => seqB r = Set.univ) (Classical.decPred _) hex_u
    have hr₁_spec : seqB r₁ = Set.univ :=
      @Nat.find_spec (fun r => seqB r = Set.univ) (Classical.decPred _) hex_u
    have hr₁_pos : 0 < r₁ := by
      by_contra h0; have hr0 : r₁ = 0 := by omega
      rw [hr0] at hr₁_spec; exact hBprop hr₁_spec
    let X : Set A := seqB (r₁ - 1)
    have hXne : X.Nonempty := hBne.mono (hseq_mono (r₁ - 1))
    have hXprop : IsProper X :=
      @Nat.find_min (fun r => seqB r = Set.univ) (Classical.decPred _) hex_u (r₁ - 1) (by omega)
    have hXsub : 𝒜.IsSubuniverse X := hseq_sub (r₁ - 1)
    have hXabs : 𝒜.AbsorbsBy X t := hseq_abs (r₁ - 1)
    have hXS : setImage X S = Set.univ := by
      have hk : r₁ - 1 + 1 = r₁ := by omega
      change seqB (r₁ - 1 + 1) = Set.univ; rwa [hk]
    let D : Set A := setImage X (E j)
    by_cases hD : D = Set.univ
    · refine ⟨X, hXne, hXprop, hXsub, hXabs, hGood_mono (hseq_mono (r₁ - 1)), ?_⟩
      obtain ⟨c, hcX⟩ := hXne
      have hcD : c ∈ D := hD ▸ Set.mem_univ c
      obtain ⟨a, haX, hac⟩ := hcD
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hj0, a, haX, c, hcX, hac⟩
    · have hDne : D.Nonempty := by
        obtain ⟨x, hxX⟩ := hXne; obtain ⟨y, hxy⟩ := (hE_sd j).1 x; exact ⟨y, x, hxX, hxy⟩
      refine ⟨D, hDne, hD, isSubuniverse_setImage hXsub (hE_sub j),
        absorbsBy_setImage (hE_sub j) (hE_sd j) hXabs,
        (hGood_mono (hseq_mono (r₁ - 1))).trans (hGood_img X j), ?_⟩
      obtain ⟨c, hcD⟩ := hDne
      have hcU : c ∈ setImage X S := hXS ▸ Set.mem_univ c
      obtain ⟨x, hxX, d, hxd, hcd⟩ := hcU
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hj0, c, hcD, d, ⟨x, hxX, hxd⟩, hcd⟩
  -- Induct on `p - (Good B).card` to obtain `C` with `∀ k ≠ 0, k ∈ Good C`!
  have hall_good : ∀ (m : ℕ) (B : Set A), B.Nonempty → IsProper B → 𝒜.IsSubuniverse B →
      𝒜.AbsorbsBy B t → p - (Good B).card ≤ m →
      ∃ C : Set A, C.Nonempty ∧ IsProper C ∧ 𝒜.IsSubuniverse C ∧ 𝒜.AbsorbsBy C t ∧
        ∀ k : Fin p, k.1 ≠ 0 → k ∈ Good C := by
    intro m
    induction m with
    | zero =>
      intro B hBne hBprop hBsub hBabs hm
      refine ⟨B, hBne, hBprop, hBsub, hBabs, fun k hk0 => ?_⟩
      have hcard_le : (Good B).card ≤ p - 1 := by
        have hnot0 : ⟨0, hp⟩ ∉ Good B := by simp [Good]
        have hsub : Good B ⊆ Finset.univ.erase ⟨0, hp⟩ :=
          fun j hj => Finset.mem_erase.mpr ⟨fun heq => hnot0 (heq ▸ hj), Finset.mem_univ j⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
        exact hle
      omega
    | succ m ih =>
      intro B hBne hBprop hBsub hBabs hm
      by_cases hall : ∀ k : Fin p, k.1 ≠ 0 → k ∈ Good B
      · exact ⟨B, hBne, hBprop, hBsub, hBabs, hall⟩
      · push Not at hall
        obtain ⟨j, hj0, hj_not⟩ := hall
        obtain ⟨C, hCne, hCprop, hCsub, hCabs, hsubG, hjC⟩ :=
          hgrow B hBne hBprop hBsub hBabs j hj0 hj_not
        have hlt : (Good B).card < (Good C).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsubG, fun heq => hj_not (heq ▸ hjC)⟩)
        exact ih C hCne hCprop hCsub hCabs (by omega)
  obtain ⟨C, hCne, hCprop, hCsub, hCabs, hCgood⟩ :=
    hall_good p B₀ hB₀nt.1 hB₀nt.2 hB₀sub ht₀ (Nat.sub_le p _)
  refine ⟨C, hCne, hCprop, hCsub, exists_mem_pow_of_absorbs3_pairs hp hRsub hCabs fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨c, hcC⟩ := hCne
    obtain ⟨x, hxR, hxi⟩ := hRsd i c
    exact ⟨x, hxR, hxi ▸ hcC, hxi ▸ hcC⟩
  · let k : Fin p := ⟨(j.1 + p - i.1) % p, Nat.mod_lt _ hp⟩
    have hk0 : k.1 ≠ 0 := by
      intro h0
      have hdvd : p ∣ j.1 + p - i.1 := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨q, hq⟩ := hdvd
      have hi2 := i.2; have hj2 := j.2
      by_cases hlt : i.1 < j.1
      · have hval : j.1 + p - i.1 = p + (j.1 - i.1) := by omega
        have h1 : p < p * q := by omega
        have h2 : p * q < 2 * p := by omega
        have hq1 : 1 < q := by nlinarith
        have hq2 : q < 2 := by nlinarith
        omega
      · have hgt : j.1 < i.1 := by
          have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          omega
        have h1 : 0 < p * q := by omega
        have h2 : p * q < p := by omega
        have hq0 : 0 < q := by nlinarith
        have hq1 : q < 1 := by nlinarith
        omega
    have hkG := hCgood k hk0
    obtain ⟨_, a, haC, b, hbC, y, hyR, hy0, hyk⟩ := (Finset.mem_filter.mp hkG).2
    let x : Fin p → A := fun r => y ⟨(r.1 + (p - i.1)) % p, Nat.mod_lt _ hp⟩
    have hxR : x ∈ R := isCyclicRel_shift_add hp hRcyc (p - i.1) hyR
    refine ⟨x, hxR, ?_, ?_⟩
    · dsimp only [x]
      have hidx : (⟨(i.1 + (p - i.1)) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ := by
        apply Fin.ext; dsimp
        have : i.1 + (p - i.1) = p := by have := i.2; omega
        rw [this, Nat.mod_self]
      rw [hidx, hy0]; exact haC
    · dsimp only [x]
      have hidx : (⟨(j.1 + (p - i.1)) % p, Nat.mod_lt _ hp⟩ : Fin p) = k := by
        apply Fin.ext; dsimp [k]
        have : j.1 + (p - i.1) = j.1 + p - i.1 := by have := i.2; omega
        rw [this]
      rw [hidx, hyk]; exact hbC

/-- Every nonempty subdirect cyclic subpower `R ≤_sd 𝒜^p` of a finite idempotent Taylor algebra
`𝒜` for a prime `p > |A|` contains a constant tuple. -/
private theorem exists_const_of_cyclic_subpower {σ : AlgSignature.{u}} {A : Type v}
    [Finite A] [Nonempty A] {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hT : 𝒜.IsTaylor)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card A < p)
    {R : Set (Fin p → A)} (hRsub : 𝒜.IsSubpower R) (hRsd : IsSubdirect R) (hRcyc : IsCyclicRel R) :
    ∃ a : A, (fun _ : Fin p => a) ∈ R := by
  classical
  have hp0 : 0 < p := hp.pos
  have hind : ∀ (n : ℕ) (B : Type v) [Fintype B] [Nonempty B] (ℬ : FinAlg σ B),
      Fintype.card B ≤ n → Fintype.card B < p → ℬ.IsIdempotent → ℬ.IsTaylor →
      ∀ (R : Set (Fin p → B)), ℬ.IsSubpower R → IsSubdirect R → IsCyclicRel R →
        ∃ a : B, (fun _ : Fin p => a) ∈ R := by
    intro n
    induction n with
    | zero =>
      intro B _ _ _ hle
      have hpos : 0 < Fintype.card B := Fintype.card_pos
      omega
    | succ n ih =>
      intro B _ _ ℬ hcardB hB_lt_p hBid hBT R hRsub hRsd hRcyc
      by_cases hsubB : Subsingleton B
      · obtain ⟨b₀⟩ := ‹Nonempty B›
        obtain ⟨x, hxR, _⟩ := hRsd ⟨0, hp0⟩ b₀
        have hxconst : x = fun _ => b₀ := funext fun _ => Subsingleton.elim _ _
        exact ⟨b₀, hxconst ▸ hxR⟩
      · have hntB : Nontrivial B := not_subsingleton_iff_nontrivial.mp hsubB
        by_cases hRuniv : R = Set.univ
        · obtain ⟨b₀⟩ := ‹Nonempty B›
          exact ⟨b₀, hRuniv ▸ Set.mem_univ _⟩
        · -- Step 1: If some proper subuniverse `C < B` meets `R` on `C^p`, reduce to `C' ≤ C`!
          by_cases hsub_hit : ∃ C : Set B, C.Nonempty ∧ IsProper C ∧ ℬ.IsSubuniverse C ∧
              ∃ x ∈ R, ∀ i : Fin p, x i ∈ C
          · obtain ⟨C, _, hCprop, hCsub, x₀, hx₀R, hx₀C⟩ := hsub_hit
            let C' : Set B := {b | ∃ x ∈ R, (∀ i, x i ∈ C) ∧ x ⟨0, hp0⟩ = b}
            have hC'sub_C : C' ⊆ C := by
              rintro b ⟨x, _, hxC, rfl⟩; exact hxC ⟨0, hp0⟩
            have hC'ne : C'.Nonempty := ⟨x₀ ⟨0, hp0⟩, x₀, hx₀R, hx₀C, rfl⟩
            have hC'sub : ℬ.IsSubuniverse C' := by
              intro s bs hbs
              choose xs hxsR hxsC hxs0 using hbs
              refine ⟨fun i => ℬ.interp s (fun r => xs r i), hRsub s xs hxsR,
                fun i => hCsub s (fun r => xs r i) (fun r => hxsC r i), ?_⟩
              change ℬ.interp s (fun r => xs r ⟨0, hp0⟩) = ℬ.interp s bs
              congr 1; funext r; exact hxs0 r
            have hC'card : Fintype.card C' < Fintype.card B := by
              rw [Fintype.card_subtype]
              have hne_u : Finset.univ.filter (· ∈ C') ≠ Finset.univ := by
                intro h
                apply hCprop
                ext b; simp only [Set.mem_univ, iff_true]
                have hb := Finset.ext_iff.mp h b
                have hbC' : b ∈ C' := by
                  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
                    hb.mpr (Finset.mem_univ b)
                exact hC'sub_C hbC'
              exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
            let 𝒞 := ℬ.restrict C' hC'sub
            have : Nonempty C' := hC'ne.to_subtype
            let R' : Set (Fin p → C') := {y | (fun i => (y i).1) ∈ R}
            have hR'sub : 𝒞.IsSubpower R' := fun s ys hys =>
              hRsub s (fun r i => (ys r i).1) hys
            have hR'cyc : IsCyclicRel R' := fun y hy => hRcyc (fun i => (y i).1) hy
            have hR'sd : IsSubdirect R' := by
              intro i ⟨b, x, hxR, hxC, hx0⟩
              let yraw : Fin p → B := fun j => x ⟨(j.1 + (p - i.1)) % p, Nat.mod_lt _ hp0⟩
              have hyrawR : yraw ∈ R := isCyclicRel_shift_add hp0 hRcyc (p - i.1) hxR
              have hyrawC' : ∀ j : Fin p, yraw j ∈ C' := fun j => by
                let z : Fin p → B := fun r => yraw ⟨(r.1 + j.1) % p, Nat.mod_lt _ hp0⟩
                refine ⟨z, isCyclicRel_shift_add hp0 hRcyc j.1 hyrawR,
                  fun r => hxC _, ?_⟩
                dsimp only [z]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt j.2]
              refine ⟨fun j => ⟨yraw j, hyrawC' j⟩, hyrawR, Subtype.ext ?_⟩
              dsimp only [yraw]
              have hidx : (⟨(i.1 + (p - i.1)) % p, Nat.mod_lt _ hp0⟩ : Fin p) = ⟨0, hp0⟩ := by
                apply Fin.ext; dsimp
                have : i.1 + (p - i.1) = p := by have := i.2; omega
                rw [this, Nat.mod_self]
              rw [hidx, hx0]
            obtain ⟨c, hc⟩ := ih C' 𝒞 (by omega) (by omega)
              (fun s x => Subtype.ext (hBid s x.1)) (hBT.restrict hC'sub) R' hR'sub hR'sd hR'cyc
            exact ⟨c.1, hc⟩
          · -- Step 2: If `ℬ` is not simple, pass to a proper quotient `ℬ / θ`!
            by_cases hnot_simp : ∃ θ : ℬ.Congruence,
                θ ≠ FinAlg.Congruence.bot ℬ ∧ θ ≠ FinAlg.Congruence.top ℬ
            · obtain ⟨θ, hθbot, hθtop⟩ := hnot_simp
              have hθ_ne : ∃ a b : B, a ≠ b ∧ θ.rel a b := by
                by_contra hall; push Not at hall
                apply hθbot
                ext a b
                exact ⟨fun h => by_contra fun hne => hall a b hne h, fun h => h ▸ θ.iseqv.refl a⟩
              obtain ⟨a₁, b₁, hab_ne, hab_rel⟩ := hθ_ne
              let Q := Quotient θ.toSetoid
              let 𝒬 := ℬ.quotient θ
              have : Nonempty Q := ⟨Quotient.mk θ.toSetoid a₁⟩
              have hQcard : Fintype.card Q < Fintype.card B := by
                have hsurj : Function.Surjective (Quotient.mk θ.toSetoid) := Quotient.mk_surjective
                have hnotinj : ¬ Function.Injective (Quotient.mk θ.toSetoid) := fun hinj =>
                  hab_ne (hinj (Quotient.sound hab_rel))
                have hle : Fintype.card Q ≤ Fintype.card B := Fintype.card_le_of_surjective _ hsurj
                rcases lt_or_eq_of_le hle with hlt | heq
                · exact hlt
                · exfalso
                  exact hnotinj ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj,
                    heq.symm⟩).1
              let RQ : Set (Fin p → Q) :=
                {q | ∃ x ∈ R, ∀ i : Fin p, Quotient.mk θ.toSetoid (x i) = q i}
              have hRQsub : 𝒬.IsSubpower RQ := by
                intro s qs hqs
                choose xs hxsR hxsQ using hqs
                refine ⟨fun i => ℬ.interp s (fun r => xs r i), hRsub s xs hxsR, fun i => ?_⟩
                change Quotient.mk θ.toSetoid (ℬ.interp s (fun r => xs r i)) =
                  𝒬.interp s (fun r => qs r i)
                rw [← FinAlg.quotient_interp_mk]
                congr 1; funext r; exact hxsQ r i
              have hRQsd : IsSubdirect RQ := by
                intro i q
                obtain ⟨b, rfl⟩ := Quotient.exists_rep q
                obtain ⟨x, hxR, hxi⟩ := hRsd i b
                exact ⟨fun j => Quotient.mk θ.toSetoid (x j), ⟨x, hxR, fun _ => rfl⟩,
                  by dsimp; rw [hxi]⟩
              have hRQcyc : IsCyclicRel RQ := by
                rintro q ⟨x, hxR, hxQ⟩
                exact ⟨fun i => x (cycShift i), hRcyc x hxR, fun i => hxQ (cycShift i)⟩
              obtain ⟨q₀, x, hxR, hxQ⟩ := ih Q 𝒬 (by omega) (by omega)
                (FinAlg.quotient_idempotent hBid θ) (hBT.quotient θ) RQ hRQsub hRQsd hRQcyc
              obtain ⟨b₀, rfl⟩ := Quotient.exists_rep q₀
              have hblk_prop : IsProper (θ.block b₀) := by
                intro hall
                apply hθtop
                ext a b
                have ha : θ.rel b₀ a := show a ∈ θ.block b₀ from hall ▸ Set.mem_univ a
                have hb : θ.rel b₀ b := show b ∈ θ.block b₀ from hall ▸ Set.mem_univ b
                exact ⟨fun _ => trivial, fun _ => θ.iseqv.trans (θ.iseqv.symm ha) hb⟩
              exact (hsub_hit ⟨θ.block b₀, ⟨b₀, θ.iseqv.refl b₀⟩, hblk_prop,
                θ.block_isSubuniverse hBid b₀, x, hxR, fun i =>
                  @Quotient.exact _ θ.toSetoid b₀ (x i) (hxQ i).symm⟩).elim
            · -- Step 3: `ℬ` is simple! Rule out any bijection projection `π_{i,j}(R)`.
              push Not at hnot_simp
              have hBsimp : ℬ.IsSimple :=
                ⟨hntB, fun θ => by
                  by_cases h : θ = FinAlg.Congruence.bot ℬ
                  · exact Or.inl h
                  · exact Or.inr (hnot_simp θ h)⟩
              have hbij_const : ∀ (i j : Fin p), i ≠ j → ∀ (e : B ≃ B),
                  (∀ a b : B, (∃ x ∈ R, x i = a ∧ x j = b) ↔ e a = b) →
                  ∃ a : B, (fun _ : Fin p => a) ∈ R := by
                intro i j hij e he
                let k : Fin p := ⟨(j.1 + p - i.1) % p, Nat.mod_lt _ hp0⟩
                have hk0 : k.1 ≠ 0 := by
                  intro h0
                  have hdvd : p ∣ j.1 + p - i.1 := Nat.dvd_of_mod_eq_zero h0
                  obtain ⟨q, hq⟩ := hdvd
                  have hi2 := i.2; have hj2 := j.2
                  have hsub : j.1 + p = p * q + i.1 := by omega
                  by_cases hlt : i.1 < j.1
                  · have hq1 : 1 < q := by nlinarith
                    have hq2 : q < 2 := by nlinarith
                    omega
                  · have hgt : j.1 < i.1 := by
                      have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
                      omega
                    have hq0 : 0 < q := by nlinarith
                    have hq1 : q < 1 := by nlinarith
                    omega
                have he_k : ∀ x ∈ R, ∀ r : Fin p,
                    x ⟨(r.1 + k.1) % p, Nat.mod_lt _ hp0⟩ = e (x r) := by
                  intro x hxR r
                  let y : Fin p → B := fun u => x ⟨(u.1 + (r.1 + (p - i.1))) % p, Nat.mod_lt _ hp0⟩
                  have hyR : y ∈ R := isCyclicRel_shift_add hp0 hRcyc (r.1 + (p - i.1)) hxR
                  have hyi : y i = x r := by
                    dsimp only [y]; congr 1; apply Fin.ext; dsimp
                    have hsum : i.1 + (r.1 + (p - i.1)) = r.1 + p := by have := i.2; omega
                    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
                  have hyj : y j = x ⟨(r.1 + k.1) % p, Nat.mod_lt _ hp0⟩ := by
                    dsimp only [y, k]; congr 1; apply Fin.ext; dsimp
                    rw [Nat.add_mod_mod]
                    have hsum : j.1 + (r.1 + (p - i.1)) = r.1 + (j.1 + p - i.1) := by
                      have := i.2; omega
                    rw [hsum]
                  exact ((he (x r) (x ⟨(r.1 + k.1) % p, Nat.mod_lt _ hp0⟩)).mp
                    ⟨y, hyR, hyi, hyj⟩).symm
                have he_iter : ∀ x ∈ R, ∀ m : ℕ,
                    x ⟨(m * k.1) % p, Nat.mod_lt _ hp0⟩ = e^[m] (x ⟨0, hp0⟩) := by
                  intro x hxR m
                  induction m with
                  | zero => simp
                  | succ m ihm =>
                    rw [Function.iterate_succ_apply', ← ihm]
                    have hstep := he_k x hxR ⟨(m * k.1) % p, Nat.mod_lt _ hp0⟩
                    rw [← hstep]
                    congr 1; apply Fin.ext; dsimp
                    rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]
                have he_pow_p : ∀ a : B, e^[p] a = a := by
                  intro a
                  obtain ⟨x, hxR, hx0⟩ := hRsd ⟨0, hp0⟩ a
                  have h := he_iter x hxR p
                  have hidx : (⟨p * k.1 % p, Nat.mod_lt _ hp0⟩ : Fin p) = ⟨0, hp0⟩ :=
                    Fin.ext (Nat.mul_mod_right p k.1)
                  rw [hidx, hx0] at h
                  exact h.symm
                have he_id : ∀ a : B, e a = a := by
                  intro a
                  have hex_per : ∃ r : ℕ, 0 < r ∧ e^[r] a = a := ⟨p, hp0, he_pow_p a⟩
                  let d := @Nat.find (fun r => 0 < r ∧ e^[r] a = a) (Classical.decPred _) hex_per
                  have hd_spec : 0 < d ∧ e^[d] a = a :=
                    @Nat.find_spec (fun r => 0 < r ∧ e^[r] a = a) (Classical.decPred _) hex_per
                  have hd_le : d ≤ Fintype.card B := by
                    by_contra hgt
                    have hnotinj : ¬ Function.Injective
                        (fun r : Fin (Fintype.card B + 1) => e^[r.1] a) := by
                      intro hinj
                      have hle := Fintype.card_le_of_injective _ hinj
                      rw [Fintype.card_fin] at hle; omega
                    unfold Function.Injective at hnotinj; push Not at hnotinj
                    obtain ⟨r₁, r₂, hr_eq, hr_ne⟩ := hnotinj
                    have hex2 : ∃ u v : ℕ, u < v ∧ v ≤ Fintype.card B ∧ e^[u] a = e^[v] a := by
                      rcases Nat.lt_or_gt.mp (fun h => hr_ne (Fin.ext h)) with h | h
                      · exact ⟨r₁.1, r₂.1, h, by have := r₂.2; omega, hr_eq⟩
                      · exact ⟨r₂.1, r₁.1, h, by have := r₁.2; omega, hr_eq.symm⟩
                    obtain ⟨u, v, huv, hv, huv_eq⟩ := hex2
                    have hdiff : e^[v - u] a = a := by
                      have h1 : e^[u] (e^[v - u] a) = e^[u] a := by
                        rw [← Function.iterate_add_apply, show u + (v - u) = v by omega, huv_eq]
                      exact e.injective.iterate u h1
                    have hmin := @Nat.find_min (fun r => 0 < r ∧ e^[r] a = a)
                      (Classical.decPred _) hex_per (v - u) (by omega)
                    exact hmin ⟨by omega, hdiff⟩
                  have hd_dvd : d ∣ p := by
                    have hmod : e^[p % d] a = a := by
                      have hmul : ∀ q : ℕ, e^[q * d + p % d] a = e^[p % d] a := by
                        intro q
                        induction q with
                        | zero => simp
                        | succ q ihq =>
                          rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm,
                            Function.iterate_add_apply, hd_spec.2, ihq]
                      have hdiv := Nat.div_add_mod p d
                      rw [Nat.mul_comm] at hdiv
                      rw [← hmul (p / d), hdiv, he_pow_p a]
                    by_contra hndvd
                    have hrem_pos : 0 < p % d := Nat.pos_of_ne_zero (fun h0 =>
                      hndvd (Nat.dvd_of_mod_eq_zero h0))
                    have hrem_lt : p % d < d := Nat.mod_lt p hd_spec.1
                    exact @Nat.find_min (fun r => 0 < r ∧ e^[r] a = a)
                      (Classical.decPred _) hex_per (p % d) hrem_lt ⟨hrem_pos, hmod⟩
                  rcases hp.eq_one_or_self_of_dvd d hd_dvd with hd1 | hdp
                  · have h1 := hd_spec.2; rw [hd1] at h1; exact h1
                  · omega
                -- Since `e = id` and `Nat.Coprime k.1 p`, any `x ∈ R` is constant!
                obtain ⟨b₀⟩ := ‹Nonempty B›
                obtain ⟨x, hxR, _⟩ := hRsd ⟨0, hp0⟩ b₀
                have hcop : Nat.Coprime k.1 p :=
                  ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => by
                    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd
                    have := k.2; omega).symm
                have hinv : ∃ u : ℕ, u * k.1 % p = 1 := by
                  have hbez : (1 : ℤ) = (k.1 : ℤ) * k.1.gcdA p + (p : ℤ) * k.1.gcdB p := by
                    have h := Nat.gcd_eq_gcd_ab k.1 p
                    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
                  let uZ : ℤ := k.1.gcdA p % (p : ℤ)
                  have huZ_nn : 0 ≤ uZ := Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hp0.ne')
                  let u := uZ.toNat
                  have hu_c : (u : ℤ) = uZ := Int.toNat_of_nonneg huZ_nn
                  have hdiv := Int.mul_ediv_add_emod (k.1.gcdA p) (p : ℤ)
                  have hdvd : (p : ℤ) ∣ (1 : ℤ) - ((u * k.1 : ℕ) : ℤ) := by
                    refine ⟨(k.1.gcdA p / p) * (k.1 : ℤ) + k.1.gcdB p, ?_⟩
                    push_cast; rw [hu_c]
                    have huZ_eq : uZ = k.1.gcdA p - (p : ℤ) * (k.1.gcdA p / p) := by linarith
                    rw [huZ_eq]; linarith
                  have hmod : ((u * k.1 : ℕ) : ℤ) % (p : ℤ) = (1 : ℤ) % (p : ℤ) :=
                    Int.modEq_iff_dvd.mpr hdvd
                  have hnat : u * k.1 % p = 1 % p := Int.ofNat_inj.mp (by
                    simpa only [Int.natCast_emod, Nat.cast_one] using hmod)
                  rw [Nat.mod_eq_of_lt hp.one_lt] at hnat
                  exact ⟨u, hnat⟩
                obtain ⟨u, hu⟩ := hinv
                have hxconst : x = fun _ => x ⟨0, hp0⟩ := by
                  funext r
                  have h1 := he_iter x hxR (r.1 * u)
                  have hid_iter : ∀ m, e^[m] (x ⟨0, hp0⟩) = x ⟨0, hp0⟩ := fun m => by
                    induction m with
                    | zero => rfl
                    | succ m ihm => rw [Function.iterate_succ_apply', ihm, he_id]
                  rw [hid_iter] at h1
                  have hidx : (⟨(r.1 * u * k.1) % p, Nat.mod_lt _ hp0⟩ : Fin p) = r := by
                    apply Fin.ext; dsimp
                    rw [Nat.mul_assoc, Nat.mul_mod, hu, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt r.2]
                  rwa [hidx] at h1
                exact ⟨x ⟨0, hp0⟩, hxconst ▸ hxR⟩
              by_cases hred : ¬ IsIrredundant R
              · obtain ⟨i, j, hij, e, he⟩ := of_not_not hred
                exact hbij_const i j hij e (fun a b => (he a b).trans eq_comm)
              · push Not at hred
                have hlink_all : ∀ k : Fin p, k.1 ≠ 0 →
                    IsLinked {q : B × B | ∃ x ∈ R, x ⟨0, hp0⟩ = q.1 ∧ x k = q.2} := by
                  intro k hk0
                  let Ek : Set (B × B) := {q | ∃ x ∈ R, x ⟨0, hp0⟩ = q.1 ∧ x k = q.2}
                  have hEksub : (ℬ.prod ℬ).IsSubuniverse Ek := by
                    intro s ps hps
                    choose xs hxsR hxs0 hxsk using hps
                    refine ⟨fun i => ℬ.interp s (fun r => xs r i), hRsub s xs hxsR, ?_, ?_⟩
                    · change ℬ.interp s (fun r => xs r ⟨0, hp0⟩) = ℬ.interp s (fun r => (ps r).1)
                      congr 1; funext r; exact hxs0 r
                    · change ℬ.interp s (fun r => xs r k) = ℬ.interp s (fun r => (ps r).2)
                      congr 1; funext r; exact hxsk r
                  have hEksd : IsSubdirect₂ Ek := by
                    constructor
                    · intro a
                      obtain ⟨x, hxR, hx0⟩ := hRsd ⟨0, hp0⟩ a
                      exact ⟨x k, x, hxR, hx0, rfl⟩
                    · intro b
                      obtain ⟨x, hxR, hxk⟩ := hRsd k b
                      exact ⟨x ⟨0, hp0⟩, x, hxR, rfl, hxk⟩
                  have hEkirr : IsIrredundant (binToRel2 Ek) := by
                    rintro ⟨r₁, r₂, hrne, e, he⟩
                    have hne0k : (⟨0, hp0⟩ : Fin p) ≠ k := fun h => hk0 (congrArg Fin.val h).symm
                    apply hred
                    fin_cases r₁ <;> fin_cases r₂
                    · exact absurd rfl hrne
                    · refine ⟨⟨0, hp0⟩, k, hne0k, e, fun a b => ?_⟩
                      have h := he a b
                      exact ⟨fun ⟨x, hxR, h0, hk⟩ => h.mp ⟨![a, b], ⟨x, hxR, h0, hk⟩, rfl, rfl⟩,
                        fun h1 => by
                          obtain ⟨u, ⟨x, hxR, h0, hk⟩, hu0, hu1⟩ := h.mpr h1
                          exact ⟨x, hxR, h0.trans hu0, hk.trans hu1⟩⟩
                    · refine ⟨⟨0, hp0⟩, k, hne0k, e.symm, fun a b => ?_⟩
                      have h := he b a
                      have hiff : (∃ x ∈ R, x ⟨0, hp0⟩ = a ∧ x k = b) ↔ a = e b :=
                        ⟨fun ⟨x, hxR, h0, hk⟩ => h.mp ⟨![a, b], ⟨x, hxR, h0, hk⟩, rfl, rfl⟩,
                          fun h1 => by
                            obtain ⟨u, ⟨x, hxR, h0, hk⟩, hu1, hu0⟩ := h.mpr h1
                            exact ⟨x, hxR, h0.trans hu0, hk.trans hu1⟩⟩
                      exact hiff.trans ⟨fun h1 => e.injective (by rw [e.apply_symm_apply, h1]),
                        fun h1 => by rw [h1, e.apply_symm_apply]⟩
                    · exact absurd rfl hrne
                  exact isLinked_of_simple_irredundant hBsimp hEksub hEksd hEkirr
                -- Apply Theorem 4.7 (`thm_subdirect`) to `R`!
                rcases thm_subdirect hp0 hRsd hred hRuniv with
                    ⟨R', hR'pp, hR'sd, hR'irr, hR'prop⟩ | ⟨m, Ts, hTs, hTppR, hRppT⟩
                · have hR'sub : ℬ.IsSubpower R' :=
                    PPDef.isSubpower hBid (fun T hT => by rcases hT with rfl; exact hRsub) hR'pp
                  let R'bin := rel2ToBin R'
                  have hR'binsub : (ℬ.prod ℬ).IsSubuniverse R'bin :=
                    (isSubpower_binToRel2_iff ℬ R'bin).mp (by simpa [R'bin] using hR'sub)
                  have hR'binsd : IsSubdirect₂ R'bin :=
                    ⟨fun a => by
                      obtain ⟨x, hx, hx0⟩ := hR'sd 0 a
                      exact ⟨x 1, by
                        change ![a, x 1] ∈ R'
                        convert hx using 1; ext i; fin_cases i <;> simp [hx0]⟩,
                     fun b => by
                      obtain ⟨x, hx, hx1⟩ := hR'sd 1 b
                      exact ⟨x 0, by
                        change ![x 0, b] ∈ R'
                        convert hx using 1; ext i; fin_cases i <;> simp [hx1]⟩⟩
                  have hR'binprop : IsProper R'bin := fun hall => hR'prop (by
                    ext x; simp only [Set.mem_univ, iff_true]
                    have hx : (x 0, x 1) ∈ R'bin := hall ▸ Set.mem_univ _
                    change ![x 0, x 1] ∈ R' at hx
                    convert hx using 1; ext i; fin_cases i <;> rfl)
                  have hR'binirr : IsIrredundant (binToRel2 R'bin) := by simpa [R'bin] using hR'irr
                  have hR'link : IsLinked R'bin :=
                    isLinked_of_simple_irredundant hBsimp hR'binsub hR'binsd hR'binirr
                  obtain ⟨B₀, hB₀nt, hB₀3⟩ :=
                    cor_newAT hBid hBT hR'binsub hR'binsd hR'binprop hR'link
                  exact (hsub_hit (exists_mem_pow_of_cyclic_absorbs3_linked hp0 hRsub hRsd hRcyc
                    hlink_all hB₀nt hB₀3)).elim
                · have hmpos : 0 < m := by
                    by_contra hm0
                    have hmzero : m = 0 := by omega
                    subst hmzero
                    have hemp : Set.range (fun i : Fin 0 => (⟨3, Ts i⟩ : Σ r, Set (Fin r →
                      B))) = ∅ := by
                      ext ⟨_, _⟩; simp
                    have hpp0 : PPDef (∅ : RelFamily B) p R :=
                      hemp ▸ hRppT ⟨p, R⟩ (Set.mem_singleton _)
                    exact hRuniv (eq_univ_of_ppDef_empty hp0 hpp0 hRsd hred)
                  have hT0sub : ℬ.IsSubpower (Ts ⟨0, hmpos⟩) :=
                    PPDef.isSubpower hBid (fun T hT => by rcases hT with rfl; exact hRsub)
                      (hTppR ⟨3, Ts ⟨0, hmpos⟩⟩ ⟨⟨0, hmpos⟩, rfl⟩)
                  have hBab : ℬ.IsAbelian := prop_impliesAbelian hT0sub (hTs ⟨0, hmpos⟩).2
                  have hBaff : ℬ.IsAffineModule :=
                    isAffineModule_of_simple_abelian_sf hBid hBT hBsimp hBab hT0sub (hTs ⟨0,
                      hmpos⟩).2
                  obtain ⟨t, ht_mem, ht_cyc⟩ := exists_cyclic_of_isAffineModule hBaff hp
                    (by rw [Nat.card_eq_fintype_card]; exact hB_lt_p)
                  obtain ⟨b₀⟩ := ‹Nonempty B›
                  obtain ⟨x, hxR, _⟩ := hRsd ⟨0, hp0⟩ b₀
                  let xs : Fin p → Fin p → B := fun r i =>
                    x ⟨(i.1 + r.1) % p, Nat.mod_lt _ hp0⟩
                  have hxsR : ∀ r : Fin p, xs r ∈ R := fun r =>
                    isCyclicRel_shift_add hp0 hRcyc r.1 hxR
                  let w : Fin p → B := fun i => t (fun r => xs r i)
                  have hwR : w ∈ R :=
                    hRsub.isPolymorphism_termOp (FinAlg.mem_clone_iff.mp ht_mem) xs hxsR
                  have ht_shift : ∀ (u : Fin p → B) (k : ℕ),
                      t (fun r : Fin p => u ⟨(r.1 + k) % p, Nat.mod_lt _ hp0⟩) = t u := by
                    intro u k
                    induction k with
                    | zero =>
                      congr 1; funext r; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r.2]
                    | succ k ihk =>
                      have h1 := ht_cyc (fun r : Fin p => u ⟨(r.1 + k) % p, Nat.mod_lt _ hp0⟩)
                      rw [← ihk, h1]
                      congr 1; funext r; congr 1; apply Fin.ext
                      dsimp only; rw [cycShift_val, Nat.mod_add_mod]; congr 1; omega
                  have hwconst : w = fun _ => w ⟨0, hp0⟩ := by
                    funext i
                    change t (fun r => x ⟨(i.1 + r.1) % p, Nat.mod_lt _ hp0⟩) =
                      t (fun r => x ⟨(0 + r.1) % p, Nat.mod_lt _ hp0⟩)
                    have hl : (fun r : Fin p => x ⟨(i.1 + r.1) % p, Nat.mod_lt _ hp0⟩) =
                        fun r => x ⟨(r.1 + i.1) % p, Nat.mod_lt _ hp0⟩ := by
                      funext r; congr 1; apply Fin.ext; rw [Nat.add_comm]
                    have hr : (fun r : Fin p => x ⟨(0 + r.1) % p, Nat.mod_lt _ hp0⟩) = x := by
                      funext r; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r.2]
                    rw [hl, hr, ht_shift x i.1]
                  exact ⟨w ⟨0, hp0⟩, hwconst ▸ hwR⟩
  have : Fintype A := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at hcard
  exact hind (Fintype.card A) A 𝒜 le_rfl hcard hid hT R hRsub hRsd hRcyc

/-! ### Theorem 3.2: Cyclic Terms Characterization of Taylor Algebras -/

/-- Existence of a `p`-ary cyclic term operation for every prime `p > |A|` in a finite idempotent
Taylor algebra (Barto–Kozik 2012, Theorem 4.1). -/
theorem exists_cyclic_of_isTaylor {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hT : 𝒜.IsTaylor)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card A < p) :
    ∃ t : (Fin p → A) → A, t ∈ 𝒜.clone.ops p ∧ IsCyclic t := by
  classical
  have hp0 : 0 < p := hp.pos
  by_cases hemp : IsEmpty A
  · exact ⟨fun x => x ⟨0, hp0⟩, 𝒜.clone.proj ⟨0, hp0⟩, fun x => isEmptyElim (x ⟨0, hp0⟩)⟩
  · have : Nonempty A := not_isEmpty_iff.mp hemp
    have : Fintype A := Fintype.ofFinite A
    have hind : ∀ (k : ℕ) (S : Finset (Fin p → A)), S.card ≤ k →
        ∃ t : (Fin p → A) → A, t ∈ 𝒜.clone.ops p ∧
          ∀ a ∈ S, ∀ r : ℕ, t (fun j : Fin p => a ⟨(j.1 + r) % p, Nat.mod_lt _ hp0⟩) = t a := by
      intro k
      induction k with
      | zero =>
        intro S hS
        refine ⟨fun x => x ⟨0, hp0⟩, 𝒜.clone.proj ⟨0, hp0⟩, fun a ha => ?_⟩
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)] at ha
        exact (Finset.notMem_empty a ha).elim
      | succ k ih =>
        intro S hS
        by_cases hSne : S = ∅
        · refine ⟨fun x => x ⟨0, hp0⟩, 𝒜.clone.proj ⟨0, hp0⟩, fun a ha => ?_⟩
          rw [hSne] at ha; exact (Finset.notMem_empty a ha).elim
        · obtain ⟨b, hbS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
          obtain ⟨t, ht_mem, ht_S⟩ := ih (S.erase b) (by rw [Finset.card_erase_of_mem hbS]; omega)
          let b' : Fin p → A := fun r => t (fun j => b ⟨(r.1 + j.1) % p, Nat.mod_lt _ hp0⟩)
          let R : Set (Fin p → A) :=
            {y | ∃ g ∈ 𝒜.clone.ops p,
              ∀ r : Fin p, y r = g (fun j => b' ⟨(r.1 + j.1) % p, Nat.mod_lt _ hp0⟩)}
          have hRsub : 𝒜.IsSubpower R := by
            intro sym ys hys
            choose gs hgs hgy using hys
            refine ⟨fun x => 𝒜.interp sym (fun u => gs u x),
              𝒜.clone.comp (σ.arity_pos sym) hp0 (𝒜.interp_mem_clone sym) hgs, fun r => ?_⟩
            change 𝒜.interp sym (fun u => ys u r) = _
            congr 1; funext u; exact hgy u r
          have hRcyc : IsCyclicRel R := by
            rintro y ⟨g, hg, hgy⟩
            refine ⟨fun x => g (fun j => x (cycShift j)),
              𝒜.clone.minor hp0 hp0 hg cycShift, fun r => ?_⟩
            dsimp only
            rw [hgy (cycShift r)]
            congr 1; funext j; congr 1; apply Fin.ext
            dsimp only
            rw [cycShift_val, cycShift_val, Nat.mod_add_mod, Nat.add_mod_mod]
            congr 1; omega
          have hb'R : b' ∈ R :=
            ⟨fun x => x ⟨0, hp0⟩, 𝒜.clone.proj ⟨0, hp0⟩, fun r => by
              dsimp only; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r.2]⟩
          let B : Set A := {a | ∃ y ∈ R, y ⟨0, hp0⟩ = a}
          have hBsub : 𝒜.IsSubuniverse B := by
            intro sym as has
            choose ys hysR hys0 using has
            refine ⟨fun i => 𝒜.interp sym (fun u => ys u i), hRsub sym ys hysR, ?_⟩
            change 𝒜.interp sym (fun u => ys u ⟨0, hp0⟩) = 𝒜.interp sym as
            congr 1; funext u; exact hys0 u
          have hBne : B.Nonempty := ⟨b' ⟨0, hp0⟩, b', hb'R, rfl⟩
          have : Nonempty B := hBne.to_subtype
          have hBcard : Nat.card B < p := by
            have hle : Fintype.card B ≤ Fintype.card A := Fintype.card_subtype_le _
            rw [Nat.card_eq_fintype_card] at hcard ⊢
            omega
          let ℬ := 𝒜.restrict B hBsub
          let RB : Set (Fin p → B) := {y | (fun i => (y i).1) ∈ R}
          have hRBsub : ℬ.IsSubpower RB := fun sym ys hys => hRsub sym (fun u i => (ys u i).1) hys
          have hRBcyc : IsCyclicRel RB := fun y hy => hRcyc (fun i => (y i).1) hy
          have hRBsd : IsSubdirect RB := by
            intro i ⟨a, y, hyR, hy0⟩
            let z : Fin p → A := fun r => y ⟨(r.1 + (p - i.1)) % p, Nat.mod_lt _ hp0⟩
            have hzR : z ∈ R := isCyclicRel_shift_add hp0 hRcyc (p - i.1) hyR
            have hzB : ∀ r : Fin p, z r ∈ B := fun r => by
              refine ⟨fun u => z ⟨(u.1 + r.1) % p, Nat.mod_lt _ hp0⟩,
                isCyclicRel_shift_add hp0 hRcyc r.1 hzR, ?_⟩
              dsimp only; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r.2]
            refine ⟨fun r => ⟨z r, hzB r⟩, hzR, Subtype.ext ?_⟩
            dsimp only [z]
            have hidx : (⟨(i.1 + (p - i.1)) % p, Nat.mod_lt _ hp0⟩ : Fin p) = ⟨0, hp0⟩ := by
              apply Fin.ext; dsimp
              have : i.1 + (p - i.1) = p := by have := i.2; omega
              rw [this, Nat.mod_self]
            rw [hidx, hy0]
          obtain ⟨c, g, hg_mem, hgc⟩ := exists_const_of_cyclic_subpower
            (fun sym x => Subtype.ext (hid sym x.1)) (hT.restrict hBsub) hp hBcard
            hRBsub hRBsd hRBcyc
          refine ⟨cyclicComp g t, cyclicComp_mem_clone hg_mem ht_mem, fun a ha r => ?_⟩
          by_cases hab : a = b
          · rw [hab]
            have hshift_eval : ∀ k : ℕ,
                cyclicComp g t (fun j => b ⟨(j.1 + k) % p, Nat.mod_lt _ hp0⟩) = c.1 := by
              intro k
              let r₀ : Fin p := ⟨k % p, Nat.mod_lt _ hp0⟩
              have h1 := (hgc r₀).symm
              convert h1 using 1
              rw [cyclicComp_eq]; dsimp only [b', r₀]
              congr 1; funext i; congr 1; funext j; congr 1; apply Fin.ext; dsimp
              rw [Nat.mod_add_mod, Nat.mod_add_mod,
                show k % p + i.1 + j.1 = i.1 + j.1 + k % p by omega, Nat.add_mod_mod]
            rw [hshift_eval r]
            have h0 := hshift_eval 0
            have hb0 : (fun j : Fin p => b ⟨(j.1 + 0) % p, Nat.mod_lt _ hp0⟩) = b := by
              funext j; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt j.2]
            rw [hb0] at h0
            exact h0.symm
          · have ha' : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
            have hta_shift : ∀ k : ℕ,
                t (fun j => a ⟨(j.1 + k) % p, Nat.mod_lt _ hp0⟩) = t a := ht_S a ha'
            have heval_k : ∀ k : ℕ,
                cyclicComp g t (fun j => a ⟨(j.1 + k) % p, Nat.mod_lt _ hp0⟩) = t a := by
              intro k
              rw [cyclicComp_eq]
              have hinner : ∀ i : Fin p,
                  t (fun j => a ⟨((i.1 + j.1) % p + k) % p, Nat.mod_lt _ hp0⟩) = t a := by
                intro i
                have heq : (fun j : Fin p => a ⟨((i.1 + j.1) % p + k) % p, Nat.mod_lt _ hp0⟩) =
                    fun j => a ⟨(j.1 + (i.1 + k)) % p, Nat.mod_lt _ hp0⟩ := by
                  funext j; congr 1; apply Fin.ext; dsimp
                  rw [Nat.mod_add_mod]; congr 1; omega
                rw [heq]; exact hta_shift (i.1 + k)
              simp_rw [hinner]
              exact (FinAlg.mem_clone_iff.mp hg_mem).idempotent hid (t a)
            rw [heval_k r]
            have h0 := heval_k 0
            have ha0 : (fun j : Fin p => a ⟨(j.1 + 0) % p, Nat.mod_lt _ hp0⟩) = a := by
              funext j; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt j.2]
            rw [ha0] at h0
            exact h0.symm
    obtain ⟨t, ht_mem, ht_all⟩ := hind (Fintype.card (Fin p → A)) Finset.univ le_rfl
    refine ⟨t, ht_mem, fun x => (ht_all x (Finset.mem_univ x) 1).symm⟩

/-- Theorem 3.2 (`thm:cyclic`, Barto–Kozik 2012): for every finite idempotent algebra `𝒜`,
being Taylor, admitting an `n`-ary cyclic term (`n > 1`), and admitting a `p`-ary cyclic term
for every prime `p > |A|` are equivalent. -/
theorem thm_cyclic {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) :
    (𝒜.IsTaylor ↔ ∃ n : ℕ, 1 < n ∧ ∃ t : (Fin n → A) → A, t ∈ 𝒜.clone.ops n ∧ IsCyclic t) ∧
    (𝒜.IsTaylor ↔ ∀ p : ℕ, p.Prime → Nat.card A < p →
      ∃ t : (Fin p → A) → A, t ∈ 𝒜.clone.ops p ∧ IsCyclic t) := by
  have h1to3 : 𝒜.IsTaylor → ∀ p : ℕ, p.Prime → Nat.card A < p →
      ∃ t : (Fin p → A) → A, t ∈ 𝒜.clone.ops p ∧ IsCyclic t :=
    fun hT _ hp hcard => exists_cyclic_of_isTaylor hid hT hp hcard
  have h3to2 : (∀ p : ℕ, p.Prime → Nat.card A < p →
      ∃ t : (Fin p → A) → A, t ∈ 𝒜.clone.ops p ∧ IsCyclic t) →
      ∃ n : ℕ, 1 < n ∧ ∃ t : (Fin n → A) → A, t ∈ 𝒜.clone.ops n ∧ IsCyclic t := by
    intro hall
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (Nat.card A + 1)
    exact ⟨p, hp.one_lt, hall p hp (by omega)⟩
  have h2to1 : (∃ n : ℕ, 1 < n ∧ ∃ t : (Fin n → A) → A, t ∈ 𝒜.clone.ops n ∧ IsCyclic t) →
      𝒜.IsTaylor := by
    rintro ⟨n, hn1, t, ht_mem, ht_cyc⟩
    intro m S hS θ ⟨⟨eqB⟩, hproj⟩
    let 𝒮 := (𝒜.pow (Fin m)).restrict S hS
    let 𝒬 := 𝒮.quotient θ
    have ht_pow : (𝒜.pow (Fin m)).TermOp n (fun xs i => t (fun r => xs r i)) :=
      FinAlg.termOp_pow_of_termOp (Fin m) (FinAlg.mem_clone_iff.mp ht_mem)
    let tS : (Fin n → S) → S := fun x =>
      ⟨fun i => t (fun r => (x r).1 i), hS.termOp ht_pow (fun r => (x r).2)⟩
    have htS : 𝒮.TermOp n tS := FinAlg.termOp_restrict_exists hS ht_pow
    have htS_eq : ∀ x : Fin n → S, (tS x).1 = fun i => t (fun r => (x r).1 i) := fun _ => rfl
    obtain ⟨tQ, htQ, htQ_eq⟩ := (𝒮.quotientHom θ).map_termOp htS
    have hproj_clone := (FinAlg.isProjectionAlg_iff_clone_eq 𝒬).mp hproj
    have htQ_proj : tQ ∈ (Clone.projClone (Quotient θ.toSetoid)).ops n := by
      rw [← hproj_clone]; exact FinAlg.mem_clone_iff.mpr htQ
    obtain ⟨i, hi⟩ := Set.mem_ofPred.mp htQ_proj
    have htQ_cyc : IsCyclic tQ := by
      intro qs
      choose xs hxs using fun r : Fin n => Quotient.exists_rep (qs r)
      have h1 : tQ qs = Quotient.mk θ.toSetoid (tS xs) := by
        have hqs : qs = fun r => (𝒮.quotientHom θ).toFun (xs r) := funext fun r => (hxs r).symm
        rw [hqs]
        exact (htQ_eq xs).symm
      have h2 : tQ (fun r => qs (cycShift r)) =
          Quotient.mk θ.toSetoid (tS (fun r => xs (cycShift r))) := by
        have hqs : (fun r => qs (cycShift r)) =
            fun r => (𝒮.quotientHom θ).toFun (xs (cycShift r)) :=
          funext fun r => (hxs (cycShift r)).symm
        rw [hqs]
        exact (htQ_eq (fun r => xs (cycShift r))).symm
      rw [h1, h2]
      congr 1; apply Subtype.ext; funext j
      rw [htS_eq, htS_eq]
      exact ht_cyc (fun r => (xs r).1 j)
    let q0 : Quotient θ.toSetoid := eqB.symm false
    let q1 : Quotient θ.toSetoid := eqB.symm true
    have hq_ne : q0 ≠ q1 := fun h => Bool.false_ne_true (by
      have := congrArg eqB h; simp [q0, q1] at this)
    let u : Fin n → Quotient θ.toSetoid := fun r => if r = i then q0 else q1
    have hcyc_u := htQ_cyc u
    rw [hi u, hi (fun r => u (cycShift r))] at hcyc_u
    have hne_shift : cycShift i ≠ i := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [cycShift_val] at hval
      have hi2 := i.2
      by_cases hlast : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · have h1 : i.1 + 1 = n := by omega
        rw [h1, Nat.mod_self] at hval; omega
    simp only [u, ↓reduceIte, hne_shift] at hcyc_u
    exact hq_ne hcyc_u
  exact ⟨⟨fun h => h3to2 (h1to3 h), h2to1⟩, ⟨h1to3, fun h => h2to1 (h3to2 h)⟩⟩

/-! ### Theorem 3.4: Fundamental Theorem of Abelian Taylor Algebras (FTA) -/

/-- Theorem 3.4 (`thm:FTA`, Hobby–McKenzie 1988 / Barto–Kozik 2012): every finite nonempty
idempotent abelian Taylor algebra is an affine module. -/
theorem thm_FTA {σ : AlgSignature.{u}} {A : Type v} [Finite A] [Nonempty A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hab : 𝒜.IsAbelian) (hT : 𝒜.IsTaylor) :
    𝒜.IsAffineModule := by
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max (Nat.card A + 1) 3)
  have hcard : Nat.card A < p := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hpge)
  have hp3 : 3 ≤ p := (le_max_right _ _).trans hpge
  obtain ⟨t, ht_mem, ht_cyc⟩ := exists_cyclic_of_isTaylor hid hT hp hcard
  obtain ⟨m, hm_mem, hm_mal⟩ := exists_malcev_of_isAbelian_cyclic hid hab hp3 ht_mem ht_cyc
  exact isAffineModule_of_isAbelian_malcev hid hab hm_mem hm_mal

end

end Papers.arxiv_2104_11808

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
import Papers.arxiv_2104_11808.Section4Edges
import Papers.arxiv_2104_11808.CyclicTerms
import Papers.arxiv_2104_11808.Section5General
import Papers.arxiv_2104_11808.Section5MajClone
import Papers.arxiv_2104_11808.Section5Center
import Papers.arxiv_2104_11808.Section5EdgeQuotients
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unique Edge Types and Thin Semilattice Edges in Minimal Taylor Algebras

This module proves:
- `pro_unique_type` (Proposition 5.13): unique maximal congruence (`= μ_ℰ`) and unique edge type
  for every minimal edge;
- `prop_inside_abs` (Proposition C.9): thin semilattice edges into 2-absorbing subuniverses and
  thin semilattice or majority edges into 3-absorbing subuniverses;
- `prop_thin_semilattice` (Proposition 5.14): every minimal semilattice edge `(a, b)` satisfies
  `Sg_𝒜(a, b) = {a, b}` with witnessing congruence `⊥`.
-/

namespace Papers.arxiv_2104_11808

universe u v

public section

/-! ### Proposition 5.13 (`pro:unique-type`) -/

/-- Proposition 5.13 (`pro:unique-type`): if `(a, b)` is a minimal edge of a finite idempotent
minimal Taylor algebra `𝒜`, witnessed by `θ` on `ℰ = Sg_𝒜(a, b)`, then:
1. Every proper congruence `α` of `ℰ` satisfies `α ≤ θ` (so `θ` is the unique maximal congruence);
2. `θ` coincides with `μ_ℰ` (`ℰ.connBySubuniv`);
3. `(a, b)` has a unique edge type (cannot simultaneously be two of semilattice, majority,
   abelian, nor a semilattice edge in both directions). -/
theorem pro_unique_type {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {a b : A} {θ : (𝒜.sgPairAlg a b).Congruence}
    (hθ : 𝒜.IsEdgeWitness a b θ) (hmin : 𝒜.IsMinimalWitness a b θ) :
    (∀ α : (𝒜.sgPairAlg a b).Congruence, α.IsProper → α ≤ θ) ∧
    (∀ x y : 𝒜.sgPair a b, (𝒜.sgPairAlg a b).connBySubuniv x y ↔ θ.rel x y) ∧
    (¬ (𝒜.IsSemilatticeEdge a b ∧ 𝒜.IsMajorityEdge a b) ∧
     ¬ (𝒜.IsSemilatticeEdge a b ∧ 𝒜.IsAbelianEdge a b) ∧
     ¬ (𝒜.IsMajorityEdge a b ∧ 𝒜.IsAbelianEdge a b) ∧
     ¬ (𝒜.IsSemilatticeEdge a b ∧ 𝒜.IsSemilatticeEdge b a)) := by
  classical
  let ℰ := 𝒜.sgPairAlg a b
  have hℰid : ℰ.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
  have hℰMT : ℰ.IsMinimalTaylor :=
    prop_MinimalVariety_restrict hid hMT (𝒜.sg_isSubuniverse {a, b})
  let 𝒬 := ℰ.quotient θ
  have h𝒬simp : 𝒬.IsSimple := FinAlg.quotient_isSimple_of_isMaximal hmin.1
  -- Key property: every subuniverse `U ≤ 𝒬` with at least 2 elements equals `Set.univ`!
  have h𝒬_no_sub2 : ∀ U : Set (Quotient θ.toSetoid), 𝒬.IsSubuniverse U →
      (∃ u v : Quotient θ.toSetoid, u ∈ U ∧ v ∈ U ∧ u ≠ v) → U = Set.univ := by
    intro U hUsub ⟨u, v, hu, hv, huv⟩
    rcases hθ with hsem | hmaj | hab
    · obtain ⟨⟨e, _, _, _⟩, _, _⟩ := thm_minimaledgesquotients_semilattice hid hMT hsem
      ext q; simp only [Set.mem_univ, iff_true]
      have hne : e u ≠ e v := fun h => huv (e.injective h)
      cases hq : e q <;> cases h1 : e u <;> cases h2 : e v
      · exact (hne (h1.trans h2.symm)).elim
      · exact (e.injective (hq.trans h1.symm)) ▸ hu
      · exact (e.injective (hq.trans h2.symm)) ▸ hv
      · exact (hne (h1.trans h2.symm)).elim
      · exact (hne (h1.trans h2.symm)).elim
      · exact (e.injective (hq.trans h2.symm)) ▸ hv
      · exact (e.injective (hq.trans h1.symm)) ▸ hu
      · exact (hne (h1.trans h2.symm)).elim
    · obtain ⟨⟨e, _, _, _⟩, _, _⟩ := thm_minimaledgesquotients_majority hid hMT hmaj
      ext q; simp only [Set.mem_univ, iff_true]
      have hne : e u ≠ e v := fun h => huv (e.injective h)
      cases hq : e q <;> cases h1 : e u <;> cases h2 : e v
      · exact (hne (h1.trans h2.symm)).elim
      · exact (e.injective (hq.trans h1.symm)) ▸ hu
      · exact (e.injective (hq.trans h2.symm)) ▸ hv
      · exact (hne (h1.trans h2.symm)).elim
      · exact (hne (h1.trans h2.symm)).elim
      · exact (e.injective (hq.trans h2.symm)) ▸ hv
      · exact (e.injective (hq.trans h1.symm)) ▸ hu
      · exact (hne (h1.trans h2.symm)).elim
    · obtain ⟨grp, h𝒬eq, m, hm1, e, hec⟩ := thm_minimaledgesquotients_abelian hid hMT hab
      -- Simplicity of `𝒬` forces `m` to be prime!
      have hm_prime : m.Prime := by
        rw [Nat.prime_def_lt]
        refine ⟨hm1, fun d hlt hdvd => ?_⟩
        -- Define congruence `η` on `𝒬`: `x ~ y ↔ (d : ℤ) ∣ ((e x).val - (e y).val)` (i.e. `d ∣` in
        -- `ZMod m`)!
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.lt_trans Nat.zero_lt_one hm1)
        let H : Set (ZMod m) := {z | ∃ k : ℕ, z = ((d * k : ℕ) : ZMod m)}
        have hH0 : (0 : ZMod m) ∈ H := ⟨0, by simp⟩
        have hHadd : ∀ {x y : ZMod m}, x ∈ H → y ∈ H → x + y ∈ H := by
          rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
          exact ⟨k₁ + k₂, by rw [Nat.mul_add]; push_cast; rfl⟩
        have hHneg : ∀ {x : ZMod m}, x ∈ H → -x ∈ H := by
          rintro _ ⟨k, rfl⟩
          obtain ⟨q, hq⟩ := hdvd
          have : NeZero m := ⟨by omega⟩
          refine ⟨(m - k % m) % m, ?_⟩
          have h1 : ((d * ((m - k % m) % m) : ℕ) : ZMod m) + ((d * k : ℕ) : ZMod m) = 0 := by
            have hmod : (d * ((m - k % m) % m) + d * k) % m = 0 := by
              rw [← Nat.mul_add]
              have hdiv : m ∣ d * ((m - k % m) % m + k) := by
                have hklt : k % m < m := Nat.mod_lt k (by omega)
                have h2 : (m - k % m) % m + k % m ≡ 0 [MOD m] := by
                  by_cases hk0 : k % m = 0
                  · simp [hk0, Nat.ModEq]
                  · rw [Nat.mod_eq_of_lt (by omega : m - k % m < m),
                      show m - k % m + k % m = m by omega]; simp [Nat.ModEq]
                have h3 : m ∣ (m - k % m) % m + k :=
                  Nat.dvd_of_mod_eq_zero (by rw [← Nat.add_mod_mod]; exact h2)
                exact dvd_mul_of_dvd_right h3 d
              exact Nat.mod_eq_zero_of_dvd hdiv
            have : ((d * ((m - k % m) % m) + d * k : ℕ) : ZMod m) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hmod
            simpa [Nat.cast_add] using this
          exact (eq_neg_of_add_eq_zero_left h1).symm
        let η : 𝒬.Congruence :=
          { rel := fun x y => e x - e y ∈ H
            iseqv :=
              ⟨fun x => by simpa [sub_self] using hH0,
               fun {x y} h => by have : e y - e x = -(e x - e y) := by abel
                                 rw [this]; exact hHneg h,
               fun {x y z} h1 h2 => by have : e x - e z = (e x - e y) + (e y - e z) := by abel
                                       rw [this]; exact hHadd h1 h2⟩
            compat := fun s xs ys hxy => by
              have hmem : (fun z : Fin (σ.arity s) → ZMod m =>
                  e (𝒬.interp s (fun i => e.symm (z i)))) ∈
                  (FinAlg.ofOp (n :=
                    3) (by decide) (fun z : Fin 3 → ZMod m => z 0 - z 1 + z 2)).clone.ops
                    (σ.arity s) := by
                rw [← hec]
                change (fun q => e.symm (e (𝒬.interp s (fun i => e.symm (e (q i)))))) ∈
                  𝒬.clone.ops (σ.arity s)
                convert 𝒬.interp_mem_clone s using 1; funext q; simp
              have hterm : (FinAlg.ofOp (n := 3) (by decide)
                  (fun z : Fin 3 → ZMod m => z 0 - z 1 + z 2)).TermOp (σ.arity s)
                  (fun z => e (𝒬.interp s (fun i => e.symm (z i)))) :=
                FinAlg.mem_clone_iff.mp hmem
              have hind : ∀ {k} {g : (Fin k → ZMod m) → ZMod m},
                  (FinAlg.ofOp (n := 3) (by decide)
                    (fun z : Fin 3 → ZMod m => z 0 - z 1 + z 2)).TermOp k g →
                  ∀ p q : Fin k → ZMod m, (∀ i, p i - q i ∈ H) → g p - g q ∈ H := by
                intro k g hg
                induction hg with
                | proj i => intro p q hpq; exact hpq i
                | @comp s _ _ gs _ ih =>
                  cases s
                  intro p q hpq
                  change (gs (0 : Fin 3) p - gs (1 : Fin 3) p + gs (2 : Fin 3) p) -
                    (gs (0 : Fin 3) q - gs (1 : Fin 3) q + gs (2 : Fin 3) q) ∈ H
                  have heq : (gs (0 : Fin 3) p - gs (1 : Fin 3) p + gs (2 : Fin 3) p) -
                      (gs (0 : Fin 3) q - gs (1 : Fin 3) q + gs (2 : Fin 3) q) =
                      (gs (0 : Fin 3) p - gs (0 : Fin 3) q) +
                      -(gs (1 : Fin 3) p - gs (1 : Fin 3) q) +
                      (gs (2 : Fin 3) p - gs (2 : Fin 3) q) := by abel
                  rw [heq]
                  exact hHadd (hHadd (ih (0 : Fin 3) p q hpq) (hHneg (ih (1 : Fin 3) p q hpq)))
                    (ih (2 : Fin 3) p q hpq)
              have hres := hind hterm (fun i => e (xs i)) (fun i => e (ys i)) hxy
              simpa [e.symm_apply_apply] using hres }
        rcases h𝒬simp.2 η with hbot | htop
        · -- `η = ⊥` ⇒ `d` is `0` mod `m`, impossible since `0 < d < m`!
          have hrel : η.rel (e.symm (d : ZMod m)) (e.symm 0) := by
            change e (e.symm (d : ZMod m)) - e (e.symm 0) ∈ H
            simp only [e.apply_symm_apply, sub_zero]
            exact ⟨1, by simp⟩
          rw [hbot] at hrel
          have hd0z : (d : ZMod m) = 0 := by
            have := congrArg e hrel; simpa using this
          have hm_dvd : m ∣ d := (ZMod.natCast_eq_zero_iff d m).mp hd0z
          have := Nat.le_of_dvd hd0 hm_dvd; omega
        · -- `η = ⊤` ⇒ `1 ∈ H` ⇒ `d ∣ 1` ⇒ `d = 1`!
          have hrel : η.rel (e.symm 1) (e.symm 0) := by rw [htop]; trivial
          change e (e.symm 1) - e (e.symm 0) ∈ H at hrel
          simp only [e.apply_symm_apply, sub_zero] at hrel
          obtain ⟨k, hk⟩ := hrel
          have hdk : (d * k : ℕ) % m = 1 := by
            have : Fact (1 < m) := ⟨hm1⟩
            have h1 := congrArg ZMod.val hk.symm
            rw [ZMod.val_natCast, ZMod.val_one] at h1
            exact h1
          have hd1 : d ∣ 1 := by
            obtain ⟨q, hq⟩ := hdvd
            have hdiv := Nat.div_add_mod (d * k) m
            rw [hdk] at hdiv
            have hmul : d * (q * (d * k / m)) + 1 = d * k := by
              rw [← mul_assoc, ← hq]; exact hdiv
            have hle : q * (d * k / m) ≤ k :=
              Nat.le_of_mul_le_mul_left (by omega : d * (q * (d * k / m)) ≤ d * k) hd0
            have : 1 = d * (k - q * (d * k / m)) := by rw [Nat.mul_sub]; omega
            exact ⟨k - q * (d * k / m), this⟩
          exact Nat.dvd_one.mp hd1
      -- In `(ZMod m; x - y + z)` with `m` prime, `{e u, e v}` generates all of `ZMod m`!
      have : Fact m.Prime := ⟨hm_prime⟩
      have hdiff_ne : e v - e u ≠ 0 := sub_ne_zero.mpr fun h => huv (e.injective h.symm)
      have hmal_in : (fun x : Fin 3 → Quotient θ.toSetoid =>
          e.symm (e (x 0) - e (x 1) + e (x 2))) ∈ 𝒬.clone.ops 3 := by
        have h : (fun z : Fin 3 → ZMod m => z 0 - z 1 + z 2) ∈
            (((𝒜.sgPairAlg a b).quotient θ).clone.mapEquiv e.toEquiv).ops 3 := by
          rw [hec]; exact (FinAlg.ofOp (n := 3) (by decide)
            (fun z : Fin 3 → ZMod m => z 0 - z 1 + z 2)).interp_mem_clone PUnit.unit
        exact h
      have hstep : ∀ k : ℕ, e.symm (e u + (k : ZMod m) * (e v - e u)) ∈ U := by
        intro k
        induction k with
        | zero => simpa using hu
        | succ k ih =>
          have hmem := hUsub.termOp (FinAlg.mem_clone_iff.mp hmal_in)
            (x := ![e.symm (e u + (k : ZMod m) * (e v - e u)), u, v])
            (fun i => by fin_cases i; exacts [ih, hu, hv])
          convert hmem using 1
          congr 1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            e.apply_symm_apply]
          push_cast; ring
      ext q; simp only [Set.mem_univ, iff_true]
      let c : ZMod m := (e q - e u) * (e v - e u)⁻¹
      have hmem := hstep c.val
      have hcz : (c.val : ZMod m) = c := ZMod.natCast_zmod_val c
      rw [hcz] at hmem
      have hval : e u + c * (e v - e u) = e q := by
        dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hdiff_ne, mul_one]; abel
      rw [hval, e.symm_apply_apply] at hmem
      exact hmem
  -- Helper: any subuniverse `S ≤ ℰ` meeting two distinct `θ`-blocks equals `Set.univ`!
  have hS_full_of_two : ∀ (S : Set (𝒜.sgPair a b)), ℰ.IsSubuniverse S →
      (∃ x y : 𝒜.sgPair a b, x ∈ S ∧ y ∈ S ∧ ¬ θ.rel x y) → S = Set.univ := by
    intro S hSsub ⟨x, y, hx, hy, hxy⟩
    let U : Set (Quotient θ.toSetoid) := {q | ∃ s ∈ S, Quotient.mk θ.toSetoid s = q}
    have hUsub : 𝒬.IsSubuniverse U := fun s qs hqs => by
      choose xs hxsS hxsQ using hqs
      refine ⟨ℰ.interp s xs, hSsub s xs hxsS, ?_⟩
      have hq : qs = fun i => Quotient.mk θ.toSetoid (xs i) := funext fun i => (hxsQ i).symm
      rw [hq, FinAlg.quotient_interp_mk]
    have hUuniv : U = Set.univ := h𝒬_no_sub2 U hUsub
      ⟨Quotient.mk θ.toSetoid x, Quotient.mk θ.toSetoid y, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩,
        fun heq => hxy (@Quotient.exact _ θ.toSetoid x y heq)⟩
    obtain ⟨a', ha'S, ha'Q⟩ := hUuniv ▸ Set.mem_univ (𝒜.sgPairLeft a b θ)
    obtain ⟨b', hb'S, hb'Q⟩ := hUuniv ▸ Set.mem_univ (𝒜.sgPairRight a b θ)
    have hsg_eq : 𝒜.sgPair a'.1 b'.1 = 𝒜.sgPair a b :=
      hmin.2 a' b' (@Quotient.exact _ θ.toSetoid _ a' ha'Q.symm)
        (@Quotient.exact _ θ.toSetoid _ b' hb'Q.symm)
    let S' : Set A := Subtype.val '' S
    have hS'sub : 𝒜.IsSubuniverse S' := fun s xs hxs => by
      choose ys hysS hysE using hxs
      refine ⟨ℰ.interp s ys, hSsub s ys hysS, ?_⟩
      change 𝒜.interp s (fun i => (ys i).1) = 𝒜.interp s xs
      congr 1; funext i; exact hysE i
    have hgen : ({a'.1, b'.1} : Set A) ⊆ S' := by
      rintro z (rfl | rfl)
      · exact ⟨a', ha'S, rfl⟩
      · exact ⟨b', hb'S, rfl⟩
    ext z; simp only [Set.mem_univ, iff_true]
    have hz : z.1 ∈ 𝒜.sgPair a'.1 b'.1 := hsg_eq.symm ▸ z.2
    obtain ⟨w, hwS, hwE⟩ := 𝒜.sg_min hS'sub hgen hz
    exact Subtype.ext hwE ▸ hwS
  -- Part 1: every proper congruence `α` of `ℰ` satisfies `α ≤ θ`!
  have h1 : ∀ α : ℰ.Congruence, α.IsProper → α ≤ θ := by
    intro α hαprop x y hxy
    by_contra hnotθ
    have hblk := hS_full_of_two (α.block x) (α.block_isSubuniverse hℰid x)
      ⟨x, y, α.iseqv.refl x, hxy, hnotθ⟩
    apply hαprop
    ext u v
    have hu : u ∈ α.block x := hblk ▸ Set.mem_univ u
    have hv : v ∈ α.block x := hblk ▸ Set.mem_univ v
    exact ⟨fun _ => trivial, fun _ => α.iseqv.trans (α.iseqv.symm hu) hv⟩
  -- Part 2: `ℰ.connBySubuniv x y ↔ θ.rel x y`!
  have h2 : ∀ x y : 𝒜.sgPair a b, ℰ.connBySubuniv x y ↔ θ.rel x y := by
    intro x y
    constructor
    · intro hconn
      induction hconn with
      | rel u v huv =>
        by_contra hnotθ
        exact huv (hS_full_of_two (ℰ.sgPair u v) (ℰ.sg_isSubuniverse _)
          ⟨u, v, ℰ.left_mem_sgPair u v, ℰ.right_mem_sgPair u v, hnotθ⟩)
      | refl u => exact θ.iseqv.refl u
      | symm _ _ _ ih => exact θ.iseqv.symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact θ.iseqv.trans ih1 ih2
    · intro hxy
      apply Relation.EqvGen.rel
      intro hall
      have hsub : ℰ.sgPair x y ⊆ θ.block x :=
        ℰ.sg_min (θ.block_isSubuniverse hℰid x) (by
          rintro z (hz | hz)
          · subst z; exact θ.iseqv.refl x
          · subst z; exact hxy)
      apply hmin.1.1
      ext u v
      have hu : θ.rel x u := hsub (hall ▸ Set.mem_univ u)
      have hv : θ.rel x v := hsub (hall ▸ Set.mem_univ v)
      exact ⟨fun _ => trivial, fun _ => θ.iseqv.trans (θ.iseqv.symm hu) hv⟩
  -- Part 3: unique edge type!
  have h3_sm : ¬ (𝒜.IsSemilatticeEdge a b ∧ 𝒜.IsMajorityEdge a b) := by
    rintro ⟨⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩⟩
    obtain ⟨⟨e₁, _, _, he₁c⟩, hθ₁max, _⟩ := thm_minimaledgesquotients_semilattice hid hMT hθ₁
    obtain ⟨⟨e₂, _, _, he₂c⟩, hθ₂max, _⟩ := thm_minimaledgesquotients_majority hid hMT hθ₂
    have hθ₁eq : θ₁ = θ := by
      by_contra hne; exact hmin.1.1 (hθ₁max.2 θ (lt_of_le_of_ne (h1 θ₁ hθ₁.1) hne))
    have hθ₂eq : θ₂ = θ := by
      by_contra hne; exact hmin.1.1 (hθ₂max.2 θ (lt_of_le_of_ne (h1 θ₂ hθ₂.1) hne))
    subst θ₁; subst θ₂
    -- `orBoolOp ∈ ((ℰ.quotient θ).clone.mapEquiv e₁).ops 2`, transported via `e₂ ∘ e₁.symm`
    -- gives a non-projection binary op in `majClone.ops 2`, contradiction!
    let σe : Bool ≃ Bool := e₁.symm.trans e₂
    have hor_in : orBoolOp ∈ ((ℰ.quotient θ).clone.mapEquiv e₁).ops 2 := by
      rw [he₁c]; exact (FinAlg.ofOp (by decide : 0 < 2) orBoolOp).interp_mem_clone PUnit.unit
    have hbin_in : (fun x : Fin 2 → Bool => σe (orBoolOp (fun i => σe.symm (x i)))) ∈
        majClone.ops 2 := by
      rw [← he₂c]
      change (fun q : Fin 2 → Quotient θ.toSetoid =>
        e₁.symm (orBoolOp (fun i => e₁ (q i)))) ∈ (ℰ.quotient θ).clone.ops 2 at hor_in
      change (fun q : Fin 2 → Quotient θ.toSetoid =>
        e₂.symm (σe (orBoolOp (fun i => σe.symm (e₂ (q i)))))) ∈ (ℰ.quotient θ).clone.ops 2
      convert hor_in using 1
      funext q; simp [σe]
    rcases majClone_binary_eq_proj hbin_in with h0 | h1'
    · have hv := congrFun h0 ![σe false, σe true]
      have hft : orBoolOp ![false, true] = false := σe.injective (by
        convert hv using 1
        · congr 1; congr 1; funext i; fin_cases i <;> simp [σe]
        · rfl)
      exact Bool.noConfusion hft
    · have hv := congrFun h1' ![σe true, σe false]
      have hft : orBoolOp ![true, false] = false := σe.injective (by
        convert hv using 1
        · congr 1; congr 1; funext i; fin_cases i <;> simp [σe]
        · rfl)
      exact Bool.noConfusion hft
  have h3_sa : ¬ (𝒜.IsSemilatticeEdge a b ∧ 𝒜.IsAbelianEdge a b) := by
    rintro ⟨⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩⟩
    obtain ⟨⟨e₁, _, _, he₁c⟩, hθ₁max, _⟩ := thm_minimaledgesquotients_semilattice hid hMT hθ₁
    have hθ₁eq : θ₁ = θ := by
      by_contra hne; exact hmin.1.1 (hθ₁max.2 θ (lt_of_le_of_ne (h1 θ₁ hθ₁.1) hne))
    subst θ₁
    have hθ₂le : θ₂ ≤ θ := h1 θ₂ hθ₂.1
    -- Abelianness passes to quotients: `ℰ/θ` is a quotient of `ℰ/θ₂`, hence abelian!
    -- Even simpler: `θ₂` is abelian ⇒ `ℰ/θ₂` has a Mal'cev term ⇒ `ℰ/θ` has a Mal'cev term ⇒
    -- `orClone` has a Mal'cev term, impossible (`orClone_true_absorbs`!)!
    obtain ⟨grp, hQ2eq, _, _, _, _⟩ := thm_minimaledgesquotients_abelian hid hMT hθ₂
    let _ : AddCommGroup (Quotient θ₂.toSetoid) := grp
    have hmal2 : (fun x : Fin 3 → Quotient θ₂.toSetoid => x 0 - x 1 + x 2) ∈
        (ℰ.quotient θ₂).clone.ops 3 := by
      rw [hQ2eq]; exact (FinAlg.ofOp (n := 3) (by decide) _).interp_mem_clone PUnit.unit
    obtain ⟨mE, hmE_term, hmE_eq⟩ :=
      (FinAlg.termOp_quotient_iff θ₂).mp (FinAlg.mem_clone_iff.mp hmal2)
    obtain ⟨mQ1, hmQ1_term, hmQ1_eq⟩ := (ℰ.quotientHom θ).map_termOp hmE_term
    have hmQ1_mk : ∀ u : Fin 3 → 𝒜.sgPair a b,
        Quotient.mk θ.toSetoid (mE u) = mQ1 (fun i => Quotient.mk θ.toSetoid (u i)) := hmQ1_eq
    let gB : (Fin 3 → Bool) → Bool := fun x => e₁ (mQ1 (fun i => e₁.symm (x i)))
    have hgB_in : gB ∈ orClone.ops 3 := by
      rw [← he₁c]
      change (fun q => e₁.symm (gB (fun i => e₁ (q i)))) ∈ (ℰ.quotient θ).clone.ops 3
      convert FinAlg.mem_clone_iff.mpr hmQ1_term using 1; funext q; simp [gB]
    have hgB_mal : IsMalcevOp gB := by
      intro x y
      obtain ⟨ux, hux⟩ := Quotient.exists_rep (e₁.symm x)
      obtain ⟨uy, huy⟩ := Quotient.exists_rep (e₁.symm y)
      have hrel1 : θ₂.rel (mE ![uy, ux, ux]) uy := by
        apply @Quotient.exact _ θ₂.toSetoid
        rw [← hmE_eq ![uy, ux, ux]]
        change Quotient.mk θ₂.toSetoid uy - Quotient.mk θ₂.toSetoid ux +
          Quotient.mk θ₂.toSetoid ux = Quotient.mk θ₂.toSetoid uy
        abel
      have hrel2 : θ₂.rel (mE ![ux, ux, uy]) uy := by
        apply @Quotient.exact _ θ₂.toSetoid
        rw [← hmE_eq ![ux, ux, uy]]
        change Quotient.mk θ₂.toSetoid ux - Quotient.mk θ₂.toSetoid ux +
          Quotient.mk θ₂.toSetoid uy = Quotient.mk θ₂.toSetoid uy
        abel
      constructor
      · dsimp only [gB]
        rw [show (fun i : Fin 3 => e₁.symm (![y, x, x] i)) =
              fun i => Quotient.mk θ.toSetoid (![uy, ux, ux] i) by
            ext i; fin_cases i <;> simp [hux, huy], ← hmQ1_mk,
          Quotient.sound (hθ₂le _ _ hrel1), huy, e₁.apply_symm_apply]
      · dsimp only [gB]
        rw [show (fun i : Fin 3 => e₁.symm (![x, x, y] i)) =
              fun i => Quotient.mk θ.toSetoid (![ux, ux, uy] i) by
            ext i; fin_cases i <;> simp [hux, huy], ← hmQ1_mk,
          Quotient.sound (hθ₂le _ _ hrel2), huy, e₁.apply_symm_apply]
    obtain ⟨S, ⟨i₀, hi₀⟩, hS⟩ := orClone_true_absorbs hgB_in
    fin_cases i₀
    · have h := (hgB_mal true false).2
      have ht : gB ![true, true, false] = true := (hS _).mpr ⟨0, hi₀, rfl⟩
      rw [ht] at h; exact Bool.noConfusion h
    · have h := (hgB_mal true false).1
      have ht : gB ![false, true, true] = true := (hS _).mpr ⟨1, hi₀, rfl⟩
      rw [ht] at h; exact Bool.noConfusion h
    · have h := (hgB_mal true false).1
      have ht : gB ![false, true, true] = true := (hS _).mpr ⟨2, hi₀, rfl⟩
      rw [ht] at h; exact Bool.noConfusion h
  have h3_ma : ¬ (𝒜.IsMajorityEdge a b ∧ 𝒜.IsAbelianEdge a b) := by
    rintro ⟨⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩⟩
    obtain ⟨⟨e₁, _, _, he₁c⟩, hθ₁max, _⟩ := thm_minimaledgesquotients_majority hid hMT hθ₁
    have hθ₁eq : θ₁ = θ := by
      by_contra hne; exact hmin.1.1 (hθ₁max.2 θ (lt_of_le_of_ne (h1 θ₁ hθ₁.1) hne))
    subst θ₁
    have hθ₂le : θ₂ ≤ θ := h1 θ₂ hθ₂.1
    obtain ⟨grp, hQ2eq, _, _, _, _⟩ := thm_minimaledgesquotients_abelian hid hMT hθ₂
    let _ : AddCommGroup (Quotient θ₂.toSetoid) := grp
    have hmal2 : (fun x : Fin 3 → Quotient θ₂.toSetoid => x 0 - x 1 + x 2) ∈
        (ℰ.quotient θ₂).clone.ops 3 := by
      rw [hQ2eq]; exact (FinAlg.ofOp (n := 3) (by decide) _).interp_mem_clone PUnit.unit
    obtain ⟨mE, hmE_term, hmE_eq⟩ :=
      (FinAlg.termOp_quotient_iff θ₂).mp (FinAlg.mem_clone_iff.mp hmal2)
    obtain ⟨mQ1, hmQ1_term, hmQ1_eq⟩ := (ℰ.quotientHom θ).map_termOp hmE_term
    have hmQ1_mk : ∀ u : Fin 3 → 𝒜.sgPair a b,
        Quotient.mk θ.toSetoid (mE u) = mQ1 (fun i => Quotient.mk θ.toSetoid (u i)) := hmQ1_eq
    let gB : (Fin 3 → Bool) → Bool := fun x => e₁ (mQ1 (fun i => e₁.symm (x i)))
    have hgB_in : gB ∈ majClone.ops 3 := by
      rw [← he₁c]
      change (fun q => e₁.symm (gB (fun i => e₁ (q i)))) ∈ (ℰ.quotient θ).clone.ops 3
      convert FinAlg.mem_clone_iff.mpr hmQ1_term using 1; funext q; simp [gB]
    have hgB_mal : IsMalcevOp gB := by
      intro x y
      obtain ⟨ux, hux⟩ := Quotient.exists_rep (e₁.symm x)
      obtain ⟨uy, huy⟩ := Quotient.exists_rep (e₁.symm y)
      have hrel1 : θ₂.rel (mE ![uy, ux, ux]) uy := by
        apply @Quotient.exact _ θ₂.toSetoid
        rw [← hmE_eq ![uy, ux, ux]]
        change Quotient.mk θ₂.toSetoid uy - Quotient.mk θ₂.toSetoid ux +
          Quotient.mk θ₂.toSetoid ux = Quotient.mk θ₂.toSetoid uy
        abel
      have hrel2 : θ₂.rel (mE ![ux, ux, uy]) uy := by
        apply @Quotient.exact _ θ₂.toSetoid
        rw [← hmE_eq ![ux, ux, uy]]
        change Quotient.mk θ₂.toSetoid ux - Quotient.mk θ₂.toSetoid ux +
          Quotient.mk θ₂.toSetoid uy = Quotient.mk θ₂.toSetoid uy
        abel
      constructor
      · dsimp only [gB]
        rw [show (fun i : Fin 3 => e₁.symm (![y, x, x] i)) =
              fun i => Quotient.mk θ.toSetoid (![uy, ux, ux] i) by
            ext i; fin_cases i <;> simp [hux, huy], ← hmQ1_mk,
          Quotient.sound (hθ₂le _ _ hrel1), huy, e₁.apply_symm_apply]
      · dsimp only [gB]
        rw [show (fun i : Fin 3 => e₁.symm (![x, x, y] i)) =
              fun i => Quotient.mk θ.toSetoid (![ux, ux, uy] i) by
            ext i; fin_cases i <;> simp [hux, huy], ← hmQ1_mk,
          Quotient.sound (hθ₂le _ _ hrel2), huy, e₁.apply_symm_apply]
    rcases majClone_ternary_cases hgB_in with hg | ⟨i₀, hg⟩
    · have h := (hgB_mal true false).1; rw [hg] at h; revert h; decide
    · fin_cases i₀
      · have h := (hgB_mal true false).2; rw [hg] at h; revert h; decide
      · have h := (hgB_mal true false).1; rw [hg] at h; revert h; decide
      · have h := (hgB_mal true false).1; rw [hg] at h; revert h; decide
  have h3_sdir : ¬ (𝒜.IsSemilatticeEdge a b ∧ 𝒜.IsSemilatticeEdge b a) := by
    rintro ⟨⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩⟩
    obtain ⟨⟨e₁, he₁a, he₁b, he₁c⟩, hθ₁max, _⟩ := thm_minimaledgesquotients_semilattice hid hMT hθ₁
    have hθ₁eq : θ₁ = θ := by
      by_contra hne; exact hmin.1.1 (hθ₁max.2 θ (lt_of_le_of_ne (h1 θ₁ hθ₁.1) hne))
    subst θ₁
    -- Transport `θ₂` from `sgPairAlg b a` to `sgPairAlg a b` (`sgPair b a = sgPair a b`)!
    have hsg_comm : 𝒜.sgPair b a = 𝒜.sgPair a b := 𝒜.sgPair_comm b a
    let ePair : 𝒜.sgPair a b ≃ 𝒜.sgPair b a :=
      { toFun := fun x => ⟨x.1, hsg_comm.symm ▸ x.2⟩
        invFun := fun x => ⟨x.1, hsg_comm ▸ x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let θ₂' : ℰ.Congruence :=
      { rel := fun x y => θ₂.rel (ePair x) (ePair y)
        iseqv := ⟨fun _ => θ₂.iseqv.1 _, fun h => θ₂.iseqv.2 h, fun h1 h2 => θ₂.iseqv.3 h1 h2⟩
        compat := fun s xs ys hxy => θ₂.compat s (fun i => ePair (xs i))
          (fun i => ePair (ys i)) hxy }
    have hθ₂'prop : θ₂'.IsProper := fun htop => hθ₂.1 (by
      ext x y; have h : θ₂'.rel (ePair.symm x) (ePair.symm y) := by rw [htop]; trivial
      exact ⟨fun _ => trivial, fun _ => h⟩)
    have hθ₂'le : θ₂' ≤ θ := h1 θ₂' hθ₂'prop
    obtain ⟨_, f, hf_clo, _, hfab, hfba, _⟩ := hθ₂
    have hba_mem : f ![b, a] ∈ 𝒜.sgPair a b :=
      (𝒜.sg_isSubuniverse _).termOp (FinAlg.mem_clone_iff.mp hf_clo) (fun i => by
        fin_cases i
        · exact 𝒜.right_mem_sgPair a b
        · exact 𝒜.left_mem_sgPair a b)
    have hab_mem : f ![a, b] ∈ 𝒜.sgPair a b :=
      (𝒜.sg_isSubuniverse _).termOp (FinAlg.mem_clone_iff.mp hf_clo) (fun i => by
        fin_cases i
        · exact 𝒜.left_mem_sgPair a b
        · exact 𝒜.right_mem_sgPair a b)
    have hf_rel : θ.rel ⟨f ![b, a], hba_mem⟩ ⟨a, 𝒜.left_mem_sgPair a b⟩ :=
      hθ₂'le ⟨f ![b, a], hba_mem⟩ ⟨a, 𝒜.left_mem_sgPair a b⟩ hfab
    have hf_rel2 : θ.rel ⟨f ![a, b], hab_mem⟩ ⟨a, 𝒜.left_mem_sgPair a b⟩ :=
      hθ₂'le ⟨f ![a, b], hab_mem⟩ ⟨a, 𝒜.left_mem_sgPair a b⟩ hfba
    obtain ⟨fE, hfE_term, hfE_eq⟩ :=
      termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b}) (FinAlg.mem_clone_iff.mp hf_clo)
    obtain ⟨fQ, hfQ_term, hfQ_eq⟩ := (ℰ.quotientHom θ).map_termOp hfE_term
    have hfQ_mk : ∀ u : Fin 2 → 𝒜.sgPair a b,
        Quotient.mk θ.toSetoid (fE u) = fQ (fun i => Quotient.mk θ.toSetoid (u i)) := hfQ_eq
    let gB : (Fin 2 → Bool) → Bool := fun x => e₁ (fQ (fun i => e₁.symm (x i)))
    have hgB_in : gB ∈ orClone.ops 2 := by
      rw [← he₁c]
      change (fun q => e₁.symm (gB (fun i => e₁ (q i)))) ∈ (ℰ.quotient θ).clone.ops 2
      convert FinAlg.mem_clone_iff.mpr hfQ_term using 1; funext q; simp [gB]
    have hrel_congr : ∀ {u v w : 𝒜.sgPair a b}, u.1 = v.1 → θ.rel v w → θ.rel u w :=
      fun h hr => Subtype.ext h ▸ hr
    have hgB_tf : gB ![true, false] = false := by
      dsimp only [gB]
      let u : Fin 2 → 𝒜.sgPair a b := ![⟨b, 𝒜.right_mem_sgPair a b⟩, ⟨a, 𝒜.left_mem_sgPair a b⟩]
      rw [show (fun i : Fin 2 => e₁.symm (![true, false] i)) =
            fun i => Quotient.mk θ.toSetoid (u i) by
          ext i; fin_cases i
          · exact (e₁.symm_apply_eq.mpr he₁b.symm)
          · exact (e₁.symm_apply_eq.mpr he₁a.symm), ← hfQ_mk]
      have hq : Quotient.mk θ.toSetoid (fE u) = 𝒜.sgPairLeft a b θ :=
        Quotient.sound (hrel_congr
          ((hfE_eq u).trans (by congr 1; ext i; fin_cases i <;> rfl)) hf_rel)
      rw [hq, he₁a]
    have hgB_ft : gB ![false, true] = false := by
      dsimp only [gB]
      let u : Fin 2 → 𝒜.sgPair a b := ![⟨a, 𝒜.left_mem_sgPair a b⟩, ⟨b, 𝒜.right_mem_sgPair a b⟩]
      rw [show (fun i : Fin 2 => e₁.symm (![false, true] i)) =
            fun i => Quotient.mk θ.toSetoid (u i) by
          ext i; fin_cases i
          · exact (e₁.symm_apply_eq.mpr he₁a.symm)
          · exact (e₁.symm_apply_eq.mpr he₁b.symm), ← hfQ_mk]
      have hq : Quotient.mk θ.toSetoid (fE u) = 𝒜.sgPairLeft a b θ :=
        Quotient.sound (hrel_congr
          ((hfE_eq u).trans (by congr 1; ext i; fin_cases i <;> rfl)) hf_rel2)
      rw [hq, he₁a]
    obtain ⟨S, ⟨i₀, hi₀⟩, hS⟩ := orClone_true_absorbs hgB_in
    fin_cases i₀
    · have ht : gB ![true, false] = true := (hS _).mpr ⟨0, hi₀, rfl⟩
      rw [ht] at hgB_tf; exact Bool.noConfusion hgB_tf
    · have ht : gB ![false, true] = true := (hS _).mpr ⟨1, hi₀, rfl⟩
      rw [ht] at hgB_ft; exact Bool.noConfusion hgB_ft
  exact ⟨h1, h2, h3_sm, h3_sa, h3_ma, h3_sdir⟩

/-! ### Proposition C.9 (`prop:inside_abs`) and Proposition 5.14 (`prop:thin_semilattice`) -/

/-- Proposition C.9 (`prop:inside_abs`): in a finite idempotent minimal Taylor algebra `𝒜`:
1. If `B ◁_2 𝒜` is nonempty and `a ∉ B`, then `∃ b ∈ B` such that `(a, b)` is a semilattice edge
   with `Sg_𝒜(a, b) = {a, b}` (hence minimal semilattice edge);
2. If `B ◁_3 𝒜` is nonempty and `a ∉ B`, then `∃ b ∈ B` such that either `(a, b)` is a semilattice
   edge with `Sg_𝒜(a, b) = {a, b}`, or `(a, b)` is a majority edge witnessed by a congruence `θ`
   on `Sg_𝒜(a, b)` whose `b`-block is `Sg_𝒜(a, b) ∩ B`. -/
theorem prop_inside_abs {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {B : Set A} (hBne : B.Nonempty) {a : A} (ha : a ∉ B) :
    (𝒜.Absorbs 2 B →
      ∃ b ∈ B, 𝒜.IsMinimalSemilatticeEdge a b ∧ 𝒜.sgPair a b = {a, b}) ∧
    (𝒜.Absorbs 3 B →
      ∃ b ∈ B,
        (𝒜.IsMinimalSemilatticeEdge a b ∧ 𝒜.sgPair a b = {a, b}) ∨
        ∃ θ : (𝒜.sgPairAlg a b).Congruence,
          𝒜.IsMajorityEdgeWitness a b θ ∧
          ∀ x : 𝒜.sgPair a b, θ.rel ⟨b, 𝒜.right_mem_sgPair a b⟩ x ↔ x.1 ∈ B) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  -- Pick `b ∈ B` minimizing `|Sg_𝒜(a, b)|`!
  let Bfin : Finset A := Finset.univ.filter (· ∈ B)
  have hBfin_ne : Bfin.Nonempty :=
    ⟨hBne.some, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBne.some_mem⟩⟩
  obtain ⟨b, hb_mem, hb_min⟩ :=
    Finset.exists_min_image Bfin (fun x => (Finset.univ.filter (· ∈ 𝒜.sgPair a x)).card) hBfin_ne
  have hbB : b ∈ B := (Finset.mem_filter.mp hb_mem).2
  have hne : a ≠ b := fun h => ha (h ▸ hbB)
  let C : Set A := 𝒜.sgPair a b
  let 𝒞 := 𝒜.sgPairAlg a b
  have h𝒞id : 𝒞.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
  have h𝒞MT : 𝒞.IsMinimalTaylor := prop_MinimalVariety_restrict hid hMT (𝒜.sg_isSubuniverse {a, b})
  let D : Set C := {x | x.1 ∈ B}
  have hbD : (⟨b, 𝒜.right_mem_sgPair a b⟩ : C) ∈ D := hbB
  have haD : (⟨a, 𝒜.left_mem_sgPair a b⟩ : C) ∉ D := ha
  have hsg_min_D : ∀ b' : C, b' ∈ D → 𝒜.sgPair a b'.1 = C := by
    intro b' hb'
    have hsub : 𝒜.sgPair a b'.1 ⊆ C := 𝒜.sg_min (𝒜.sg_isSubuniverse {a, b}) (by
      rintro z (hz | hz)
      · subst z; exact 𝒜.left_mem_sgPair a b
      · subst z; exact b'.2)
    have hsub_fin : Finset.univ.filter (· ∈ 𝒜.sgPair a b'.1) ⊆ Finset.univ.filter (· ∈ C) :=
      fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hz).2⟩
    have hcard_le := hb_min b'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩)
    have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin hcard_le
    ext z
    have := Finset.ext_iff.mp heq_fin z
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
  let aC : C := ⟨a, 𝒜.left_mem_sgPair a b⟩
  let bC : C := ⟨b, 𝒜.right_mem_sgPair a b⟩
  let R : Set (C × C) := (𝒞.prod 𝒞).Sg {(aC, bC), (bC, aC)}
  have hRsub : (𝒞.prod 𝒞).IsSubuniverse R := (𝒞.prod 𝒞).sg_isSubuniverse _
  -- Common core: if `B` is a subuniverse and `(D ×ˢ D ∩ R).Nonempty`, `(a, b)` is a thin s-edge!
  have hthin_of_meet : 𝒜.IsSubuniverse B → (D ×ˢ D ∩ R).Nonempty →
      𝒜.IsMinimalSemilatticeEdge a b ∧ 𝒜.sgPair a b = {a, b} := by
    intro hBsub ⟨⟨d1, d2⟩, ⟨hd1, hd2⟩, hdR⟩
    have hDsub : 𝒞.IsSubuniverse D := fun s xs hxs => hBsub s (fun i => (xs i).1) hxs
    have hDRsub : 𝒞.IsSubuniverse (setImage D R) := isSubuniverse_setImage hDsub hRsub
    have ha_in_DR : aC ∈ setImage D R := ⟨bC, hbD, (𝒞.prod 𝒞).subset_sg _ (Or.inr rfl)⟩
    have hd2_in_DR : d2 ∈ setImage D R := ⟨d1, hd1, hdR⟩
    have hDR_univ : setImage D R = Set.univ := by
      let S' : Set A := Subtype.val '' (setImage D R)
      have hS'sub : 𝒜.IsSubuniverse S' := fun s xs hxs => by
        choose ys hys hyE using hxs
        refine ⟨𝒞.interp s ys, hDRsub s ys hys, ?_⟩
        change 𝒜.interp s (fun i => (ys i).1) = 𝒜.interp s xs
        congr 1; funext i; exact hyE i
      have hgen : ({a, d2.1} : Set A) ⊆ S' := by
        rintro z (hz | hz)
        · subst z; exact ⟨aC, ha_in_DR, rfl⟩
        · subst z; exact ⟨d2, hd2_in_DR, rfl⟩
      ext z; simp only [Set.mem_univ, iff_true]
      have hz : z.1 ∈ 𝒜.sgPair a d2.1 := (hsg_min_D d2 hd2).symm ▸ z.2
      obtain ⟨w, hw, hwE⟩ := 𝒜.sg_min hS'sub hgen hz
      exact Subtype.ext hwE ▸ hw
    obtain ⟨b', hb'D, hb'bR⟩ : bC ∈ setImage D R := hDR_univ ▸ Set.mem_univ bC
    let L : Set C := {x | (x, bC) ∈ R}
    have hLsub : 𝒞.IsSubuniverse L := fun s xs hxs => by
      have hm := hRsub s (fun i => (xs i, bC)) hxs
      change (𝒞.interp s xs, 𝒞.interp s (fun _ => bC)) ∈ R at hm
      rwa [h𝒞id s bC] at hm
    have hL_univ : L = Set.univ := by
      let S' : Set A := Subtype.val '' L
      have hS'sub : 𝒜.IsSubuniverse S' := fun s xs hxs => by
        choose ys hys hyE using hxs
        refine ⟨𝒞.interp s ys, hLsub s ys hys, ?_⟩
        change 𝒜.interp s (fun i => (ys i).1) = 𝒜.interp s xs
        congr 1; funext i; exact hyE i
      have hgen : ({a, b'.1} : Set A) ⊆ S' := by
        rintro z (hz | hz)
        · subst z; exact ⟨aC, (𝒞.prod 𝒞).subset_sg _ (Or.inl rfl), rfl⟩
        · subst z; exact ⟨b', hb'bR, rfl⟩
      ext z; simp only [Set.mem_univ, iff_true]
      have hz : z.1 ∈ 𝒜.sgPair a b'.1 := (hsg_min_D b' hb'D).symm ▸ z.2
      obtain ⟨w, hw, hwE⟩ := 𝒜.sg_min hS'sub hgen hz
      exact Subtype.ext hwE ▸ hw
    have hbbR : bC ∈ L := hL_univ ▸ Set.mem_univ bC
    change (bC, bC) ∈ R at hbbR
    let gen : Fin 2 → C × C := ![(aC, bC), (bC, aC)]
    have hrange : Set.range gen = {(aC, bC), (bC, aC)} := by
      ext p; constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [gen]
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [show R = (𝒞.prod 𝒞).Sg (Set.range gen) by rw [hrange],
      (𝒞.prod 𝒞).mem_sg_range_iff (by decide : 0 < 2)] at hbbR
    obtain ⟨tProd, htProd_term, htProd_eq⟩ := hbbR
    have hprod_extract : ∀ {k : ℕ} {g : (Fin k → C × C) → C × C}, (𝒞.prod 𝒞).TermOp k g →
        ∃ h : (Fin k → C) → C, 𝒞.TermOp k h ∧
          ∀ p, g p = (h (fun i => (p i).1), h (fun i => (p i).2)) := by
      intro k g hg
      induction hg with
      | proj i => exact ⟨fun x => x i, FinAlg.TermOp.proj i, fun _ => rfl⟩
      | @comp s _ _ gs _ ih =>
        choose hs hhs hgeq using ih
        refine ⟨fun x => 𝒞.interp s (fun r => hs r x), FinAlg.TermOp.comp s ‹_› hhs, fun p => ?_⟩
        exact Prod.ext
          (congrArg (𝒞.interp s) (funext fun r => by dsimp only; rw [hgeq r p]))
          (congrArg (𝒞.interp s) (funext fun r => by dsimp only; rw [hgeq r p]))
    obtain ⟨tC, htC_term, htC_prod⟩ := hprod_extract htProd_term
    obtain ⟨t, ht_term, ht_eq⟩ := FinAlg.termOp_of_restrict (𝒜.sg_isSubuniverse {a, b}) htC_term
    have htab : t ![a, b] = b := by
      have h1 := congrArg (fun p : C × C => p.1.1) htProd_eq
      rw [htC_prod gen] at h1
      exact (by congr 1; funext i; fin_cases i <;> rfl :
        t ![a, b] = t fun i => ((gen i).1).1).trans
          ((ht_eq (fun i => (gen i).1)).symm.trans h1)
    have htba : t ![b, a] = b := by
      have h1 := congrArg (fun p : C × C => p.2.1) htProd_eq
      rw [htC_prod gen] at h1
      exact (by congr 1; funext i; fin_cases i <;> rfl :
        t ![b, a] = t fun i => ((gen i).2).1).trans
          ((ht_eq (fun i => (gen i).2)).symm.trans h1)
    have htaa : t ![a, a] = a :=
      (by congr 1; ext i; fin_cases i <;> rfl : t ![a, a] = t (fun _ => a)).trans
        (ht_term.idempotent hid a)
    have htbb : t ![b, b] = b :=
      (by congr 1; ext i; fin_cases i <;> rfl : t ![b, b] = t (fun _ => b)).trans
        (ht_term.idempotent hid b)
    have hUt : (FinAlg.ofOp (by decide : 0 < 2) t).IsSubuniverse ({a, b} : Set A) := by
      intro s x hx; cases s
      have hxeq : x = ![x (0 : Fin 2), x (1 : Fin 2)] := by ext i; fin_cases i <;> rfl
      change t x ∈ ({a, b} : Set A); rw [hxeq]
      rcases hx (0 : Fin 2) with h0 | h0 <;> rcases hx (1 : Fin 2) with h1 | h1 <;> rw [h0, h1]
      · exact Or.inl htaa
      · exact Or.inr htab
      · exact Or.inr htba
      · exact Or.inr htbb
    let 𝒯 := (FinAlg.ofOp (by decide : 0 < 2) t).restrict {a, b} hUt
    have h𝒯id : 𝒯.IsIdempotent := fun _ x => Subtype.ext (ht_term.idempotent hid x.1)
    have h𝒯cyc : IsCyclic (𝒯.interp PUnit.unit) := by
      intro x; apply Subtype.ext
      have h1 : (fun i : Fin 2 => (x i).1) = ![(x (0 : Fin 2)).1, (x (1 : Fin 2)).1] := by
        ext i; fin_cases i <;> rfl
      have h2 : (fun i : Fin 2 => (x (cycShift i)).1) =
          ![(x (1 : Fin 2)).1, (x (0 : Fin 2)).1] := by
        ext i; fin_cases i <;> rfl
      change t (fun i => (x i).1) = t (fun i => (x (cycShift i)).1)
      rw [h1, h2]
      rcases (x (0 : Fin 2)).2 with h0 | h0 <;> rcases (x (1 : Fin 2)).2 with h1' | h1' <;>
        rw [h0, h1']
      · exact htab.trans htba.symm
      · exact htba.trans htab.symm
    have h𝒯T : 𝒯.IsTaylor := (thm_cyclic h𝒯id).1.mpr
      ⟨2, by decide, 𝒯.interp PUnit.unit, 𝒯.interp_mem_clone PUnit.unit, h𝒯cyc⟩
    have hab_sub : 𝒜.IsSubuniverse ({a, b} : Set A) :=
      ff_TMsubs hid hMT (by decide : 0 < 2) (FinAlg.mem_clone_iff.mpr ht_term) hUt h𝒯T
    have hsg_eq : 𝒜.sgPair a b = {a, b} :=
      Set.Subset.antisymm (𝒜.sg_min hab_sub (Set.Subset.refl _)) (𝒜.subset_sg _)
    have hbot_wit : 𝒜.IsSemilatticeEdgeWitness a b (FinAlg.Congruence.bot (𝒜.sgPairAlg a b)) :=
      isSemilatticeEdgeWitness_bot hne (FinAlg.mem_clone_iff.mpr ht_term) htaa htab htba htbb
    have hbot_max : (FinAlg.Congruence.bot (𝒜.sgPairAlg a b)).IsMaximal :=
      (thm_minimaledgesquotients_semilattice hid hMT hbot_wit).2.1
    have hmin_wit : 𝒜.IsMinimalWitness a b (FinAlg.Congruence.bot (𝒜.sgPairAlg a b)) :=
      ⟨hbot_max, fun a' b' ha' hb' => by
        have hae : a'.1 = a := (congrArg Subtype.val ha').symm
        have hbe : b'.1 = b := (congrArg Subtype.val hb').symm
        rw [hae, hbe]⟩
    exact ⟨⟨FinAlg.Congruence.bot (𝒜.sgPairAlg a b), hbot_wit, hmin_wit⟩, hsg_eq⟩
  constructor
  · -- Part (1): `B ◁_2 𝒜`!
    intro hB2
    obtain ⟨hBsub, f, hf_clo, hf_abs⟩ := hB2
    obtain ⟨fC, hfC_term, hfC_eq⟩ :=
      termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b}) (FinAlg.mem_clone_iff.mp hf_clo)
    have hfC_prod : (𝒞.prod 𝒞).TermOp 2
        (fun p => (fC (fun i => (p i).1), fC (fun i => (p i).2))) := by
      have hdiag : ∀ {k : ℕ} {g : (Fin k → C) → C}, 𝒞.TermOp k g →
          (𝒞.prod 𝒞).TermOp k (fun p => (g (fun i => (p i).1), g (fun i => (p i).2))) := by
        intro k g hg
        induction hg with
        | proj i => exact FinAlg.TermOp.proj i
        | comp s hn _ ih => exact FinAlg.TermOp.comp s hn ih
      exact hdiag hfC_term
    have hpair := hRsub.termOp hfC_prod (x := ![(aC, bC), (bC, aC)]) (fun i => by
      fin_cases i
      · exact (𝒞.prod 𝒞).subset_sg _ (Or.inl rfl)
      · exact (𝒞.prod 𝒞).subset_sg _ (Or.inr rfl))
    have h1D : fC ![aC, bC] ∈ D := by
      change (fC ![aC, bC]).1 ∈ B
      rw [hfC_eq]
      exact hf_abs (fun i => (![aC, bC] i).1) fun i j hne => by
        fin_cases i <;> fin_cases j <;> simp [bC, hbB] at hne ⊢
    have h2D : fC ![bC, aC] ∈ D := by
      change (fC ![bC, aC]).1 ∈ B
      rw [hfC_eq]
      exact hf_abs (fun i => (![bC, aC] i).1) fun i j hne => by
        fin_cases i <;> fin_cases j <;> simp [bC, hbB] at hne ⊢
    have hmeet : (D ×ˢ D ∩ R).Nonempty := ⟨(fC ![aC, bC], fC ![bC, aC]), ⟨h1D, h2D⟩, by
      have heq : (fC ![aC, bC], fC ![bC, aC]) =
          (fC (fun i => (![(aC, bC), (bC, aC)] i).1),
            fC (fun i => (![(aC, bC), (bC, aC)] i).2)) :=
        Prod.ext (congrArg fC (funext fun i => by fin_cases i <;> rfl))
          (congrArg fC (funext fun i => by fin_cases i <;> rfl))
      exact heq.symm ▸ hpair⟩
    exact ⟨b, hbB, hthin_of_meet hBsub hmeet⟩
  · -- Part (2): `B ◁_3 𝒜`!
    intro hB3
    obtain ⟨hBsub, f, hf_clo, hf_abs⟩ := hB3
    by_cases hmeet : (D ×ˢ D ∩ R).Nonempty
    · exact ⟨b, hbB, Or.inl (hthin_of_meet hBsub hmeet)⟩
    · refine ⟨b, hbB, Or.inr ?_⟩
      -- `D ◁_3 𝒞`!
      obtain ⟨fC, hfC_term, hfC_eq⟩ :=
        termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b}) (FinAlg.mem_clone_iff.mp hf_clo)
      have hDsub : 𝒞.IsSubuniverse D := fun s xs hxs => hBsub s (fun i => (xs i).1) hxs
      have hD3 : 𝒞.Absorbs 3 D := by
        refine ⟨hDsub, fC, FinAlg.mem_clone_iff.mpr hfC_term, fun x hx => ?_⟩
        change (fC x).1 ∈ B
        rw [show (fC x).1 = f (fun i => (x i).1) from hfC_eq x]
        exact hf_abs (fun i => (x i).1) hx
      -- `R ⊆ {p | p.1 ∈ D ∨ p.2 ∈ D}` by `thm_center_abs_equiv` on `𝒞`!
      have hDrel := (thm_center_abs_equiv h𝒞id h𝒞MT D).1.mp hD3
      have hR_le : R ⊆ {p : C × C | p.1 ∈ D ∨ p.2 ∈ D} := by
        refine (𝒞.prod 𝒞).sg_min (fun s ps hps => hDrel s (fun i => ![(ps i).1, (ps i).2]) hps) ?_
        rintro p (rfl | rfl)
        · exact Or.inr hbD
        · exact Or.inl hbD
      -- `R` is subdirect (`proj₂ R = Set.univ`), so `setImage D R = Dᶜ`!
      have hR_sd2 : ∀ y : C, ∃ x : C, (x, y) ∈ R := by
        let P2 : Set C := {y | ∃ x, (x, y) ∈ R}
        have hP2sub : 𝒞.IsSubuniverse P2 := fun s ys hys => by
          choose xs hxs using hys
          exact ⟨𝒞.interp s xs, hRsub s (fun i => (xs i, ys i)) hxs⟩
        let S' : Set A := Subtype.val '' P2
        have hS'sub : 𝒜.IsSubuniverse S' := fun s xs hxs => by
          choose ys hys hyE using hxs
          refine ⟨𝒞.interp s ys, hP2sub s ys hys, ?_⟩
          change 𝒜.interp s (fun i => (ys i).1) = 𝒜.interp s xs
          congr 1; funext i; exact hyE i
        have hgen : ({a, b} : Set A) ⊆ S' := by
          rintro z (rfl | rfl)
          · exact ⟨aC, ⟨bC, (𝒞.prod 𝒞).subset_sg _ (Or.inr rfl)⟩, rfl⟩
          · exact ⟨bC, ⟨aC, (𝒞.prod 𝒞).subset_sg _ (Or.inl rfl)⟩, rfl⟩
        intro y
        obtain ⟨w, hw, hwE⟩ := 𝒜.sg_min hS'sub hgen y.2
        exact Subtype.ext hwE ▸ hw
      have hDR_eq : setImage D R = Dᶜ := by
        ext y; constructor
        · rintro ⟨x, hxD, hxyR⟩ hyD
          exact hmeet ⟨(x, y), ⟨hxD, hyD⟩, hxyR⟩
        · intro hyNotD
          obtain ⟨x, hxyR⟩ := hR_sd2 y
          have hxD : x ∈ D := (hR_le hxyR).resolve_right hyNotD
          exact ⟨x, hxD, hxyR⟩
      -- `Dᶜ = setImage D R` 3-absorbs `𝒞` by `absorbsBy_setImage`!
      have hRsd : IsSubdirect₂ R := by
        refine ⟨fun x => ?_, hR_sd2⟩
        let P1 : Set C := {z | ∃ y, (z, y) ∈ R}
        have hP1sub : 𝒞.IsSubuniverse P1 := fun s xs hxs => by
          choose ys hys using hxs
          exact ⟨𝒞.interp s ys, hRsub s (fun i => (xs i, ys i)) hys⟩
        let S' : Set A := Subtype.val '' P1
        have hS'sub : 𝒜.IsSubuniverse S' := fun s xs hxs => by
          choose ys hys hyE using hxs
          refine ⟨𝒞.interp s ys, hP1sub s ys hys, ?_⟩
          change 𝒜.interp s (fun i => (ys i).1) = 𝒜.interp s xs
          congr 1; funext i; exact hyE i
        have hgen : ({a, b} : Set A) ⊆ S' := by
          rintro z (rfl | rfl)
          · exact ⟨aC, ⟨bC, (𝒞.prod 𝒞).subset_sg _ (Or.inl rfl)⟩, rfl⟩
          · exact ⟨bC, ⟨aC, (𝒞.prod 𝒞).subset_sg _ (Or.inr rfl)⟩, rfl⟩
        obtain ⟨w, hw, hwE⟩ := 𝒜.sg_min hS'sub hgen x.2
        exact Subtype.ext hwE ▸ hw
      have hDc3' : 𝒞.Absorbs 3 Dᶜ := by
        rw [← hDR_eq]
        exact ⟨isSubuniverse_setImage hDsub hRsub, hD3.2.choose,
          absorbsBy_setImage hRsub hRsd hD3.2.choose_spec⟩
      -- Apply `prop_3_abs_intersect` part (3) to `D` and `Dᶜ` on `𝒞`!
      have hunion : D ∪ Dᶜ = Set.univ := Set.union_compl_self D
      have hdisj : D ∩ Dᶜ = ∅ := Set.inter_compl_self D
      have hpart3 := (prop_3_abs_intersect h𝒞id h𝒞MT hD3 hDc3').2.2
        ⟨bC, hbD⟩ ⟨aC, haD⟩ hdisj (by rw [hunion]; exact fun _ _ _ => trivial)
      obtain ⟨θU, hθU_iff, eU, heUc⟩ := hpart3
      -- Transport `θU` from `𝒞.restrict (D ∪ Dᶜ)` back to `𝒞`!
      let eC : C ≃ ↥(D ∪ Dᶜ) :=
        { toFun := fun x => ⟨x, hunion ▸ Set.mem_univ x⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let θ : 𝒞.Congruence :=
        { rel := fun x y => θU.rel (eC x) (eC y)
          iseqv := ⟨fun _ => θU.iseqv.1 _, fun h => θU.iseqv.2 h, fun h1 h2 => θU.iseqv.3 h1 h2⟩
          compat := fun s xs ys hxy => θU.compat s (fun i => eC (xs i)) (fun i => eC (ys i)) hxy }
      have hθ_iff : ∀ x y : C, θ.rel x y ↔ (x ∈ D ∧ y ∈ D) ∨ (x ∉ D ∧ y ∉ D) := fun x y => by
        exact hθU_iff (eC x) (eC y)
      have hθprop : θ.IsProper := fun htop => by
        have h : θ.rel aC bC := by rw [htop]; trivial
        rcases (hθ_iff aC bC).mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact haD h1
        · exact h2 hbD
      -- Pull back the majority operation from `((𝒞.restrict _).quotient θU).clone.mapEquiv eU =
      -- majClone`!
      have hmaj_in :
          FinAlg.majBoolOp ∈ (((𝒞.restrict (D ∪ Dᶜ) _).quotient θU).clone.mapEquiv eU).ops 3 := by
        rw [heUc]
        exact (FinAlg.ofOp (by decide : 0 < 3) FinAlg.majBoolOp).interp_mem_clone PUnit.unit
      obtain ⟨mU, hmU_term, hmU_eq⟩ :=
        (FinAlg.termOp_quotient_iff θU).mp (FinAlg.mem_clone_iff.mp hmaj_in)
      obtain ⟨mC, hmC_term, hmC_eq⟩ := FinAlg.termOp_of_restrict _ hmU_term
      obtain ⟨m, hm_term, hm_eq⟩ := FinAlg.termOp_of_restrict (𝒜.sg_isSubuniverse {a, b}) hmC_term
      have hθ_wit : 𝒜.IsMajorityEdgeWitness a b θ := by
        refine ⟨hθprop, m, FinAlg.mem_clone_iff.mpr hm_term, fun x y _ _ => ?_⟩
        have hm_eval : ∀ u : Fin 3 → C,
            eU (Quotient.mk θU.toSetoid (eC (mC u))) =
              FinAlg.majBoolOp (fun i => eU (Quotient.mk θU.toSetoid (eC (u i)))) := by
          intro u
          have h1 : mU (fun i => eC (u i)) = eC (mC u) := Subtype.ext (hmC_eq (fun i => eC (u i)))
          have h2 := congrArg eU (hmU_eq (fun i => eC (u i)))
          rw [h1] at h2
          simpa [eU.apply_symm_apply] using h2.symm
        have hmaj_rel : ∀ u : Fin 3 →
          C, (u 0 = x ∧ u 1 = x ∨ u 0 = x ∧ u 2 = x ∨ u 1 = x ∧ u 2 = x) →
            θ.rel ⟨m (fun i => (u i).1),
              (𝒜.sg_isSubuniverse _).termOp hm_term (fun i => (u i).2)⟩ x := by
          intro u hu
          have hval : (⟨m (fun i => (u i).1),
              (𝒜.sg_isSubuniverse _).termOp hm_term (fun i => (u i).2)⟩ : C) = mC u :=
            Subtype.ext (hm_eq u).symm
          rw [hval]
          change θU.rel (eC (mC u)) (eC x)
          apply @Quotient.exact _ θU.toSetoid
          apply eU.injective
          rw [hm_eval u]
          let bx := eU (Quotient.mk θU.toSetoid (eC x))
          let b0 := eU (Quotient.mk θU.toSetoid (eC (u 0)))
          let b1 := eU (Quotient.mk θU.toSetoid (eC (u 1)))
          let b2 := eU (Quotient.mk θU.toSetoid (eC (u 2)))
          change ((b0 && b1) || (b0 && b2) || (b1 && b2)) = bx
          rcases hu with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
          · have hb0 : b0 = bx := congrArg (fun z => eU (Quotient.mk θU.toSetoid (eC z))) h0
            have hb1 : b1 = bx := congrArg (fun z => eU (Quotient.mk θU.toSetoid (eC z))) h1
            rw [hb0, hb1]; cases bx <;> cases b2 <;> decide
          · have hb0 : b0 = bx := congrArg (fun z => eU (Quotient.mk θU.toSetoid (eC z))) h0
            have hb2 : b2 = bx := congrArg (fun z => eU (Quotient.mk θU.toSetoid (eC z))) h2
            rw [hb0, hb2]; cases bx <;> cases b1 <;> decide
          · have hb1 : b1 = bx := congrArg (fun z => eU (Quotient.mk θU.toSetoid (eC z))) h1
            have hb2 : b2 = bx := congrArg (fun z => eU (Quotient.mk θU.toSetoid (eC z))) h2
            rw [hb1, hb2]; cases bx <;> cases b0 <;> decide
        have hθ_congr : ∀ {u v w : 𝒜.sgPair a b}, u.1 = v.1 → θ.rel v w → θ.rel u w :=
          fun h hr => Subtype.ext h ▸ hr
        exact ⟨hθ_congr (by dsimp only; congr 1; funext i; fin_cases i <;> rfl)
            (hmaj_rel ![x, x, y] (Or.inl ⟨rfl, rfl⟩)),
          hθ_congr (by dsimp only; congr 1; funext i; fin_cases i <;> rfl)
            (hmaj_rel ![x, y, x] (Or.inr (Or.inl ⟨rfl, rfl⟩))),
          hθ_congr (by dsimp only; congr 1; funext i; fin_cases i <;> rfl)
            (hmaj_rel ![y, x, x] (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
      refine ⟨θ, hθ_wit, fun x => ?_⟩
      rw [hθ_iff bC x]
      exact ⟨fun h => h.elim And.right (fun h => (h.1 hbD).elim), fun hx => Or.inl ⟨hbD, hx⟩⟩

/-- Proposition 5.14 (`prop:thin_semilattice`): if `(a, b)` is a minimal semilattice edge in a
finite idempotent minimal Taylor algebra `𝒜`, then `{a, b}` is a subuniverse of `𝒜` (so
`Sg_𝒜(a, b) = {a, b}` and the witnessing congruence is `⊥`). -/
theorem prop_thin_semilattice {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {a b : A} (hmin : 𝒜.IsMinimalSemilatticeEdge a b) :
    𝒜.IsSubuniverse ({a, b} : Set A) ∧ 𝒜.sgPair a b = {a, b} ∧
      ∀ θ : (𝒜.sgPairAlg a b).Congruence, 𝒜.IsSemilatticeEdgeWitness a b θ →
        θ = FinAlg.Congruence.bot (𝒜.sgPairAlg a b) := by
  obtain ⟨θ, hθwit, hθmin⟩ := hmin
  let ℰ := 𝒜.sgPairAlg a b
  have hℰid : ℰ.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
  have hℰMT : ℰ.IsMinimalTaylor :=
    prop_MinimalVariety_restrict hid hMT (𝒜.sg_isSubuniverse {a, b})
  obtain ⟨⟨e, hea, heb, hec⟩, _, huniq⟩ := thm_minimaledgesquotients_semilattice hid hMT hθwit
  -- `b/θ` 2-absorbs `ℰ`!
  let bE : 𝒜.sgPair a b := ⟨b, 𝒜.right_mem_sgPair a b⟩
  let aE : 𝒜.sgPair a b := ⟨a, 𝒜.left_mem_sgPair a b⟩
  have hb_abs2 : ℰ.Absorbs 2 (θ.block bE) := by
    have hor_in : orBoolOp ∈ ((ℰ.quotient θ).clone.mapEquiv e).ops 2 := by
      rw [hec]; exact (FinAlg.ofOp (by decide : 0 < 2) orBoolOp).interp_mem_clone PUnit.unit
    obtain ⟨fE, hfE_term, hfE_eq⟩ :=
      (FinAlg.termOp_quotient_iff θ).mp (FinAlg.mem_clone_iff.mp hor_in)
    refine ⟨θ.block_isSubuniverse hℰid bE, fE, FinAlg.mem_clone_iff.mpr hfE_term, fun x hx => ?_⟩
    apply @Quotient.exact _ θ.toSetoid
    apply e.injective
    have h1 : e (Quotient.mk θ.toSetoid (fE x)) =
        orBoolOp (fun i => e (Quotient.mk θ.toSetoid (x i))) := by
      have hf := congrArg e (hfE_eq x)
      simpa [e.apply_symm_apply] using hf.symm
    rw [h1]
    change e (𝒜.sgPairRight a b θ) = orBoolOp (fun i => e (Quotient.mk θ.toSetoid (x i)))
    rw [heb]
    rcases hx 0 1 (by decide) with h0 | h1'
    · have he0 : e (Quotient.mk θ.toSetoid (x 0)) = true :=
        (congrArg e (Quotient.sound (θ.iseqv.symm h0))).trans heb
      change true = (e (Quotient.mk θ.toSetoid (x 0)) || e (Quotient.mk θ.toSetoid (x 1)))
      rw [he0]; rfl
    · have he1 : e (Quotient.mk θ.toSetoid (x 1)) = true :=
        (congrArg e (Quotient.sound (θ.iseqv.symm h1'))).trans heb
      change true = (e (Quotient.mk θ.toSetoid (x 0)) || e (Quotient.mk θ.toSetoid (x 1)))
      rw [he1]; simp
  have ha_not_blk : aE ∉ θ.block bE := fun hab => by
    have h : e (𝒜.sgPairLeft a b θ) = true := (congrArg e (Quotient.sound hab)).symm.trans heb
    rw [hea] at h; exact Bool.false_ne_true h
  obtain ⟨b', hb'blk, _, hsg_E⟩ :=
    (prop_inside_abs hℰid hℰMT ⟨bE, θ.iseqv.refl bE⟩ ha_not_blk).1 hb_abs2
  have hsg_ab' : 𝒜.sgPair a b'.1 = 𝒜.sgPair a b := hθmin.2 aE b' (θ.iseqv.refl aE) hb'blk
  have hsub_ab' : 𝒜.sgPair a b'.1 = {a, b'.1} := by
    have h1 : Subtype.val '' (ℰ.sgPair aE b') = {a, b'.1} := by
      rw [hsg_E]; ext z; simp [aE]
    have h2 : Subtype.val '' (ℰ.sgPair aE b') = 𝒜.sgPair a b'.1 := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        have hS : ℰ.IsSubuniverse {u : 𝒜.sgPair a b | u.1 ∈ 𝒜.sgPair a b'.1} := fun s xs hxs =>
          (𝒜.sg_isSubuniverse {a, b'.1}) s (fun i => (xs i).1) hxs
        exact ℰ.sg_min hS (by
          rintro u (hu | hu)
          · subst u; exact 𝒜.left_mem_sgPair a b'.1
          · subst u; exact 𝒜.right_mem_sgPair a b'.1) hw
      · intro hz
        let S' : Set A := Subtype.val '' (ℰ.sgPair aE b')
        have hS'sub : 𝒜.IsSubuniverse S' := fun s xs hxs => by
          choose ys hys hyE using hxs
          refine ⟨ℰ.interp s ys, (ℰ.sg_isSubuniverse _) s ys hys, ?_⟩
          change 𝒜.interp s (fun i => (ys i).1) = 𝒜.interp s xs
          congr 1; funext i; exact hyE i
        exact 𝒜.sg_min hS'sub (by
          rintro u (hu | hu)
          · subst u; exact ⟨aE, ℰ.left_mem_sgPair aE b', rfl⟩
          · subst u; exact ⟨b', ℰ.right_mem_sgPair aE b', rfl⟩) hz
    exact h2.symm.trans h1
  have hb_in : b ∈ ({a, b'.1} : Set A) := hsub_ab' ▸ hsg_ab'.symm ▸ 𝒜.right_mem_sgPair a b
  have hba_ne : b ≠ a := fun he => ha_not_blk (by
    have : aE = bE := Subtype.ext he.symm
    rw [this]; exact θ.iseqv.refl bE)
  have hbb' : b = b'.1 := hb_in.resolve_left hba_ne
  have hsg_eq : 𝒜.sgPair a b = {a, b} := by rw [← hsg_ab', hsub_ab', ← hbb']
  have hsub : 𝒜.IsSubuniverse ({a, b} : Set A) := hsg_eq ▸ 𝒜.sg_isSubuniverse {a, b}
  have hθbot : θ = FinAlg.Congruence.bot (𝒜.sgPairAlg a b) := by
    ext x y
    constructor
    · intro hxy
      by_contra hne
      have hx2 : x.1 ∈ ({a, b} : Set A) := hsg_eq ▸ x.2
      have hy2 : y.1 ∈ ({a, b} : Set A) := hsg_eq ▸ y.2
      rcases hx2 with hx | hx <;> rcases hy2 with hy | hy
      · exact hne (Subtype.ext (hx.trans hy.symm))
      · have hxa : x = aE := Subtype.ext hx
        have hyb : y = bE := Subtype.ext hy
        rw [hxa, hyb] at hxy; exact ha_not_blk (θ.iseqv.symm hxy)
      · have hxb : x = bE := Subtype.ext hx
        have hya : y = aE := Subtype.ext hy
        rw [hxb, hya] at hxy; exact ha_not_blk hxy
      · exact hne (Subtype.ext (hx.trans hy.symm))
    · intro h; rw [h]; exact θ.iseqv.refl y
  exact ⟨hsub, hsg_eq, fun γ hγ => (huniq γ hγ).trans hθbot⟩

end

end Papers.arxiv_2104_11808

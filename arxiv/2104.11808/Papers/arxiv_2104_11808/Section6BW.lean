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

public import Papers.arxiv_2104_11808.Section6BWDefs

import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.Section6BWAbs
import Papers.arxiv_2104_11808.Section6PC
import Papers.arxiv_2104_11808.Section6Inter
import Papers.arxiv_2104_11808.CyclicTerms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Section 6 (Part 4f): Case 4 (Maximal PC Congruences) and Width `(2, 3)` for `a`-Free Algebras

This module completes the proof that every finite idempotent `a`-free algebra has width `(2, 3)`
(and hence bounded width):
- `shrink_pc_case4`: when all domains `D v` and constraint relations `R c` are `3`-absorption-free
  and some domain `D v₀` is nontrivial, fixing a compatible class across the walk-linked component
  of maximal polynomially complete quotients yields a strictly smaller `Good` sub-instance;
- `hasWidth_2_3_of_isAFree` and `hasBoundedWidth_of_isAFree`: Theorem 6.1 `(i) → (iv)`.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

namespace Papers.arxiv_2104_11808

universe u v w

public section

/-! ### Helper: Flattening a Closed `CWalk` into Indexed Steps -/

private structure FlatWalk {N M : ℕ} (scope : Fin M → Finset (Fin N)) (v : Fin N) where
  len : ℕ
  vert : Fin (len + 1) → Fin N
  hstart : vert 0 = v
  hend : vert (Fin.last len) = v
  edgeC : Fin len → Fin M
  hu : ∀ k : Fin len, vert k.castSucc ∈ scope (edgeC k)
  hv : ∀ k : Fin len, vert k.succ ∈ scope (edgeC k)

private def flattenWalk {N M : ℕ} {scope : Fin M → Finset (Fin N)} :
    ∀ {u w : Fin N}, CWalk scope u w →
      Σ (L : ℕ) (vert : Fin (L + 1) → Fin N) (edgeC : Fin L → Fin M),
        PLift (vert 0 = u ∧ vert (Fin.last L) = w ∧
          (∀ k : Fin L, vert k.castSucc ∈ scope (edgeC k)) ∧
          (∀ k : Fin L, vert k.succ ∈ scope (edgeC k)))
  | u, _, .nil _ => ⟨0, fun _ => u, Fin.elim0, ⟨rfl, rfl, fun k => k.elim0, fun k => k.elim0⟩⟩
  | u, _, .cons c hu hv rest =>
    let ⟨L, vert, edgeC, ⟨h0, hL, hru, hrv⟩⟩ := flattenWalk rest
    ⟨L + 1, Fin.cons u vert, Fin.cons c edgeC,
      ⟨rfl, by simpa using hL,
       fun k => Fin.cases (by simpa using hu) (fun j => by simpa using hru j) k,
       fun k => Fin.cases (by simpa [h0] using hv) (fun j => by simpa using hrv j) k⟩⟩

/-- Sub-walk along indices `a, a+1, ..., b` (`a ≤ b ≤ L`) of a flattened walk. -/
private def subWalk {N M : ℕ} {scope : Fin M → Finset (Fin N)} {L : ℕ}
    (vert : Fin (L + 1) → Fin N) (edgeC : Fin L → Fin M)
    (hu : ∀ k : Fin L, vert k.castSucc ∈ scope (edgeC k))
    (hv : ∀ k : Fin L, vert k.succ ∈ scope (edgeC k)) :
    ∀ (d a : ℕ) (h : a + d ≤ L),
      CWalk scope (vert ⟨a, by omega⟩) (vert ⟨a + d, by omega⟩)
  | 0, a, _ => .nil _
  | d + 1, a, h =>
    have hk : a < L := by omega
    have h1 : vert ⟨a + 1, by omega⟩ = vert (⟨a, hk⟩ : Fin L).succ := rfl
    have h2 : vert ⟨a + 1 + d, by omega⟩ = vert ⟨a + (d + 1), by omega⟩ :=
      congrArg vert (Fin.ext (by dsimp only; omega))
    .cons (edgeC ⟨a, hk⟩) (hu ⟨a, hk⟩) (hv ⟨a, hk⟩)
      (h1 ▸ (h2 ▸ subWalk vert edgeC hu hv d (a + 1) (by omega)))

private theorem walkRel_eq_rec_left {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    {u₁ u₂ w : Fin N} (h : u₁ = u₂) (γ : CWalk scope u₁ w) :
    walkRel D R (h ▸ γ) = walkRel D R γ := by subst h; rfl

private theorem walkRel_eq_rec_right {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    {u w₁ w₂ : Fin N} (h : w₁ = w₂) (γ : CWalk scope u w₁) :
    walkRel D R (h ▸ γ) = walkRel D R γ := by subst h; rfl

private theorem flattenWalk_walkRel {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hRdom : ∀ c, ∀ f ∈ R c, ∀ v : scope c, f v ∈ D v.1) :
    ∀ {u w : Fin N} (γ : CWalk scope u w) (p : A × A),
      p ∈ walkRel D R γ ↔
        let ⟨L, vert, edgeC, ⟨_, _, hu, hv⟩⟩ := flattenWalk γ
        ∃ x : Fin (L + 1) → A, x 0 = p.1 ∧ x (Fin.last L) = p.2 ∧
          (∀ i : Fin (L + 1), x i ∈ D (vert i)) ∧
          (∀ k : Fin L, (x k.castSucc, x k.succ) ∈ stepRel R (edgeC k) (hu k) (hv k)) := by
  intro u w γ
  induction γ with
  | nil u =>
    rintro ⟨a, b⟩
    rw [mem_walkRel_nil_iff]
    simp only [flattenWalk]
    constructor
    · rintro ⟨hEq, ha⟩
      have hab : a = b := hEq
      exact ⟨fun _ => a, rfl, hab, fun _ => ha, fun k => k.elim0⟩
    · rintro ⟨x, hx0, hxL, hxD, _⟩
      exact ⟨hx0.symm.trans hxL, hx0 ▸ hxD 0⟩
  | @cons u' v' w' c hu hv rest ih =>
    rintro ⟨a, b⟩
    have hcons : ∀ {L : ℕ} {vert : Fin (L + 1) → Fin N} {edgeC : Fin L → Fin M}
        {h0 : vert 0 = v'} {hL : vert (Fin.last L) = w'}
        {hru : ∀ k : Fin L, vert k.castSucc ∈ scope (edgeC k)}
        {hrv : ∀ k : Fin L, vert k.succ ∈ scope (edgeC k)}
        (hu' : ∀ k : Fin (L + 1),
          (Fin.cons u' vert : Fin (L + 2) → Fin N) k.castSucc ∈
            scope ((Fin.cons c edgeC : Fin (L + 1) → Fin M) k))
        (hv' : ∀ k : Fin (L + 1),
          (Fin.cons u' vert : Fin (L + 2) → Fin N) k.succ ∈
            scope ((Fin.cons c edgeC : Fin (L + 1) → Fin M) k)),
        flattenWalk rest = ⟨L, vert, edgeC, ⟨h0, hL, hru, hrv⟩⟩ →
        ((a, b) ∈ walkRel D R (.cons c hu hv rest) ↔
          ∃ x : Fin (L + 1 + 1) → A, x 0 = a ∧ x (Fin.last (L + 1)) = b ∧
            (∀ i : Fin (L + 1 + 1), x i ∈ D ((Fin.cons u' vert : Fin (L + 2) → Fin N) i)) ∧
            (∀ k : Fin (L + 1), (x k.castSucc, x k.succ) ∈
              stepRel R ((Fin.cons c edgeC : Fin (L + 1) → Fin M) k) (hu' k) (hv' k))) := by
      intro L vert edgeC h0 hL hru hrv hu' hv' hflat
      have ih'' : ∀ p : A × A, p ∈ walkRel D R rest ↔
          ∃ x : Fin (L + 1) → A, x 0 = p.1 ∧ x (Fin.last L) = p.2 ∧
            (∀ i : Fin (L + 1), x i ∈ D (vert i)) ∧
            (∀ k : Fin L, (x k.castSucc, x k.succ) ∈
              stepRel R (edgeC k) (hru k) (hrv k)) := fun p => by
        have h := ih p
        rw [hflat] at h
        exact h
      rw [mem_walkRel_cons_iff]
      constructor
      · rintro ⟨m, hstep, hrest⟩
        obtain ⟨x, hx0, hxL, hxD, hxstep⟩ := (ih'' (m, b)).mp hrest
        have haD : a ∈ D u' := by
          obtain ⟨f, hf, hfu, _⟩ := hstep
          have hfu' : f ⟨u', hu⟩ = a := hfu
          exact hfu' ▸ hRdom c f hf ⟨u', hu⟩
        refine ⟨Fin.cons a x, rfl, by simpa using hxL,
          fun i => Fin.cases haD (fun j => hxD j) i, fun k => Fin.cases ?_ (fun j => hxstep j) k⟩
        obtain ⟨f, hf, hf1, hf2⟩ := hstep
        refine ⟨f, hf, hf1, ?_⟩
        change f ⟨vert 0, hv' 0⟩ = x 0
        rw [hx0, show (⟨vert 0, hv' 0⟩ : scope c) = ⟨v', hv⟩ from Subtype.ext h0]
        exact hf2
      · rintro ⟨x, hx0, hxL, hxD, hxstep⟩
        refine ⟨x 1, ?_, (ih'' (x 1, b)).mpr ⟨fun j => x j.succ, rfl, by simpa using hxL,
          fun j => hxD j.succ, fun k => hxstep k.succ⟩⟩
        obtain ⟨f, hf, hf1, hf2⟩ := hxstep 0
        refine ⟨f, hf, ?_, ?_⟩
        · change f ⟨u', hu⟩ = a
          rw [← hx0]
          exact hf1
        · exact (congrArg f (Subtype.ext h0.symm)).trans hf2
    rcases hflat : flattenWalk rest with ⟨L, vert, edgeC, ⟨h0, hL, hru, hrv⟩⟩
    have hstep := @hcons L vert edgeC h0 hL hru hrv
      (fun k => Fin.cases (by simpa using hu) (fun j => by simpa using hru j) k)
      (fun k => Fin.cases (by simpa [h0] using hv) (fun j => by simpa using hrv j) k) hflat
    dsimp only [flattenWalk]
    rw [hflat]
    exact hstep

private theorem subWalk_mem_of_seq {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    {L : ℕ} {vert : Fin (L + 1) → Fin N} {edgeC : Fin L → Fin M}
    (hu : ∀ k : Fin L, vert k.castSucc ∈ scope (edgeC k))
    (hv : ∀ k : Fin L, vert k.succ ∈ scope (edgeC k))
    {x : Fin (L + 1) → A} (hxD : ∀ i, x i ∈ D (vert i))
    (hxstep : ∀ k : Fin L, (x k.castSucc, x k.succ) ∈ stepRel R (edgeC k) (hu k) (hv k)) :
    ∀ (d a : ℕ) (h : a + d ≤ L),
      (x ⟨a, by omega⟩, x ⟨a + d, by omega⟩) ∈ walkRel D R (subWalk vert edgeC hu hv d a h)
  | 0, a, _ => ⟨rfl, hxD ⟨a, by omega⟩⟩
  | d + 1, a, h => by
    have hk : a < L := by omega
    have ih := subWalk_mem_of_seq hu hv hxD hxstep d (a + 1) (by omega)
    dsimp only [subWalk]
    rw [mem_walkRel_cons_iff]
    refine ⟨x ⟨a + 1, by omega⟩, hxstep ⟨a, hk⟩, ?_⟩
    have h2 : vert ⟨a + 1 + d, by omega⟩ = vert ⟨a + (d + 1), by omega⟩ :=
      congrArg vert (Fin.ext (by dsimp only; omega))
    have h1 : vert ⟨a + 1, by omega⟩ = vert (⟨a, hk⟩ : Fin L).succ := rfl
    rw [walkRel_eq_rec_left h1, walkRel_eq_rec_right h2]
    have hxend : x ⟨a + 1 + d, by omega⟩ = x ⟨a + (d + 1), by omega⟩ :=
      congrArg x (Fin.ext (by dsimp only; omega))
    rwa [← hxend]

private theorem seq_of_subWalk_mem {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hRdom : ∀ c, ∀ f ∈ R c, ∀ v : scope c, f v ∈ D v.1)
    {L : ℕ} {vert : Fin (L + 1) → Fin N} {edgeC : Fin L → Fin M}
    (hu : ∀ k : Fin L, vert k.castSucc ∈ scope (edgeC k))
    (hv : ∀ k : Fin L, vert k.succ ∈ scope (edgeC k)) :
    ∀ (d a : ℕ) (h : a + d ≤ L) {p q : A},
      (p, q) ∈ walkRel D R (subWalk vert edgeC hu hv d a h) →
      ∃ y : Fin (d + 1) → A, y 0 = p ∧ y (Fin.last d) = q ∧
        (∀ j : Fin (d + 1), y j ∈ D (vert ⟨a + j.1, by omega⟩)) ∧
        (∀ k : Fin d,
          (y k.castSucc, y k.succ) ∈
            stepRel R (edgeC ⟨a + k.1, by omega⟩) (hu ⟨a + k.1, by omega⟩)
              (hv ⟨a + k.1, by omega⟩))
  | 0, a, _, p, q, hmem => by
    have hpq : p = q := hmem.1
    refine ⟨fun _ => p, rfl, hpq, fun j => ?_, fun k => k.elim0⟩
    have hj0 : a + j.1 = a := by omega
    convert hmem.2 using 2; exact congrArg vert (Fin.ext hj0)
  | d + 1, a, h, p, q, hmem => by
    have hk : a < L := by omega
    dsimp only [subWalk] at hmem
    rw [mem_walkRel_cons_iff] at hmem
    obtain ⟨m, hstep, hrest⟩ := hmem
    have h2 : vert ⟨a + 1 + d, by omega⟩ = vert ⟨a + (d + 1), by omega⟩ :=
      congrArg vert (Fin.ext (by dsimp only; omega))
    have h1 : vert ⟨a + 1, by omega⟩ = vert (⟨a, hk⟩ : Fin L).succ := rfl
    rw [walkRel_eq_rec_left h1, walkRel_eq_rec_right h2] at hrest
    obtain ⟨y, hy0, hyL, hyD, hystep⟩ := seq_of_subWalk_mem hRdom hu hv d (a + 1) (by omega) hrest
    have hpD : p ∈ D (vert ⟨a, by omega⟩) := by
      obtain ⟨f, hf, hfu, _⟩ := hstep
      have hfu' : f ⟨vert (⟨a, hk⟩ : Fin L).castSucc, hu ⟨a, hk⟩⟩ = p := hfu
      exact hfu' ▸ hRdom _ f hf ⟨_, hu ⟨a, hk⟩⟩
    have hstep_congr : ∀ {k₁' k₂' : Fin L} {a₁ b₁ : A}, k₁' = k₂' →
        (a₁, b₁) ∈ stepRel R (edgeC k₁') (hu k₁') (hv k₁') →
        (a₁, b₁) ∈ stepRel R (edgeC k₂') (hu k₂') (hv k₂') := by
      rintro _ _ _ _ rfl h; exact h
    refine ⟨Fin.cons p y, rfl, by simpa using hyL, fun j => ?_, fun k => ?_⟩
    · refine Fin.cases ?_ (fun j' => ?_) j
      · exact hpD
      · have hveq : vert ⟨a + 1 + j'.1, by omega⟩ = vert ⟨a + j'.succ.1, by omega⟩ :=
          congrArg vert (Fin.ext (by simp; omega))
        exact hveq ▸ hyD j'
    · refine Fin.cases ?_ (fun k' => ?_) k
      · simpa [hy0] using hstep
      · exact hstep_congr (Fin.ext (by simp; omega)) (hystep k')

/-! ### Case 4: Maximal PC Congruences Reduction (`shrink_pc_case4`) -/

/-- Case 4: if all domains `D v` and all constraint relations `R c` are `3`-absorption-free, and
some `D v₀` is nontrivial, then `(D, R)` shrinks to a strictly smaller `Good` sub-instance. -/
theorem shrink_pc_case4 {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hA : 𝒜.IsAFree)
    {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hG : Good 𝒜 scope D R)
    (hD3 : ∀ v, (𝒜.restrict (D v) (hG.hDsub v)).IsAbs3Free)
    (hR3 : ∀ c, ((𝒜.pow (scope c)).restrict (R c) (hG.hRsub c)).IsAbs3Free)
    (v₀ : Fin N) (hnt₀ : Nontrivial (D v₀)) :
    ∃ (D' : Fin N → Set A) (R' : ∀ c : Fin M, Set (scope c → A)),
      Good 𝒜 scope D' R' ∧ (∀ v, D' v ⊆ D v) ∧ (∀ c, R' c ⊆ R c) ∧ D' v₀ ≠ D v₀ := by
  classical
  have hAT : 𝒜.IsTaylor := isTaylor_of_isAFree hid hA
  obtain ⟨p, hp1, tc, htc_clo, htc_cyc⟩ := (thm_cyclic hid).1.mp hAT
  obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htc_clo)
  have hcycA : IsCyclic (τ.eval 𝒜) := hτ.symm ▸ htc_cyc
  let 𝒟 : ∀ v : Fin N, FinAlg σ (D v) := fun v => 𝒜.restrict (D v) (hG.hDsub v)
  have hDid : ∀ v, (𝒟 v).IsIdempotent := fun v s x => Subtype.ext (hid s x.1)
  have hDA : ∀ v, (𝒟 v).IsAFree := fun v => isAFree_restrict (hG.hDsub v) hA
  have hcycD : ∀ v, IsCyclic (τ.eval (𝒟 v)) := fun v => τ.isCyclic_restrict (hG.hDsub v) hcycA
  -- Pick a maximal congruence `θ₀` on `𝒟 v₀`.
  have hbot_prop : (FinAlg.Congruence.bot (𝒟 v₀)).IsProper := fun htop => by
    obtain ⟨x, y, hne⟩ := hnt₀
    have h : (FinAlg.Congruence.bot (𝒟 v₀)).rel x y := by rw [htop]; trivial
    exact hne h
  obtain ⟨θ₀, _, hθ₀max⟩ := (𝒟 v₀).exists_maximal_congruence (FinAlg.Congruence.bot (𝒟 v₀))
    hbot_prop
  -- Define the finite type of maximal congruence factors `(v, θ)`.
  let Factor := {f : Σ v : Fin N, (𝒟 v).Congruence // f.2.IsMaximal}
  have hFinCong : ∀ v, Finite ((𝒟 v).Congruence) := fun v =>
    Finite.of_injective (fun θ : (𝒟 v).Congruence => θ.rel)
      (fun _ _ h => FinAlg.Congruence.ext h)
  have : ∀ v, Finite ((𝒟 v).Congruence) := hFinCong
  have : Finite Factor := Subtype.finite
  let Q : Factor → Type v := fun f => Quotient f.1.2.toSetoid
  let 𝒬 : ∀ f : Factor, FinAlg σ (Q f) := fun f => (𝒟 f.1.1).quotient f.1.2
  have hQid : ∀ f, (𝒬 f).IsIdempotent := fun f => (𝒟 f.1.1).quotient_idempotent (hDid f.1.1) f.1.2
  have hQsimp : ∀ f, (𝒬 f).IsSimple := fun f => (𝒟 f.1.1).quotient_isSimple_of_isMaximal f.2
  have hQ3 : ∀ f, (𝒬 f).IsAbs3Free := fun f => isAbs3Free_quotient f.1.2 (hD3 f.1.1)
  have hQpc : ∀ f, (𝒬 f).IsPolynomiallyComplete := fun f =>
    isPolynomiallyComplete_quotient_of_isMaximal (hDid f.1.1) (hDA f.1.1) (hD3 f.1.1) f.2
  have hQT : ∀ f, (𝒬 f).IsTaylor := fun f =>
    isTaylor_of_isAFree (hQid f) (isAFree_quotient f.1.2 (hDA f.1.1))
  have hcycQ : ∀ f, IsCyclic (τ.eval (𝒬 f)) := fun f =>
    τ.isCyclic_quotient f.1.2 (hcycD f.1.1)
  -- Quotient walk relation between two factors.
  let QWalkRel (f₁ f₂ : Factor) (γ : CWalk scope f₁.1.1 f₂.1.1) : Set (Q f₁ × Q f₂) :=
    {z | ∃ (x : D f₁.1.1) (y : D f₂.1.1), (x.1, y.1) ∈ walkRel D R γ ∧
      Quotient.mk f₁.1.2.toSetoid x = z.1 ∧ Quotient.mk f₂.1.2.toSetoid y = z.2}
  have hQWalk_sub : ∀ f₁ f₂ γ, ((𝒬 f₁).prod (𝒬 f₂)).IsSubuniverse (QWalkRel f₁ f₂ γ) := by
    intro f₁ f₂ γ s zs hzs
    choose xs ys hxy hx hy using hzs
    refine ⟨(𝒟 f₁.1.1).interp s xs, (𝒟 f₂.1.1).interp s ys,
      walkRel_isSubuniverse hG.hDsub hG.hRsub γ s (fun i => ((xs i).1, (ys i).1)) hxy, ?_, ?_⟩
    · change Quotient.mk _ _ = (𝒬 f₁).interp s _
      rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hx i
    · change Quotient.mk _ _ = (𝒬 f₂).interp s _
      rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hy i
  have hQWalk_sd : ∀ f₁ f₂ γ, IsSubdirect₂ (QWalkRel f₁ f₂ γ) := fun f₁ f₂ γ =>
    ⟨fun q₁ => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨y, hyD, hxy⟩ := (walkRel_subdirect hG.h1min hG.hRdom γ).1 x.1 x.2
      exact ⟨Quotient.mk _ ⟨y, hyD⟩, x, ⟨y, hyD⟩, hxy, rfl, rfl⟩,
     fun q₂ => by
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
      obtain ⟨x, hxD, hxy⟩ := (walkRel_subdirect hG.h1min hG.hRdom γ).2 y.1 y.2
      exact ⟨Quotient.mk _ ⟨x, hxD⟩, ⟨x, hxD⟩, y, hxy, rfl, rfl⟩⟩
  have hqwalk_iso : ∀ {f₁ f₂ : Factor} {γ : CWalk scope f₁.1.1 f₂.1.1},
      QWalkRel f₁ f₂ γ ≠ Set.univ →
      ∃ φ : (𝒬 f₁).Hom (𝒬 f₂), Function.Bijective φ.toFun ∧
        ∀ q₁ q₂, (q₁, q₂) ∈ QWalkRel f₁ f₂ γ ↔ φ.toFun q₁ = q₂ := by
    intro f₁ f₂ γ hprop
    obtain ⟨φ, hsurj, hiff⟩ := exists_hom_of_proper_subdirect_simple (hQid f₁) (hQid f₂)
      (hQT f₂) (hQ3 f₁) (hQ3 f₂) (hQsimp f₂) (hQWalk_sub f₁ f₂ γ) (hQWalk_sd f₁ f₂ γ) hprop
    have hinj : Function.Injective φ.toFun := by
      rcases (hQsimp f₁).2 φ.ker with hbot | htop
      · intro a b hab; have h : φ.ker.rel a b := hab; rw [hbot] at h; exact h
      · exfalso; obtain ⟨y₁, y₂, hne⟩ := (hQsimp f₂).1
        obtain ⟨x₁, rfl⟩ := hsurj y₁; obtain ⟨x₂, rfl⟩ := hsurj y₂
        have h : φ.ker.rel x₁ x₂ := by rw [htop]; trivial
        exact hne h
    exact ⟨φ, ⟨hinj, hsurj⟩, hiff⟩
  have hqwalk_unique : ∀ {f₁ f₂ : Factor} {γ₁ γ₂ : CWalk scope f₁.1.1 f₂.1.1}
      {φ₁ φ₂ : (𝒬 f₁).Hom (𝒬 f₂)},
      (∀ q₁ q₂, (q₁, q₂) ∈ QWalkRel f₁ f₂ γ₁ ↔ φ₁.toFun q₁ = q₂) →
      (∀ q₁ q₂, (q₁, q₂) ∈ QWalkRel f₁ f₂ γ₂ ↔ φ₂.toFun q₁ = q₂) →
      ∀ q, φ₁.toFun q = φ₂.toFun q := by
    intro f₁ f₂ γ₁ γ₂ φ₁ φ₂ h1 h2 q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hcyc := hG.hcyc f₁.1.1 (γ₁.append γ₂.rev) x.1 x.2
    rw [walkRel_append hG.hRdom, walkRel_rev hG.hRdom] at hcyc
    obtain ⟨y, hy1, hy2⟩ := hcyc
    have hyD : y ∈ D f₂.1.1 := (walkRel_dom hG.hRdom γ₁ hy1).2
    have e1 : φ₁.toFun (Quotient.mk _ x) = Quotient.mk _ ⟨y, hyD⟩ :=
      (h1 _ _).mp ⟨x, ⟨y, hyD⟩, hy1, rfl, rfl⟩
    have e2 : φ₂.toFun (Quotient.mk _ x) = Quotient.mk _ ⟨y, hyD⟩ :=
      (h2 _ _).mp ⟨x, ⟨y, hyD⟩, hy2, rfl, rfl⟩
    exact e1.trans e2.symm
  -- Helper: a surjective hom `ψ : 𝒟 v → 𝒬 f` has maximal kernel `ψ.ker`.
  have hker_max : ∀ {v : Fin N} {f : Factor} (ψ : (𝒟 v).Hom (𝒬 f)),
      Function.Surjective ψ.toFun → ψ.ker.IsMaximal := by
    intro v f ψ hsurj
    refine ⟨fun htop => ?_, fun η hlt => ?_⟩
    · obtain ⟨q₁, q₂, hne⟩ := (hQsimp f).1
      obtain ⟨x₁, rfl⟩ := hsurj q₁; obtain ⟨x₂, rfl⟩ := hsurj q₂
      have h : ψ.ker.rel x₁ x₂ := by rw [htop]; trivial
      exact hne h
    · let ηQ : (𝒬 f).Congruence :=
        { rel := fun a b => ∀ x y : D v, ψ.toFun x = a → ψ.toFun y = b → η.rel x y
          iseqv := ⟨fun _ x y hx hy => hlt.1 x y (hx.trans hy.symm),
            fun h x y hx hy => η.iseqv.symm (h y x hy hx),
            fun {a b c} h12 h23 x z hx hz => by
              obtain ⟨y, hy⟩ := hsurj b; exact η.iseqv.trans (h12 x y hx hy) (h23 y z hy hz)⟩
          compat := fun s as bs hab x y hx hy => by
            choose xs hxs using fun i => hsurj (as i)
            choose ys hys using fun i => hsurj (bs i)
            have h1 : η.rel x ((𝒟 v).interp s xs) := hlt.1 x _ (hx.trans (by
              rw [ψ.map_interp]; congr 1; funext i; exact (hxs i).symm))
            have h2 : η.rel ((𝒟 v).interp s xs) ((𝒟 v).interp s ys) :=
              η.compat s xs ys (fun i => hab i (xs i) (ys i) (hxs i) (hys i))
            have h3' : ψ.toFun ((𝒟 v).interp s ys) = (𝒬 f).interp s bs := by
              rw [ψ.map_interp]; congr 1; funext i; exact hys i
            have h3 : η.rel ((𝒟 v).interp s ys) y := hlt.1 _ y (h3'.trans hy.symm)
            exact η.iseqv.trans h1 (η.iseqv.trans h2 h3) }
      rcases (hQsimp f).2 ηQ with hbot | htop
      · exfalso
        exact hlt.2 fun x y hxy => by
          have hq : ηQ.rel (ψ.toFun x) (ψ.toFun y) := fun x' y' hx' hy' =>
            η.iseqv.trans (hlt.1 x' x hx') (η.iseqv.trans hxy (hlt.1 y y' hy'.symm))
          rw [hbot] at hq; exact hq
      · exact FinAlg.Congruence.ext (funext₂ fun x y => propext ⟨fun _ => trivial, fun _ => by
          have hq : ηQ.rel (ψ.toFun x) (ψ.toFun y) := by rw [htop]; trivial
          exact hq x y rfl rfl⟩)
  -- Define component `InComp` of `f₀ := (v₀, θ₀)` and pinned target `qTarget`.
  let f₀ : Factor := ⟨⟨v₀, θ₀⟩, hθ₀max⟩
  let InComp (f : Factor) : Prop := ∃ γ : CWalk scope v₀ f.1.1, QWalkRel f₀ f γ ≠ Set.univ
  have hf₀_in : InComp f₀ := ⟨.nil v₀, fun hall => by
    obtain ⟨q₁, q₂, hne⟩ := (hQsimp f₀).1
    obtain ⟨x, y, ⟨hxy, _⟩, hx, hy⟩ := (Set.ext_iff.mp hall (q₁, q₂)).mpr trivial
    exact hne (hx.symm.trans ((congrArg (Quotient.mk _) (Subtype.ext hxy)).trans hy))⟩
  obtain ⟨d₀, hd₀⟩ := hG.hDne v₀
  let q₀ : Q f₀ := Quotient.mk f₀.1.2.toSetoid ⟨d₀, hd₀⟩
  have hex_phi : ∀ (f : Factor), InComp f →
      ∃ (γ : CWalk scope v₀ f.1.1) (φ : (𝒬 f₀).Hom (𝒬 f)), Function.Bijective φ.toFun ∧
        ∀ q₁ q₂, (q₁, q₂) ∈ QWalkRel f₀ f γ ↔ φ.toFun q₁ = q₂ := fun f ⟨γ, hprop⟩ =>
    let ⟨φ, hbij, hiff⟩ := hqwalk_iso hprop
    ⟨γ, φ, hbij, hiff⟩
  let qTarget (f : Factor) (hf : InComp f) : Q f :=
    (hex_phi f hf).choose_spec.choose.toFun q₀
  have hqTarget_spec : ∀ {f : Factor} (hf : InComp f) {γ : CWalk scope v₀ f.1.1}
      {φ : (𝒬 f₀).Hom (𝒬 f)},
      (∀ q₁ q₂, (q₁, q₂) ∈ QWalkRel f₀ f γ ↔ φ.toFun q₁ = q₂) →
      qTarget f hf = φ.toFun q₀ := fun {f} hf {γ} {φ} hiff =>
    hqwalk_unique (hex_phi f hf).choose_spec.choose_spec.2 hiff q₀
  have hqTarget_f0 : qTarget f₀ hf₀_in = q₀ := by
    refine hqTarget_spec hf₀_in (γ := .nil v₀) (φ := ⟨id, fun _ _ => rfl⟩) fun q₁ q₂ => ?_
    constructor
    · rintro ⟨x, y, ⟨hxy, _⟩, rfl, rfl⟩; exact congrArg (Quotient.mk _) (Subtype.ext hxy)
    · intro h; obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
      exact ⟨x, x, ⟨rfl, x.2⟩, rfl, h⟩
  -- Key compatibility: for any `f₁, f₂ ∈ InComp` and ANY walk `η : f₁.v → f₂.v`,
  -- `(qTarget f₁, qTarget f₂) ∈ QWalkRel f₁ f₂ η`.
  have hqTarget_compat : ∀ {f₁ f₂ : Factor} (h₁ : InComp f₁) (h₂ : InComp f₂)
      (η : CWalk scope f₁.1.1 f₂.1.1),
      (qTarget f₁ h₁, qTarget f₂ h₂) ∈ QWalkRel f₁ f₂ η := by
    intro f₁ f₂ h₁ h₂ η
    by_cases hfull : QWalkRel f₁ f₂ η = Set.univ
    · exact (Set.ext_iff.mp hfull _).mpr trivial
    · obtain ⟨ψ, _, hψiff⟩ := hqwalk_iso hfull
      obtain ⟨γ₁, φ₁, _, hφ₁⟩ := hex_phi f₁ h₁
      have hfwd : ∀ q₁ q₂, (q₁, q₂) ∈ QWalkRel f₀ f₂ (γ₁.append η) →
          ψ.toFun (φ₁.toFun q₁) = q₂ := by
        rintro q₁ q₂ ⟨x, z, hxz, rfl, rfl⟩
        rw [walkRel_append hG.hRdom] at hxz
        obtain ⟨y, hxy, hyz⟩ := hxz
        have hyD : y ∈ D f₁.1.1 := (walkRel_dom hG.hRdom γ₁ hxy).2
        have e1 : φ₁.toFun (Quotient.mk _ x) = Quotient.mk _ ⟨y, hyD⟩ :=
          (hφ₁ _ _).mp ⟨x, ⟨y, hyD⟩, hxy, rfl, rfl⟩
        have e2 : ψ.toFun (Quotient.mk _ ⟨y, hyD⟩) = Quotient.mk _ z :=
          (hψiff _ _).mp ⟨⟨y, hyD⟩, z, hyz, rfl, rfl⟩
        exact (congrArg ψ.toFun e1).trans e2
      have hprop2 : QWalkRel f₀ f₂ (γ₁.append η) ≠ Set.univ := fun hall => by
        have := (hQsimp f₂).1
        obtain ⟨q_bad, hqne⟩ := exists_ne (ψ.toFun (φ₁.toFun q₀))
        have hmem : (q₀, q_bad) ∈ QWalkRel f₀ f₂ (γ₁.append η) :=
          (Set.ext_iff.mp hall (q₀, q_bad)).mpr trivial
        exact hqne (hfwd q₀ q_bad hmem).symm
      obtain ⟨φ₂, _, hφ₂⟩ := hqwalk_iso hprop2
      have hφ₂_eq : φ₂.toFun q₀ = ψ.toFun (φ₁.toFun q₀) :=
        (hfwd q₀ (φ₂.toFun q₀) ((hφ₂ q₀ (φ₂.toFun q₀)).mpr rfl)).symm
      have ht1 : qTarget f₁ h₁ = φ₁.toFun q₀ := hqTarget_spec h₁ hφ₁
      have ht2 : qTarget f₂ h₂ = φ₂.toFun q₀ := hqTarget_spec h₂ hφ₂
      rw [hψiff, ht1, ht2, hφ₂_eq]
  -- Define shrunk domains `D'` and constraints `R'`.
  let D' : Fin N → Set A := fun v =>
    {a | ∃ ha : a ∈ D v, ∀ (θ : (𝒟 v).Congruence) (hmax : θ.IsMaximal)
      (hf : InComp ⟨⟨v, θ⟩, hmax⟩),
      Quotient.mk θ.toSetoid ⟨a, ha⟩ = qTarget ⟨⟨v, θ⟩, hmax⟩ hf}
  let R' : ∀ c : Fin M, Set (scope c → A) := fun c =>
    {g | g ∈ R c ∧ ∀ u : scope c, g u ∈ D' u.1}
  have hD'_sub_D : ∀ v, D' v ⊆ D v := fun _ _ ha => ha.1
  have hR'_sub_R : ∀ c, R' c ⊆ R c := fun _ _ hg => hg.1
  have hD'_sub : ∀ v, 𝒜.IsSubuniverse (D' v) := fun v s xs hxs => by
    have hxD : ∀ i, xs i ∈ D v := fun i => (hxs i).1
    refine ⟨hG.hDsub v s xs hxD, fun θ hmax hf => ?_⟩
    let f : Factor := ⟨⟨v, θ⟩, hmax⟩
    have h1 : Quotient.mk θ.toSetoid ⟨𝒜.interp s xs, hG.hDsub v s xs hxD⟩ =
        (𝒬 f).interp s (fun i => Quotient.mk θ.toSetoid ⟨xs i, hxD i⟩) :=
      (FinAlg.quotient_interp_mk (𝒟 v) θ s (fun i => ⟨xs i, hxD i⟩)).symm
    rw [h1]
    have h2 : (fun i => Quotient.mk θ.toSetoid ⟨xs i, hxD i⟩) = fun _ => qTarget f hf :=
      funext fun i => (hxs i).2 θ hmax hf
    rw [h2]
    exact hQid f s (qTarget f hf)
  have hR'_sub : ∀ c, (𝒜.pow (scope c)).IsSubuniverse (R' c) := fun c s gs hgs =>
    ⟨hG.hRsub c s gs (fun i => (hgs i).1),
     fun u => hD'_sub u.1 s (fun i => gs i u) (fun i => (hgs i).2 u)⟩
  have hD'_v0_ne : D' v₀ ≠ D v₀ := fun hall => by
    have := (hQsimp f₀).1
    obtain ⟨q₁, hqne⟩ := exists_ne q₀
    obtain ⟨x₁, hx₁⟩ := Quotient.exists_rep q₁
    have hmem : x₁.1 ∈ D' v₀ := hall.symm ▸ x₁.2
    have heq := hmem.2 θ₀ hθ₀max hf₀_in
    rw [hqTarget_f0] at heq
    exact hqne (hx₁.symm.trans heq)
  -- Key forcing lemma: any surjective hom `ψ : 𝒟 v → 𝒬 f` (`f ∈ InComp`) compatible with a walk
  -- `η : v → f.v` maps every `x ∈ D' v` to `qTarget f`.
  have hdom_forces_hom : ∀ {v : Fin N} {f : Factor} (hf : InComp f) (η : CWalk scope v f.1.1)
      (ψ : (𝒟 v).Hom (𝒬 f)), Function.Surjective ψ.toFun →
      (∀ (x : D v) (y : D f.1.1), (x.1, y.1) ∈ walkRel D R η →
        ψ.toFun x = Quotient.mk f.1.2.toSetoid y) →
      ∀ (x : D v), x.1 ∈ D' v → ψ.toFun x = qTarget f hf := by
    intro v f hf η ψ hsurj hcompat x hxD'
    let hmax' : ψ.ker.IsMaximal := hker_max ψ hsurj
    let f' : Factor := ⟨⟨v, ψ.ker⟩, hmax'⟩
    let qbar : Q f' → Q f := Quotient.lift ψ.toFun (fun _ _ h => h)
    have hqbar_inj : Function.Injective qbar := fun a b hab => by
      induction a using Quotient.ind with | _ u =>
      induction b using Quotient.ind with | _ w =>
      exact Quotient.sound hab
    have hrel : ∀ q₁ q₂, (q₁, q₂) ∈ QWalkRel f' f η → qbar q₁ = q₂ := by
      rintro q₁ q₂ ⟨u, y, huy, rfl, rfl⟩
      exact hcompat u y huy
    have hf'_in : InComp f' := by
      obtain ⟨γ, φ, _, hφ⟩ := hex_phi f hf
      refine ⟨γ.append η.rev, fun hall => ?_⟩
      obtain ⟨q₁, q₂, hne⟩ := (hQsimp f').1
      have hval : ∀ q : Q f', qbar q = φ.toFun q₀ := fun q => by
        obtain ⟨u₀, u', hu0u', hu0, hu'⟩ := (Set.ext_iff.mp hall (q₀, q)).mpr trivial
        rw [walkRel_append hG.hRdom, walkRel_rev hG.hRdom] at hu0u'
        obtain ⟨y, hy1, hy2⟩ := hu0u'
        have hyD : y ∈ D f.1.1 := (walkRel_dom hG.hRdom γ hy1).2
        have e1 : φ.toFun q₀ = Quotient.mk f.1.2.toSetoid ⟨y, hyD⟩ :=
          (hφ q₀ _).mp ⟨u₀, ⟨y, hyD⟩, hy1, hu0, rfl⟩
        have e2 : qbar q = Quotient.mk f.1.2.toSetoid ⟨y, hyD⟩ :=
          (congrArg qbar hu'.symm).trans (hcompat u' ⟨y, hyD⟩ hy2)
        exact e2.trans e1.symm
      exact hne (hqbar_inj ((hval q₁).trans (hval q₂).symm))
    have hqt := hrel _ _ (hqTarget_compat hf'_in hf η)
    have hx_eq : Quotient.mk ψ.ker.toSetoid x = qTarget f' hf'_in := hxD'.2 ψ.ker hmax' hf'_in
    calc ψ.toFun x = qbar (Quotient.mk ψ.ker.toSetoid x) := rfl
      _ = qbar (qTarget f' hf'_in) := congrArg qbar hx_eq
      _ = qTarget f hf := hqt
  -- Step 1: Every `D' v` is nonempty (via `mem_of_binary_compat` on `PUnit × ∏ Q`).
  have hD'_ne : ∀ v, (D' v).Nonempty := by
    intro v
    let Cv := {θ : (𝒟 v).Congruence // ∃ hmax : θ.IsMaximal, InComp ⟨⟨v, θ⟩, hmax⟩}
    have : Fintype Cv := Fintype.ofFinite Cv
    let m := Fintype.card Cv
    let e : Fin m ≃ Cv := (Fintype.equivFin Cv).symm
    let fav : Fin m → Factor := fun i => ⟨⟨v, (e i).1⟩, (e i).2.choose⟩
    let hfav : ∀ i, InComp (fav i) := fun i => (e i).2.choose_spec
    let 𝒫u : FinAlg σ PUnit.{v + 1} := ⟨fun _ _ => PUnit.unit⟩
    have hPu_id : 𝒫u.IsIdempotent := fun _ _ => rfl
    have hPu_3 : 𝒫u.IsAbs3Free := fun B ⟨⟨u, hu⟩, hprop⟩ _ => hprop (by
      ext x; simp only [Set.mem_univ, iff_true]; cases x; cases u; exact hu)
    let S : Set (PUnit.{v + 1} × (∀ i : Fin m, Q (fav i))) :=
      {z | ∃ x : D v, ∀ i : Fin m, Quotient.mk (e i).1.toSetoid x = z.2 i}
    have hS_sub : (𝒫u.prod (FinAlg.pi (fun i => 𝒬 (fav i)))).IsSubuniverse S := by
      intro s zs hzs
      choose xs hxs using hzs
      refine ⟨(𝒟 v).interp s xs, fun i => ?_⟩
      change Quotient.mk (e i).1.toSetoid ((𝒟 v).interp s xs) =
        (𝒬 (fav i)).interp s (fun r => (zs r).2 i)
      rw [← FinAlg.quotient_interp_mk]; congr 1; funext r; exact hxs r i
    have hmem := mem_of_binary_compat hPu_id hPu_3 hp1 τ m (Q := fun i => Q (fav i))
      (𝒬 := fun i => 𝒬 (fav i)) (fun i => hQid (fav i)) (fun i => hQpc (fav i))
      (fun i => hQsimp (fav i)) (fun i => hQ3 (fav i)) (fun i => hcycQ (fav i)) hS_sub
      (fun u => by
        obtain ⟨a, ha⟩ := hG.hDne v
        exact ⟨(u, fun i => Quotient.mk _ ⟨a, ha⟩), ⟨⟨a, ha⟩, fun _ => rfl⟩, rfl⟩)
      (fun i q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        exact ⟨(PUnit.unit, fun j => Quotient.mk _ x), ⟨x, fun _ => rfl⟩, rfl⟩)
      PUnit.unit (fun i => qTarget (fav i) (hfav i))
      (fun i => by
        obtain ⟨x, hx⟩ := Quotient.exists_rep (qTarget (fav i) (hfav i))
        exact ⟨(PUnit.unit, fun j => Quotient.mk _ x), ⟨x, fun _ => rfl⟩, rfl, hx⟩)
      (fun i j _ => by
        obtain ⟨x, y, hnil, hx, hy⟩ := hqTarget_compat (hfav i) (hfav j) (.nil v)
        have hxy : x = y := Subtype.ext hnil.1
        exact ⟨(PUnit.unit, fun k => Quotient.mk _ x), ⟨x, fun _ => rfl⟩, hx, hxy ▸ hy⟩)
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x.1, x.2, fun θ hmax hf => ?_⟩
    let cθ : Cv := ⟨θ, hmax, hf⟩
    have hgen : ∀ (p : Cv), p = cθ →
        Quotient.mk p.1.toSetoid x = qTarget ⟨⟨v, p.1⟩, p.2.choose⟩ p.2.choose_spec →
        Quotient.mk θ.toSetoid x = qTarget ⟨⟨v, θ⟩, hmax⟩ hf := by
      rintro _ rfl h; exact h
    exact hgen (e (e.symm cθ)) (e.apply_symm_apply cθ) (hx (e.symm cθ))
  -- Step 2: `1`-minimality of `(D', R')` (via `mem_of_binary_compat` on `𝒟 u₀.1 × ∏ Q`).
  have h1min' : ∀ (c : Fin M) (u₀ : scope c) (a : A), a ∈ D' u₀.1 → ∃ g ∈ R' c, g u₀ = a := by
    intro c u₀ a haD'
    let Fc := {p : Σ u : scope c, (𝒟 u.1).Congruence //
      ∃ hmax : p.2.IsMaximal, InComp ⟨⟨p.1.1, p.2⟩, hmax⟩}
    have : Fintype Fc := Fintype.ofFinite Fc
    let m := Fintype.card Fc
    let e : Fin m ≃ Fc := (Fintype.equivFin Fc).symm
    let fac : Fin m → Factor := fun i => ⟨⟨(e i).1.1.1, (e i).1.2⟩, (e i).2.choose⟩
    let hfac : ∀ i, InComp (fac i) := fun i => (e i).2.choose_spec
    let S : Set (D u₀.1 × (∀ i : Fin m, Q (fac i))) :=
      {z | ∃ g, ∃ hg : g ∈ R c, g u₀ = z.1.1 ∧
        ∀ i : Fin m, Quotient.mk (e i).1.2.toSetoid ⟨g (e i).1.1, hG.hRdom c g hg _⟩ = z.2 i}
    have hS_sub : ((𝒟 u₀.1).prod (FinAlg.pi (fun i => 𝒬 (fac i)))).IsSubuniverse S := by
      intro s zs hzs
      choose gs hgsR hgsu hgsq using hzs
      refine ⟨(𝒜.pow (scope c)).interp s gs, hG.hRsub c s gs hgsR, ?_, fun i => ?_⟩
      · change 𝒜.interp s (fun r => gs r u₀) = 𝒜.interp s (fun r => (zs r).1.1)
        congr 1; funext r; exact hgsu r
      · change Quotient.mk (e i).1.2.toSetoid
            ((𝒟 (e i).1.1.1).interp s (fun r => ⟨gs r (e i).1.1, hG.hRdom c (gs r) (hgsR r) _⟩)) =
          (𝒬 (fac i)).interp s (fun r => (zs r).2 i)
        rw [← FinAlg.quotient_interp_mk]; congr 1; funext r; exact hgsq r i
    have hmem := mem_of_binary_compat (hDid u₀.1) (hD3 u₀.1) hp1 τ m (Q := fun i => Q (fac i))
      (𝒬 := fun i => 𝒬 (fac i)) (fun i => hQid (fac i)) (fun i => hQpc (fac i))
      (fun i => hQsimp (fac i)) (fun i => hQ3 (fac i)) (fun i => hcycQ (fac i)) hS_sub
      (fun d => by
        obtain ⟨g, hgR, hgu⟩ := hG.h1min c u₀ d.1 d.2
        exact ⟨(d, fun i => Quotient.mk _ ⟨g (e i).1.1, hG.hRdom c g hgR _⟩),
          ⟨g, hgR, hgu, fun _ => rfl⟩, rfl⟩)
      (fun i q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        obtain ⟨g, hgR, hgu⟩ := hG.h1min c (e i).1.1 x.1 x.2
        refine ⟨(⟨g u₀, hG.hRdom c g hgR u₀⟩,
          fun j => Quotient.mk _ ⟨g (e j).1.1, hG.hRdom c g hgR _⟩),
          ⟨g, hgR, rfl, fun _ => rfl⟩, ?_⟩
        exact congrArg (Quotient.mk _) (Subtype.ext hgu))
      ⟨a, haD'.1⟩ (fun i => qTarget (fac i) (hfac i))
      (fun i => by
        let P : Set (D u₀.1 × Q (fac i)) := {z | ∃ x ∈ S, x.1 = z.1 ∧ x.2 i = z.2}
        by_cases hfull : P = Set.univ
        · exact (Set.ext_iff.mp hfull (⟨a, haD'.1⟩, qTarget (fac i) (hfac i))).mpr trivial
        · have hPsub : ((𝒟 u₀.1).prod (𝒬 (fac i))).IsSubuniverse P := fun s zs hzs => by
            choose xs hxs h1 h2 using hzs
            refine ⟨((𝒟 u₀.1).prod (FinAlg.pi (fun j => 𝒬 (fac j)))).interp s xs,
              hS_sub s xs hxs, ?_, ?_⟩
            · change (𝒟 u₀.1).interp s (fun r => (xs r).1) = (𝒟 u₀.1).interp s (fun r => (zs r).1)
              congr 1; funext r; exact h1 r
            · change (𝒬 (fac i)).interp s (fun r => (xs r).2 i) =
                (𝒬 (fac i)).interp s (fun r => (zs r).2)
              congr 1; funext r; exact h2 r
          have hPsd : IsSubdirect₂ P :=
            ⟨fun d => by
              obtain ⟨g, hgR, hgu⟩ := hG.h1min c u₀ d.1 d.2
              exact ⟨Quotient.mk _ ⟨g (e i).1.1, hG.hRdom c g hgR _⟩,
                (d, fun j => Quotient.mk _ ⟨g (e j).1.1, hG.hRdom c g hgR _⟩),
                ⟨g, hgR, hgu, fun _ => rfl⟩, rfl, rfl⟩,
             fun q => by
              obtain ⟨x, rfl⟩ := Quotient.exists_rep q
              obtain ⟨g, hgR, hgu⟩ := hG.h1min c (e i).1.1 x.1 x.2
              exact ⟨⟨g u₀, hG.hRdom c g hgR u₀⟩,
                (⟨g u₀, hG.hRdom c g hgR u₀⟩,
                  fun j => Quotient.mk _ ⟨g (e j).1.1, hG.hRdom c g hgR _⟩),
                ⟨g, hgR, rfl, fun _ => rfl⟩, rfl, congrArg (Quotient.mk _) (Subtype.ext hgu)⟩⟩
          obtain ⟨ψ, hψsurj, hψiff⟩ := exists_hom_of_proper_subdirect_simple (hDid u₀.1)
            (hQid (fac i)) (hQT (fac i)) (hD3 u₀.1) (hQ3 (fac i)) (hQsimp (fac i))
            hPsub hPsd hfull
          have hψeq : ψ.toFun ⟨a, haD'.1⟩ = qTarget (fac i) (hfac i) :=
            hdom_forces_hom (hfac i) (.cons c u₀.2 (e i).1.1.2 (.nil _)) ψ hψsurj
              (fun x y hxy => by
                obtain ⟨m', ⟨g, hgR, hgu, hgi⟩, hnil⟩ := hxy
                have hmy : m' = y.1 := hnil.1
                exact (hψiff x (Quotient.mk _ y)).mp
                  ⟨(x, fun j => Quotient.mk _ ⟨g (e j).1.1, hG.hRdom c g hgR _⟩),
                   ⟨g, hgR, hgu, fun _ => rfl⟩, rfl,
                   congrArg (Quotient.mk _) (Subtype.ext (hgi.trans hmy))⟩)
              ⟨a, haD'.1⟩ haD'
          exact (hψiff _ _).mpr hψeq)
      (fun i j _ => by
        obtain ⟨x, y, hxy, hx, hy⟩ :=
          hqTarget_compat (hfac i) (hfac j) (.cons c (e i).1.1.2 (e j).1.1.2 (.nil _))
        obtain ⟨m', ⟨g, hgR, hgi, hgj⟩, hnil⟩ := hxy
        have hmy : m' = y.1 := hnil.1
        refine ⟨(⟨g u₀, hG.hRdom c g hgR u₀⟩,
            fun k => Quotient.mk _ ⟨g (e k).1.1, hG.hRdom c g hgR _⟩),
          ⟨g, hgR, rfl, fun _ => rfl⟩, ?_, ?_⟩
        · exact (congrArg (Quotient.mk _) (Subtype.ext hgi)).trans hx
        · exact (congrArg (Quotient.mk _) (Subtype.ext (hgj.trans hmy))).trans hy)
    obtain ⟨g, hgR, hgu, hgq⟩ := hmem
    refine ⟨g, ⟨hgR, fun u => ⟨hG.hRdom c g hgR u, fun θ hmax hf => ?_⟩⟩, hgu⟩
    let cf : Fc := ⟨⟨u, θ⟩, hmax, hf⟩
    have hgen : ∀ (p : Fc), p = cf →
        Quotient.mk p.1.2.toSetoid ⟨g p.1.1, hG.hRdom c g hgR p.1.1⟩ =
          qTarget ⟨⟨p.1.1.1, p.1.2⟩, p.2.choose⟩ p.2.choose_spec →
        Quotient.mk θ.toSetoid ⟨g u, hG.hRdom c g hgR u⟩ = qTarget ⟨⟨u.1, θ⟩, hmax⟩ hf := by
      rintro _ rfl h; exact h
    exact hgen (e (e.symm cf)) (e.apply_symm_apply cf) (hgq (e.symm cf))
  have hR'_ne : ∀ c, (R' c).Nonempty := fun c => by
    by_cases hsc : (scope c).Nonempty
    · obtain ⟨u, hu⟩ := hsc
      obtain ⟨a, ha⟩ := hD'_ne u
      obtain ⟨g, hg, _⟩ := h1min' c ⟨u, hu⟩ a ha
      exact ⟨g, hg⟩
    · obtain ⟨g, hg⟩ := hG.hRne c
      exact ⟨g, hg, fun u => (hsc ⟨u.1, u.2⟩).elim⟩
  -- Step 3b: Lifting any `R`-step between `D'`-elements to an `R'`-step.
  have lift_step_to_R' : ∀ (c : Fin M) (u₁ u₂ : scope c) (a₁ a₂ : A),
      a₁ ∈ D' u₁.1 → a₂ ∈ D' u₂.1 → (a₁, a₂) ∈ stepRel R c u₁.2 u₂.2 →
      (a₁, a₂) ∈ stepRel R' c u₁.2 u₂.2 := by
    intro c u₁ u₂ a₁ a₂ ha₁ ha₂ hstep
    let Pc : Set (D u₁.1 × D u₂.1) := {p | (p.1.1, p.2.1) ∈ stepRel R c u₁.2 u₂.2}
    have hPc_sub : ((𝒟 u₁.1).prod (𝒟 u₂.1)).IsSubuniverse Pc := fun s ps hps =>
      stepRel_isSubuniverse hG.hRsub c u₁.2 u₂.2 s (fun r => ((ps r).1.1, (ps r).2.1)) hps
    let 𝒫c : FinAlg σ Pc := ((𝒟 u₁.1).prod (𝒟 u₂.1)).restrict Pc hPc_sub
    have hPc_id : 𝒫c.IsIdempotent := fun s p =>
      Subtype.ext (Prod.ext (Subtype.ext (hid s p.1.1.1)) (Subtype.ext (hid s p.1.2.1)))
    have hPc_3 : 𝒫c.IsAbs3Free := by
      let πc : ((𝒜.pow (scope c)).restrict (R c) (hG.hRsub c)).Hom 𝒫c :=
        { toFun := fun g => ⟨(⟨g.1 u₁, hG.hRdom c g.1 g.2 u₁⟩, ⟨g.1 u₂, hG.hRdom c g.1 g.2 u₂⟩),
            ⟨g.1, g.2, rfl, rfl⟩⟩
          map_interp := fun _ _ => rfl }
      have hsurj : Function.Surjective πc.toFun := by
        rintro ⟨⟨x₁, x₂⟩, g, hgR, hg1, hg2⟩
        exact ⟨⟨g, hgR⟩, Subtype.ext (Prod.ext (Subtype.ext hg1) (Subtype.ext hg2))⟩
      exact isAbs3Free_of_surj_hom πc hsurj (hR3 c)
    let Fc := {p : Σ u : scope c, (𝒟 u.1).Congruence //
      ∃ hmax : p.2.IsMaximal, InComp ⟨⟨p.1.1, p.2⟩, hmax⟩}
    have : Fintype Fc := Fintype.ofFinite Fc
    let m := Fintype.card Fc
    let e : Fin m ≃ Fc := (Fintype.equivFin Fc).symm
    let fac : Fin m → Factor := fun i => ⟨⟨(e i).1.1.1, (e i).1.2⟩, (e i).2.choose⟩
    let hfac : ∀ i, InComp (fac i) := fun i => (e i).2.choose_spec
    let S : Set (Pc × (∀ i : Fin m, Q (fac i))) :=
      {z | ∃ g, ∃ hg : g ∈ R c, g u₁ = z.1.1.1.1 ∧ g u₂ = z.1.1.2.1 ∧
        ∀ i : Fin m, Quotient.mk (e i).1.2.toSetoid ⟨g (e i).1.1, hG.hRdom c g hg _⟩ = z.2 i}
    have hS_sub : (𝒫c.prod (FinAlg.pi (fun i => 𝒬 (fac i)))).IsSubuniverse S := by
      intro s zs hzs
      choose gs hgsR hgs1 hgs2 hgsq using hzs
      refine ⟨(𝒜.pow (scope c)).interp s gs, hG.hRsub c s gs hgsR, ?_, ?_, fun i => ?_⟩
      · change 𝒜.interp s (fun r => gs r u₁) = 𝒜.interp s (fun r => (zs r).1.1.1.1)
        congr 1; funext r; exact hgs1 r
      · change 𝒜.interp s (fun r => gs r u₂) = 𝒜.interp s (fun r => (zs r).1.1.2.1)
        congr 1; funext r; exact hgs2 r
      · change Quotient.mk (e i).1.2.toSetoid
            ((𝒟 (e i).1.1.1).interp s (fun r => ⟨gs r (e i).1.1, hG.hRdom c (gs r) (hgsR r) _⟩)) =
          (𝒬 (fac i)).interp s (fun r => (zs r).2 i)
        rw [← FinAlg.quotient_interp_mk]; congr 1; funext r; exact hgsq r i
    let d₀ : Pc := ⟨(⟨a₁, ha₁.1⟩, ⟨a₂, ha₂.1⟩), hstep⟩
    have hmem := mem_of_binary_compat hPc_id hPc_3 hp1 τ m (Q := fun i => Q (fac i))
      (𝒬 := fun i => 𝒬 (fac i)) (fun i => hQid (fac i)) (fun i => hQpc (fac i))
      (fun i => hQsimp (fac i)) (fun i => hQ3 (fac i)) (fun i => hcycQ (fac i)) hS_sub
      (fun p => by
        obtain ⟨g, hgR, hg1, hg2⟩ := p.2
        exact ⟨(p, fun i => Quotient.mk _ ⟨g (e i).1.1, hG.hRdom c g hgR _⟩),
          ⟨g, hgR, hg1, hg2, fun _ => rfl⟩, rfl⟩)
      (fun i q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        obtain ⟨g, hgR, hgu⟩ := hG.h1min c (e i).1.1 x.1 x.2
        let pg : Pc := ⟨(⟨g u₁, hG.hRdom c g hgR u₁⟩, ⟨g u₂, hG.hRdom c g hgR u₂⟩),
          ⟨g, hgR, rfl, rfl⟩⟩
        exact ⟨(pg, fun j => Quotient.mk _ ⟨g (e j).1.1, hG.hRdom c g hgR _⟩),
          ⟨g, hgR, rfl, rfl, fun _ => rfl⟩, congrArg (Quotient.mk _) (Subtype.ext hgu)⟩)
      d₀ (fun i => qTarget (fac i) (hfac i))
      (fun i => by
        let P : Set (Pc × Q (fac i)) := {z | ∃ x ∈ S, x.1 = z.1 ∧ x.2 i = z.2}
        by_cases hfull : P = Set.univ
        · exact (Set.ext_iff.mp hfull (d₀, qTarget (fac i) (hfac i))).mpr trivial
        · have hPsub : (𝒫c.prod (𝒬 (fac i))).IsSubuniverse P := fun s zs hzs => by
            choose xs hxs h1 h2 using hzs
            refine ⟨(𝒫c.prod (FinAlg.pi (fun j => 𝒬 (fac j)))).interp s xs, hS_sub s xs hxs,
              ?_, ?_⟩
            · change 𝒫c.interp s (fun r => (xs r).1) = 𝒫c.interp s (fun r => (zs r).1)
              congr 1; funext r; exact h1 r
            · change (𝒬 (fac i)).interp s (fun r => (xs r).2 i) =
                (𝒬 (fac i)).interp s (fun r => (zs r).2)
              congr 1; funext r; exact h2 r
          have hPsd : IsSubdirect₂ P :=
            ⟨fun p => by
              obtain ⟨g, hgR, hg1, hg2⟩ := p.2
              exact ⟨Quotient.mk _ ⟨g (e i).1.1, hG.hRdom c g hgR _⟩,
                (p, fun j => Quotient.mk _ ⟨g (e j).1.1, hG.hRdom c g hgR _⟩),
                ⟨g, hgR, hg1, hg2, fun _ => rfl⟩, rfl, rfl⟩,
             fun q => by
              obtain ⟨x, rfl⟩ := Quotient.exists_rep q
              obtain ⟨g, hgR, hgu⟩ := hG.h1min c (e i).1.1 x.1 x.2
              let pg : Pc := ⟨(⟨g u₁, hG.hRdom c g hgR u₁⟩, ⟨g u₂, hG.hRdom c g hgR u₂⟩),
                ⟨g, hgR, rfl, rfl⟩⟩
              exact ⟨pg, (pg, fun j => Quotient.mk _ ⟨g (e j).1.1, hG.hRdom c g hgR _⟩),
                ⟨g, hgR, rfl, rfl, fun _ => rfl⟩, rfl, congrArg (Quotient.mk _) (Subtype.ext hgu)⟩⟩
          obtain ⟨ψ, hψsurj, hψiff⟩ := exists_hom_of_proper_subdirect_simple hPc_id
            (hQid (fac i)) (hQT (fac i)) hPc_3 (hQ3 (fac i)) (hQsimp (fac i))
            hPsub hPsd hfull
          have := (hQsimp (fac i)).1
          rcases no_essential_hom_to_pc_of_cyclic (hQid (fac i)) (hQpc (fac i)) hp1 τ
              (hcycD u₂.1) hPc_sub ψ hψsurj with hdep1 | hdep2
          · have hlif1 : ∀ x : D u₁.1, ∃ p : Pc, p.1.1 = x := fun x => by
              obtain ⟨g, hgR, hgu1⟩ := hG.h1min c u₁ x.1 x.2
              exact ⟨⟨(x, ⟨g u₂, hG.hRdom c g hgR u₂⟩), ⟨g, hgR, hgu1, rfl⟩⟩, rfl⟩
            choose lift1 hlift1 using hlif1
            let ψ₁ : (𝒟 u₁.1).Hom (𝒬 (fac i)) :=
              { toFun := fun x => ψ.toFun (lift1 x)
                map_interp := fun s xs => by
                  have h1 := hdep1 (lift1 ((𝒟 u₁.1).interp s xs))
                    (𝒫c.interp s (fun r => lift1 (xs r)))
                    (by
                      rw [hlift1]
                      change (𝒟 u₁.1).interp s xs =
                        (𝒟 u₁.1).interp s (fun r => (lift1 (xs r)).1.1)
                      congr 1; funext r; exact (hlift1 (xs r)).symm)
                  exact h1.trans (ψ.map_interp s (fun r => lift1 (xs r))) }
            have hψ₁_eq : ∀ p : Pc, ψ.toFun p = ψ₁.toFun p.1.1 := fun p =>
              hdep1 p (lift1 p.1.1) (hlift1 p.1.1).symm
            have hψ₁_surj : Function.Surjective ψ₁.toFun := fun q => by
              obtain ⟨p, rfl⟩ := hψsurj q; exact ⟨p.1.1, (hψ₁_eq p).symm⟩
            have hval := hdom_forces_hom (hfac i) (.cons c u₁.2 (e i).1.1.2 (.nil _)) ψ₁ hψ₁_surj
              (fun x y hxy => by
                obtain ⟨m', ⟨g, hgR, hgu1, hgi⟩, hnil⟩ := hxy
                have hmy : m' = y.1 := hnil.1
                let pg : Pc := ⟨(x, ⟨g u₂, hG.hRdom c g hgR u₂⟩), ⟨g, hgR, hgu1, rfl⟩⟩
                rw [← hψ₁_eq pg]
                exact (hψiff pg (Quotient.mk _ y)).mp
                  ⟨(pg, fun j => Quotient.mk _ ⟨g (e j).1.1, hG.hRdom c g hgR _⟩),
                   ⟨g, hgR, hgu1, rfl, fun _ => rfl⟩, rfl,
                   congrArg (Quotient.mk _) (Subtype.ext (hgi.trans hmy))⟩)
              ⟨a₁, ha₁.1⟩ ha₁
            exact (hψiff d₀ _).mpr ((hψ₁_eq d₀).trans hval)
          · have hlif2 : ∀ x : D u₂.1, ∃ p : Pc, p.1.2 = x := fun x => by
              obtain ⟨g, hgR, hgu2⟩ := hG.h1min c u₂ x.1 x.2
              exact ⟨⟨(⟨g u₁, hG.hRdom c g hgR u₁⟩, x), ⟨g, hgR, rfl, hgu2⟩⟩, rfl⟩
            choose lift2 hlift2 using hlif2
            let ψ₂ : (𝒟 u₂.1).Hom (𝒬 (fac i)) :=
              { toFun := fun x => ψ.toFun (lift2 x)
                map_interp := fun s xs => by
                  have h1 := hdep2 (lift2 ((𝒟 u₂.1).interp s xs))
                    (𝒫c.interp s (fun r => lift2 (xs r)))
                    (by
                      rw [hlift2]
                      change (𝒟 u₂.1).interp s xs =
                        (𝒟 u₂.1).interp s (fun r => (lift2 (xs r)).1.2)
                      congr 1; funext r; exact (hlift2 (xs r)).symm)
                  exact h1.trans (ψ.map_interp s (fun r => lift2 (xs r))) }
            have hψ₂_eq : ∀ p : Pc, ψ.toFun p = ψ₂.toFun p.1.2 := fun p =>
              hdep2 p (lift2 p.1.2) (hlift2 p.1.2).symm
            have hψ₂_surj : Function.Surjective ψ₂.toFun := fun q => by
              obtain ⟨p, rfl⟩ := hψsurj q; exact ⟨p.1.2, (hψ₂_eq p).symm⟩
            have hval := hdom_forces_hom (hfac i) (.cons c u₂.2 (e i).1.1.2 (.nil _)) ψ₂ hψ₂_surj
              (fun x y hxy => by
                obtain ⟨m', ⟨g, hgR, hgu2, hgi⟩, hnil⟩ := hxy
                have hmy : m' = y.1 := hnil.1
                let pg : Pc := ⟨(⟨g u₁, hG.hRdom c g hgR u₁⟩, x), ⟨g, hgR, rfl, hgu2⟩⟩
                rw [← hψ₂_eq pg]
                exact (hψiff pg (Quotient.mk _ y)).mp
                  ⟨(pg, fun j => Quotient.mk _ ⟨g (e j).1.1, hG.hRdom c g hgR _⟩),
                   ⟨g, hgR, rfl, hgu2, fun _ => rfl⟩, rfl,
                   congrArg (Quotient.mk _) (Subtype.ext (hgi.trans hmy))⟩)
              ⟨a₂, ha₂.1⟩ ha₂
            exact (hψiff d₀ _).mpr ((hψ₂_eq d₀).trans hval))
      (fun i j _ => by
        obtain ⟨x, y, hxy, hx, hy⟩ :=
          hqTarget_compat (hfac i) (hfac j) (.cons c (e i).1.1.2 (e j).1.1.2 (.nil _))
        obtain ⟨m', ⟨g, hgR, hgi, hgj⟩, hnil⟩ := hxy
        have hmy : m' = y.1 := hnil.1
        let pg : Pc := ⟨(⟨g u₁, hG.hRdom c g hgR u₁⟩, ⟨g u₂, hG.hRdom c g hgR u₂⟩),
          ⟨g, hgR, rfl, rfl⟩⟩
        refine ⟨(pg, fun k => Quotient.mk _ ⟨g (e k).1.1, hG.hRdom c g hgR _⟩),
          ⟨g, hgR, rfl, rfl, fun _ => rfl⟩, ?_, ?_⟩
        · exact (congrArg (Quotient.mk _) (Subtype.ext hgi)).trans hx
        · exact (congrArg (Quotient.mk _) (Subtype.ext (hgj.trans hmy))).trans hy)
    obtain ⟨g, hgR, hg1, hg2, hgq⟩ := hmem
    refine ⟨g, ⟨hgR, fun u => ⟨hG.hRdom c g hgR u, fun θ hmax hf => ?_⟩⟩, hg1, hg2⟩
    let cf : Fc := ⟨⟨u, θ⟩, hmax, hf⟩
    have hgen : ∀ (p : Fc), p = cf →
        Quotient.mk p.1.2.toSetoid ⟨g p.1.1, hG.hRdom c g hgR p.1.1⟩ =
          qTarget ⟨⟨p.1.1.1, p.1.2⟩, p.2.choose⟩ p.2.choose_spec →
        Quotient.mk θ.toSetoid ⟨g u, hG.hRdom c g hgR u⟩ = qTarget ⟨⟨u.1, θ⟩, hmax⟩ hf := by
      rintro _ rfl h; exact h
    exact hgen (e (e.symm cf)) (e.apply_symm_apply cf) (hgq (e.symm cf))
  -- Step 3a: Cycle-consistency of `(D', R')`.
  have hcyc' : ∀ (v : Fin N) (γ : CWalk scope v v) (a₀ : A),
      a₀ ∈ D' v → (a₀, a₀) ∈ walkRel D' R' γ := by
    intro v γ a₀ ha₀
    rw [flattenWalk_walkRel (D := D') (R := R') (fun c g hg => hg.2)]
    rcases hflat : flattenWalk γ with ⟨L, vert, edgeC, ⟨h0, hL, hu, hv⟩⟩
    by_cases hL0 : L = 0
    · subst hL0
      refine ⟨fun _ => a₀, rfl, rfl, fun i => ?_, fun k => k.elim0⟩
      have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0, h0]; exact ha₀
    · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
      let Seq : Set (Fin (L + 1) → A) :=
        {x | x (Fin.last L) = x 0 ∧ (∀ i : Fin (L + 1), x i ∈ D (vert i)) ∧
          (∀ k : Fin L, (x k.castSucc, x k.succ) ∈ stepRel R (edgeC k) (hu k) (hv k))}
      have hSeq_sub : (𝒜.pow (Fin (L + 1))).IsSubuniverse Seq := fun s xs hxs =>
        ⟨congrArg (𝒜.interp s) (funext fun r => (hxs r).1),
         fun i => hG.hDsub (vert i) s (fun r => xs r i) (fun r => (hxs r).2.1 i),
         fun k => stepRel_isSubuniverse hG.hRsub (edgeC k) (hu k) (hv k) s
           (fun r => (xs r k.castSucc, xs r k.succ)) (fun r => (hxs r).2.2 k)⟩
      -- Helper: build two complementary arcs between any `k₁ < k₂ < L`.
      have hsplit_arcs : ∀ (k₁ k₂ : Fin L), k₁.1 < k₂.1 →
          ∃ (w₁ w₂ : CWalk scope (vert k₁.castSucc) (vert k₂.castSucc)),
            (∀ a b : A, ((a, b) ∈ walkRel D R w₁ ∧ (a, b) ∈ walkRel D R w₂) ↔
              ∃ x ∈ Seq, x k₁.castSucc = a ∧ x k₂.castSucc = b) ∧
            IsSubdirect₂ {p : D (vert k₁.castSucc) × D (vert k₂.castSucc) |
              (p.1.1, p.2.1) ∈ walkRel D R w₁ ∩ walkRel D R w₂} := by
        intro k₁ k₂ hlt
        have he1 : vert ⟨k₁.1 + (k₂.1 - k₁.1), by omega⟩ = vert k₂.castSucc :=
          congrArg vert (Fin.ext (by simp; omega))
        let w₁ : CWalk scope (vert k₁.castSucc) (vert k₂.castSucc) :=
          he1 ▸ subWalk vert edgeC hu hv (k₂.1 - k₁.1) k₁.1 (by omega)
        have he0 : vert ⟨0 + k₁.1, by omega⟩ = vert k₁.castSucc :=
          congrArg vert (Fin.ext (by simp))
        have he2 : vert ⟨k₂.1 + (L - k₂.1), by omega⟩ = vert (Fin.last L) :=
          congrArg vert (Fin.ext (by simp))
        let seg0 : CWalk scope (vert 0) (vert k₁.castSucc) :=
          he0 ▸ subWalk vert edgeC hu hv k₁.1 0 (by omega)
        let seg2 : CWalk scope (vert k₂.castSucc) (vert (Fin.last L)) :=
          he2 ▸ subWalk vert edgeC hu hv (L - k₂.1) k₂.1 (by omega)
        have h0L : vert (Fin.last L) = vert 0 := hL.trans h0.symm
        let w₂ : CWalk scope (vert k₁.castSucc) (vert k₂.castSucc) :=
          seg0.rev.append (h0L ▸ seg2.rev)
        have hw1_rel : walkRel D R w₁ =
            walkRel D R (subWalk vert edgeC hu hv (k₂.1 - k₁.1) k₁.1 (by omega)) :=
          walkRel_eq_rec_right he1 _
        have hseg0_rel : walkRel D R seg0 =
            walkRel D R (subWalk vert edgeC hu hv k₁.1 0 (by omega)) :=
          walkRel_eq_rec_right he0 _
        have hseg2_rel : walkRel D R seg2 =
            walkRel D R (subWalk vert edgeC hu hv (L - k₂.1) k₂.1 (by omega)) :=
          walkRel_eq_rec_right he2 _
        have hw2_rel : ∀ a b, (a, b) ∈ walkRel D R w₂ ↔
            ∃ m : A, (m, a) ∈ walkRel D R seg0 ∧ (b, m) ∈ walkRel D R seg2 := by
          intro a b
          simp only [w₂, walkRel_append hG.hRdom, walkRel_rev hG.hRdom, walkRel_eq_rec_left h0L]
          rfl
        refine ⟨w₁, w₂, fun a b => ⟨?_, ?_⟩, ?_⟩
        · rintro ⟨h1, h2⟩
          rw [hw1_rel] at h1
          obtain ⟨y₁, hy1_0, hy1_L, hy1_D, hy1_s⟩ :=
            seq_of_subWalk_mem hG.hRdom hu hv (k₂.1 - k₁.1) k₁.1 (by omega) h1
          obtain ⟨m, hm0, hm2⟩ := (hw2_rel a b).mp h2
          rw [hseg0_rel] at hm0; rw [hseg2_rel] at hm2
          obtain ⟨y₀, hy0_0, hy0_L, hy0_D, hy0_s⟩ :=
            seq_of_subWalk_mem hG.hRdom hu hv k₁.1 0 (by omega) hm0
          obtain ⟨y₂, hy2_0, hy2_L, hy2_D, hy2_s⟩ :=
            seq_of_subWalk_mem hG.hRdom hu hv (L - k₂.1) k₂.1 (by omega) hm2
          let x : Fin (L + 1) → A := fun j =>
            if hj1 : j.1 ≤ k₁.1 then y₀ ⟨j.1, by omega⟩
            else if hj2 : j.1 ≤ k₂.1 then y₁ ⟨j.1 - k₁.1, by omega⟩
            else y₂ ⟨j.1 - k₂.1, by omega⟩
          have hx0 : x 0 = m := by
            have hle : (0 : Fin (L + 1)).1 ≤ k₁.1 := Nat.zero_le _
            simpa [x, hle] using hy0_0
          have hxL : x (Fin.last L) = m := by
            have hn1 : ¬ (Fin.last L).1 ≤ k₁.1 := by simp
            have hn2 : ¬ (Fin.last L).1 ≤ k₂.1 := by simp
            simp only [x, hn1, hn2, ↓reduceDIte]
            exact hy2_L
          have hxk1 : x k₁.castSucc = a := by
            have hle : k₁.castSucc.1 ≤ k₁.1 := le_rfl
            simp only [x, hle, ↓reduceDIte]
            exact hy0_L
          have hxk2 : x k₂.castSucc = b := by
            have hn1 : ¬ k₂.castSucc.1 ≤ k₁.1 := by simp; omega
            have hle : k₂.castSucc.1 ≤ k₂.1 := le_rfl
            simp only [x, hn1, hle, ↓reduceDIte]
            exact hy1_L
          have hstep_congr : ∀ {k₁' k₂' : Fin L} {a₁ a₂ b₁ b₂ : A},
              k₁' = k₂' → a₁ = a₂ → b₁ = b₂ →
              (a₁, b₁) ∈ stepRel R (edgeC k₁') (hu k₁') (hv k₁') →
              (a₂, b₂) ∈ stepRel R (edgeC k₂') (hu k₂') (hv k₂') := by
            rintro _ _ _ _ _ _ rfl rfl rfl h; exact h
          refine ⟨x, ⟨hxL.trans hx0.symm, fun j => ?_, fun k => ?_⟩, hxk1, hxk2⟩
          · dsimp only [x]
            split_ifs with hj1 hj2
            · convert hy0_D ⟨j.1, by omega⟩ using 2; exact congrArg vert (Fin.ext (by simp))
            · convert hy1_D ⟨j.1 - k₁.1, by omega⟩ using 2
              exact congrArg vert (Fin.ext (by simp; omega))
            · convert hy2_D ⟨j.1 - k₂.1, by omega⟩ using 2
              exact congrArg vert (Fin.ext (by simp; omega))
          · by_cases hk1 : k.1 < k₁.1
            · have ha1 : k.castSucc.1 ≤ k₁.1 := by simp; omega
              have hb1 : k.succ.1 ≤ k₁.1 := by simp; omega
              simp only [x, ha1, hb1, ↓reduceDIte]
              exact hstep_congr (Fin.ext (by simp)) (congrArg y₀ (Fin.ext (by simp)))
                (congrArg y₀ (Fin.ext (by simp))) (hy0_s ⟨k.1, hk1⟩)
            · by_cases hk1eq : k.1 = k₁.1
              · have ha1 : k.castSucc.1 ≤ k₁.1 := by simp; omega
                have hbn1 : ¬ k.succ.1 ≤ k₁.1 := by simp; omega
                have hb2 : k.succ.1 ≤ k₂.1 := by simp; omega
                simp only [x, ha1, hbn1, hb2, ↓reduceDIte]
                have hleft : y₁ 0 = y₀ ⟨k.castSucc.1, by omega⟩ :=
                  (hy1_0.trans hy0_L.symm).trans (congrArg y₀ (Fin.ext (by simp [hk1eq])))
                exact hstep_congr (Fin.ext (by simp [hk1eq])) hleft
                  (congrArg y₁ (Fin.ext (by simp [hk1eq]))) (hy1_s ⟨0, by omega⟩)
              · by_cases hk2 : k.1 < k₂.1
                · have han1 : ¬ k.castSucc.1 ≤ k₁.1 := by simp; omega
                  have ha2 : k.castSucc.1 ≤ k₂.1 := by simp; omega
                  have hbn1 : ¬ k.succ.1 ≤ k₁.1 := by simp; omega
                  have hb2 : k.succ.1 ≤ k₂.1 := by simp; omega
                  simp only [x, han1, ha2, hbn1, hb2, ↓reduceDIte]
                  exact hstep_congr (Fin.ext (by simp; omega))
                    (congrArg y₁ (Fin.ext (by simp))) (congrArg y₁ (Fin.ext (by simp; omega)))
                    (hy1_s ⟨k.1 - k₁.1, by omega⟩)
                · by_cases hk2eq : k.1 = k₂.1
                  · have han1 : ¬ k.castSucc.1 ≤ k₁.1 := by simp; omega
                    have ha2 : k.castSucc.1 ≤ k₂.1 := by simp; omega
                    have hbn1 : ¬ k.succ.1 ≤ k₁.1 := by simp; omega
                    have hbn2 : ¬ k.succ.1 ≤ k₂.1 := by simp; omega
                    simp only [x, han1, ha2, hbn1, hbn2, ↓reduceDIte]
                    have hleft : y₂ 0 = y₁ ⟨k.castSucc.1 - k₁.1, by omega⟩ :=
                      (hy2_0.trans hy1_L.symm).trans (congrArg y₁ (Fin.ext (by simp [hk2eq])))
                    exact hstep_congr (Fin.ext (by simp [hk2eq])) hleft
                      (congrArg y₂ (Fin.ext (by simp [hk2eq]))) (hy2_s ⟨0, by omega⟩)
                  · have han1 : ¬ k.castSucc.1 ≤ k₁.1 := by simp; omega
                    have han2 : ¬ k.castSucc.1 ≤ k₂.1 := by simp; omega
                    have hbn1 : ¬ k.succ.1 ≤ k₁.1 := by simp; omega
                    have hbn2 : ¬ k.succ.1 ≤ k₂.1 := by simp; omega
                    simp only [x, han1, han2, hbn1, hbn2, ↓reduceDIte]
                    exact hstep_congr (Fin.ext (by simp; omega))
                      (congrArg y₂ (Fin.ext (by simp))) (congrArg y₂ (Fin.ext (by simp; omega)))
                      (hy2_s ⟨k.1 - k₂.1, by omega⟩)
        · rintro ⟨x, ⟨hxL0, hxD, hxstep⟩, rfl, rfl⟩
          constructor
          · rw [hw1_rel]
            have hmem1 := subWalk_mem_of_seq hu hv hxD hxstep (k₂.1 - k₁.1) k₁.1 (by omega)
            have heq1 : x ⟨k₁.1 + (k₂.1 - k₁.1), by omega⟩ = x k₂.castSucc :=
              congrArg x (Fin.ext (by simp; omega))
            rwa [← heq1]
          · refine (hw2_rel _ _).mpr ⟨x 0, ?_, ?_⟩
            · rw [hseg0_rel]
              have hmem0 := subWalk_mem_of_seq hu hv hxD hxstep k₁.1 0 (by omega)
              have heq0 : x ⟨0 + k₁.1, by omega⟩ = x k₁.castSucc :=
                congrArg x (Fin.ext (by simp))
              rwa [← heq0]
            · rw [hseg2_rel]
              have hmem2 := subWalk_mem_of_seq hu hv hxD hxstep (L - k₂.1) k₂.1 (by omega)
              have heq2 : x ⟨k₂.1 + (L - k₂.1), by omega⟩ = x 0 :=
                (congrArg x (Fin.ext (by simp))).trans hxL0
              rwa [← heq2]
        · constructor
          · intro a
            have hloop := hG.hcyc (vert k₁.castSucc) (w₁.append w₂.rev) a.1 a.2
            rw [walkRel_append hG.hRdom, walkRel_rev hG.hRdom] at hloop
            obtain ⟨b, hb1, hb2⟩ := hloop
            exact ⟨⟨b, (walkRel_dom hG.hRdom w₁ hb1).2⟩, hb1, hb2⟩
          · intro b
            have hloop := hG.hcyc (vert k₂.castSucc) (w₁.rev.append w₂) b.1 b.2
            rw [walkRel_append hG.hRdom, walkRel_rev hG.hRdom] at hloop
            obtain ⟨a, ha1, ha2⟩ := hloop
            exact ⟨⟨a, (walkRel_dom hG.hRdom w₁ ha1).1⟩, ha1, ha2⟩
      -- Helper: every `a ∈ D (vert k.castSucc)` extends to some `x ∈ Seq` with `x k.castSucc = a`.
      have hSeq_proj : ∀ (k : Fin L) (a : A), a ∈ D (vert k.castSucc) →
          ∃ x ∈ Seq, x k.castSucc = a := by
        intro k a ha
        have he0 : vert ⟨0 + k.1, by omega⟩ = vert k.castSucc :=
          congrArg vert (Fin.ext (by simp))
        have he2 : vert ⟨k.1 + (L - k.1), by omega⟩ = vert (Fin.last L) :=
          congrArg vert (Fin.ext (by simp))
        let seg0 : CWalk scope (vert ⟨0, by omega⟩) (vert k.castSucc) :=
          he0 ▸ subWalk vert edgeC hu hv k.1 0 (by omega)
        let seg2 : CWalk scope (vert k.castSucc) (vert (Fin.last L)) :=
          he2 ▸ subWalk vert edgeC hu hv (L - k.1) k.1 (by omega)
        have h0L : vert ⟨0, by omega⟩ = vert (Fin.last L) := h0.trans hL.symm
        let rot : CWalk scope (vert k.castSucc) (vert k.castSucc) :=
          seg2.append (h0L ▸ seg0)
        have hloop := hG.hcyc (vert k.castSucc) rot a ha
        simp only [rot, walkRel_append hG.hRdom] at hloop
        obtain ⟨m, hm2, hm0⟩ := hloop
        rw [walkRel_eq_rec_right he2] at hm2
        rw [walkRel_eq_rec_left h0L] at hm0
        dsimp only [seg0] at hm0
        rw [walkRel_eq_rec_right he0] at hm0
        obtain ⟨y₀, hy0_0, hy0_L, hy0_D, hy0_s⟩ :=
          seq_of_subWalk_mem hG.hRdom hu hv k.1 0 (by omega) hm0
        obtain ⟨y₂, hy2_0, hy2_L, hy2_D, hy2_s⟩ :=
          seq_of_subWalk_mem hG.hRdom hu hv (L - k.1) k.1 (by omega) hm2
        let x : Fin (L + 1) → A := fun j =>
          if hj : j.1 ≤ k.1 then y₀ ⟨j.1, by omega⟩ else y₂ ⟨j.1 - k.1, by omega⟩
        have hx0 : x 0 = m := by
          have hle : (0 : Fin (L + 1)).1 ≤ k.1 := Nat.zero_le _
          simpa [x, hle] using hy0_0
        have hxL : x (Fin.last L) = m := by
          have hn : ¬ (Fin.last L).1 ≤ k.1 := by simp
          simp only [x, hn, ↓reduceDIte]
          exact hy2_L
        have hxk : x k.castSucc = a := by
          have hle : k.castSucc.1 ≤ k.1 := le_rfl
          simp only [x, hle, ↓reduceDIte]
          exact hy0_L
        have hstep_congr : ∀ {k₁' k₂' : Fin L} {a₁ a₂ b₁ b₂ : A},
            k₁' = k₂' → a₁ = a₂ → b₁ = b₂ →
            (a₁, b₁) ∈ stepRel R (edgeC k₁') (hu k₁') (hv k₁') →
            (a₂, b₂) ∈ stepRel R (edgeC k₂') (hu k₂') (hv k₂') := by
          rintro _ _ _ _ _ _ rfl rfl rfl h; exact h
        refine ⟨x, ⟨hxL.trans hx0.symm, fun j => ?_, fun r => ?_⟩, hxk⟩
        · dsimp only [x]; split_ifs with hj
          · convert hy0_D ⟨j.1, by omega⟩ using 2; exact congrArg vert (Fin.ext (by simp))
          · convert hy2_D ⟨j.1 - k.1, by omega⟩ using 2
            exact congrArg vert (Fin.ext (by simp; omega))
        · by_cases hr1 : r.1 < k.1
          · have ha1 : r.castSucc.1 ≤ k.1 := by simp; omega
            have hb1 : r.succ.1 ≤ k.1 := by simp; omega
            simp only [x, ha1, hb1, ↓reduceDIte]
            exact hstep_congr (Fin.ext (by simp)) (congrArg y₀ (Fin.ext (by simp)))
              (congrArg y₀ (Fin.ext (by simp))) (hy0_s ⟨r.1, hr1⟩)
          · by_cases hreq : r.1 = k.1
            · have ha1 : r.castSucc.1 ≤ k.1 := by simp; omega
              have hbn : ¬ r.succ.1 ≤ k.1 := by simp; omega
              simp only [x, ha1, hbn, ↓reduceDIte]
              have hleft : y₂ 0 = y₀ ⟨r.castSucc.1, by omega⟩ :=
                (hy2_0.trans hy0_L.symm).trans (congrArg y₀ (Fin.ext (by simp [hreq])))
              exact hstep_congr (Fin.ext (by simp [hreq])) hleft
                (congrArg y₂ (Fin.ext (by simp [hreq]))) (hy2_s ⟨0, by omega⟩)
            · have han : ¬ r.castSucc.1 ≤ k.1 := by simp; omega
              have hbn : ¬ r.succ.1 ≤ k.1 := by simp; omega
              simp only [x, han, hbn, ↓reduceDIte]
              exact hstep_congr (Fin.ext (by simp; omega))
                (congrArg y₂ (Fin.ext (by simp))) (congrArg y₂ (Fin.ext (by simp; omega)))
                (hy2_s ⟨r.1 - k.1, by omega⟩)
      -- Apply `mem_of_binary_compat` on `𝒟 v × ∏_{j < L, θ ∈ InComp(vert j)} Q`.
      let Fseq := {p : Σ j : Fin L, (𝒟 (vert j.castSucc)).Congruence //
        ∃ hmax : p.2.IsMaximal, InComp ⟨⟨vert p.1.castSucc, p.2⟩, hmax⟩}
      have : Fintype Fseq := Fintype.ofFinite Fseq
      let m := Fintype.card Fseq
      let e : Fin m ≃ Fseq := (Fintype.equivFin Fseq).symm
      let fseq : Fin m → Factor := fun i => ⟨⟨vert (e i).1.1.castSucc, (e i).1.2⟩, (e i).2.choose⟩
      let hfseq : ∀ i, InComp (fseq i) := fun i => (e i).2.choose_spec
      let S : Set (D v × (∀ i : Fin m, Q (fseq i))) :=
        {z | ∃ x, ∃ hx : x ∈ Seq, x 0 = z.1.1 ∧
          ∀ i : Fin m, Quotient.mk (e i).1.2.toSetoid ⟨x (e i).1.1.castSucc, hx.2.1 _⟩ = z.2 i}
      have hS_sub : ((𝒟 v).prod (FinAlg.pi (fun i => 𝒬 (fseq i)))).IsSubuniverse S := by
        intro s zs hzs
        choose xs hxs hx0 hxq using hzs
        refine ⟨(𝒜.pow (Fin (L + 1))).interp s xs, hSeq_sub s xs hxs, ?_, fun i => ?_⟩
        · change 𝒜.interp s (fun r => xs r 0) = 𝒜.interp s (fun r => (zs r).1.1)
          congr 1; funext r; exact hx0 r
        · change Quotient.mk (e i).1.2.toSetoid
              ((𝒟 (vert (e i).1.1.castSucc)).interp s
                (fun r => ⟨xs r (e i).1.1.castSucc, (hxs r).2.1 _⟩)) =
            (𝒬 (fseq i)).interp s (fun r => (zs r).2 i)
          rw [← FinAlg.quotient_interp_mk]; congr 1; funext r; exact hxq r i
      have hmem := mem_of_binary_compat (hDid v) (hD3 v) hp1 τ m (Q := fun i => Q (fseq i))
        (𝒬 := fun i => 𝒬 (fseq i)) (fun i => hQid (fseq i)) (fun i => hQpc (fseq i))
        (fun i => hQsimp (fseq i)) (fun i => hQ3 (fseq i)) (fun i => hcycQ (fseq i)) hS_sub
        (fun d => by
          obtain ⟨x, hx, hx0⟩ := hSeq_proj ⟨0, hLpos⟩ d.1 (by convert d.2 using 2; exact h0)
          exact ⟨(d, fun i => Quotient.mk _ ⟨x (e i).1.1.castSucc, hx.2.1 _⟩),
            ⟨x, hx, hx0, fun _ => rfl⟩, rfl⟩)
        (fun i q => by
          obtain ⟨a, rfl⟩ := Quotient.exists_rep q
          obtain ⟨x, hx, hxk⟩ := hSeq_proj (e i).1.1 a.1 a.2
          refine ⟨(⟨x 0, h0 ▸ hx.2.1 0⟩,
            fun j => Quotient.mk _ ⟨x (e j).1.1.castSucc, hx.2.1 _⟩),
            ⟨x, hx, rfl, fun _ => rfl⟩, ?_⟩
          exact congrArg (Quotient.mk _) (Subtype.ext hxk))
        ⟨a₀, ha₀.1⟩ (fun i => qTarget (fseq i) (hfseq i))
        (fun i => by
          by_cases hj0 : (e i).1.1 = ⟨0, hLpos⟩
          · obtain ⟨x, hx, hx0⟩ := hSeq_proj ⟨0, hLpos⟩ a₀ (by convert ha₀.1 using 2; exact h0)
            refine ⟨(⟨a₀, ha₀.1⟩, fun j => Quotient.mk _ ⟨x (e j).1.1.castSucc, hx.2.1 _⟩),
              ⟨x, hx, hx0, fun _ => rfl⟩, rfl, ?_⟩
            have hv0 : vert (e i).1.1.castSucc = v := by rw [hj0]; exact h0
            have hx_eq : x (e i).1.1.castSucc = a₀ := by rw [hj0]; exact hx0
            have ha₀' : a₀ ∈ D' (vert (e i).1.1.castSucc) := hv0.symm ▸ ha₀
            have h1 := ha₀'.2 (e i).1.2 (e i).2.choose (hfseq i)
            exact (congrArg (Quotient.mk _) (Subtype.ext hx_eq)).trans h1
          · have hlt : (⟨0, hLpos⟩ : Fin L).1 < (e i).1.1.1 :=
              Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
            obtain ⟨w₁, w₂, harc, hsd⟩ := hsplit_arcs ⟨0, hLpos⟩ (e i).1.1 hlt
            let P : Set (D v × Q (fseq i)) := {z | ∃ y ∈ S, y.1 = z.1 ∧ y.2 i = z.2}
            by_cases hfull : P = Set.univ
            · exact (Set.ext_iff.mp hfull (⟨a₀, ha₀.1⟩, qTarget (fseq i) (hfseq i))).mpr trivial
            · have hPsub : ((𝒟 v).prod (𝒬 (fseq i))).IsSubuniverse P := fun s zs hzs => by
                choose ys hys h1 h2 using hzs
                refine ⟨((𝒟 v).prod (FinAlg.pi (fun j => 𝒬 (fseq j)))).interp s ys,
                  hS_sub s ys hys, ?_, ?_⟩
                · change (𝒟 v).interp s (fun r => (ys r).1) = (𝒟 v).interp s (fun r => (zs r).1)
                  congr 1; funext r; exact h1 r
                · change (𝒬 (fseq i)).interp s (fun r => (ys r).2 i) =
                    (𝒬 (fseq i)).interp s (fun r => (zs r).2)
                  congr 1; funext r; exact h2 r
              have hPsd : IsSubdirect₂ P :=
                ⟨fun d => by
                  obtain ⟨x, hx, hx0⟩ := hSeq_proj ⟨0, hLpos⟩ d.1 (by convert d.2 using 2; exact h0)
                  exact ⟨Quotient.mk _ ⟨x (e i).1.1.castSucc, hx.2.1 _⟩,
                    (d, fun j => Quotient.mk _ ⟨x (e j).1.1.castSucc, hx.2.1 _⟩),
                    ⟨x, hx, hx0, fun _ => rfl⟩, rfl, rfl⟩,
                 fun q => by
                  obtain ⟨a, rfl⟩ := Quotient.exists_rep q
                  obtain ⟨x, hx, hxk⟩ := hSeq_proj (e i).1.1 a.1 a.2
                  exact ⟨⟨x 0, h0 ▸ hx.2.1 0⟩,
                    (⟨x 0, h0 ▸ hx.2.1 0⟩, fun j => Quotient.mk _ ⟨x (e j).1.1.castSucc, hx.2.1 _⟩),
                    ⟨x, hx, rfl, fun _ => rfl⟩, rfl, congrArg (Quotient.mk _) (Subtype.ext hxk)⟩⟩
              obtain ⟨ψ, hψsurj, hψiff⟩ := exists_hom_of_proper_subdirect_simple (hDid v)
                (hQid (fseq i)) (hQT (fseq i)) (hD3 v) (hQ3 (fseq i)) (hQsimp (fseq i))
                hPsub hPsd hfull
              have h0' : vert (⟨0, hLpos⟩ : Fin L).castSucc = v := h0
              let w₁' : CWalk scope v (vert (e i).1.1.castSucc) := h0' ▸ w₁
              let w₂' : CWalk scope v (vert (e i).1.1.castSucc) := h0' ▸ w₂
              let R₁ : Set (D v × D (vert (e i).1.1.castSucc)) :=
                {p | (p.1.1, p.2.1) ∈ walkRel D R w₁'}
              let R₂ : Set (D v × D (vert (e i).1.1.castSucc)) :=
                {p | (p.1.1, p.2.1) ∈ walkRel D R w₂'}
              have hR1_sub : ((𝒟 v).prod (𝒟 (vert (e i).1.1.castSucc))).IsSubuniverse R₁ :=
                fun s ps hps =>
                  walkRel_isSubuniverse hG.hDsub hG.hRsub w₁' s (fun r => ((ps r).1.1, (ps r).2.1))
                    hps
              have hR2_sub : ((𝒟 v).prod (𝒟 (vert (e i).1.1.castSucc))).IsSubuniverse R₂ :=
                fun s ps hps =>
                  walkRel_isSubuniverse hG.hDsub hG.hRsub w₂' s (fun r => ((ps r).1.1, (ps r).2.1))
                    hps
              have hR12_iff : ∀ p : D v × D (vert (e i).1.1.castSucc),
                  p ∈ R₁ ∩ R₂ ↔ ∃ x ∈ Seq, x 0 = p.1.1 ∧ x (e i).1.1.castSucc = p.2.1 := by
                intro p
                have h1 : walkRel D R w₁' = walkRel D R w₁ := walkRel_eq_rec_left h0' w₁
                have h2 : walkRel D R w₂' = walkRel D R w₂ := walkRel_eq_rec_left h0' w₂
                simpa [R₁, R₂, h1, h2] using harc p.1.1 p.2.1
              have hR12_sd : IsSubdirect₂ (R₁ ∩ R₂) := by
                constructor
                · intro a
                  obtain ⟨b, hb1, hb2⟩ := hsd.1 ⟨a.1, h0'.symm ▸ a.2⟩
                  refine ⟨b, ?_, ?_⟩
                  · change (a.1, b.1) ∈ walkRel D R (h0' ▸ w₁)
                    rwa [walkRel_eq_rec_left h0']
                  · change (a.1, b.1) ∈ walkRel D R (h0' ▸ w₂)
                    rwa [walkRel_eq_rec_left h0']
                · intro b
                  obtain ⟨a, ha1, ha2⟩ := hsd.2 b
                  refine ⟨⟨a.1, h0' ▸ a.2⟩, ?_, ?_⟩
                  · change (a.1, b.1) ∈ walkRel D R (h0' ▸ w₁)
                    rwa [walkRel_eq_rec_left h0']
                  · change (a.1, b.1) ∈ walkRel D R (h0' ▸ w₂)
                    rwa [walkRel_eq_rec_left h0']
              let hmax' : ψ.ker.IsMaximal := hker_max ψ hψsurj
              let f' : Factor := ⟨⟨v, ψ.ker⟩, hmax'⟩
              have hnot_both : ¬ (QWalkRel f' (fseq i) w₁' = Set.univ ∧
                  QWalkRel f' (fseq i) w₂' = Set.univ) := by
                rintro ⟨h1u, h2u⟩
                have hfull12 := inter_subdirect_pc_full (hDid v) (hDid (vert (e i).1.1.castSucc))
                  (hDA v) (hDA (vert (e i).1.1.castSucc)) (hD3 v) (hD3 (vert (e i).1.1.castSucc))
                  hmax' (e i).2.choose hR1_sub hR2_sub hR12_sd
                  (fun q₁ q₂ => (Set.ext_iff.mp h1u (q₁, q₂)).mpr trivial)
                  (fun q₁ q₂ => (Set.ext_iff.mp h2u (q₁, q₂)).mpr trivial)
                obtain ⟨q₁, q₂, hne⟩ := (hQsimp (fseq i)).1
                obtain ⟨x₀, hψx0⟩ := hψsurj q₁
                obtain ⟨u, y, huy, huq, hyq⟩ := hfull12 (Quotient.mk ψ.ker.toSetoid x₀) q₂
                obtain ⟨x, hx, hx0, hxk⟩ := (hR12_iff (u, y)).mp huy
                have hψu : ψ.toFun u = q₂ := by
                  rw [← hyq]
                  exact (hψiff u (Quotient.mk _ y)).mp
                    ⟨(u, fun j => Quotient.mk _ ⟨x (e j).1.1.castSucc, hx.2.1 _⟩),
                     ⟨x, hx, hx0, fun _ => rfl⟩, rfl,
                     congrArg (Quotient.mk _) (Subtype.ext hxk)⟩
                have hψeq : ψ.toFun u = ψ.toFun x₀ := Quotient.exact huq
                exact hne (hψx0.symm.trans (hψeq.symm.trans hψu))
              have hstep_walk : ∀ (wα : CWalk scope v (vert (e i).1.1.castSucc)),
                  (∀ p ∈ R₁ ∩ R₂, (p.1.1, p.2.1) ∈ walkRel D R wα) →
                  QWalkRel f' (fseq i) wα ≠ Set.univ →
                  (⟨a₀, ha₀.1⟩, qTarget (fseq i) (hfseq i)) ∈ P := by
                intro wα hsubα hpropα
                obtain ⟨φ, _, hφiff⟩ := hqwalk_iso hpropα
                have hψ_eq_φ : ∀ u : D v, ψ.toFun u = φ.toFun (Quotient.mk ψ.ker.toSetoid u) := by
                  intro u
                  obtain ⟨y, huy⟩ := hR12_sd.1 u
                  obtain ⟨x, hx, hx0, hxk⟩ := (hR12_iff (u, y)).mp huy
                  have e1 : ψ.toFun u = Quotient.mk (e i).1.2.toSetoid y :=
                    (hψiff u _).mp ⟨(u, fun j => Quotient.mk _ ⟨x (e j).1.1.castSucc, hx.2.1 _⟩),
                      ⟨x, hx, hx0, fun _ => rfl⟩, rfl,
                      congrArg (Quotient.mk _) (Subtype.ext hxk)⟩
                  have e2 : φ.toFun (Quotient.mk ψ.ker.toSetoid u) =
                      Quotient.mk (e i).1.2.toSetoid y :=
                    (hφiff _ _).mp ⟨u, y, hsubα (u, y) huy, rfl, rfl⟩
                  exact e1.trans e2.symm
                have hval := hdom_forces_hom (hfseq i) wα ψ hψsurj
                  (fun u y huy => (hψ_eq_φ u).trans ((hφiff _ _).mp ⟨u, y, huy, rfl, rfl⟩))
                  ⟨a₀, ha₀.1⟩ ha₀
                exact (hψiff _ _).mpr hval
              by_cases h1u : QWalkRel f' (fseq i) w₁' = Set.univ
              · exact hstep_walk w₂' (fun _ hp => hp.2) (fun h2u => hnot_both ⟨h1u, h2u⟩)
              · exact hstep_walk w₁' (fun _ hp => hp.1) h1u)
        (fun i j _ => by
          let ki := (e i).1.1
          let kj := (e j).1.1
          by_cases hkij : ki = kj
          · have hveq : vert ki.castSucc = vert kj.castSucc := by rw [hkij]
            let η : CWalk scope (vert ki.castSucc) (vert kj.castSucc) := hveq ▸ .nil _
            obtain ⟨x, y, hxy, hx, hy⟩ := hqTarget_compat (hfseq i) (hfseq j) η
            have hxy_val : x.1 = y.1 := by
              rw [walkRel_eq_rec_right hveq] at hxy; exact hxy.1
            obtain ⟨seq, hseq, hseqk⟩ := hSeq_proj ki x.1 x.2
            refine ⟨(⟨seq 0, h0 ▸ hseq.2.1 0⟩,
              fun r => Quotient.mk _ ⟨seq (e r).1.1.castSucc, hseq.2.1 _⟩),
              ⟨seq, hseq, rfl, fun _ => rfl⟩, ?_, ?_⟩
            · exact (congrArg (Quotient.mk _) (Subtype.ext hseqk)).trans hx
            · have hseqj : seq kj.castSucc = y.1 := by rw [← hkij]; exact hseqk.trans hxy_val
              exact (congrArg (Quotient.mk _) (Subtype.ext hseqj)).trans hy
          · have hpair_ord : ∀ (i₁ i₂ : Fin m), (e i₁).1.1.1 < (e i₂).1.1.1 →
                ∃ seq, ∃ hseq : seq ∈ Seq,
                  Quotient.mk (e i₁).1.2.toSetoid ⟨seq (e i₁).1.1.castSucc, hseq.2.1 _⟩ =
                    qTarget (fseq i₁) (hfseq i₁) ∧
                  Quotient.mk (e i₂).1.2.toSetoid ⟨seq (e i₂).1.1.castSucc, hseq.2.1 _⟩ =
                    qTarget (fseq i₂) (hfseq i₂) := by
              intro i₁ i₂ hlt
              obtain ⟨w₁, w₂, harc, hsd⟩ := hsplit_arcs (e i₁).1.1 (e i₂).1.1 hlt
              by_cases h1u : QWalkRel (fseq i₁) (fseq i₂) w₁ = Set.univ
              · by_cases h2u : QWalkRel (fseq i₁) (fseq i₂) w₂ = Set.univ
                · let R₁ : Set (D (vert (e i₁).1.1.castSucc) × D (vert (e i₂).1.1.castSucc)) :=
                    {p | (p.1.1, p.2.1) ∈ walkRel D R w₁}
                  let R₂ : Set (D (vert (e i₁).1.1.castSucc) × D (vert (e i₂).1.1.castSucc)) :=
                    {p | (p.1.1, p.2.1) ∈ walkRel D R w₂}
                  have hfull := inter_subdirect_pc_full (hDid _) (hDid _) (hDA _) (hDA _)
                    (hD3 _) (hD3 _) (e i₁).2.choose (e i₂).2.choose (R₁ := R₁) (R₂ := R₂)
                    (fun s ps hps => walkRel_isSubuniverse hG.hDsub hG.hRsub w₁ s
                      (fun r => ((ps r).1.1, (ps r).2.1)) hps)
                    (fun s ps hps => walkRel_isSubuniverse hG.hDsub hG.hRsub w₂ s
                      (fun r => ((ps r).1.1, (ps r).2.1)) hps)
                    hsd
                    (fun q₁ q₂ => (Set.ext_iff.mp h1u (q₁, q₂)).mpr trivial)
                    (fun q₁ q₂ => (Set.ext_iff.mp h2u (q₁, q₂)).mpr trivial)
                  obtain ⟨a, b, hab, ha, hb⟩ :=
                    hfull (qTarget (fseq i₁) (hfseq i₁)) (qTarget (fseq i₂) (hfseq i₂))
                  obtain ⟨seq, hseq, h1, h2⟩ := (harc a.1 b.1).mp hab
                  exact ⟨seq, hseq, (congrArg (Quotient.mk _) (Subtype.ext h1)).trans ha,
                    (congrArg (Quotient.mk _) (Subtype.ext h2)).trans hb⟩
                · obtain ⟨φ, _, hφiff⟩ := hqwalk_iso h2u
                  have hφt : φ.toFun (qTarget (fseq i₁) (hfseq i₁)) =
                      qTarget (fseq i₂) (hfseq i₂) :=
                    (hφiff _ _).mp (hqTarget_compat (hfseq i₁) (hfseq i₂) w₂)
                  obtain ⟨a, ha⟩ := Quotient.exists_rep (qTarget (fseq i₁) (hfseq i₁))
                  obtain ⟨b, hb1, hb2⟩ := hsd.1 a
                  have hb : Quotient.mk (e i₂).1.2.toSetoid b = qTarget (fseq i₂) (hfseq i₂) := by
                    have e1 := (hφiff (Quotient.mk _ a) (Quotient.mk _ b)).mp ⟨a, b, hb2, rfl, rfl⟩
                    rw [ha, hφt] at e1; exact e1.symm
                  obtain ⟨seq, hseq, h1, h2⟩ := (harc a.1 b.1).mp ⟨hb1, hb2⟩
                  exact ⟨seq, hseq, (congrArg (Quotient.mk _) (Subtype.ext h1)).trans ha,
                    (congrArg (Quotient.mk _) (Subtype.ext h2)).trans hb⟩
              · obtain ⟨φ, _, hφiff⟩ := hqwalk_iso h1u
                have hφt : φ.toFun (qTarget (fseq i₁) (hfseq i₁)) =
                    qTarget (fseq i₂) (hfseq i₂) :=
                  (hφiff _ _).mp (hqTarget_compat (hfseq i₁) (hfseq i₂) w₁)
                obtain ⟨a, ha⟩ := Quotient.exists_rep (qTarget (fseq i₁) (hfseq i₁))
                obtain ⟨b, hb1, hb2⟩ := hsd.1 a
                have hb : Quotient.mk (e i₂).1.2.toSetoid b = qTarget (fseq i₂) (hfseq i₂) := by
                  have e1 := (hφiff (Quotient.mk _ a) (Quotient.mk _ b)).mp ⟨a, b, hb1, rfl, rfl⟩
                  rw [ha, hφt] at e1; exact e1.symm
                obtain ⟨seq, hseq, h1, h2⟩ := (harc a.1 b.1).mp ⟨hb1, hb2⟩
                exact ⟨seq, hseq, (congrArg (Quotient.mk _) (Subtype.ext h1)).trans ha,
                  (congrArg (Quotient.mk _) (Subtype.ext h2)).trans hb⟩
            rcases Nat.lt_or_gt_of_ne (fun h => hkij (Fin.ext h)) with hlt | hgt
            · obtain ⟨seq, hseq, hi1, hj1⟩ := hpair_ord i j hlt
              exact ⟨(⟨seq 0, h0 ▸ hseq.2.1 0⟩,
                fun r => Quotient.mk _ ⟨seq (e r).1.1.castSucc, hseq.2.1 _⟩),
                ⟨seq, hseq, rfl, fun _ => rfl⟩, hi1, hj1⟩
            · obtain ⟨seq, hseq, hj1, hi1⟩ := hpair_ord j i hgt
              exact ⟨(⟨seq 0, h0 ▸ hseq.2.1 0⟩,
                fun r => Quotient.mk _ ⟨seq (e r).1.1.castSucc, hseq.2.1 _⟩),
                ⟨seq, hseq, rfl, fun _ => rfl⟩, hi1, hj1⟩)
      obtain ⟨x, ⟨hxL0, hxD, hxstep⟩, hx0, hxq⟩ := hmem
      have hxD' : ∀ i : Fin (L + 1), x i ∈ D' (vert i) := by
        intro i
        by_cases hi : i.1 < L
        · let k : Fin L := ⟨i.1, hi⟩
          have hik : i = k.castSucc := Fin.ext rfl
          rw [hik]
          refine ⟨hxD k.castSucc, fun θ hmax hf => ?_⟩
          let cf : Fseq := ⟨⟨k, θ⟩, hmax, hf⟩
          have hgen : ∀ (p : Fseq), p = cf →
              Quotient.mk p.1.2.toSetoid ⟨x p.1.1.castSucc, hxD p.1.1.castSucc⟩ =
                qTarget ⟨⟨vert p.1.1.castSucc, p.1.2⟩, p.2.choose⟩ p.2.choose_spec →
              Quotient.mk θ.toSetoid ⟨x k.castSucc, hxD k.castSucc⟩ =
                qTarget ⟨⟨vert k.castSucc, θ⟩, hmax⟩ hf := by
            rintro _ rfl h; exact h
          exact hgen (e (e.symm cf)) (e.apply_symm_apply cf) (hxq (e.symm cf))
        · have hiL : i = Fin.last L := Fin.ext (by simp; omega)
          rw [hiL, hL, hxL0, hx0]; exact ha₀
      exact ⟨x, hx0, hxL0.trans hx0, hxD',
        fun k => lift_step_to_R' (edgeC k) ⟨_, hu k⟩ ⟨_, hv k⟩ (x k.castSucc) (x k.succ)
          (hxD' k.castSucc) (hxD' k.succ) (hxstep k)⟩
  exact ⟨D', R', ⟨hD'_sub, hD'_ne, hR'_sub, hR'_ne, fun _ _ hg => hg.2, h1min', hcyc'⟩,
    hD'_sub_D, hR'_sub_R, hD'_v0_ne⟩

/-- Theorem 6.1 `(i) → (iv)` (sharp width `(2, 3)`): every finite idempotent `a`-free algebra has
width `(2, 3)`. -/
theorem hasWidth_2_3_of_isAFree {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hA : 𝒜.IsAFree) : 𝒜.HasWidth 2 3 := by
  classical
  intro N ℐ hmin
  obtain ⟨D₀, hG₀⟩ := good_of_isKLMinimal_2_3 ℐ hmin
  let M := ℐ.constraints.length
  let scope : Fin M → Finset (Fin N) := fun c => (ℐ.constraints.get c).scope
  let R₀ : ∀ c : Fin M, Set (scope c → A) := fun c => (ℐ.constraints.get c).rel
  have : Fintype A := Fintype.ofFinite A
  let totalCard (D : Fin N → Set A) (R : ∀ c : Fin M, Set (scope c → A)) : ℕ :=
    (∑ v : Fin N, Nat.card (D v)) + ∑ c : Fin M, Nat.card (R c)
  have hind : ∀ k : ℕ, ∀ (D : Fin N → Set A) (R : ∀ c : Fin M, Set (scope c → A)),
      Good 𝒜 scope D R → (∀ c, R c ⊆ R₀ c) → totalCard D R ≤ k →
      ∃ f : Fin N → A, ∀ c : Fin M, (fun v : scope c => f v.1) ∈ R₀ c := by
    intro k
    induction k with
    | zero =>
      intro D R hG hRsub hle
      by_cases hN : N = 0
      · subst hN
        refine ⟨Fin.elim0, fun c => ?_⟩
        obtain ⟨g, hgR⟩ := hG.hRne c
        have heq : (fun v : scope c => Fin.elim0 v.1) = g := funext fun v => v.1.elim0
        rw [heq]; exact hRsub c hgR
      · have hpos : 0 < totalCard D R := by
          let v0 : Fin N := ⟨0, by omega⟩
          obtain ⟨a, ha⟩ := hG.hDne v0
          have : Fintype (D v0) := Fintype.ofFinite _
          have hcard_pos : 0 < Nat.card (D v0) := by
            rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩
          have hsum_ge : Nat.card (D v0) ≤ ∑ v : Fin N, Nat.card (D v) :=
            Finset.single_le_sum (f := fun v => Nat.card (D v))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ v0)
          dsimp only [totalCard]; omega
        omega
    | succ k ih =>
      intro D R hG hRsub hle
      have hshrink_card : ∀ (D' : Fin N → Set A) (R' : ∀ c : Fin M, Set (scope c → A)),
          (∀ v, D' v ⊆ D v) → (∀ c, R' c ⊆ R c) →
          ((∃ v, D' v ≠ D v) ∨ (∃ c, R' c ≠ R c)) → totalCard D' R' ≤ k := by
        intro D' R' hDs hRs hstr
        have hleV : ∀ v, Nat.card (D' v) ≤ Nat.card (D v) := fun v => by
          have : Fintype (D' v) := Fintype.ofFinite _; have : Fintype (D v) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Fintype.card_subtype, Fintype.card_subtype]
          exact Finset.card_le_card fun a ha =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, hDs v (Finset.mem_filter.mp ha).2⟩
        have hleC : ∀ c, Nat.card (R' c) ≤ Nat.card (R c) := fun c => by
          have : Fintype (scope c → A) := Fintype.ofFinite _
          have : Fintype (R' c) := Fintype.ofFinite _; have : Fintype (R c) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Fintype.card_subtype, Fintype.card_subtype]
          exact Finset.card_le_card fun f hf =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ f, hRs c (Finset.mem_filter.mp hf).2⟩
        have hlt : totalCard D' R' < totalCard D R := by
          rcases hstr with ⟨v, hne⟩ | ⟨c, hne⟩
          · have hlt_v : Nat.card (D' v) < Nat.card (D v) := by
              have : Fintype (D' v) := Fintype.ofFinite _
              have : Fintype (D v) := Fintype.ofFinite _
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
                Fintype.card_subtype, Fintype.card_subtype]
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ a, hDs v (Finset.mem_filter.mp ha).2⟩,
                fun h => hne (by ext a; simpa using Finset.ext_iff.mp h a)⟩)
            have h1 := Finset.sum_lt_sum (fun w _ => hleV w) ⟨v, Finset.mem_univ v, hlt_v⟩
            have h2 := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hleC c)
            dsimp only [totalCard]; omega
          · have hlt_c : Nat.card (R' c) < Nat.card (R c) := by
              have : Fintype (scope c → A) := Fintype.ofFinite _
              have : Fintype (R' c) := Fintype.ofFinite _
              have : Fintype (R c) := Fintype.ofFinite _
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
                Fintype.card_subtype, Fintype.card_subtype]
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun f hf =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ f, hRs c (Finset.mem_filter.mp hf).2⟩,
                fun h => hne (by ext f; simpa using Finset.ext_iff.mp h f)⟩)
            have h1 := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hleV w)
            have h2 := Finset.sum_lt_sum (fun c' _ => hleC c') ⟨c, Finset.mem_univ c, hlt_c⟩
            dsimp only [totalCard]; omega
        omega
      by_cases hsing : ∀ v : Fin N, Subsingleton (D v)
      · obtain ⟨f, hf⟩ := isSat_of_good_singleton hG hsing
        exact ⟨f, fun c => hRsub c (hf c)⟩
      · by_cases hlink : ∀ v : Fin N, ∀ a ∈ D v, ∀ b ∈ D v,
            ∃ γ : CWalk scope v v, (a, b) ∈ walkRel D R γ
        · by_cases hD3 : ∀ v : Fin N, (𝒜.restrict (D v) (hG.hDsub v)).IsAbs3Free
          · by_cases hR3 : ∀ c : Fin M, ((𝒜.pow (scope c)).restrict (R c) (hG.hRsub c)).IsAbs3Free
            · push Not at hsing
              obtain ⟨v₀, hnt₀⟩ := hsing
              obtain ⟨D', R', hG', hDs, hRs, hne⟩ :=
                shrink_pc_case4 hid hA hG hD3 hR3 v₀ hnt₀
              exact ih D' R' hG' (fun c f hf => hRsub c (hRs c hf))
                (hshrink_card D' R' hDs hRs (Or.inl ⟨v₀, hne⟩))
            · push Not at hR3
              obtain ⟨c₀, hc₀⟩ := hR3
              obtain ⟨D', R', hG', hDs, hRs, hstr⟩ := shrink_constraint_abs3 hid hG hD3 c₀ hc₀
              exact ih D' R' hG' (fun c f hf => hRsub c (hRs c hf))
                (hshrink_card D' R' hDs hRs hstr)
          · push Not at hD3
            obtain ⟨v₀, hv₀⟩ := hD3
            obtain ⟨D', R', hG', hDs, hRs, hstr⟩ := shrink_domain_abs3 hid hG v₀ hv₀
            exact ih D' R' hG' (fun c f hf => hRsub c (hRs c hf))
              (hshrink_card D' R' hDs hRs hstr)
        · push Not at hlink
          obtain ⟨v₀, a, ha, b, hb, hno⟩ := hlink
          obtain ⟨D', R', hG', hDs, hRs, hne⟩ :=
            shrink_not_linked hid hG v₀ (fun h => let ⟨γ, hγ⟩ := h a ha b hb; hno γ hγ)
          exact ih D' R' hG' (fun c f hf => hRsub c (hRs c hf))
            (hshrink_card D' R' hDs hRs (Or.inl ⟨v₀, hne⟩))
  obtain ⟨f, hf⟩ := hind (totalCard D₀ R₀) D₀ R₀ hG₀ (fun _ => Set.Subset.rfl) le_rfl
  refine ⟨f, fun c hc => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hc
  exact hf i

/-- Theorem 6.1 `(i) → (iv)`: every finite idempotent `a`-free algebra has bounded width. -/
theorem hasBoundedWidth_of_isAFree {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hA : 𝒜.IsAFree) : 𝒜.HasBoundedWidth :=
  ⟨2, 3, by decide, by decide, hasWidth_2_3_of_isAFree hid hA⟩

end

end Papers.arxiv_2104_11808

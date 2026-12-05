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

public import Papers.arxiv_2104_11808.Section6SynTerm

import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.Section4Abs
import Papers.arxiv_2104_11808.CyclicTerms
import Mathlib.Tactic.FinCases

/-!
# Section 6 (Part 4b): Polynomial Completeness, Essential Coordinates, and Subdirect Products

This module establishes the structural theorems for homomorphisms onto polynomially complete
algebras and subdirect products of `3`-absorption-free Taylor algebras:
- `no_essential_hom_to_pc_of_cyclic`: surjective homomorphisms from subalgebras of binary products
  onto nontrivial polynomially complete algebras in the presence of a cyclic term depend on at most
  one coordinate;
- `meet_prime_of_pc_max_cong`: maximal congruences with polynomially complete quotients are
  meet-prime in the congruence lattice;
- `exists_hom_of_proper_subdirect_simple`: proper subdirect binary relations into a simple
  `3`-abs-free Taylor algebra are graphs of surjective homomorphisms;
- `prod_abs3Free`, `pi_fin_abs3Free`, `subdirect_prod_pc_full`, and `mem_of_binary_compat`.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

namespace Papers.arxiv_2104_11808

universe u v w

public section

/-! ### Essential-Coordinate Dichotomy for Homomorphisms to PC Algebras -/

/-- In the presence of a cyclic syntactic term `τ` of arity `p > 1`, every surjective homomorphism
`φ : P → 𝒬` from a subalgebra `P ≤ 𝒟₁ × 𝒟₂` onto a nontrivial idempotent polynomially complete
algebra `𝒬` depends only on the first coordinate or only on the second coordinate. -/
theorem no_essential_hom_to_pc_of_cyclic {σ : AlgSignature.{u}}
    {D₁ : Type v} {D₂ : Type v} {Q : Type v}
    {𝒟₁ : FinAlg σ D₁} {𝒟₂ : FinAlg σ D₂} {𝒬 : FinAlg σ Q}
    (hQid : 𝒬.IsIdempotent) [Nontrivial Q] (hQpc : 𝒬.IsPolynomiallyComplete)
    {p : ℕ} (hp : 1 < p) (τ : SynTerm σ p) (hcyc₂ : IsCyclic (τ.eval 𝒟₂))
    {P : Set (D₁ × D₂)} (hP : (𝒟₁.prod 𝒟₂).IsSubuniverse P)
    (φ : ((𝒟₁.prod 𝒟₂).restrict P hP).Hom 𝒬) (hsurj : Function.Surjective φ.toFun) :
    (∀ u v : P, u.1.1 = v.1.1 → φ.toFun u = φ.toFun v) ∨
    (∀ u v : P, u.1.2 = v.1.2 → φ.toFun u = φ.toFun v) := by
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨u₀, u₁, hu1, hφu⟩, ⟨v₀, v₁, hv2, hφv⟩⟩ := hboth
  let a₀ := φ.toFun u₀
  let a₁ := φ.toFun u₁
  let b₀ := φ.toFun v₀
  let b₁ := φ.toFun v₁
  obtain ⟨uq, vq, hne⟩ := ‹Nontrivial Q›
  let palg := (𝒟₁.prod 𝒟₂).restrict P hP
  have hrect : ∀ f : (Fin 2 → Q) → Q,
      ∃ r₀₀ r₀₁ r₁₀ r₁₁ : P,
        r₀₀.1.1 = r₁₀.1.1 ∧ r₀₁.1.1 = r₁₁.1.1 ∧
        r₀₀.1.2 = r₀₁.1.2 ∧ r₁₀.1.2 = r₁₁.1.2 ∧
        φ.toFun r₀₀ = f ![a₀, b₀] ∧ φ.toFun r₀₁ = f ![a₀, b₁] ∧
        φ.toFun r₁₀ = f ![a₁, b₀] ∧ φ.toFun r₁₁ = f ![a₁, b₁] := by
    intro f
    obtain ⟨M, tQ, cs, htQ_clo, hft⟩ := hQpc 2 (by decide) f
    obtain ⟨η, hη⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htQ_clo)
    choose ps hps using fun m : Fin M => hsurj (cs m)
    let r₀₀ := η.eval palg (Fin.append ![u₀, v₀] ps)
    let r₀₁ := η.eval palg (Fin.append ![u₀, v₁] ps)
    let r₁₀ := η.eval palg (Fin.append ![u₁, v₀] ps)
    let r₁₁ := η.eval palg (Fin.append ![u₁, v₁] ps)
    have hfst : ∀ x : Fin (2 + M) → P,
        (η.eval palg x).1.1 = η.eval 𝒟₁ (fun i => (x i).1.1) := fun x => by
      rw [η.eval_restrict hP, η.eval_prod]
    have hsnd : ∀ x : Fin (2 + M) → P,
        (η.eval palg x).1.2 = η.eval 𝒟₂ (fun i => (x i).1.2) := fun x => by
      rw [η.eval_restrict hP, η.eval_prod]
    have hmap : ∀ x y : P, φ.toFun (η.eval palg (Fin.append ![x, y] ps)) =
        f ![φ.toFun x, φ.toFun y] := fun x y => by
      rw [η.map_hom φ, hη, hft]
      congr 1; funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · fin_cases i <;> simp [Fin.append_left]
      · simp [Fin.append_right, hps]
    refine ⟨r₀₀, r₀₁, r₁₀, r₁₁, ?_, ?_, ?_, ?_, hmap u₀ v₀, hmap u₀ v₁, hmap u₁ v₀, hmap u₁ v₁⟩
    · rw [hfst, hfst]; congr 1; funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · fin_cases i
        · simp [Fin.append_left, hu1]
        · simp [Fin.append_left]
      · simp [Fin.append_right]
    · rw [hfst, hfst]; congr 1; funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · fin_cases i
        · simp [Fin.append_left, hu1]
        · simp [Fin.append_left]
      · simp [Fin.append_right]
    · rw [hsnd, hsnd]; congr 1; funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · fin_cases i
        · simp [Fin.append_left]
        · simp [Fin.append_left, hv2]
      · simp [Fin.append_right]
    · rw [hsnd, hsnd]; congr 1; funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · fin_cases i
        · simp [Fin.append_left]
        · simp [Fin.append_left, hv2]
      · simp [Fin.append_right]
  have hcyc_step : ∀ (r₀₀ r₀₁ r₁₀ r₁₁ : P),
      r₀₀.1.1 = r₁₀.1.1 → r₀₁.1.1 = r₁₁.1.1 →
      r₀₀.1.2 = r₀₁.1.2 → r₁₀.1.2 = r₁₁.1.2 →
      ∀ k : ℕ, 1 ≤ k → k < p →
      τ.eval 𝒬 (fun i : Fin p => if i.1 < k then φ.toFun r₀₀ else φ.toFun r₁₁) =
      τ.eval 𝒬 (fun i : Fin p =>
        if i.1 = 0 then φ.toFun r₁₀
        else if i.1 < k then φ.toFun r₀₀
        else if i.1 = k then φ.toFun r₀₁
        else φ.toFun r₁₁) := by
    intro r₀₀ r₀₁ r₁₀ r₁₁ hx0 hx1 hy0 hy1 k hk1 hkp
    let a : Fin p → P := fun i => if i.1 < k then r₀₀ else r₁₁
    let b : Fin p → P := fun i =>
      if i.1 = 0 then r₁₀
      else if i.1 < k then r₀₀
      else if i.1 = k then r₀₁
      else r₁₁
    have hab : τ.eval palg a = τ.eval palg b := by
      apply Subtype.ext; apply Prod.ext
      · rw [τ.eval_restrict hP, τ.eval_prod, τ.eval_restrict hP, τ.eval_prod]
        dsimp only; congr 1; funext i
        dsimp only [a, b]
        by_cases h0 : i.1 = 0
        · simp [h0, show 0 < k by omega, hx0]
        · by_cases hlt : i.1 < k
          · simp [h0, hlt]
          · by_cases heq : i.1 = k
            · have hk0 : k ≠ 0 := by omega
              simp [heq, hk0, hx1]
            · simp [h0, hlt, heq]
      · rw [τ.eval_restrict hP, τ.eval_prod, τ.eval_restrict hP, τ.eval_prod]
        dsimp only
        rw [hcyc₂ (fun i => (b i).1.2)]
        congr 1; funext i
        dsimp only [a, b]
        by_cases hlast : i.1 + 1 < p
        · have hval : (cycShift i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlast
          rw [hval]
          by_cases hlt : i.1 < k
          · by_cases hlt1 : i.1 + 1 < k
            · simp [hlt, hlt1]
            · have heq1 : i.1 + 1 = k := by omega
              have hk0 : k ≠ 0 := by omega
              simp [hlt, heq1, hk0, hy0]
          · have hlt1 : ¬ (i.1 + 1 < k) := by omega
            have heq1 : i.1 + 1 ≠ k := by omega
            simp [hlt, hlt1, heq1]
        · have hi : i.1 + 1 = p := by omega
          have hval : (cycShift i).1 = 0 := by
            change (i.1 + 1) % p = 0; rw [hi, Nat.mod_self]
          rw [hval]
          have hlt : ¬ (i.1 < k) := by omega
          simp [hlt, hy1]
    have hmap := congrArg φ.toFun hab
    rw [τ.map_hom φ, τ.map_hom φ] at hmap
    convert hmap using 2
    · funext i; dsimp only [a]; split_ifs <;> rfl
    · funext i; dsimp only [b]; split_ifs <;> rfl
  -- Step 1 (`k = 1` with `f₁`): `τ(uq, vq, ..., vq) = vq`.
  have ha : a₀ ≠ a₁ := hφu
  have hb : b₀ ≠ b₁ := hφv
  let f₁ : (Fin 2 → Q) → Q := fun z => if z 0 = a₀ ∧ z 1 = b₀ then uq else vq
  obtain ⟨r₀₀, r₀₁, r₁₀, r₁₁, hx0, hx1, hy0, hy1, h00, h01, h10, h11⟩ := hrect f₁
  have hf1_00 : φ.toFun r₀₀ = uq := by rw [h00]; simp [f₁]
  have hf1_01 : φ.toFun r₀₁ = vq := by rw [h01]; simp [f₁, hb.symm]
  have hf1_10 : φ.toFun r₁₀ = vq := by rw [h10]; simp [f₁, ha.symm]
  have hf1_11 : φ.toFun r₁₁ = vq := by rw [h11]; simp [f₁, ha.symm]
  have hbase : τ.eval 𝒬 (fun i : Fin p => if i.1 < 1 then uq else vq) = vq := by
    have hs := hcyc_step r₀₀ r₀₁ r₁₀ r₁₁ hx0 hx1 hy0 hy1 1 le_rfl hp
    rw [hf1_00, hf1_01, hf1_10, hf1_11] at hs
    have hrhs : (fun i : Fin p =>
        if i.1 = 0 then vq else if i.1 < 1 then uq else if i.1 = 1 then vq else vq) =
        fun _ => vq := by
      funext i
      by_cases h0 : i.1 = 0
      · simp [h0]
      · have hlt : ¬ (i.1 < 1) := by omega
        simp [h0, hlt]
    rw [hrhs, (τ.eval_termOp 𝒬 (by omega)).idempotent hQid] at hs
    exact hs
  -- Step 2 (`1 ≤ k < p` with `f₂`): `τ(uq^k, vq^{p-k}) = τ(uq^{k+1}, vq^{p-k-1})`.
  let f₂ : (Fin 2 → Q) → Q := fun z => if z 0 = a₁ ∧ z 1 = b₁ then vq else uq
  obtain ⟨s₀₀, s₀₁, s₁₀, s₁₁, sx0, sx1, sy0, sy1, hs00, hs01, hs10, hs11⟩ := hrect f₂
  have hf2_00 : φ.toFun s₀₀ = uq := by rw [hs00]; simp [f₂, ha]
  have hf2_01 : φ.toFun s₀₁ = uq := by rw [hs01]; simp [f₂, ha]
  have hf2_10 : φ.toFun s₁₀ = uq := by rw [hs10]; simp [f₂, hb]
  have hf2_11 : φ.toFun s₁₁ = vq := by rw [hs11]; simp [f₂]
  have hstep : ∀ k, 1 ≤ k → k < p →
      τ.eval 𝒬 (fun i : Fin p => if i.1 < k then uq else vq) =
      τ.eval 𝒬 (fun i : Fin p => if i.1 < k + 1 then uq else vq) := by
    intro k hk1 hkp
    have hs := hcyc_step s₀₀ s₀₁ s₁₀ s₁₁ sx0 sx1 sy0 sy1 k hk1 hkp
    rw [hf2_00, hf2_01, hf2_10, hf2_11] at hs
    refine hs.trans (congrArg (τ.eval 𝒬) ?_)
    funext i
    by_cases h0 : i.1 = 0
    · simp [h0]
    · by_cases hlt : i.1 < k
      · simp [h0, hlt, show i.1 < k + 1 by omega]
      · by_cases heq : i.1 = k
        · simp [heq]
        · have hge : ¬ (i.1 < k + 1) := by omega
          simp [h0, hlt, heq, hge]
  have hall : ∀ k, 1 ≤ k → k ≤ p →
      τ.eval 𝒬 (fun i : Fin p => if i.1 < k then uq else vq) = vq := by
    intro k hk1 hkp
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; exact hbase
      · rw [← hstep k (by omega) (by omega)]
        exact ih (by omega) (by omega)
  have hp_eq := hall p (by omega) le_rfl
  have hconst : (fun i : Fin p => if i.1 < p then uq else vq) = fun _ => uq := by
    funext i; simp [i.2]
  rw [hconst, (τ.eval_termOp 𝒬 (by omega)).idempotent hQid] at hp_eq
  exact hne hp_eq

/-- Every maximal congruence whose quotient is polynomially complete (with a cyclic term) is
meet-prime in the congruence lattice. -/
theorem meet_prime_of_pc_max_cong {σ : AlgSignature.{u}} {A : Type v}
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent)
    {p : ℕ} (hp : 1 < p) (τ : SynTerm σ p) (hcyc : IsCyclic (τ.eval 𝒜))
    {θ α β : 𝒜.Congruence} (hmax : θ.IsMaximal)
    (hQpc : (𝒜.quotient θ).IsPolynomiallyComplete)
    (hle : ∀ x y : A, α.rel x y → β.rel x y → θ.rel x y) :
    (∀ x y : A, α.rel x y → θ.rel x y) ∨ (∀ x y : A, β.rel x y → θ.rel x y) := by
  let 𝒬 := 𝒜.quotient θ
  have hQsimp : 𝒬.IsSimple := 𝒜.quotient_isSimple_of_isMaximal hmax
  have : Nontrivial (Quotient θ.toSetoid) := hQsimp.1
  let P : Set (Quotient α.toSetoid × Quotient β.toSetoid) :=
    {z | ∃ a : A, Quotient.mk α.toSetoid a = z.1 ∧ Quotient.mk β.toSetoid a = z.2}
  have hP : ((𝒜.quotient α).prod (𝒜.quotient β)).IsSubuniverse P := fun s zs hzs => by
    choose as has1 has2 using hzs
    refine ⟨𝒜.interp s as, ?_, ?_⟩
    · change Quotient.mk α.toSetoid (𝒜.interp s as) = (𝒜.quotient α).interp s (fun i => (zs i).1)
      rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact has1 i
    · change Quotient.mk β.toSetoid (𝒜.interp s as) = (𝒜.quotient β).interp s (fun i => (zs i).2)
      rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact has2 i
  let φfun : P → Quotient θ.toSetoid := fun z => Quotient.mk θ.toSetoid z.2.choose
  have hφ_eq : ∀ a : A, ∀ h : (Quotient.mk α.toSetoid a, Quotient.mk β.toSetoid a) ∈ P,
      φfun ⟨_, h⟩ = Quotient.mk θ.toSetoid a := fun a h => by
    obtain ⟨h1, h2⟩ := h.choose_spec
    exact Quotient.sound (hle _ a (Quotient.exact h1) (Quotient.exact h2))
  let φ : (((𝒜.quotient α).prod (𝒜.quotient β)).restrict P hP).Hom 𝒬 :=
    { toFun := φfun
      map_interp := fun s zs => by
        let a := 𝒜.interp s (fun i => (zs i).2.choose)
        have h1 : (𝒜.quotient α).interp s (fun i => (zs i).1.1) = Quotient.mk α.toSetoid a := by
          rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact (zs i).2.choose_spec.1.symm
        have h2 : (𝒜.quotient β).interp s (fun i => (zs i).1.2) = Quotient.mk β.toSetoid a := by
          rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact (zs i).2.choose_spec.2.symm
        have hres : (((𝒜.quotient α).prod (𝒜.quotient β)).restrict P hP).interp s zs =
            ⟨(Quotient.mk α.toSetoid a, Quotient.mk β.toSetoid a), ⟨a, rfl, rfl⟩⟩ :=
          Subtype.ext (Prod.ext h1 h2)
        rw [hres, hφ_eq a ⟨a, rfl, rfl⟩, ← FinAlg.quotient_interp_mk] }
  have hsurj : Function.Surjective φ.toFun := fun q => by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    exact ⟨⟨(Quotient.mk α.toSetoid a, Quotient.mk β.toSetoid a), a, rfl, rfl⟩, hφ_eq a _⟩
  rcases no_essential_hom_to_pc_of_cyclic (𝒜.quotient_idempotent hid θ) hQpc hp τ
      (τ.isCyclic_quotient β hcyc) hP φ hsurj with h1 | h2
  · refine Or.inl fun x y hxy => ?_
    have h := h1 ⟨(Quotient.mk α.toSetoid x, Quotient.mk β.toSetoid x), x, rfl, rfl⟩
      ⟨(Quotient.mk α.toSetoid y, Quotient.mk β.toSetoid y), y, rfl, rfl⟩ (Quotient.sound hxy)
    dsimp [φ] at h
    rw [hφ_eq, hφ_eq] at h
    exact Quotient.exact h
  · refine Or.inr fun x y hxy => ?_
    have h := h2 ⟨(Quotient.mk α.toSetoid x, Quotient.mk β.toSetoid x), x, rfl, rfl⟩
      ⟨(Quotient.mk α.toSetoid y, Quotient.mk β.toSetoid y), y, rfl, rfl⟩ (Quotient.sound hxy)
    dsimp [φ] at h
    rw [hφ_eq, hφ_eq] at h
    exact Quotient.exact h

/-! ### Subdirect Products, `3`-Absorption-Freeness, and Compatibility -/

/-- Helper: a non-linked subdirect binary subalgebra `R ≤_sd 𝒜 × 𝒬` with `𝒬` simple is the graph of
a surjective homomorphism `𝒜 → 𝒬`. -/
theorem exists_hom_of_not_isLinked_simple {σ : AlgSignature.{u}} {A : Type v} {Q : Type v}
    [Finite A] [Finite Q] {𝒜 : FinAlg σ A} {𝒬 : FinAlg σ Q} (hQsimp : 𝒬.IsSimple)
    {R : Set (A × Q)} (hRsub : (𝒜.prod 𝒬).IsSubuniverse R) (hRsubd : IsSubdirect₂ R)
    (hnlink : ¬ IsLinked R) :
    ∃ φ : 𝒜.Hom 𝒬, Function.Surjective φ.toFun ∧ ∀ a q, (a, q) ∈ R ↔ φ.toFun a = q := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype Q := Fintype.ofFinite Q
  let Rinv : Set (Q × A) := relInv R
  have hRinv_sub : (𝒬.prod 𝒜).IsSubuniverse Rinv := fun s ps hps =>
    hRsub s (fun i => ((ps i).2, (ps i).1)) hps
  have hRinv_subd : ∀ q : Q, ∃ a : A, (q, a) ∈ Rinv := hRsubd.2
  let μ := linkedCongruence hRinv_sub hRinv_subd
  rcases hQsimp.2 μ with hbot | htop
  · have huniq : ∀ a q₁ q₂, (a, q₁) ∈ R → (a, q₂) ∈ R → q₁ = q₂ := by
      intro a q₁ q₂ h1 h2
      have hrel : μ.rel q₁ q₂ := (relIterComp_relSub_eq_eqvGen hRinv_subd q₁ q₂).mpr
        (Relation.ReflTransGen.single ⟨a, h1, h2⟩)
      rw [hbot] at hrel; exact hrel
    choose f hf using hRsubd.1
    refine ⟨{
      toFun := f
      map_interp := fun s xs => huniq _ _ _ (hf _)
        (hRsub s (fun i => (xs i, f (xs i))) (fun i => hf (xs i))) },
      fun q => by obtain ⟨a, ha⟩ := hRsubd.2 q; exact ⟨a, huniq a (f a) q (hf a) ha⟩,
      fun a q => ⟨fun h => huniq a (f a) q (hf a) h, fun h => h ▸ hf a⟩⟩
  · exfalso; apply hnlink
    let k := Fintype.card Q
    have hinv_all : ∀ q₁ q₂ : Q, (q₁, q₂) ∈ relIterComp (relSub Rinv Rinv) k := fun q₁ q₂ => by
      have h : μ.rel q₁ q₂ := by rw [htop]; trivial
      exact h
    have hstep : ∀ m q₁ q₂, (q₁, q₂) ∈ relIterComp (relSub Rinv Rinv) m →
        ∀ a₁ a₂, (a₁, q₁) ∈ R → (a₂, q₂) ∈ R →
          (a₁, a₂) ∈ relIterComp (relSub R R) (m + 1) := by
      intro m
      induction m with
      | zero =>
        rintro q₁ q₂ ⟨a, h1, h2⟩ a₁ a₂ ha₁ ha₂
        exact ⟨a, ⟨q₁, ha₁, h1⟩, ⟨q₂, h2, ha₂⟩⟩
      | succ m ih =>
        rintro q₁ q₂ ⟨q, h1, ⟨a, ha1, ha2⟩⟩ a₁ a₂ ha₁ ha₂
        exact ⟨a, ih q₁ q h1 a₁ a ha₁ ha1, ⟨q₂, ha2, ha₂⟩⟩
    refine ⟨k + 1, ?_⟩
    ext ⟨a₁, a₂⟩
    have hfst : Prod.fst '' R = Set.univ := by
      ext a; simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
        Set.mem_univ, iff_true]; exact hRsubd.1 a
    rw [hfst, Set.univ_prod_univ]
    simp only [Set.mem_univ, iff_true]
    obtain ⟨q₁, hq₁⟩ := hRsubd.1 a₁
    obtain ⟨q₂, hq₂⟩ := hRsubd.1 a₂
    exact hstep k q₁ q₂ (hinv_all q₁ q₂) a₁ a₂ hq₁ hq₂

/-- A proper subdirect binary subalgebra `R ≤_sd 𝒟 × 𝒬` with `𝒟, 𝒬` finite idempotent Taylor
`3`-abs-free and `𝒬` simple is the graph of a surjective homomorphism `𝒟 → 𝒬`. -/
theorem exists_hom_of_proper_subdirect_simple {σ : AlgSignature.{u}} {D : Type v} {Q : Type v}
    [Finite D] [Finite Q] {𝒟 : FinAlg σ D} {𝒬 : FinAlg σ Q}
    (hDid : 𝒟.IsIdempotent) (hQid : 𝒬.IsIdempotent) (hQT : 𝒬.IsTaylor)
    (hD3 : 𝒟.IsAbs3Free) (hQ3 : 𝒬.IsAbs3Free) (hQsimp : 𝒬.IsSimple)
    {R : Set (D × Q)} (hRsub : (𝒟.prod 𝒬).IsSubuniverse R) (hRsubd : IsSubdirect₂ R)
    (hRprop : IsProper R) :
    ∃ φ : 𝒟.Hom 𝒬, Function.Surjective φ.toFun ∧ ∀ d q, (d, q) ∈ R ↔ φ.toFun d = q := by
  refine exists_hom_of_not_isLinked_simple hQsimp hRsub hRsubd fun hlink => ?_
  rcases cor_B9 hDid hQid hQT hRsub hRsubd hRprop hlink with ⟨B, hnt, h3⟩ | ⟨B, hnt, h3⟩
  · exact hD3 B hnt h3
  · exact hQ3 B hnt h3

/-- Binary product of finite idempotent Taylor `3`-absorption-free algebras is `3`-abs-free. -/
theorem prod_abs3Free {σ : AlgSignature.{u}} {D₁ : Type v} {D₂ : Type v} [Finite D₁] [Finite D₂]
    {𝒟₁ : FinAlg σ D₁} {𝒟₂ : FinAlg σ D₂}
    (h1id : 𝒟₁.IsIdempotent) (h2id : 𝒟₂.IsIdempotent)
    (h2T : 𝒟₂.IsTaylor) (h13 : 𝒟₁.IsAbs3Free) (h23 : 𝒟₂.IsAbs3Free) :
    (𝒟₁.prod 𝒟₂).IsAbs3Free := by
  intro C ⟨hCne, hCprop⟩ ⟨hCsub, tP, htP_clo, htP_abs⟩
  obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htP_clo)
  have hCsubd : IsSubdirect₂ C := by
    constructor
    · intro x
      let P₁ : Set D₁ := {a | ∃ y : D₂, (a, y) ∈ C}
      have hP₁3 : 𝒟₁.Absorbs 3 P₁ := by
        refine ⟨fun s xs hxs => ?_, τ.eval 𝒟₁,
          FinAlg.mem_clone_iff.mpr (τ.eval_termOp 𝒟₁ (by decide)), fun xs hxs => ?_⟩
        · choose ys hys using hxs
          exact ⟨𝒟₂.interp s ys, hCsub s (fun i => (xs i, ys i)) hys⟩
        · have hex : ∀ i : Fin 3, ∃ y : D₂, (xs i ∈ P₁ → (xs i, y) ∈ C) := fun i => by
            by_cases hi : xs i ∈ P₁
            · obtain ⟨y, hyC⟩ := hi; exact ⟨y, fun _ => hyC⟩
            · obtain ⟨⟨_, y₀⟩, _⟩ := hCne; exact ⟨y₀, fun h => (hi h).elim⟩
          choose ys hys using hex
          have hmem : τ.eval (𝒟₁.prod 𝒟₂) (fun i => (xs i, ys i)) ∈ C := by
            rw [hτ]; exact htP_abs (fun i => (xs i, ys i)) fun i j hij =>
              (hxs i j hij).imp (hys i) (hys j)
          rw [τ.eval_prod] at hmem
          exact ⟨_, hmem⟩
      have hP₁univ : P₁ = Set.univ := by
        by_contra hprop
        obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hCne
        exact h13 P₁ ⟨⟨x₀, y₀, hxy₀⟩, hprop⟩ hP₁3
      exact (Set.ext_iff.mp hP₁univ x).mpr trivial
    · intro y
      let P₂ : Set D₂ := {b | ∃ x : D₁, (x, b) ∈ C}
      have hP₂3 : 𝒟₂.Absorbs 3 P₂ := by
        refine ⟨fun s ys hys => ?_, τ.eval 𝒟₂,
          FinAlg.mem_clone_iff.mpr (τ.eval_termOp 𝒟₂ (by decide)), fun ys hys => ?_⟩
        · choose xs hxs using hys
          exact ⟨𝒟₁.interp s xs, hCsub s (fun i => (xs i, ys i)) hxs⟩
        · have hex : ∀ i : Fin 3, ∃ x : D₁, (ys i ∈ P₂ → (x, ys i) ∈ C) := fun i => by
            by_cases hi : ys i ∈ P₂
            · obtain ⟨x, hxC⟩ := hi; exact ⟨x, fun _ => hxC⟩
            · obtain ⟨⟨x₀, _⟩, _⟩ := hCne; exact ⟨x₀, fun h => (hi h).elim⟩
          choose xs hxs using hex
          have hmem : τ.eval (𝒟₁.prod 𝒟₂) (fun i => (xs i, ys i)) ∈ C := by
            rw [hτ]; exact htP_abs (fun i => (xs i, ys i)) fun i j hij =>
              (hys i j hij).imp (hxs i) (hxs j)
          rw [τ.eval_prod] at hmem
          exact ⟨_, hmem⟩
      have hP₂univ : P₂ = Set.univ := by
        by_contra hprop
        obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hCne
        exact h23 P₂ ⟨⟨y₀, x₀, hxy₀⟩, hprop⟩ hP₂3
      exact (Set.ext_iff.mp hP₂univ y).mpr trivial
  by_cases hlink : IsLinked C
  · rcases cor_B9 h1id h2id h2T hCsub hCsubd hCprop hlink with ⟨B, hnt, h3⟩ | ⟨B, hnt, h3⟩
    · exact h13 B hnt h3
    · exact h23 B hnt h3
  · have : Fintype D₂ := Fintype.ofFinite D₂
    let Cinv : Set (D₂ × D₁) := relInv C
    have hCinv_sub : (𝒟₂.prod 𝒟₁).IsSubuniverse Cinv := fun s ps hps =>
      hCsub s (fun i => ((ps i).2, (ps i).1)) hps
    let μ := linkedCongruence hCinv_sub hCsubd.2
    have hμprop : μ.IsProper := by
      intro htop; apply hlink
      let k := Fintype.card D₂
      have hstep : ∀ m y₁ y₂, (y₁, y₂) ∈ relIterComp (relSub Cinv Cinv) m →
          ∀ x₁ x₂, (x₁, y₁) ∈ C → (x₂, y₂) ∈ C →
            (x₁, x₂) ∈ relIterComp (relSub C C) (m + 1) := by
        intro m
        induction m with
        | zero =>
          rintro y₁ y₂ ⟨x, h1, h2⟩ x₁ x₂ hx₁ hx₂
          exact ⟨x, ⟨y₁, hx₁, h1⟩, ⟨y₂, h2, hx₂⟩⟩
        | succ m ih =>
          rintro y₁ y₂ ⟨y, h1, ⟨x, hx1, hx2⟩⟩ x₁ x₂ hx₁ hx₂
          exact ⟨x, ih y₁ y h1 x₁ x hx₁ hx1, ⟨y₂, hx2, hx₂⟩⟩
      refine ⟨k + 1, ?_⟩
      ext ⟨x₁, x₂⟩
      have hfst : Prod.fst '' C = Set.univ := by
        ext x; simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
          Set.mem_univ, iff_true]; exact hCsubd.1 x
      rw [hfst, Set.univ_prod_univ]; simp only [Set.mem_univ, iff_true]
      obtain ⟨y₁, hy₁⟩ := hCsubd.1 x₁; obtain ⟨y₂, hy₂⟩ := hCsubd.1 x₂
      have hrel : μ.rel y₁ y₂ := by rw [htop]; trivial
      exact hstep k y₁ y₂ hrel x₁ x₂ hy₁ hy₂
    obtain ⟨θ, hμθ, hθmax⟩ := 𝒟₂.exists_maximal_congruence μ hμprop
    let 𝒬 := 𝒟₂.quotient θ
    have hQsimp : 𝒬.IsSimple := 𝒟₂.quotient_isSimple_of_isMaximal hθmax
    have hQ3 : 𝒬.IsAbs3Free := isAbs3Free_quotient θ h23
    let CQ : Set (D₁ × Quotient θ.toSetoid) :=
      {p | ∃ y : D₂, (p.1, y) ∈ C ∧ Quotient.mk θ.toSetoid y = p.2}
    have hCQ_subd : IsSubdirect₂ CQ :=
      ⟨fun x => by obtain ⟨y, hy⟩ := hCsubd.1 x; exact ⟨Quotient.mk θ.toSetoid y, y, hy, rfl⟩,
       fun q => by
        obtain ⟨y, rfl⟩ := Quotient.exists_rep q
        obtain ⟨x, hx⟩ := hCsubd.2 y
        exact ⟨x, y, hx, rfl⟩⟩
    have hCQ_func : ∀ x q₁ q₂, (x, q₁) ∈ CQ → (x, q₂) ∈ CQ → q₁ = q₂ := by
      rintro x q₁ q₂ ⟨y₁, h1, rfl⟩ ⟨y₂, h2, rfl⟩
      apply Quotient.sound
      exact hμθ y₁ y₂ ((relIterComp_relSub_eq_eqvGen hCsubd.2 y₁ y₂).mpr
        (Relation.ReflTransGen.single (show (y₁, y₂) ∈ relSub Cinv Cinv from ⟨x, h1, h2⟩)))
    obtain ⟨q₀, q₁, hqne⟩ := hQsimp.1
    have hmaj : ∀ a b : Quotient θ.toSetoid,
        τ.eval 𝒬 ![a, a, b] = a ∧ τ.eval 𝒬 ![a, b, a] = a ∧ τ.eval 𝒬 ![b, a, a] = a := by
      intro a b
      obtain ⟨x, hx⟩ := hCQ_subd.2 a
      obtain ⟨y₁, hy₁C, hy₁q⟩ := hx
      obtain ⟨y₂, hy₂q⟩ := Quotient.exists_rep b
      have hxa : (x, a) ∈ CQ := ⟨y₁, hy₁C, hy₁q⟩
      have h1 : (x, τ.eval 𝒬 ![a, a, b]) ∈ CQ := by
        have hmem : τ.eval (𝒟₁.prod 𝒟₂) ![(x, y₁), (x, y₁), (x, y₂)] ∈ C := by
          rw [hτ]; exact htP_abs ![(x, y₁), (x, y₁), (x, y₂)] fun i j hij => by
            fin_cases i <;> fin_cases j <;> simp_all
        rw [τ.eval_prod] at hmem
        have hxid : τ.eval 𝒟₁ (fun i => (![(x, y₁), (x, y₁), (x, y₂)] i).1) = x := by
          have : (fun i : Fin 3 => (![(x, y₁), (x, y₁), (x, y₂)] i).1) = fun _ => x := by
            funext i; fin_cases i <;> rfl
          rw [this, (τ.eval_termOp 𝒟₁ (by decide)).idempotent h1id]
        rw [hxid] at hmem
        refine ⟨_, hmem, ?_⟩
        rw [← τ.eval_quotient θ]
        congr 1; funext i; fin_cases i <;> simp [hy₁q, hy₂q]
      have h2 : (x, τ.eval 𝒬 ![a, b, a]) ∈ CQ := by
        have hmem : τ.eval (𝒟₁.prod 𝒟₂) ![(x, y₁), (x, y₂), (x, y₁)] ∈ C := by
          rw [hτ]; exact htP_abs ![(x, y₁), (x, y₂), (x, y₁)] fun i j hij => by
            fin_cases i <;> fin_cases j <;> simp_all
        rw [τ.eval_prod] at hmem
        have hxid : τ.eval 𝒟₁ (fun i => (![(x, y₁), (x, y₂), (x, y₁)] i).1) = x := by
          have : (fun i : Fin 3 => (![(x, y₁), (x, y₂), (x, y₁)] i).1) = fun _ => x := by
            funext i; fin_cases i <;> rfl
          rw [this, (τ.eval_termOp 𝒟₁ (by decide)).idempotent h1id]
        rw [hxid] at hmem
        refine ⟨_, hmem, ?_⟩
        rw [← τ.eval_quotient θ]
        congr 1; funext i; fin_cases i <;> simp [hy₁q, hy₂q]
      have h3 : (x, τ.eval 𝒬 ![b, a, a]) ∈ CQ := by
        have hmem : τ.eval (𝒟₁.prod 𝒟₂) ![(x, y₂), (x, y₁), (x, y₁)] ∈ C := by
          rw [hτ]; exact htP_abs ![(x, y₂), (x, y₁), (x, y₁)] fun i j hij => by
            fin_cases i <;> fin_cases j <;> simp_all
        rw [τ.eval_prod] at hmem
        have hxid : τ.eval 𝒟₁ (fun i => (![(x, y₂), (x, y₁), (x, y₁)] i).1) = x := by
          have : (fun i : Fin 3 => (![(x, y₂), (x, y₁), (x, y₁)] i).1) = fun _ => x := by
            funext i; fin_cases i <;> rfl
          rw [this, (τ.eval_termOp 𝒟₁ (by decide)).idempotent h1id]
        rw [hxid] at hmem
        refine ⟨_, hmem, ?_⟩
        rw [← τ.eval_quotient θ]
        congr 1; funext i; fin_cases i <;> simp [hy₁q, hy₂q]
      exact ⟨hCQ_func x _ _ h1 hxa, hCQ_func x _ _ h2 hxa, hCQ_func x _ _ h3 hxa⟩
    refine hQ3 {q₀} ⟨⟨q₀, rfl⟩, fun hall =>
        hqne (show q₁ = q₀ from (Set.ext_iff.mp hall q₁).mpr trivial).symm⟩
      ⟨𝒬.isSubuniverse_singleton (𝒟₂.quotient_idempotent h2id θ) q₀,
       τ.eval 𝒬, FinAlg.mem_clone_iff.mpr (τ.eval_termOp 𝒬 (by decide)), fun v hv => ?_⟩
    by_cases h0 : v 0 = q₀
    · by_cases h1 : v 1 = q₀
      · have : v = ![q₀, q₀, v 2] := by funext i; fin_cases i <;> simp [h0, h1]
        rw [this]; exact (hmaj q₀ (v 2)).1
      · have h2 : v 2 = q₀ := (hv 1 2 (by decide)).resolve_left h1
        have : v = ![q₀, v 1, q₀] := by funext i; fin_cases i <;> simp [h0, h2]
        rw [this]; exact (hmaj q₀ (v 1)).2.1
    · have h1 : v 1 = q₀ := (hv 0 1 (by decide)).resolve_left h0
      have h2 : v 2 = q₀ := (hv 0 2 (by decide)).resolve_left h0
      have : v = ![v 0, q₀, q₀] := by funext i; fin_cases i <;> simp [h1, h2]
      rw [this]; exact (hmaj q₀ (v 0)).2.2

/-- Dependent product of `Fin m` finite idempotent Taylor `3`-abs-free algebras is `3`-abs-free. -/
theorem pi_fin_abs3Free {σ : AlgSignature.{u}} :
    ∀ (m : ℕ) {Q : Fin m → Type v} [∀ i, Finite (Q i)] {𝒬 : ∀ i, FinAlg σ (Q i)},
      (∀ i, (𝒬 i).IsIdempotent) → (∀ i, (𝒬 i).IsTaylor) → (∀ i, (𝒬 i).IsAbs3Free) →
      (FinAlg.pi 𝒬).IsAbs3Free := by
  intro m
  induction m with
  | zero =>
    intro Q _ 𝒬 _ _ _ B ⟨⟨b₀, hb₀⟩, hprop⟩ _
    apply hprop; ext b
    have : b = b₀ := funext fun i => i.elim0
    exact ⟨fun _ => trivial, fun _ => this ▸ hb₀⟩
  | succ m ih =>
    intro Q _ 𝒬 hid hT h3
    let Q' : Fin m → Type v := fun i => Q i.castSucc
    let 𝒬' : ∀ i, FinAlg σ (Q' i) := fun i => 𝒬 i.castSucc
    have h'3 : (FinAlg.pi 𝒬').IsAbs3Free :=
      ih (fun i => hid i.castSucc) (fun i => hT i.castSucc) (fun i => h3 i.castSucc)
    have hprod3 : ((FinAlg.pi 𝒬').prod (𝒬 (Fin.last m))).IsAbs3Free :=
      prod_abs3Free (FinAlg.pi_idempotent fun i => hid i.castSucc) (hid (Fin.last m))
        (hT (Fin.last m)) h'3 (h3 (Fin.last m))
    let φ : ((FinAlg.pi 𝒬').prod (𝒬 (Fin.last m))).Hom (FinAlg.pi 𝒬) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        map_interp := fun s xs => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc, FinAlg.pi_interp_apply, FinAlg.prod_interp_snd]
          · simp [𝒬', Fin.snoc, FinAlg.pi_interp_apply, FinAlg.prod_interp_fst] }
    have hsurj : Function.Surjective φ.toFun := fun f =>
      ⟨(fun j => f j.castSucc, f (Fin.last m)), by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [φ, Fin.snoc]⟩
    exact isAbs3Free_of_surj_hom φ hsurj hprod3

/-- Helper: `Fin.snoc (fun j => f j.castSucc) (f (Fin.last m)) = f`. -/
private theorem snoc_castSucc_last {m : ℕ} {Q : Fin (m + 1) → Type v} (f : ∀ i, Q i) :
    Fin.snoc (fun j : Fin m => f j.castSucc) (f (Fin.last m)) = f := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]

/-- A surjective homomorphism from `D × ∏_{i : Fin m} Q_i` onto a nontrivial PC algebra `𝒬_last`
depends only on `D` or only on a single factor `Q_i`. -/
private theorem no_essential_hom_prod_pi_to_pc {σ : AlgSignature.{u}}
    {D : Type v} {𝒟 : FinAlg σ D}
    {Qlast : Type v} {𝒬last : FinAlg σ Qlast}
    (hQlid : 𝒬last.IsIdempotent) [Nontrivial Qlast] (hQlpc : 𝒬last.IsPolynomiallyComplete)
    {p : ℕ} (hp : 1 < p) (τ : SynTerm σ p) :
    ∀ (m : ℕ) {Q : Fin m → Type v} {𝒬 : ∀ i, FinAlg σ (Q i)},
      (∀ i, IsCyclic (τ.eval (𝒬 i))) →
      ∀ (φ : (𝒟.prod (FinAlg.pi 𝒬)).Hom 𝒬last), Function.Surjective φ.toFun →
      (∀ u v : D × (∀ i, Q i), u.1 = v.1 → φ.toFun u = φ.toFun v) ∨
      (∃ i : Fin m, ∀ u v : D × (∀ i, Q i), u.2 i = v.2 i → φ.toFun u = φ.toFun v) := by
  intro m
  induction m with
  | zero =>
    intro Q 𝒬 _ φ _
    refine Or.inl fun u v huv => ?_
    congr 1; exact Prod.ext huv (funext fun i => i.elim0)
  | succ m ih =>
    intro Q 𝒬 hcycQ φ hsurj
    let Q' : Fin m → Type v := fun i => Q i.castSucc
    let 𝒬' : ∀ i, FinAlg σ (Q' i) := fun i => 𝒬 i.castSucc
    let 𝒰 := 𝒟.prod (FinAlg.pi 𝒬')
    let e : ((D × (∀ i, Q' i)) × Q (Fin.last m)) ≃ (D × (∀ i, Q i)) :=
      { toFun := fun z => (z.1.1, Fin.snoc z.1.2 z.2)
        invFun := fun z => ((z.1, fun j => z.2 j.castSucc), z.2 (Fin.last m))
        left_inv := fun z => Prod.ext (Prod.ext rfl (by funext j; simp [Fin.snoc]))
          (by simp [Fin.snoc])
        right_inv := fun z => Prod.ext rfl (snoc_castSucc_last z.2) }
    let φ' : ((𝒰.prod (𝒬 (Fin.last m))).restrict Set.univ (𝒰.prod _).isSubuniverse_univ).Hom
        𝒬last :=
      { toFun := fun z => φ.toFun (e z.1)
        map_interp := fun s zs => by
          change φ.toFun (e _) = 𝒬last.interp s (fun r => φ.toFun (e (zs r).1))
          rw [← φ.map_interp]
          congr 1; apply Prod.ext
          · rfl
          · funext i
            refine Fin.lastCases ?_ (fun j => ?_) i <;>
              simp [e, 𝒰, 𝒬', Fin.snoc, FinAlg.pi_interp_apply, FinAlg.prod_interp_fst,
                FinAlg.prod_interp_snd, FinAlg.restrict_interp_val] }
    have hsurj' : Function.Surjective φ'.toFun := fun q => by
      obtain ⟨z, hz⟩ := hsurj q
      exact ⟨⟨e.symm z, trivial⟩, by dsimp [φ']; rw [e.apply_symm_apply, hz]⟩
    rcases no_essential_hom_to_pc_of_cyclic hQlid hQlpc hp τ (hcycQ (Fin.last m))
        (𝒰.prod _).isSubuniverse_univ φ' hsurj' with h1 | h2
    · have hne_last : Nonempty (Q (Fin.last m)) := by
        obtain ⟨z, _⟩ := hsurj (Classical.arbitrary Qlast)
        exact ⟨z.2 (Fin.last m)⟩
      obtain ⟨ql0⟩ := hne_last
      let ψ : 𝒰.Hom 𝒬last :=
        { toFun := fun w => φ.toFun (e (w, ql0))
          map_interp := fun s ws => by
            have hstep := φ'.map_interp s (fun r => ⟨(ws r, ql0), trivial⟩)
            have hfix : φ'.toFun ⟨(𝒰.interp s ws, (𝒬 (Fin.last m)).interp s (fun _ => ql0)),
                trivial⟩ = φ'.toFun ⟨(𝒰.interp s ws, ql0), trivial⟩ :=
              h1 ⟨_, trivial⟩ ⟨_, trivial⟩ rfl
            exact hfix.symm.trans hstep }
      have hψ_eq : ∀ u : D × (∀ i, Q i), φ.toFun u = ψ.toFun (u.1, fun j => u.2 j.castSucc) := by
        intro u
        have h := h1 ⟨e.symm u, trivial⟩ ⟨((u.1, fun j => u.2 j.castSucc), ql0), trivial⟩ rfl
        dsimp [φ', ψ] at h ⊢
        rwa [e.apply_symm_apply] at h
      have hψ_surj : Function.Surjective ψ.toFun := fun q => by
        obtain ⟨u, rfl⟩ := hsurj q
        exact ⟨(u.1, fun j => u.2 j.castSucc), (hψ_eq u).symm⟩
      rcases ih (fun j => hcycQ j.castSucc) ψ hψ_surj with hD | ⟨j, hj⟩
      · exact Or.inl fun u v huv => by rw [hψ_eq u, hψ_eq v]; exact hD _ _ huv
      · exact Or.inr ⟨j.castSucc, fun u v huv => by rw [hψ_eq u, hψ_eq v]; exact hj _ _ huv⟩
    · refine Or.inr ⟨Fin.last m, fun u v huv => ?_⟩
      have h := h2 ⟨e.symm u, trivial⟩ ⟨e.symm v, trivial⟩ huv
      dsimp [φ'] at h
      rwa [e.apply_symm_apply, e.apply_symm_apply] at h

/-- Any subdirect subalgebra `S ≤_sd D × ∏_{i : Fin m} Q_i` (with `𝒟` finite idempotent Taylor
`3`-abs-free and each `𝒬_i` finite idempotent simple PC `3`-abs-free, sharing a cyclic term `τ`)
whose all binary projections `(D, Q_i)` and `(Q_i, Q_j)` (`i ≠ j`) are full equals `Set.univ`. -/
theorem subdirect_prod_pc_full {σ : AlgSignature.{u}} {D : Type v} [Finite D]
    {𝒟 : FinAlg σ D} (hDid : 𝒟.IsIdempotent) (hD3 : 𝒟.IsAbs3Free)
    {p : ℕ} (hp : 1 < p) (τ : SynTerm σ p) :
    ∀ (m : ℕ) {Q : Fin m → Type v} [∀ i, Finite (Q i)] {𝒬 : ∀ i, FinAlg σ (Q i)},
      (∀ i, (𝒬 i).IsIdempotent) → (∀ i, (𝒬 i).IsPolynomiallyComplete) →
      (∀ i, (𝒬 i).IsSimple) → (∀ i, (𝒬 i).IsAbs3Free) →
      (∀ i, IsCyclic (τ.eval (𝒬 i))) →
      ∀ {S : Set (D × (∀ i, Q i))},
      (𝒟.prod (FinAlg.pi 𝒬)).IsSubuniverse S →
      (∀ d : D, ∃ x ∈ S, x.1 = d) →
      (∀ i (d : D) (q : Q i), ∃ x ∈ S, x.1 = d ∧ x.2 i = q) →
      (∀ i j, i ≠ j → ∀ (qi : Q i) (qj : Q j), ∃ x ∈ S, x.2 i = qi ∧ x.2 j = qj) →
      S = Set.univ := by
  intro m
  induction m with
  | zero =>
    intro Q _ 𝒬 _ _ _ _ _ S _ hsubD _ _
    ext ⟨d, f⟩
    simp only [Set.mem_univ, iff_true]
    obtain ⟨⟨d', f'⟩, hmem, rfl⟩ := hsubD d
    have hf : f = f' := funext fun i => i.elim0
    rwa [hf]
  | succ m ih =>
    intro Q _ 𝒬 hQid hQpc hQsimp hQ3 hcycQ S hSsub hsubD hprojD hprojQ
    by_cases hneD : Nonempty D
    · have hQT : ∀ i, (𝒬 i).IsTaylor := fun i => (thm_cyclic (hQid i)).1.mpr
        ⟨p, hp, τ.eval (𝒬 i), FinAlg.mem_clone_iff.mpr (τ.eval_termOp (𝒬 i) (by omega)), hcycQ i⟩
      let Q' : Fin m → Type v := fun i => Q i.castSucc
      let 𝒬' : ∀ i, FinAlg σ (Q' i) := fun i => 𝒬 i.castSucc
      let 𝒰 := 𝒟.prod (FinAlg.pi 𝒬')
      let S' : Set (D × (∀ i, Q' i)) := {w | ∃ q : Q (Fin.last m), (w.1, Fin.snoc w.2 q) ∈ S}
      have hS'sub : 𝒰.IsSubuniverse S' := fun s ws hws => by
        choose qs hqs using hws
        refine ⟨(𝒬 (Fin.last m)).interp s qs, ?_⟩
        have hmem := hSsub s (fun r => ((ws r).1, Fin.snoc (ws r).2 (qs r))) hqs
        have heq : ((𝒰.interp s ws).1, Fin.snoc (𝒰.interp s ws).2 ((𝒬 (Fin.last m)).interp s qs)) =
            (𝒟.prod (FinAlg.pi 𝒬)).interp s (fun r => ((ws r).1, Fin.snoc (ws r).2 (qs r))) := by
          apply Prod.ext
          · rfl
          · funext i
            refine Fin.lastCases ?_ (fun j => ?_) i <;>
              simp [𝒰, 𝒬', Fin.snoc, FinAlg.pi_interp_apply, FinAlg.prod_interp_snd]
        rwa [heq]
      have hS'univ : S' = Set.univ :=
        ih (fun i => hQid i.castSucc) (fun i => hQpc i.castSucc) (fun i => hQsimp i.castSucc)
          (fun i => hQ3 i.castSucc) (fun i => hcycQ i.castSucc) hS'sub
          (fun d => by
            obtain ⟨x, hx, rfl⟩ := hsubD d
            exact ⟨(x.1, fun j => x.2 j.castSucc), ⟨x.2 (Fin.last m), by
              rwa [snoc_castSucc_last]⟩, rfl⟩)
          (fun i d q => by
            obtain ⟨x, hx, h1, h2⟩ := hprojD i.castSucc d q
            exact ⟨(x.1, fun j => x.2 j.castSucc), ⟨x.2 (Fin.last m), by
              rwa [snoc_castSucc_last]⟩, h1, h2⟩)
          (fun i j hij qi qj => by
            obtain ⟨x, hx, h1, h2⟩ := hprojQ i.castSucc j.castSucc
              (fun h => hij (Fin.castSucc_injective m h)) qi qj
            exact ⟨(x.1, fun k => x.2 k.castSucc), ⟨x.2 (Fin.last m), by
              rwa [snoc_castSucc_last]⟩, h1, h2⟩)
      let R : Set ((D × (∀ i, Q' i)) × Q (Fin.last m)) := {z | (z.1.1, Fin.snoc z.1.2 z.2) ∈ S}
      have hRsub : (𝒰.prod (𝒬 (Fin.last m))).IsSubuniverse R := fun s zs hzs => by
        have hmem := hSsub s (fun r => ((zs r).1.1, Fin.snoc (zs r).1.2 (zs r).2)) hzs
        change (((𝒰.prod (𝒬 (Fin.last m))).interp s zs).1.1,
          Fin.snoc ((𝒰.prod (𝒬 (Fin.last m))).interp s zs).1.2
            ((𝒰.prod (𝒬 (Fin.last m))).interp s zs).2) ∈ S
        have heq : (((𝒰.prod (𝒬 (Fin.last m))).interp s zs).1.1,
            Fin.snoc ((𝒰.prod (𝒬 (Fin.last m))).interp s zs).1.2
              ((𝒰.prod (𝒬 (Fin.last m))).interp s zs).2) =
            (𝒟.prod (FinAlg.pi 𝒬)).interp s (fun r => ((zs r).1.1,
              Fin.snoc (zs r).1.2 (zs r).2)) := by
          apply Prod.ext
          · rfl
          · funext i
            refine Fin.lastCases ?_ (fun j => ?_) i <;>
              simp [𝒰, 𝒬', Fin.snoc, FinAlg.pi_interp_apply, FinAlg.prod_interp_fst,
                FinAlg.prod_interp_snd]
        rwa [heq]
      have hRsubd : IsSubdirect₂ R := by
        constructor
        · intro w
          have hw : w ∈ S' := hS'univ ▸ Set.mem_univ w
          exact hw
        · intro ql
          obtain ⟨d₀⟩ := hneD
          obtain ⟨x, hx, _, hxql⟩ := hprojD (Fin.last m) d₀ ql
          refine ⟨(x.1, fun j => x.2 j.castSucc), ?_⟩
          change (x.1, Fin.snoc (fun j => x.2 j.castSucc) ql) ∈ S
          rw [← hxql, snoc_castSucc_last]; exact hx
      by_cases hRuniv : R = Set.univ
      · ext ⟨d, f⟩
        simp only [Set.mem_univ, iff_true]
        have h : ((d, fun j : Fin m => f j.castSucc), f (Fin.last m)) ∈ R :=
          hRuniv ▸ Set.mem_univ _
        change (d, Fin.snoc (fun j => f j.castSucc) (f (Fin.last m))) ∈ S at h
        rwa [snoc_castSucc_last] at h
      · exfalso
        have hU3 : 𝒰.IsAbs3Free := prod_abs3Free hDid
          (FinAlg.pi_idempotent fun i => hQid i.castSucc)
          ((thm_cyclic (FinAlg.pi_idempotent fun i => hQid i.castSucc)).1.mpr
            ⟨p, hp, τ.eval (FinAlg.pi 𝒬'),
             FinAlg.mem_clone_iff.mpr (τ.eval_termOp _ (by omega)),
             τ.isCyclic_pi fun i => hcycQ i.castSucc⟩)
          hD3 (pi_fin_abs3Free m (fun i => hQid i.castSucc)
            (fun i => hQT i.castSucc) (fun i => hQ3 i.castSucc))
        have hUid : 𝒰.IsIdempotent := fun s w =>
          Prod.ext (hDid s w.1) (FinAlg.pi_idempotent (fun i => hQid i.castSucc) s w.2)
        obtain ⟨φ, hφsurj, hφiff⟩ := exists_hom_of_proper_subdirect_simple hUid (hQid (Fin.last m))
          (hQT (Fin.last m)) hU3 (hQ3 (Fin.last m)) (hQsimp (Fin.last m)) hRsub hRsubd hRuniv
        have : Nontrivial (Q (Fin.last m)) := (hQsimp (Fin.last m)).1
        obtain ⟨qa, qb, hqne⟩ := ‹Nontrivial (Q (Fin.last m))›
        rcases no_essential_hom_prod_pi_to_pc (hQid (Fin.last m)) (hQpc (Fin.last m)) hp τ m
            (fun i => hcycQ i.castSucc) φ hφsurj with hdepD | ⟨j, hdepQ⟩
        · obtain ⟨w, _⟩ := hφsurj qa
          obtain ⟨x₁, hx₁, hx₁d, hx₁q⟩ := hprojD (Fin.last m) w.1 qa
          obtain ⟨x₂, hx₂, hx₂d, hx₂q⟩ := hprojD (Fin.last m) w.1 qb
          have h1 : φ.toFun (x₁.1, fun k => x₁.2 k.castSucc) = qa :=
            (hφiff _ _).mp (by
              change (x₁.1, Fin.snoc (fun k => x₁.2 k.castSucc) qa) ∈ S
              rw [← hx₁q, snoc_castSucc_last]; exact hx₁)
          have h2 : φ.toFun (x₂.1, fun k => x₂.2 k.castSucc) = qb :=
            (hφiff _ _).mp (by
              change (x₂.1, Fin.snoc (fun k => x₂.2 k.castSucc) qb) ∈ S
              rw [← hx₂q, snoc_castSucc_last]; exact hx₂)
          exact hqne (h1.symm.trans ((hdepD _ _ (hx₁d.trans hx₂d.symm)).trans h2))
        · obtain ⟨w, _⟩ := hφsurj qa
          have hjne : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
          obtain ⟨x₁, hx₁, hx₁j, hx₁q⟩ := hprojQ j.castSucc (Fin.last m) hjne (w.2 j) qa
          obtain ⟨x₂, hx₂, hx₂j, hx₂q⟩ := hprojQ j.castSucc (Fin.last m) hjne (w.2 j) qb
          have h1 : φ.toFun (x₁.1, fun k => x₁.2 k.castSucc) = qa :=
            (hφiff _ _).mp (by
              change (x₁.1, Fin.snoc (fun k => x₁.2 k.castSucc) qa) ∈ S
              rw [← hx₁q, snoc_castSucc_last]; exact hx₁)
          have h2 : φ.toFun (x₂.1, fun k => x₂.2 k.castSucc) = qb :=
            (hφiff _ _).mp (by
              change (x₂.1, Fin.snoc (fun k => x₂.2 k.castSucc) qb) ∈ S
              rw [← hx₂q, snoc_castSucc_last]; exact hx₂)
          exact hqne (h1.symm.trans ((hdepQ _ _ (hx₁j.trans hx₂j.symm)).trans h2))
    · ext ⟨d, _⟩; exact (hneD ⟨d⟩).elim

/-- Dropping redundant factors: for `S ≤ D × ∏_{i : Fin m} Q_i` subdirect on `D` and each `Q_i`,
a target `(d₀, q₀)` belongs to `S` as soon as it is realized on every binary projection `(D, Q_i)`
and `(Q_i, Q_j)` (`i ≠ j`). -/
theorem mem_of_binary_compat {σ : AlgSignature.{u}} {D : Type v} [Finite D]
    {𝒟 : FinAlg σ D} (hDid : 𝒟.IsIdempotent) (hD3 : 𝒟.IsAbs3Free)
    {p : ℕ} (hp : 1 < p) (τ : SynTerm σ p) :
    ∀ (m : ℕ) {Q : Fin m → Type v} [∀ i, Finite (Q i)] {𝒬 : ∀ i, FinAlg σ (Q i)},
      (∀ i, (𝒬 i).IsIdempotent) → (∀ i, (𝒬 i).IsPolynomiallyComplete) →
      (∀ i, (𝒬 i).IsSimple) → (∀ i, (𝒬 i).IsAbs3Free) →
      (∀ i, IsCyclic (τ.eval (𝒬 i))) →
      ∀ {S : Set (D × (∀ i, Q i))},
      (𝒟.prod (FinAlg.pi 𝒬)).IsSubuniverse S →
      (∀ d : D, ∃ x ∈ S, x.1 = d) →
      (∀ i (q : Q i), ∃ x ∈ S, x.2 i = q) →
      ∀ (d₀ : D) (q₀ : ∀ i, Q i),
      (∀ i, ∃ x ∈ S, x.1 = d₀ ∧ x.2 i = q₀ i) →
      (∀ i j, i ≠ j → ∃ x ∈ S, x.2 i = q₀ i ∧ x.2 j = q₀ j) →
      (d₀, q₀) ∈ S := by
  classical
  intro m
  induction m with
  | zero =>
    intro Q _ 𝒬 _ _ _ _ _ S _ hsubD _ d₀ q₀ _ _
    obtain ⟨⟨d', f'⟩, hmem, rfl⟩ := hsubD d₀
    have hf : q₀ = f' := funext fun i => i.elim0
    rwa [hf]
  | succ m ih =>
    intro Q _ 𝒬 hQid hQpc hQsimp hQ3 hcycQ S hSsub hsubD hsubQ d₀ q₀ hcompatD hcompatQ
    have hQT : ∀ i, (𝒬 i).IsTaylor := fun i => (thm_cyclic (hQid i)).1.mpr
      ⟨p, hp, τ.eval (𝒬 i), FinAlg.mem_clone_iff.mpr (τ.eval_termOp (𝒬 i) (by omega)), hcycQ i⟩
    by_cases hfullD : ∀ i (d : D) (q : Q i), ∃ x ∈ S, x.1 = d ∧ x.2 i = q
    · by_cases hfullQ : ∀ i j, i ≠ j → ∀ (qi : Q i) (qj : Q j), ∃ x ∈ S, x.2 i = qi ∧ x.2 j = qj
      · exact (Set.ext_iff.mp (subdirect_prod_pc_full hDid hD3 hp τ (m + 1) hQid hQpc hQsimp hQ3
          hcycQ hSsub hsubD hfullD hfullQ) _).mpr trivial
      · push Not at hfullQ
        obtain ⟨i₀, j₀, hij, qi_bad, qj_bad, hbad⟩ := hfullQ
        let R : Set (Q i₀ × Q j₀) := {z | ∃ x ∈ S, x.2 i₀ = z.1 ∧ x.2 j₀ = z.2}
        have hRsub : ((𝒬 i₀).prod (𝒬 j₀)).IsSubuniverse R := fun s zs hzs => by
          choose xs hxs h1 h2 using hzs
          exact ⟨(𝒟.prod (FinAlg.pi 𝒬)).interp s xs, hSsub s xs hxs,
            by change (𝒬 i₀).interp s (fun r => (xs r).2 i₀) = _; congr 1; funext r; exact h1 r,
            by change (𝒬 j₀).interp s (fun r => (xs r).2 j₀) = _; congr 1; funext r; exact h2 r⟩
        have hRsubd : IsSubdirect₂ R :=
          ⟨fun qi => by obtain ⟨x, hx, h1⟩ := hsubQ i₀ qi; exact ⟨x.2 j₀, x, hx, h1, rfl⟩,
           fun qj => by obtain ⟨x, hx, h2⟩ := hsubQ j₀ qj; exact ⟨x.2 i₀, x, hx, rfl, h2⟩⟩
        have hRprop : IsProper R := fun hall => by
          obtain ⟨x, hx, h1, h2⟩ := (hall ▸ Set.mem_univ (qi_bad, qj_bad) : (qi_bad, qj_bad) ∈ R)
          exact hbad x hx h1 h2
        obtain ⟨φ, _, hφiff⟩ := exists_hom_of_proper_subdirect_simple (hQid i₀) (hQid j₀)
          (hQT j₀) (hQ3 i₀) (hQ3 j₀) (hQsimp j₀) hRsub hRsubd hRprop
        have hφq0 : φ.toFun (q₀ i₀) = q₀ j₀ := (hφiff _ _).mp (hcompatQ i₀ j₀ hij)
        let Q' : Fin m → Type v := fun k => Q (j₀.succAbove k)
        let 𝒬' : ∀ k, FinAlg σ (Q' k) := fun k => 𝒬 (j₀.succAbove k)
        let S' : Set (D × (∀ k, Q' k)) :=
          {w | ∃ x ∈ S, x.1 = w.1 ∧ ∀ k, x.2 (j₀.succAbove k) = w.2 k}
        have hS'sub : (𝒟.prod (FinAlg.pi 𝒬')).IsSubuniverse S' := fun s ws hws => by
          choose xs hxs hx1 hx2 using hws
          refine ⟨(𝒟.prod (FinAlg.pi 𝒬)).interp s xs, hSsub s xs hxs,
            by change 𝒟.interp s (fun r => (xs r).1) = _; congr 1; funext r; exact hx1 r,
            fun k => by
              change (𝒬 (j₀.succAbove k)).interp s (fun r => (xs r).2 (j₀.succAbove k)) = _
              congr 1; funext r; exact hx2 r k⟩
        have hmem' : (d₀, fun k => q₀ (j₀.succAbove k)) ∈ S' :=
          ih (fun k => hQid _) (fun k => hQpc _) (fun k => hQsimp _) (fun k => hQ3 _)
            (fun k => hcycQ _) hS'sub
            (fun d => by
              obtain ⟨x, hx, rfl⟩ := hsubD d
              exact ⟨(x.1, fun k => x.2 _), ⟨x, hx, rfl, fun _ => rfl⟩, rfl⟩)
            (fun k q => by
              obtain ⟨x, hx, hq⟩ := hsubQ (j₀.succAbove k) q
              exact ⟨(x.1, fun l => x.2 _), ⟨x, hx, rfl, fun _ => rfl⟩, hq⟩)
            d₀ (fun k => q₀ (j₀.succAbove k))
            (fun k => by
              obtain ⟨x, hx, h1, h2⟩ := hcompatD (j₀.succAbove k)
              exact ⟨(x.1, fun l => x.2 _), ⟨x, hx, rfl, fun _ => rfl⟩, h1, h2⟩)
            (fun k l hkl => by
              obtain ⟨x, hx, h1, h2⟩ := hcompatQ (j₀.succAbove k) (j₀.succAbove l)
                (fun h => hkl (Fin.succAbove_right_injective h))
              exact ⟨(x.1, fun r => x.2 _), ⟨x, hx, rfl, fun _ => rfl⟩, h1, h2⟩)
        obtain ⟨x, hxS, hx1, hx2⟩ := hmem'
        obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hij
        have hxi0 : x.2 i₀ = q₀ i₀ := by rw [← hk₀]; exact hx2 k₀
        have hxj0 : x.2 j₀ = q₀ j₀ := by
          have h := (hφiff (x.2 i₀) (x.2 j₀)).mp ⟨x, hxS, rfl, rfl⟩
          rw [hxi0, hφq0] at h; exact h.symm
        have hxeq : x = (d₀, q₀) := by
          apply Prod.ext hx1
          funext idx
          by_cases hidx : idx = j₀
          · subst hidx; exact hxj0
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hidx
            exact hx2 k
        rwa [← hxeq]
    · push Not at hfullD
      obtain ⟨j₀, d_bad, q_bad, hbad⟩ := hfullD
      let R : Set (D × Q j₀) := {z | ∃ x ∈ S, x.1 = z.1 ∧ x.2 j₀ = z.2}
      have hRsub : (𝒟.prod (𝒬 j₀)).IsSubuniverse R := fun s zs hzs => by
        choose xs hxs h1 h2 using hzs
        exact ⟨(𝒟.prod (FinAlg.pi 𝒬)).interp s xs, hSsub s xs hxs,
          by change 𝒟.interp s (fun r => (xs r).1) = _; congr 1; funext r; exact h1 r,
          by change (𝒬 j₀).interp s (fun r => (xs r).2 j₀) = _; congr 1; funext r; exact h2 r⟩
      have hRsubd : IsSubdirect₂ R :=
        ⟨fun d => by obtain ⟨x, hx, h1⟩ := hsubD d; exact ⟨x.2 j₀, x, hx, h1, rfl⟩,
         fun q => by obtain ⟨x, hx, h2⟩ := hsubQ j₀ q; exact ⟨x.1, x, hx, rfl, h2⟩⟩
      have hRprop : IsProper R := fun hall => by
        obtain ⟨x, hx, h1, h2⟩ := (hall ▸ Set.mem_univ (d_bad, q_bad) : (d_bad, q_bad) ∈ R)
        exact hbad x hx h1 h2
      obtain ⟨φ, _, hφiff⟩ := exists_hom_of_proper_subdirect_simple hDid (hQid j₀) (hQT j₀)
        hD3 (hQ3 j₀) (hQsimp j₀) hRsub hRsubd hRprop
      have hφd0 : φ.toFun d₀ = q₀ j₀ := (hφiff _ _).mp (hcompatD j₀)
      let Q' : Fin m → Type v := fun k => Q (j₀.succAbove k)
      let 𝒬' : ∀ k, FinAlg σ (Q' k) := fun k => 𝒬 (j₀.succAbove k)
      let S' : Set (D × (∀ k, Q' k)) :=
        {w | ∃ x ∈ S, x.1 = w.1 ∧ ∀ k, x.2 (j₀.succAbove k) = w.2 k}
      have hS'sub : (𝒟.prod (FinAlg.pi 𝒬')).IsSubuniverse S' := fun s ws hws => by
        choose xs hxs hx1 hx2 using hws
        refine ⟨(𝒟.prod (FinAlg.pi 𝒬)).interp s xs, hSsub s xs hxs,
          by change 𝒟.interp s (fun r => (xs r).1) = _; congr 1; funext r; exact hx1 r,
          fun k => by
            change (𝒬 (j₀.succAbove k)).interp s (fun r => (xs r).2 (j₀.succAbove k)) = _
            congr 1; funext r; exact hx2 r k⟩
      have hmem' : (d₀, fun k => q₀ (j₀.succAbove k)) ∈ S' :=
        ih (fun k => hQid _) (fun k => hQpc _) (fun k => hQsimp _) (fun k => hQ3 _)
          (fun k => hcycQ _) hS'sub
          (fun d => by
            obtain ⟨x, hx, rfl⟩ := hsubD d
            exact ⟨(x.1, fun k => x.2 _), ⟨x, hx, rfl, fun _ => rfl⟩, rfl⟩)
          (fun k q => by
            obtain ⟨x, hx, hq⟩ := hsubQ (j₀.succAbove k) q
            exact ⟨(x.1, fun l => x.2 _), ⟨x, hx, rfl, fun _ => rfl⟩, hq⟩)
          d₀ (fun k => q₀ (j₀.succAbove k))
          (fun k => by
            obtain ⟨x, hx, h1, h2⟩ := hcompatD (j₀.succAbove k)
            exact ⟨(x.1, fun l => x.2 _), ⟨x, hx, rfl, fun _ => rfl⟩, h1, h2⟩)
          (fun k l hkl => by
            obtain ⟨x, hx, h1, h2⟩ := hcompatQ (j₀.succAbove k) (j₀.succAbove l)
              (fun h => hkl (Fin.succAbove_right_injective h))
            exact ⟨(x.1, fun r => x.2 _), ⟨x, hx, rfl, fun _ => rfl⟩, h1, h2⟩)
      obtain ⟨x, hxS, hx1, hx2⟩ := hmem'
      have hxj0 : x.2 j₀ = q₀ j₀ := by
        have h := (hφiff x.1 (x.2 j₀)).mp ⟨x, hxS, rfl, rfl⟩
        rw [hx1, hφd0] at h; exact h.symm
      have hxeq : x = (d₀, q₀) := by
        apply Prod.ext hx1
        funext idx
        by_cases hidx : idx = j₀
        · subst hidx; exact hxj0
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hidx
          exact hx2 k
      rwa [← hxeq]

end

end Papers.arxiv_2104_11808

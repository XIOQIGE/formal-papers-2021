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
import Papers.arxiv_2104_11808.Section4Abs
import Papers.arxiv_2104_11808.CyclicTerms
import Papers.arxiv_2104_11808.TaylorProps
import Papers.arxiv_2104_11808.Section5General
import Papers.arxiv_2104_11808.Section5MajClone
import Papers.arxiv_2104_11808.Section5Center
import Papers.arxiv_2104_11808.Section5EdgeQuotients
import Papers.arxiv_2104_11808.Section5Edges
import Papers.arxiv_2104_11808.Section5BinStable
import Papers.arxiv_2104_11808.Section5AbsStable
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
# Unified Operations and Ternary Absorption Production in Minimal Taylor Algebras

This module proves:
- `prop_cyclicInEZAlgebras` (Proposition C.16): any `n`-ary cyclic term operation `t` of a minimal
  Taylor algebra maps tuples with first `m ≥ n / 2` entries in a 3-absorbing `B` into `B`;
- `thm_unifiededges` (Theorem 5.22): every finite idempotent minimal Taylor algebra has a single
  ternary term operation simultaneously witnessing all semilattice, majority, and abelian edges as
  well as all 3-absorptions and (upon identifying any two coordinates) all 2-absorptions;
- `lem_producing_three_abs` (Lemma C.17): producing a proper 3-absorbing subuniverse containing one
  of the generators of a two-generated minimal Taylor algebra.
-/

namespace Papers.arxiv_2104_11808

universe u v w

public section

/-! ### Proposition C.16 (`prop:cyclicInEZAlgebras`) -/

/-- Proposition C.16 (`prop:cyclicInEZAlgebras`): if `t` is an `n`-ary cyclic term operation of a
finite idempotent minimal Taylor algebra `𝒜`, `B ◁_3 𝒜`, `n ≤ 2 * m`, and `a₀, ..., a_{m-1} ∈ B`,
then `t(a) ∈ B`. -/
theorem prop_cyclicInEZAlgebras {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {n : ℕ} {t : (Fin n → A) → A} (ht_clo : t ∈ 𝒜.clone.ops n) (ht_cyc : IsCyclic t)
    {B : Set A} (hB3 : 𝒜.Absorbs 3 B)
    {m : ℕ} (hm : n ≤ 2 * m) {a : Fin n → A} (ha : ∀ i : Fin n, i.1 < m → a i ∈ B) :
    t a ∈ B := by
  have hn : 0 < n := (FinAlg.mem_clone_iff.mp ht_clo).arity_pos
  have ht_shift : ∀ (u : Fin n → A) (k : ℕ),
      t (fun i : Fin n => u ⟨(i.1 + k) % n, Nat.mod_lt _ hn⟩) = t u := by
    intro u k
    induction k with
    | zero => congr 1; funext i; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
    | succ k ih =>
      have h1 := ht_cyc (fun i : Fin n => u ⟨(i.1 + k) % n, Nat.mod_lt _ hn⟩)
      rw [← ih, h1]
      congr 1; funext i; congr 1; apply Fin.ext
      dsimp only; rw [cycShift_val, Nat.mod_add_mod]; congr 1; omega
  let b : Fin n → A := fun i => a ⟨(i.1 + (n - m)) % n, Nat.mod_lt _ hn⟩
  have htb : t b = t a := ht_shift a (n - m)
  have hrel : (𝒜.pow (Fin 2)).IsSubuniverse {x : Fin 2 → A | x 0 ∈ B ∨ x 1 ∈ B} :=
    (thm_center_abs_equiv hid hMT B).1.mp hB3
  have hpair : ∀ i : Fin n, (![a i, b i] : Fin 2 → A) ∈ {x : Fin 2 → A | x 0 ∈ B ∨ x 1 ∈ B} := by
    intro i
    by_cases hi : i.1 < m
    · exact Or.inl (ha i hi)
    · right
      apply ha
      have hi2 := i.2
      by_cases hmn : m ≤ n
      · have hge : n ≤ i.1 + (n - m) := by omega
        dsimp only
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
      · omega
  have hres := hrel.termOp (FinAlg.termOp_pow_of_termOp (Fin 2) (FinAlg.mem_clone_iff.mp ht_clo))
    hpair
  rcases hres with h | h
  · exact h
  · change t b ∈ B at h
    rwa [htb] at h

/-! ### Helper: Composite-Arity Cyclic Term via Star Composition -/

private theorem exists_cyclic_of_prime_factors_gt {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hT : 𝒜.IsTaylor) :
    ∀ n : ℕ, 1 < n → (∀ p : ℕ, p.Prime → p ∣ n → Nat.card A < p) →
      ∃ t : (Fin n → A) → A, t ∈ 𝒜.clone.ops n ∧ IsCyclic t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1 hpf
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    have hp_gt : Nat.card A < p := hpf p hp hpdvd
    obtain ⟨tp, htp_clo, htp_cyc⟩ := exists_cyclic_of_isTaylor hid hT hp hp_gt
    let q := n / p
    have hmul : p * q = n := Nat.mul_div_cancel' hpdvd
    by_cases hq1 : q = 1
    · have hpn : p = n := by rw [← hmul, hq1, mul_one]
      refine ⟨fun x => tp (x ∘ Fin.cast hpn),
        𝒜.clone.minor hp.pos (by omega) htp_clo (Fin.cast hpn), fun x => ?_⟩
      change tp (fun i => x (Fin.cast hpn i)) = tp (fun i => x (cycShift (Fin.cast hpn i)))
      rw [htp_cyc]
      congr 1; funext i; congr 1; apply Fin.ext
      simp [cycShift_val, hpn]
    · have hqgt1 : 1 < q := by
        have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
        omega
      have hqlt : q < n := Nat.div_lt_self (by omega) hp.one_lt
      have hqpf : ∀ r : ℕ, r.Prime → r ∣ q → Nat.card A < r := fun r hr hrdvd =>
        hpf r hr (hrdvd.trans (hmul ▸ dvd_mul_left q p))
      obtain ⟨tq, htq_clo, htq_cyc⟩ := ih q hqlt hqgt1 hqpf
      let t : (Fin n → A) → A := fun x => starComp tp tq (fun i => x (Fin.cast hmul i))
      refine ⟨t, 𝒜.clone.minor (Nat.mul_pos hp.pos (by omega)) (by omega)
          (starComp_mem_clone htp_clo htq_clo) (Fin.cast hmul), fun x => ?_⟩
      have hsc := starComp_isCyclic htp_cyc htq_cyc (fun i => x (Fin.cast hmul i))
      change starComp tp tq (fun i => x (Fin.cast hmul i)) =
        starComp tp tq (fun i => x (cycShift (Fin.cast hmul i)))
      rw [hsc]
      congr 1; funext i; congr 1; apply Fin.ext
      simp [cycShift_val, Fin.cast, hmul]

/-! ### Helper: Affine Mal'cev Term Characterization -/

/-- Every `n`-ary operation in the affine Mal'cev clone of an abelian group `G` is an integer affine
combination `∑ c_i • x_i` with `∑ c_i = 1`. -/
theorem mem_affineMalcev_clone_exists_coeffs {G : Type v} [AddCommGroup G] {n : ℕ}
    {f : (Fin n → G) → G}
    (hf : f ∈ (FinAlg.ofOp (n :=
      3) (by decide) (fun x : Fin 3 → G => x 0 - x 1 + x 2)).clone.ops n) :
    ∃ c : Fin n → ℤ, (∑ i : Fin n, c i) = 1 ∧ ∀ x : Fin n → G, f x = ∑ i : Fin n, c i • x i := by
  have hterm := FinAlg.mem_clone_iff.mp hf
  clear hf
  induction hterm with
  | proj i =>
    refine ⟨fun j => if j = i then 1 else 0, by simp, fun x => by simp⟩
  | @comp s m _ gs _ ih =>
    cases s
    let i0 : Fin ((AlgSignature.single 3 (by decide)).arity PUnit.unit) := ⟨0, by decide⟩
    let i1 : Fin ((AlgSignature.single 3 (by decide)).arity PUnit.unit) := ⟨1, by decide⟩
    let i2 : Fin ((AlgSignature.single 3 (by decide)).arity PUnit.unit) := ⟨2, by decide⟩
    choose cs hcs_sum hcs_eq using ih
    refine ⟨fun j => cs i0 j - cs i1 j + cs i2 j, ?_, fun x => ?_⟩
    · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        hcs_sum i0, hcs_sum i1, hcs_sum i2]
      norm_num
    · change gs i0 x - gs i1 x + gs i2 x = _
      rw [hcs_eq i0 x, hcs_eq i1 x, hcs_eq i2 x,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [add_zsmul, sub_zsmul]; abel

/-! ### Theorem 5.22 (`thm:unifiededges`) -/

/-- Theorem 5.22 (`thm:unifiededges`): every finite idempotent minimal Taylor algebra `𝒜` has a
ternary term operation `f ∈ Clo₃(𝒜)` such that:
1. on every semilattice edge quotient `ℰ/θ`, `f` acts as `x ∨ y ∨ z` (with `b/θ` top);
2. on every majority edge quotient `ℰ/θ`, `f` acts as the majority operation;
3. on every abelian edge quotient `ℰ/θ`, `f` acts as the Mal'cev operation `x - y + z`;
4. `f` witnesses every 3-absorption `B ◁_3 𝒜`;
5. every binary operation obtained from `f` by identifying two arguments witnesses every
   2-absorption `B ◁_2 𝒜`. -/
theorem thm_unifiededges {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor) :
    ∃ (f : (Fin 3 → A) → A) (hf : f ∈ 𝒜.clone.ops 3),
      (∀ (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence),
        𝒜.IsSemilatticeEdgeWitness a b θ →
        ∀ (fQ : (Fin 3 → Quotient θ.toSetoid) → Quotient θ.toSetoid),
          (∀ x : Fin 3 → 𝒜.sgPair a b,
            Quotient.mk θ.toSetoid ⟨f (fun i => (x i).1),
              (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hf) (fun i => (x i).2)⟩ =
              fQ (fun i => Quotient.mk θ.toSetoid (x i))) →
          ∀ (e : Quotient θ.toSetoid ≃ Bool),
            e (𝒜.sgPairLeft a b θ) = false → e (𝒜.sgPairRight a b θ) = true →
            ∀ u : Fin 3 → Quotient θ.toSetoid,
              e (fQ u) = (e (u 0) || e (u 1) || e (u 2))) ∧
      (∀ (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence),
        𝒜.IsMajorityEdgeWitness a b θ →
        ∀ (fQ : (Fin 3 → Quotient θ.toSetoid) → Quotient θ.toSetoid),
          (∀ x : Fin 3 → 𝒜.sgPair a b,
            Quotient.mk θ.toSetoid ⟨f (fun i => (x i).1),
              (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hf) (fun i => (x i).2)⟩ =
              fQ (fun i => Quotient.mk θ.toSetoid (x i))) →
          IsMajorityOp fQ) ∧
      (∀ (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence),
        𝒜.IsAbelianEdgeWitness a b θ →
        ∀ (fQ : (Fin 3 → Quotient θ.toSetoid) → Quotient θ.toSetoid),
          (∀ x : Fin 3 → 𝒜.sgPair a b,
            Quotient.mk θ.toSetoid ⟨f (fun i => (x i).1),
              (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hf) (fun i => (x i).2)⟩ =
              fQ (fun i => Quotient.mk θ.toSetoid (x i))) →
          IsMalcevOp fQ ∧
          ∀ (grp : AddCommGroup (Quotient θ.toSetoid)),
            ((𝒜.sgPairAlg a b).quotient θ).clone =
              (FinAlg.ofOp (n := 3) (by decide)
                (fun u : Fin 3 → Quotient θ.toSetoid => u 0 - u 1 + u 2)).clone →
            ∀ u : Fin 3 → Quotient θ.toSetoid, fQ u = u 0 - u 1 + u 2) ∧
      (∀ B : Set A, 𝒜.Absorbs 3 B → 𝒜.AbsorbsBy B f) ∧
      (∀ B : Set A, 𝒜.Absorbs 2 B → ∀ π : Fin 3 → Fin 2, Function.Surjective π →
        𝒜.AbsorbsBy B (fun u => f (u ∘ π))) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let M : ℕ := 2 * Nat.factorial (Nat.card A)
  have hM_ge2 : 2 ≤ M := by
    have hfac : 1 ≤ Nat.factorial (Nat.card A) := Nat.factorial_pos _
    omega
  let k : ℕ := M + 1
  let l : ℕ := M - 1
  let n : ℕ := 3 * M + 1
  have hn_eq : 2 * k + l = n := by dsimp [k, l, n]; omega
  have hn1 : 1 < n := by dsimp [n]; omega
  have hn0 : 0 < n := by omega
  have hpf : ∀ p : ℕ, p.Prime → p ∣ n → Nat.card A < p := by
    intro p hp hpdvd
    by_contra hle; push Not at hle
    have hpfac : p ∣ Nat.factorial (Nat.card A) := Nat.dvd_factorial hp.pos hle
    have hpM : p ∣ M := hpfac.trans (dvd_mul_left _ 2)
    have hp3M : p ∣ 3 * M := hpM.trans (dvd_mul_left M 3)
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hp3M).mp hpdvd
    exact hp.not_dvd_one hp1
  obtain ⟨t, ht_clo, ht_cyc⟩ := exists_cyclic_of_prime_factors_gt hid hMT.1 n hn1 hpf
  let idx : Fin n → Fin 3 := fun i =>
    if i.1 < k then 0 else if i.1 < k + l then 1 else 2
  let f : (Fin 3 → A) → A := fun u => t (u ∘ idx)
  have hf_clo : f ∈ 𝒜.clone.ops 3 := 𝒜.clone.minor hn0 (by decide : 0 < 3) ht_clo idx
  -- Helper: cyclic shift identity for any cyclic operation `t'`.
  have hcyc_shift : ∀ {X : Type v} {t' : (Fin n → X) → X}, IsCyclic t' →
      ∀ (u : Fin n → X) (s : ℕ),
        t' (fun i : Fin n => u ⟨(i.1 + s) % n, Nat.mod_lt _ hn0⟩) = t' u := by
    intro X t' ht' u s
    induction s with
    | zero => congr 1; funext i; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
    | succ s ih =>
      have h1 := ht' (fun i : Fin n => u ⟨(i.1 + s) % n, Nat.mod_lt _ hn0⟩)
      rw [← ih, h1]
      congr 1; funext i; congr 1; apply Fin.ext
      dsimp only; rw [cycShift_val, Nat.mod_add_mod]; congr 1; omega
  -- Helper: for any minimal Taylor algebra `𝒳` and `tX` cyclic of arity `n`, `fX := fun u => tX (u
  -- ∘ idx)`
  -- witnesses every 3-absorption of `𝒳`!
  have h3abs_gen : ∀ {X : Type v} [Finite X] {𝒳 : FinAlg σ X},
      𝒳.IsIdempotent → 𝒳.IsMinimalTaylor →
      ∀ {tX : (Fin n → X) → X}, tX ∈ 𝒳.clone.ops n → IsCyclic tX →
      ∀ {B : Set X}, 𝒳.Absorbs 3 B → 𝒳.AbsorbsBy B (fun u => tX (u ∘ idx)) := by
    intro X _ 𝒳 hXid hXMT tX htX_clo htX_cyc B hB3
    refine ⟨𝒳.clone.minor hn0 (by decide : 0 < 3) htX_clo idx, fun u hu => ?_⟩
    rcases hu 0 1 (by decide) with h0 | h1
    · rcases hu 1 2 (by decide) with h1' | h2
      · -- `u 0, u 1 ∈ B`: first `k + l` entries of `u ∘ idx` are in `B`, and `n ≤ 2 * (k + l)`!
        refine prop_cyclicInEZAlgebras hXid hXMT htX_clo htX_cyc hB3
          (m := k + l) (by dsimp [k, l, n]; omega) fun i hi => ?_
        dsimp only [Function.comp, idx]
        by_cases hlt : i.1 < k
        · simp [hlt, h0]
        · simp [hlt, hi, h1']
      · -- `u 0, u 2 ∈ B`: shift by `k + l` so the `k + k` entries (`u 2` and `u 0`) come first!
        change tX (u ∘ idx) ∈ B
        rw [← hcyc_shift htX_cyc (u ∘ idx) (k + l)]
        refine prop_cyclicInEZAlgebras hXid hXMT htX_clo htX_cyc hB3
          (m := 2 * k) (by dsimp [k, l, n]; omega) fun i hi => ?_
        dsimp only [Function.comp, idx]
        by_cases hik : i.1 < k
        · have hmod : (i.1 + (k + l)) % n = i.1 + (k + l) :=
            Nat.mod_eq_of_lt (by dsimp [k, l, n]; omega)
          have h1not : ¬ (i.1 + (k + l) < k) := by omega
          have h2not : ¬ (i.1 + (k + l) < k + l) := by omega
          simp [hmod, h1not, h2not, h2]
        · have hge : n ≤ i.1 + (k + l) := by dsimp [k, l, n]; omega
          have hmod : (i.1 + (k + l)) % n = i.1 - k := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by dsimp [k, l, n]; omega)]
            dsimp [k, l, n]; omega
          have hlt : i.1 - k < k := by omega
          simp [hmod, hlt, h0]
    · rcases hu 0 2 (by decide) with h0 | h2
      · refine prop_cyclicInEZAlgebras hXid hXMT htX_clo htX_cyc hB3
          (m := k + l) (by dsimp [k, l, n]; omega) fun i hi => ?_
        dsimp only [Function.comp, idx]
        by_cases hlt : i.1 < k
        · simp [hlt, h0]
        · simp [hlt, hi, h1]
      · -- `u 1, u 2 ∈ B`: shift by `k` so the `l + k` entries (`u 1` and `u 2`) come first!
        change tX (u ∘ idx) ∈ B
        rw [← hcyc_shift htX_cyc (u ∘ idx) k]
        refine prop_cyclicInEZAlgebras hXid hXMT htX_clo htX_cyc hB3
          (m := l + k) (by dsimp [k, l, n]; omega) fun i hi => ?_
        dsimp only [Function.comp, idx]
        have hmod : (i.1 + k) % n = i.1 + k := Nat.mod_eq_of_lt (by dsimp [k, l, n]; omega)
        have hnot : ¬ (i.1 + k < k) := by omega
        by_cases hlt : i.1 + k < k + l
        · simp [hmod, hnot, hlt, h1]
        · simp [hmod, hnot, hlt, h2]
  -- Helper: lift `t` to `ℰ / θ` on any pair `(a, b)` and congruence `θ`!
  have hlift_t : ∀ (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence),
      ∃ tQ : (Fin n → Quotient θ.toSetoid) → Quotient θ.toSetoid,
        tQ ∈ ((𝒜.sgPairAlg a b).quotient θ).clone.ops n ∧ IsCyclic tQ ∧
        ∀ (fQ : (Fin 3 → Quotient θ.toSetoid) → Quotient θ.toSetoid),
          (∀ x : Fin 3 → 𝒜.sgPair a b,
            Quotient.mk θ.toSetoid ⟨f (fun i => (x i).1),
              (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hf_clo)
                (fun i => (x i).2)⟩ = fQ (fun i => Quotient.mk θ.toSetoid (x i))) →
          ∀ u : Fin 3 → Quotient θ.toSetoid, fQ u = tQ (u ∘ idx) := by
    intro a b θ
    obtain ⟨tE, htE_term, htE_eq⟩ :=
      termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b}) (FinAlg.mem_clone_iff.mp ht_clo)
    obtain ⟨tQ, htQ_term, htQ_eq⟩ := ((𝒜.sgPairAlg a b).quotientHom θ).map_termOp htE_term
    have htQ_cyc : IsCyclic tQ := fun qs => by
      choose xs hxs using fun i => Quotient.exists_rep (qs i)
      have h1 : tQ qs = Quotient.mk θ.toSetoid (tE xs) := by
        rw [show qs = fun i => Quotient.mk θ.toSetoid (xs i) from funext fun i => (hxs i).symm]
        exact (htQ_eq xs).symm
      have h2 : tQ (fun i => qs (cycShift i)) =
          Quotient.mk θ.toSetoid (tE (fun i => xs (cycShift i))) := by
        rw [show (fun i => qs (cycShift i)) =
            fun i => Quotient.mk θ.toSetoid (xs (cycShift i)) from
          funext fun i => (hxs (cycShift i)).symm]
        exact (htQ_eq (fun i => xs (cycShift i))).symm
      rw [h1, h2]
      congr 1; apply Subtype.ext
      exact (htE_eq xs).trans ((ht_cyc (fun i => (xs i).1)).trans (htE_eq _).symm)
    refine ⟨tQ, FinAlg.mem_clone_iff.mpr htQ_term, htQ_cyc, fun fQ hfQ u => ?_⟩
    choose xs hxs using fun i : Fin 3 => Quotient.exists_rep (u i)
    have hu : u = fun i => Quotient.mk θ.toSetoid (xs i) := funext fun i => (hxs i).symm
    rw [hu, ← hfQ xs]
    have ht_eq : (⟨f (fun i => (xs i).1),
        (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hf_clo)
          (fun i => (xs i).2)⟩ : 𝒜.sgPair a b) = tE (xs ∘ idx) := by
      apply Subtype.ext; rw [htE_eq]; rfl
    rw [ht_eq]
    exact htQ_eq (xs ∘ idx)
  refine ⟨f, hf_clo, ?_, ?_, ?_, fun B hB => h3abs_gen hid hMT ht_clo ht_cyc hB, ?_⟩
  · -- Item 1: Semilattice edges.
    intro a b θ hθ fQ hfQ e hea heb u
    obtain ⟨tQ, htQ_clo, htQ_cyc, hfQ_eq⟩ := hlift_t a b θ
    obtain ⟨⟨e₀, he₀a, he₀b, he₀c⟩, _, _⟩ := thm_minimaledgesquotients_semilattice hid hMT hθ
    -- Notice `e = e₀` since both map `a/θ ↦ false`, `b/θ ↦ true` on a 2-element type!
    have he_eq : e = e₀ := by
      ext q
      have h2 : q = 𝒜.sgPairLeft a b θ ∨ q = 𝒜.sgPairRight a b θ := by
        cases hq : e₀ q
        · exact Or.inl (e₀.injective (hq.trans he₀a.symm))
        · exact Or.inr (e₀.injective (hq.trans he₀b.symm))
      rcases h2 with rfl | rfl
      · rw [hea, he₀a]
      · rw [heb, he₀b]
    subst he_eq
    let tB : (Fin n → Bool) → Bool := fun v => e (tQ (fun i => e.symm (v i)))
    have htB_in : tB ∈ orClone.ops n := by
      rw [← he₀c]
      change (fun q => e.symm (tB (fun i => e (q i)))) ∈ ((𝒜.sgPairAlg a b).quotient θ).clone.ops n
      convert htQ_clo using 1; funext q; simp [tB]
    have htB_cyc : IsCyclic tB := fun v => by
      dsimp only [tB]; congr 1; exact htQ_cyc (fun i => e.symm (v i))
    have htB_any := orClone_cyclic_eq_any hn0 htB_in htB_cyc
    rw [hfQ_eq fQ hfQ u]
    have hval : e (tQ (u ∘ idx)) = tB (fun i => e (u (idx i))) := by
      dsimp only [tB, Function.comp]
      congr 1; congr 1; funext i; exact (e.symm_apply_apply _).symm
    apply Bool.eq_iff_iff.mpr
    rw [hval, htB_any]
    simp only [Bool.or_eq_true]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [idx] at hi
      split_ifs at hi <;> tauto
    · rintro ((h0 | h1) | h2)
      · exact ⟨⟨0, hn0⟩, by simp [idx, k, h0]⟩
      · exact ⟨⟨k, by dsimp [k, l, n]; omega⟩, by
          have h2' : k < k + l := by dsimp [k, l]; omega
          simp [idx, h2', h1]⟩
      · exact ⟨⟨k + l, by dsimp [k, l, n]; omega⟩, by
          have h1' : ¬ (k + l < k) := by omega
          simp [idx, h1', h2]⟩
  · -- Item 2: Majority edges.
    intro a b θ hθ fQ hfQ
    obtain ⟨tQ, htQ_clo, htQ_cyc, hfQ_eq⟩ := hlift_t a b θ
    obtain ⟨⟨e, hea, heb, hec⟩, _, _⟩ := thm_minimaledgesquotients_majority hid hMT hθ
    let ℰ := 𝒜.sgPairAlg a b
    have hℰid : ℰ.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
    have hℰMT : ℰ.IsMinimalTaylor :=
      prop_MinimalVariety_restrict hid hMT (𝒜.sg_isSubuniverse {a, b})
    have h𝒬id : (ℰ.quotient θ).IsIdempotent := FinAlg.quotient_idempotent hℰid θ
    have h𝒬MT : (ℰ.quotient θ).IsMinimalTaylor := prop_MinimalVariety_quotient hℰid hℰMT θ
    -- Every singleton `{x}` in `ℰ/θ` is 3-absorbing (since `ℰ/θ ≃ majClone`)!
    have hsing3 : ∀ x : Quotient θ.toSetoid, (ℰ.quotient θ).Absorbs 3 {x} := by
      intro x
      have hmajQ : (fun u : Fin 3 → Quotient θ.toSetoid =>
          e.symm (FinAlg.majBoolOp (fun i => e (u i)))) ∈ (ℰ.quotient θ).clone.ops 3 := by
        change FinAlg.majBoolOp ∈ ((ℰ.quotient θ).clone.mapEquiv e).ops 3
        rw [hec]
        exact (FinAlg.ofOp (by decide : 0 < 3) FinAlg.majBoolOp).interp_mem_clone PUnit.unit
      refine ⟨fun s xs hxs => by
        have : xs = fun _ => x := funext hxs; rw [this, h𝒬id s x]; rfl,
        _, hmajQ, fun u hu => ?_⟩
      apply e.injective; simp only [e.apply_symm_apply]
      rw [FinAlg.majBoolOp_eq]
      rcases hu 0 1 (by decide) with h0 | h1
      · rcases hu 1 2 (by decide) with h1' | h2
        · rw [h0, h1']; cases e x <;> cases e (u 2) <;> decide
        · rw [h0, h2]; cases e x <;> cases e (u 1) <;> decide
      · rcases hu 0 2 (by decide) with h0 | h2
        · rw [h0, h1]; cases e x <;> cases e (u 2) <;> decide
        · rw [h1, h2]; cases e x <;> cases e (u 0) <;> decide
    intro x y
    have habs := h3abs_gen h𝒬id h𝒬MT htQ_clo htQ_cyc (hsing3 x)
    refine ⟨?_, ?_, ?_⟩
    · rw [hfQ_eq fQ hfQ]; exact habs.2 ![x, x,
      y] fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · rw [hfQ_eq fQ hfQ]; exact habs.2 ![x, y,
      x] fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · rw [hfQ_eq fQ hfQ]; exact habs.2 ![y, x,
      x] fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · -- Item 3: Abelian edges.
    intro a b θ hθ fQ hfQ
    obtain ⟨tQ, htQ_clo, htQ_cyc, hfQ_eq⟩ := hlift_t a b θ
    -- Helper: for ANY `AddCommGroup` structure on `Quotient θ` whose affine Mal'cev clone equals
    -- `(ℰ/θ).clone`, `fQ u = u 0 - u 1 + u 2`!
    have hformula : ∀ (grp : AddCommGroup (Quotient θ.toSetoid)),
        ((𝒜.sgPairAlg a b).quotient θ).clone =
          (FinAlg.ofOp (n := 3) (by decide)
            (fun u : Fin 3 → Quotient θ.toSetoid => u 0 - u 1 + u 2)).clone →
        ∀ u : Fin 3 → Quotient θ.toSetoid, fQ u = u 0 - u 1 + u 2 := by
      intro grp hclone u
      let _ : AddCommGroup (Quotient θ.toSetoid) := grp
      have : Fintype (Quotient θ.toSetoid) := Fintype.ofFinite _
      have htQ_aff : tQ ∈ (FinAlg.ofOp (n := 3) (by decide)
          (fun v : Fin 3 → Quotient θ.toSetoid => v 0 - v 1 + v 2)).clone.ops n :=
        hclone ▸ htQ_clo
      obtain ⟨c, hc_sum, hc_eq⟩ := mem_affineMalcev_clone_exists_coeffs htQ_aff
      have hcard_le : Fintype.card (Quotient θ.toSetoid) ≤ Nat.card A := by
        have h1 : Nat.card (Quotient θ.toSetoid) ≤ Nat.card (𝒜.sgPair a b) :=
          Nat.card_le_card_of_surjective _ Quotient.mk_surjective
        have h2 : Fintype.card (𝒜.sgPair a b) ≤ Fintype.card A := Fintype.card_subtype_le _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
        rw [Nat.card_eq_fintype_card]
        omega
      have hM_zero : ∀ y : Quotient θ.toSetoid, (M : ℤ) • y = 0 := by
        intro y
        have hpos : 0 < Fintype.card (Quotient θ.toSetoid) := Fintype.card_pos_iff.mpr ⟨y⟩
        have hdvd : Fintype.card (Quotient θ.toSetoid) ∣ M :=
          (Nat.dvd_factorial hpos hcard_le).trans (dvd_mul_left _ 2)
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, Nat.cast_mul, mul_zsmul, natCast_zsmul]
        exact card_nsmul_eq_zero
      -- All `c i • y` are equal by cyclicity of `tQ`!
      have hci_eq : ∀ (i : Fin n) (y : Quotient θ.toSetoid), c i • y = c ⟨0, hn0⟩ • y := by
        intro i y
        have hshift := hcyc_shift htQ_cyc
          (Function.update (fun _ : Fin n => (0 : Quotient θ.toSetoid)) (⟨0, hn0⟩ : Fin n) y)
          (n - i.1)
        have hlhs : tQ (fun r : Fin n =>
            Function.update (fun _ => (0 : Quotient θ.toSetoid)) (⟨0, hn0⟩ : Fin n) y
              (⟨(r.1 + (n - i.1)) % n, Nat.mod_lt _ hn0⟩ : Fin n)) = c i • y := by
          rw [hc_eq]
          rw [Finset.sum_eq_single i]
          · have hidx : (⟨(i.1 + (n - i.1)) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨0, hn0⟩ := by
              apply Fin.ext; dsimp
              have : i.1 + (n - i.1) = n := by have := i.2; omega
              rw [this, Nat.mod_self]
            rw [hidx, Function.update_self]
          · intro j _ hji
            have hne : (⟨(j.1 + (n - i.1)) % n, Nat.mod_lt _ hn0⟩ : Fin n) ≠ ⟨0, hn0⟩ := by
              intro h
              have hval := congrArg Fin.val h; dsimp at hval
              have hj2 := j.2; have hi2 := i.2
              by_cases hlt : j.1 < i.1
              · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
              · have hge : n ≤ j.1 + (n - i.1) := by omega
                rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hval
                exact hji (Fin.ext (by omega))
            rw [Function.update_of_ne hne, zsmul_zero]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        have hrhs : tQ (Function.update (fun _ : Fin n => (0 : Quotient θ.toSetoid)) ⟨0, hn0⟩ y) =
            c ⟨0, hn0⟩ • y := by
          rw [hc_eq, Finset.sum_eq_single ⟨0, hn0⟩]
          · rw [Function.update_self]
          · intro j _ hj; rw [Function.update_of_ne hj, zsmul_zero]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rw [hlhs, hrhs] at hshift
        exact hshift
      -- Show `c ⟨0, hn0⟩ • y = y` for every `y`!
      have hc0_one : ∀ y : Quotient θ.toSetoid, c ⟨0, hn0⟩ • y = y := by
        intro y
        have hsz : ∀ (s : Finset (Fin n)),
            (∑ i ∈ s, c i) • y = ∑ i ∈ s, c i • y := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, add_zsmul, ih, Finset.sum_insert ha]
        have hid_y : tQ (fun _ => y) = y := by
          rw [hc_eq, ← hsz Finset.univ, hc_sum, one_zsmul]
        have hsum_y : tQ (fun _ => y) = (n : ℤ) • (c ⟨0, hn0⟩ • y) := by
          rw [hc_eq]
          simp_rw [hci_eq _ y, Finset.sum_const, Finset.card_univ, Fintype.card_fin, natCast_zsmul]
        have hn_id : ∀ z : Quotient θ.toSetoid, (n : ℤ) • z = z := fun z => by
          change ((3 * M + 1 : ℕ) : ℤ) • z = z
          push_cast; rw [add_zsmul, mul_zsmul, hM_zero z, zsmul_zero, zero_add, one_zsmul]
        rw [hn_id] at hsum_y
        exact hsum_y.symm.trans hid_y
      have htQ_sum : ∀ v : Fin n → Quotient θ.toSetoid, tQ v = ∑ i : Fin n, v i := fun v => by
        rw [hc_eq]; exact Finset.sum_congr rfl fun i _ => (hci_eq i (v i)).trans (hc0_one (v i))
      rw [hfQ_eq fQ hfQ u, htQ_sum]
      -- Split `∑ i : Fin n, u (idx i)` into the three blocks of sizes `k`, `l`, `k`!
      let A0 : Finset (Fin n) := Finset.univ.filter fun i => i.1 < k
      let A1 : Finset (Fin n) := Finset.univ.filter fun i => k ≤ i.1 ∧ i.1 < k + l
      let A2 : Finset (Fin n) := Finset.univ.filter fun i => k + l ≤ i.1
      have hA0 : A0.card = k := by
        let emb : Fin k ↪ Fin n := ⟨fun r => ⟨r.1, by dsimp [k, n]; omega⟩,
          fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have himg : Finset.univ.map emb = A0 := by
          ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, A0, Finset.mem_filter, emb]
          exact ⟨fun ⟨r, hr⟩ => by rw [← hr]; exact r.2, fun h => ⟨⟨i.1, h⟩, Fin.ext rfl⟩⟩
        rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hA1 : A1.card = l := by
        let emb : Fin l ↪ Fin n := ⟨fun r => ⟨k + r.1, by dsimp [k, l, n]; omega⟩,
          fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        have himg : Finset.univ.map emb = A1 := by
          ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, A1, Finset.mem_filter]
          refine ⟨fun ⟨r, hr⟩ => ?_, fun ⟨h1, h2⟩ => ⟨⟨i.1 - k, by omega⟩, Fin.ext ?_⟩⟩
          · have hv := congrArg Fin.val hr
            change k + r.1 = i.1 at hv
            have := r.2; omega
          · change k + (i.1 - k) = i.1; omega
        rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hA2 : A2.card = k := by
        let emb : Fin k ↪ Fin n := ⟨fun r => ⟨k + l + r.1, by dsimp [k, l, n]; omega⟩,
          fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        have himg : Finset.univ.map emb = A2 := by
          ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, A2, Finset.mem_filter]
          refine ⟨fun ⟨r, hr⟩ => ?_,
            fun h => ⟨⟨i.1 - (k + l), by have := i.2; dsimp [k, l, n] at this ⊢; omega⟩,
              Fin.ext ?_⟩⟩
          · have hv := congrArg Fin.val hr
            change k + l + r.1 = i.1 at hv
            omega
          · change k + l + (i.1 - (k + l)) = i.1; omega
        rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hd01 : Disjoint A0 A1 := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
      have hd012 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_left.mpr fun i hi hi2 => by
        have h2 := (Finset.mem_filter.mp hi2).2
        rcases Finset.mem_union.mp hi with h0 | h1
        · have := (Finset.mem_filter.mp h0).2; omega
        · have := (Finset.mem_filter.mp h1).2.2; omega
      have hunion : (A0 ∪ A1) ∪ A2 = Finset.univ := by
        ext i; simp only [Finset.mem_union, A0, A1, A2, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        omega
      rw [← hunion, Finset.sum_union hd012, Finset.sum_union hd01]
      have hs0 : ∑ i ∈ A0, u (idx i) = (k : ℤ) • u 0 := by
        calc ∑ i ∈ A0, u (idx i) = ∑ _i ∈ A0, u 0 :=
              Finset.sum_congr rfl fun i hi => by
                have hlt := (Finset.mem_filter.mp hi).2; simp [idx, hlt]
          _ = (k : ℤ) • u 0 := by rw [Finset.sum_const, hA0, natCast_zsmul]
      have hs1 : ∑ i ∈ A1, u (idx i) = (l : ℤ) • u 1 := by
        calc ∑ i ∈ A1, u (idx i) = ∑ _i ∈ A1, u 1 :=
              Finset.sum_congr rfl fun i hi => by
                obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
                simp [idx, Nat.not_lt.mpr h1, h2]
          _ = (l : ℤ) • u 1 := by rw [Finset.sum_const, hA1, natCast_zsmul]
      have hs2 : ∑ i ∈ A2, u (idx i) = (k : ℤ) • u 2 := by
        calc ∑ i ∈ A2, u (idx i) = ∑ _i ∈ A2, u 2 :=
              Finset.sum_congr rfl fun i hi => by
                have hge := (Finset.mem_filter.mp hi).2
                have h1 : ¬ i.1 < k := by omega
                have h2 : ¬ i.1 < k + l := by omega
                simp [idx, h1, h2]
          _ = (k : ℤ) • u 2 := by rw [Finset.sum_const, hA2, natCast_zsmul]
      change ∑ i ∈ A0, u (idx i) + ∑ i ∈ A1, u (idx i) + ∑ i ∈ A2, u (idx i) = _
      rw [hs0, hs1, hs2]
      have hk_id : ∀ z : Quotient θ.toSetoid, (k : ℤ) • z = z := fun z => by
        change ((M + 1 : ℕ) : ℤ) • z = z
        push_cast; rw [add_zsmul, hM_zero z, zero_add, one_zsmul]
      have hl_neg : ∀ z : Quotient θ.toSetoid, (l : ℤ) • z = -z := fun z => by
        have hlm : (l : ℤ) + 1 = (M : ℤ) := by dsimp [l]; omega
        have hadd : (l : ℤ) • z + z = 0 := by
          calc (l : ℤ) • z + z = (l : ℤ) • z + (1 : ℤ) • z := by rw [one_zsmul]
            _ = ((l : ℤ) + 1) • z := (add_zsmul z (l : ℤ) 1).symm
            _ = (M : ℤ) • z := by rw [hlm]
            _ = 0 := hM_zero z
        exact eq_neg_of_add_eq_zero_left hadd
      rw [hk_id, hl_neg, hk_id]; abel
    refine ⟨?_, hformula⟩
    obtain ⟨grp, hclone, _⟩ := thm_minimaledgesquotients_abelian hid hMT hθ
    let _ : AddCommGroup (Quotient θ.toSetoid) := grp
    intro x y
    rw [hformula grp hclone ![y, x, x], hformula grp hclone ![x, x, y]]
    exact ⟨by dsimp; abel, by dsimp; abel⟩
  · -- Item 5: Binary minors witness every 2-absorption `B ◁_2 𝒜`!
    intro B hB2 π hπsurj
    let g : (Fin 2 → A) → A := fun u => f (u ∘ π)
    have hg_clo : g ∈ 𝒜.clone.ops 2 :=
      𝒜.clone.minor (by decide : 0 < 3) (by decide : 0 < 2) hf_clo π
    refine ⟨hg_clo, fun u hu => ?_⟩
    by_cases hBne : B.Nonempty
    · by_cases hBprop : B = Set.univ
      · rw [hBprop]; trivial
      · have hex_not : ∃ a : A, a ∉ B := by
          by_contra hall; push Not at hall; exact hBprop (Set.eq_univ_of_forall hall)
        obtain ⟨a, ha⟩ := hex_not
        obtain ⟨b, hbB, hmin_s, hsg_eq⟩ := (prop_inside_abs hid hMT hBne ha).1 hB2
        have hab_ne : a ≠ b := fun h => ha (h ▸ hbB)
        rcases hmin_s with ⟨θ, hθwit, hθmin⟩
        have hθbot : θ = FinAlg.Congruence.bot (𝒜.sgPairAlg a b) :=
          (prop_thin_semilattice hid hMT ⟨θ, hθwit, hθmin⟩).2.2 θ hθwit
        obtain ⟨⟨e, hea, heb, hec⟩, _, _⟩ := thm_minimaledgesquotients_semilattice hid hMT hθwit
        obtain ⟨tQ, htQ_clo, htQ_cyc, hfQ_eq⟩ := hlift_t a b θ
        obtain ⟨fE, hfE_term, hfE_eq⟩ :=
          termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b}) (FinAlg.mem_clone_iff.mp hf_clo)
        obtain ⟨fQ, _, hfQ_spec⟩ := ((𝒜.sgPairAlg a b).quotientHom θ).map_termOp hfE_term
        have hfQ_compat : ∀ x : Fin 3 → 𝒜.sgPair a b,
            Quotient.mk θ.toSetoid ⟨f (fun i => (x i).1),
              (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hf_clo)
                (fun i => (x i).2)⟩ = fQ (fun i => Quotient.mk θ.toSetoid (x i)) := fun x =>
          (congrArg (Quotient.mk θ.toSetoid) (Subtype.ext (hfE_eq x).symm)).trans (hfQ_spec x)
        let tB : (Fin n → Bool) → Bool := fun v => e (tQ (fun i => e.symm (v i)))
        have htB_in : tB ∈ orClone.ops n := by
          rw [← hec]
          change (fun q => e.symm (tB (fun i => e (q i)))) ∈
            ((𝒜.sgPairAlg a b).quotient θ).clone.ops n
          convert htQ_clo using 1; funext q; simp [tB]
        have htB_any := orClone_cyclic_eq_any hn0 htB_in (fun v => by
          dsimp only [tB]; congr 1; exact htQ_cyc (fun i => e.symm (v i)))
        have hf_ab : ∀ v : Fin 3 → 𝒜.sgPair a b,
            (∃ i, v i = ⟨b, 𝒜.right_mem_sgPair a b⟩) →
              f (fun i => (v i).1) = b := by
          intro v ⟨i₀, hi₀⟩
          have hq : Quotient.mk θ.toSetoid ⟨f (fun i => (v i).1),
              (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hf_clo)
                (fun i => (v i).2)⟩ = 𝒜.sgPairRight a b θ := by
            rw [hfQ_compat v, hfQ_eq fQ hfQ_compat]
            apply e.injective
            rw [heb]
            have hval : e (tQ ((fun i => Quotient.mk θ.toSetoid (v i)) ∘ idx)) =
                tB (fun j => e (Quotient.mk θ.toSetoid (v (idx j)))) := by
              dsimp only [tB, Function.comp]
              congr 1; congr 1; funext j; exact (e.symm_apply_apply _).symm
            rw [hval, htB_any]
            have hex_j : ∃ j : Fin n, idx j = i₀ := by
              fin_cases i₀
              · exact ⟨⟨0, hn0⟩, by simp [idx, k]⟩
              · exact ⟨⟨k, by dsimp [k, l, n]; omega⟩, by
                  have h2 : k < k + l := by dsimp [k, l]; omega
                  simp [idx, h2]⟩
              · exact ⟨⟨k + l, by dsimp [k, l, n]; omega⟩, by
                  have h1 : ¬ k + l < k := by omega
                  simp [idx, h1]⟩
            obtain ⟨j, hj⟩ := hex_j
            exact ⟨j, by rw [hj, hi₀]; exact heb⟩
          have hrel : θ.rel ⟨f (fun i => (v i).1), _⟩ ⟨b, 𝒜.right_mem_sgPair a b⟩ :=
            @Quotient.exact _ θ.toSetoid _ _ hq
          rw [hθbot] at hrel
          exact congrArg Subtype.val hrel
        have hg_aa : g ![a, a] = a := by
          convert (FinAlg.mem_clone_iff.mp hg_clo).idempotent hid a using 1
          congr 1; funext i; fin_cases i <;> rfl
        have hg_ba : g ![b, a] = b := by
          obtain ⟨i₀, hi₀⟩ := hπsurj 0
          let v : Fin 3 → 𝒜.sgPair a b := fun i =>
            if π i = 0 then ⟨b, 𝒜.right_mem_sgPair a b⟩ else ⟨a, 𝒜.left_mem_sgPair a b⟩
          have hv : (fun i => (v i).1) = (![b, a] : Fin 2 → A) ∘ π := by
            funext i; dsimp only [v, Function.comp]
            generalize hc : π i = c; fin_cases c <;> simp
          change f ((![b, a] : Fin 2 → A) ∘ π) = b
          rw [← hv]
          exact hf_ab v ⟨i₀, by simp [v, hi₀]⟩
        have hg_ab : g ![a, b] = b := by
          obtain ⟨i₁, hi₁⟩ := hπsurj 1
          let v : Fin 3 → 𝒜.sgPair a b := fun i =>
            if π i = 1 then ⟨b, 𝒜.right_mem_sgPair a b⟩ else ⟨a, 𝒜.left_mem_sgPair a b⟩
          have hv : (fun i => (v i).1) = (![a, b] : Fin 2 → A) ∘ π := by
            funext i; dsimp only [v, Function.comp]
            generalize hc : π i = c; fin_cases c <;> simp
          change f ((![a, b] : Fin 2 → A) ∘ π) = b
          rw [← hv]
          exact hf_ab v ⟨i₁, by simp [v, hi₁]⟩
        have hg_ess0 : IsEssentialCoord g 0 :=
          ⟨![a, a], ![b, a], fun j hj => by
              fin_cases j
              · exact (hj rfl).elim
              · rfl,
            by rw [hg_aa, hg_ba]; exact hab_ne⟩
        have hg_ess1 : IsEssentialCoord g 1 :=
          ⟨![a, a], ![a, b], fun j hj => by
              fin_cases j
              · rfl
              · exact (hj rfl).elim,
            by rw [hg_aa, hg_ab]; exact hab_ne⟩
        have hBsp : 𝒜.IsStronglyProjective B :=
          ((thm_bin_abs hid hMT B).2.2.mp ((thm_bin_abs hid hMT B).2.1.mp
            ((thm_bin_abs hid hMT B).1.mp hB2)))
        rcases hu 0 1 (by decide) with h0 | h1
        · exact hBsp 2 g hg_clo 0 hg_ess0 u h0
        · exact hBsp 2 g hg_clo 1 hg_ess1 u h1
    · have hemp : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hBne
      rw [hemp] at hu
      rcases hu 0 1 (by decide) with h | h <;> exact h.elim

/-! ### Lemma C.17 (`lem:producing-three-abs`) -/

/-- Lemma C.17 (`lem:producing-three-abs`): let `𝒜` be a finite idempotent minimal Taylor algebra
generated by `a, b ∈ A`. Suppose `C ◁_3 𝒜` is nontrivial and 2-absorbs both a subalgebra of `𝒜`
containing `a` and a subalgebra of `𝒜` containing `b`. Then `𝒜` has a proper 3-absorbing
subuniverse containing `a` or `b`. -/
theorem lem_producing_three_abs {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {a b : A} (hgen : 𝒜.sgPair a b = Set.univ)
    {C : Set A} (hCnt : IsNontrivial C) (hC3 : 𝒜.Absorbs 3 C)
    {Ua Ub : Set A} (hUa : 𝒜.IsSubuniverse Ua) (haUa : a ∈ Ua) (hCUa : C ⊆ Ua)
    (hC2Ua : (𝒜.restrict Ua hUa).Absorbs 2 {x : Ua | x.1 ∈ C})
    (hUb : 𝒜.IsSubuniverse Ub) (hbUb : b ∈ Ub) (hCUb : C ⊆ Ub)
    (hC2Ub : (𝒜.restrict Ub hUb).Absorbs 2 {x : Ub | x.1 ∈ C}) :
    ∃ E : Set A, IsProper E ∧ 𝒜.Absorbs 3 E ∧ (a ∈ E ∨ b ∈ E) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_cases haC : a ∈ C
  · exact ⟨C, hCnt.2, hC3, Or.inl haC⟩
  by_cases hbC : b ∈ C
  · exact ⟨C, hCnt.2, hC3, Or.inr hbC⟩
  let S : Set (A × A) := (𝒜.prod 𝒜).Sg {(a, b), (b, a)}
  have hSsub : (𝒜.prod 𝒜).IsSubuniverse S := (𝒜.prod 𝒜).sg_isSubuniverse _
  have hSsd : IsSubdirect₂ S := by
    have hproj1 : {x : A | ∃ y, (x, y) ∈ S} = Set.univ := by
      have hsub : 𝒜.IsSubuniverse {x : A | ∃ y, (x, y) ∈ S} := fun s xs hxs => by
        choose ys hys using hxs
        exact ⟨𝒜.interp s ys, hSsub s (fun r => (xs r, ys r)) hys⟩
      exact Set.Subset.antisymm (Set.subset_univ _) (fun x _ => 𝒜.sg_min hsub (by
        rintro z (hz | hz)
        · rw [hz]; exact ⟨b, (𝒜.prod 𝒜).subset_sg _ (Or.inl rfl)⟩
        · rw [hz]; exact ⟨a, (𝒜.prod 𝒜).subset_sg _ (Or.inr rfl)⟩)
        (show x ∈ 𝒜.sgPair a b from hgen ▸ Set.mem_univ x))
    have hSsym : ∀ x y, (x, y) ∈ S → (y, x) ∈ S := fun x y hxy => by
      have hsub : (𝒜.prod 𝒜).IsSubuniverse {p : A × A | (p.2, p.1) ∈ S} := fun s ps hps =>
        hSsub s (fun r => ((ps r).2, (ps r).1)) hps
      exact (𝒜.prod 𝒜).sg_min hsub (by
        rintro p (rfl | rfl)
        · exact (𝒜.prod 𝒜).subset_sg _ (Or.inr rfl)
        · exact (𝒜.prod 𝒜).subset_sg _ (Or.inl rfl)) hxy
    exact ⟨fun x => show x ∈ {x : A | ∃ y, (x, y) ∈ S} from hproj1 ▸ Set.mem_univ x, fun y => by
      obtain ⟨x, hx⟩ : y ∈ {x : A | ∃ y, (x, y) ∈ S} := hproj1 ▸ Set.mem_univ y
      exact ⟨x, hSsym y x hx⟩⟩
  -- Build a nontrivial `D ◁_3 𝒜` that 2-absorbs `a` and `b` with `(c, d) ∈ S ∩ (C × D)`.
  have hex_D : ∃ (D : Set A), IsNontrivial D ∧ 𝒜.Absorbs 3 D ∧
      (∃ (Va : Set A) (hVa : 𝒜.IsSubuniverse Va), a ∈ Va ∧ D ⊆ Va ∧
        (𝒜.restrict Va hVa).Absorbs 2 {x : Va | x.1 ∈ D}) ∧
      (∃ (Vb : Set A) (hVb : 𝒜.IsSubuniverse Vb), b ∈ Vb ∧ D ⊆ Vb ∧
        (𝒜.restrict Vb hVb).Absorbs 2 {x : Vb | x.1 ∈ D}) ∧
      ∃ c d : A, (c, d) ∈ S ∧ c ∈ C ∧ d ∈ D := by
    by_cases hCS : setImage C S = Set.univ
    · obtain ⟨c₀, hc₀C⟩ := hCnt.1
      obtain ⟨c, hcC, hcc₀S⟩ : c₀ ∈ setImage C S := hCS ▸ Set.mem_univ c₀
      exact ⟨C, hCnt, hC3, ⟨Ua, hUa, haUa, hCUa, hC2Ua⟩, ⟨Ub, hUb, hbUb, hCUb, hC2Ub⟩,
        c, c₀, hcc₀S, hcC, hc₀C⟩
    · let D := setImage C S
      have hDne : D.Nonempty := by
        obtain ⟨c₀, hc₀C⟩ := hCnt.1; obtain ⟨d₀, hcd⟩ := hSsd.1 c₀; exact ⟨d₀, c₀, hc₀C, hcd⟩
      have hD3 : 𝒜.Absorbs 3 D :=
        ⟨isSubuniverse_setImage hC3.1 hSsub, hC3.2.choose,
          absorbsBy_setImage hSsub hSsd hC3.2.choose_spec⟩
      -- `setImage Ua S` contains `b` and `D`, and `D ◁_2 setImage Ua S`!
      -- `setImage Ub S` contains `a` and `D`, and `D ◁_2 setImage Ub S`!
      have htrans_2 : ∀ {U : Set A} (hU : 𝒜.IsSubuniverse U) (hCU : C ⊆ U),
          (𝒜.restrict U hU).Absorbs 2 {x : U | x.1 ∈ C} →
          D ⊆ setImage U S ∧
          (𝒜.restrict (setImage U S) (isSubuniverse_setImage hU hSsub)).Absorbs 2
            {x : setImage U S | x.1 ∈ D} := by
        intro U hU hCU hCU2
        refine ⟨fun y ⟨c, hcC, hcy⟩ => ⟨c, hCU hcC, hcy⟩, ?_⟩
        obtain ⟨_, gU, hgU_clo, hgU_abs⟩ := hCU2
        obtain ⟨g, hg_term, hg_eq⟩ := FinAlg.termOp_of_restrict hU (FinAlg.mem_clone_iff.mp hgU_clo)
        obtain ⟨gV, hgV_term, hgV_eq⟩ :=
          termOp_restrict_spec (isSubuniverse_setImage hU hSsub) hg_term
        refine ⟨fun s xs hxs => hD3.1 s (fun i => (xs i).1) hxs,
          gV, FinAlg.mem_clone_iff.mpr hgV_term, fun xs hxs => ?_⟩
        change (gV xs).1 ∈ D; rw [hgV_eq]
        -- Pick preimages in `U` (in `C` when `xs i ∈ D`)!
        have hpre : ∀ i : Fin 2, ∃ u ∈ U, (u, (xs i).1) ∈ S ∧ ((xs i).1 ∈ D → u ∈ C) := fun i => by
          by_cases hiD : (xs i).1 ∈ D
          · obtain ⟨c, hcC, hcx⟩ := hiD
            exact ⟨c, hCU hcC, hcx, fun _ => hcC⟩
          · obtain ⟨u, huU, hux⟩ := (xs i).2
            exact ⟨u, huU, hux, fun h => (hiD h).elim⟩
        choose us husU husS husC using hpre
        have hgu_C : g us ∈ C := by
          have h1 := hg_eq (fun i => ⟨us i, husU i⟩)
          rw [← h1]
          exact hgU_abs (fun i => ⟨us i, husU i⟩) fun i j hij =>
            (hxs i j hij).imp (husC i) (husC j)
        have hdiag : ∀ {k : ℕ} {h : (Fin k → A) → A}, 𝒜.TermOp k h →
            (𝒜.prod 𝒜).TermOp k (fun p => (h (fun i => (p i).1), h (fun i => (p i).2))) := by
          intro k h hh
          induction hh with
          | proj i => exact FinAlg.TermOp.proj i
          | comp s hn _ ih => exact FinAlg.TermOp.comp s hn ih
        have hpair := hSsub.termOp (hdiag hg_term) (x := fun i => (us i, (xs i).1)) husS
        exact ⟨g us, hgu_C, hpair⟩
      have hVa_spec := htrans_2 hUb hCUb hC2Ub
      have hVb_spec := htrans_2 hUa hCUa hC2Ua
      obtain ⟨c₀, hc₀C⟩ := hCnt.1; obtain ⟨d₀, hcd⟩ := hSsd.1 c₀
      exact ⟨D, ⟨hDne, hCS⟩, hD3,
        ⟨setImage Ub S, isSubuniverse_setImage hUb hSsub,
          ⟨b, hbUb, (𝒜.prod 𝒜).subset_sg _ (Or.inr rfl)⟩, hVa_spec.1, hVa_spec.2⟩,
        ⟨setImage Ua S, isSubuniverse_setImage hUa hSsub,
          ⟨a, haUa, (𝒜.prod 𝒜).subset_sg _ (Or.inl rfl)⟩, hVb_spec.1, hVb_spec.2⟩,
        c₀, d₀, hcd, hc₀C, ⟨c₀, hc₀C, hcd⟩⟩
  obtain ⟨D, hDnt, hD3, ⟨Va, hVa, haVa, hDVa, hD2Va⟩, ⟨Vb, hVb, hbVb, hDVb, hD2Vb⟩,
    c, d, hcdS, hcC, hdD⟩ := hex_D
  by_cases haD : a ∈ D
  · exact ⟨D, hDnt.2, hD3, Or.inl haD⟩
  by_cases hbD : b ∈ D
  · exact ⟨D, hDnt.2, hD3, Or.inr hbD⟩
  -- Pick binary `f ∈ Clo₂(𝒜)` with `f(a, b) = c` and `f(b, a) = d`.
  let gen2 : Fin 2 → A × A := ![(a, b), (b, a)]
  have hrange : Set.range gen2 = {(a, b), (b, a)} := by
    ext p; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [gen2]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [show S = (𝒜.prod 𝒜).Sg (Set.range gen2) by rw [hrange],
    (𝒜.prod 𝒜).mem_sg_range_iff (by decide : 0 < 2)] at hcdS
  obtain ⟨fP, hfP_term, hfP_eq⟩ := hcdS
  have hprod_ex : ∀ {k : ℕ} {g : (Fin k → A × A) → A × A}, (𝒜.prod 𝒜).TermOp k g →
      ∃ h : (Fin k → A) → A, 𝒜.TermOp k h ∧
        ∀ p, g p = (h (fun i => (p i).1), h (fun i => (p i).2)) := by
    intro k g hg
    induction hg with
    | proj i => exact ⟨fun x => x i, FinAlg.TermOp.proj i, fun _ => rfl⟩
    | @comp s _ _ gs _ ih =>
      choose hs hhs hgeq using ih
      refine ⟨fun x => 𝒜.interp s (fun r => hs r x), FinAlg.TermOp.comp s ‹_› hhs, fun p =>
        Prod.ext (congrArg (𝒜.interp s) (funext fun r => by dsimp only; rw [hgeq r p]))
          (congrArg (𝒜.interp s) (funext fun r => by dsimp only; rw [hgeq r p]))⟩
  obtain ⟨f, hf_term, hf_eqP⟩ := hprod_ex hfP_term
  have hf_clo : f ∈ 𝒜.clone.ops 2 := FinAlg.mem_clone_iff.mpr hf_term
  have hfab : f ![a, b] = c := by
    have h1 := congrArg Prod.fst hfP_eq
    rw [hf_eqP] at h1
    exact (by congr 1; funext i; fin_cases i <;> rfl :
      f ![a, b] = f fun i => (gen2 i).1).trans h1
  have hfba : f ![b, a] = d := by
    have h1 := congrArg Prod.snd hfP_eq
    rw [hf_eqP] at h1
    exact (by congr 1; funext i; fin_cases i <;> rfl :
      f ![b, a] = f fun i => (gen2 i).2).trans h1
  -- By `thm_tomajclone`, `f ~_C f'` and `f ~_D f'` for a single binary projection `f'`.
  obtain ⟨Φ, hΦmaj, hΦsim, _⟩ := thm_tomajclone hid hMT
  have hsimC : FinAlg.SimB C f (Φ 2 f) := hΦsim 2 f hf_clo C hC3
  have hsimD : FinAlg.SimB D f (Φ 2 f) := hΦsim 2 f hf_clo D hD3
  -- Helper: build a single binary `h_all ∈ Clo₂(𝒜)` witnessing all four 2-absorptions
  -- (`C ◁_2 Ua`, `C ◁_2 Ub`, `D ◁_2 Va`, `D ◁_2 Vb`) AND satisfying `h_all(C, A) ⊆ C`,
  -- `h_all(D, A) ⊆ D` (using `thm_unifiededges` on `𝒜` or star-composing the 4 binary witnesses)!
  -- Even simpler: pick ANY unified ternary `u_op` from `thm_unifiededges` on `𝒜`! Wait: does
  -- `h_all(x, y) := u_op(x, x, y)` witness 2-absorption on EVERY subalgebra `U ≤ 𝒜`?!
  -- Check: `u_op` was built from an `n`-ary cyclic term `t`, so `t|_U` is cyclic on `U`!
  -- Even faster: lift the 4 binary witnesses `w₁, w₂, w₃, w₄ ∈ Clo₂(𝒜)` and compose them into
  -- `w(x, y)` via `w₁(w₂(x, y), w₂(y, x))`... NO, just take `h_all` from `w₁, w₂, w₃, w₄`:
  -- If `B ◁_2 U` by `g_1` (on `U`) and `g_2` is ANY binary op on `U`, then `g_1(g_2(x, y), g_2(y,
  -- x))`
  -- has BOTH coords? No, if `g_1` witnesses `B ◁_2 U` and `g_2` witnesses `B' ◁_2 U'`, then
  -- `g_1(x, g_2(x, y))`? Wait: if `x ∈ B, y ∈ U`: `g_2(x, y) ∈ U` so `g_1(x, g_2(x, y)) ∈ B`.
  -- If `y ∈ B, x ∈ U`: `g_2(x, y)` might NOT be in `B`!
  -- Instead: `g(x, y) := g_1(g_2(x, y), g_2(y, x))`! Wait: on `U'`, if `x ∈ B'` or `y ∈ B'`, BOTH
  -- `g_2(x, y) ∈ B'` and `g_2(y, x) ∈ B'`, so `g_1(g_2(x, y), g_2(y, x)) ∈ B'` (subuniverse!).
  -- On `U`, `g_2` might be a projection `g_2(x, y) = x`, so `g_1(x, y) ∈ B`!
  -- What if `g_2(x, y) = y`? Then `g_1(y, x) ∈ B`!
  -- What if `g_2` is NOT a projection on `U`? Then BOTH coords of `g_2|_U` are essential, so by
  -- strong projectivity of `B` in `U`, `g_2(x, y) ∈ B` AND `g_2(y, x) ∈ B`, so `g_1(...) ∈ B`!
  -- OH!! `comb(g₁, g₂)(x, y) := g₁(g₂(x, y), g₂(y, x))` ALWAYS witnesses BOTH `B ◁_2 U` AND `B' ◁_2
  -- U'`!!
  have hcomb2 : ∀ {g₁ g₂ : (Fin 2 → A) → A}, g₁ ∈ 𝒜.clone.ops 2 → g₂ ∈ 𝒜.clone.ops 2 →
      let g : (Fin 2 → A) → A := fun u => g₁ ![g₂ ![u 0, u 1], g₂ ![u 1, u 0]]
      g ∈ 𝒜.clone.ops 2 ∧
      (∀ {U X : Set A} (hU : 𝒜.IsSubuniverse U), X ⊆ U →
        (𝒜.restrict U hU).Absorbs 2 {z : U | z.1 ∈ X} →
        ((∀ x y : A, x ∈ U → y ∈ U → (x ∈ X ∨ y ∈ X) → g₁ ![x, y] ∈ X) ∨
         (∀ x y : A, x ∈ U → y ∈ U → (x ∈ X ∨ y ∈ X) → g₂ ![x, y] ∈ X)) →
        ∀ x y : A, x ∈ U → y ∈ U → (x ∈ X ∨ y ∈ X) → g ![x, y] ∈ X) := by
    intro g₁ g₂ hg₁ hg₂
    let g : (Fin 2 → A) → A := fun u => g₁ ![g₂ ![u 0, u 1], g₂ ![u 1, u 0]]
    have hg_clo : g ∈ 𝒜.clone.ops 2 := by
      have hxy : (fun u : Fin 2 → A => g₂ ![u 0, u 1]) ∈ 𝒜.clone.ops 2 := by
        convert hg₂ using 1; funext u; congr 1; funext i; fin_cases i <;> rfl
      have hyx : (fun u : Fin 2 → A => g₂ ![u 1, u 0]) ∈ 𝒜.clone.ops 2 := by
        convert 𝒜.clone.minor (by decide : 0 < 2) (by decide : 0 < 2) hg₂ ![1, 0] using 1
        funext u; congr 1; funext i; fin_cases i <;> rfl
      convert 𝒜.clone.comp (by decide : 0 < 2) (by decide : 0 < 2) hg₁
        (g := ![fun u => g₂ ![u 0, u 1], fun u => g₂ ![u 1, u 0]])
        (fun i => by fin_cases i; exacts [hxy, hyx]) using 1
      funext u; dsimp only [g]; congr 1; funext i; fin_cases i <;> rfl
    refine ⟨hg_clo, fun {U X} hU hXU hX2 hcase x y hxU hyU hxy => ?_⟩
    have hXsub : 𝒜.IsSubuniverse X := fun s xs hxs => by
      have hm := hX2.1 s (fun i => ⟨xs i, hXU (hxs i)⟩) hxs
      exact hm
    rcases hcase with hg₁_abs | hg₂_abs
    · -- `g₁` absorbs `X` in `U`: case split on whether `g₂|_U` has 0, 1, or 2 essential coords!
      let 𝒰 := 𝒜.restrict U hU
      have h𝒰id : 𝒰.IsIdempotent := fun s z => Subtype.ext (hid s z.1)
      have h𝒰MT : 𝒰.IsMinimalTaylor := prop_MinimalVariety_restrict hid hMT hU
      obtain ⟨g₂U, hg₂U_term, hg₂U_eq⟩ := termOp_restrict_spec hU (FinAlg.mem_clone_iff.mp hg₂)
      have hXsp : 𝒰.IsStronglyProjective {z : U | z.1 ∈ X} :=
        ((thm_bin_abs h𝒰id h𝒰MT _).2.2.mp ((thm_bin_abs h𝒰id h𝒰MT _).2.1.mp
          ((thm_bin_abs h𝒰id h𝒰MT _).1.mp hX2)))
      have hg₂U_in : ∀ u v : A, u ∈ U → v ∈ U → g₂ ![u, v] ∈ U := fun u v hu hv =>
        hU.termOp (FinAlg.mem_clone_iff.mp hg₂) (x :=
          ![u, v]) (fun i => by fin_cases i; exacts [hu, hv])
      by_cases he0 : IsEssentialCoord g₂U 0
      · by_cases he1 : IsEssentialCoord g₂U 1
        · -- Both coords essential ⇒ `g₂ ![x, y] ∈ X` AND `g₂ ![y, x] ∈ X`!
          have h1 : g₂ ![x, y] ∈ X := by
            rcases hxy with hx | hy
            · have hm := hXsp 2 g₂U (FinAlg.mem_clone_iff.mpr hg₂U_term) 0 he0
                ![⟨x, hxU⟩, ⟨y, hyU⟩] hx
              change (g₂U ![⟨x, hxU⟩, ⟨y, hyU⟩]).1 ∈ X at hm
              rw [hg₂U_eq] at hm; convert hm using 1; congr 1; funext i; fin_cases i <;> rfl
            · have hm := hXsp 2 g₂U (FinAlg.mem_clone_iff.mpr hg₂U_term) 1 he1
                ![⟨x, hxU⟩, ⟨y, hyU⟩] hy
              change (g₂U ![⟨x, hxU⟩, ⟨y, hyU⟩]).1 ∈ X at hm
              rw [hg₂U_eq] at hm; convert hm using 1; congr 1; funext i; fin_cases i <;> rfl
          exact hg₁_abs _ _ (hg₂U_in x y hxU hyU) (hg₂U_in y x hyU hxU) (Or.inl h1)
        · -- Only coord 0 essential ⇒ `g₂U ![u, v] = u` on `U`!
          have hproj0 : ∀ u v : U, g₂U ![u, v] = u := fun u v => by
            have h1 : g₂U ![u, v] = g₂U ![u, u] := op_eq_of_eq_on_essential g₂U fun j hj => by
              fin_cases j
              · rfl
              · exact (he1 hj).elim
            have h2 : g₂U ![u, u] = u := by
              convert hg₂U_term.idempotent h𝒰id u using 1; congr 1; funext i; fin_cases i <;> rfl
            exact h1.trans h2
          have h1 : g₂ ![x, y] = x := by
            have := congrArg Subtype.val (hproj0 ⟨x, hxU⟩ ⟨y, hyU⟩)
            rw [hg₂U_eq] at this; convert this using 1; congr 1; funext i; fin_cases i <;> rfl
          have h2 : g₂ ![y, x] = y := by
            have := congrArg Subtype.val (hproj0 ⟨y, hyU⟩ ⟨x, hxU⟩)
            rw [hg₂U_eq] at this; convert this using 1; congr 1; funext i; fin_cases i <;> rfl
          change g₁ ![g₂ ![x, y], g₂ ![y, x]] ∈ X
          rw [h1, h2]; exact hg₁_abs x y hxU hyU hxy
      · -- Coord 0 not essential ⇒ `g₂U ![u, v] = v` on `U`!
        have hproj1 : ∀ u v : U, g₂U ![u, v] = v := fun u v => by
          have h1 : g₂U ![u, v] = g₂U ![v, v] := op_eq_of_eq_on_essential g₂U fun j hj => by
            fin_cases j
            · exact (he0 hj).elim
            · rfl
          have h2 : g₂U ![v, v] = v := by
            convert hg₂U_term.idempotent h𝒰id v using 1; congr 1; funext i; fin_cases i <;> rfl
          exact h1.trans h2
        have h1 : g₂ ![x, y] = y := by
          have := congrArg Subtype.val (hproj1 ⟨x, hxU⟩ ⟨y, hyU⟩)
          rw [hg₂U_eq] at this; convert this using 1; congr 1; funext i; fin_cases i <;> rfl
        have h2 : g₂ ![y, x] = x := by
          have := congrArg Subtype.val (hproj1 ⟨y, hyU⟩ ⟨x, hxU⟩)
          rw [hg₂U_eq] at this; convert this using 1; congr 1; funext i; fin_cases i <;> rfl
        change g₁ ![g₂ ![x, y], g₂ ![y, x]] ∈ X
        rw [h1, h2]; exact hg₁_abs y x hyU hxU hxy.symm
    · -- `g₂` absorbs `X` in `U`: both `g₂ ![x, y]` and `g₂ ![y, x]` lie in `X`, which is a subuniv!
      have h1 : g₂ ![x, y] ∈ X := hg₂_abs x y hxU hyU hxy
      have h2 : g₂ ![y, x] ∈ X := hg₂_abs y x hyU hxU hxy.symm
      exact hXsub.termOp (FinAlg.mem_clone_iff.mp hg₁) (x := ![g₂ ![x, y], g₂ ![y, x]])
        (fun i => by fin_cases i; exacts [h1, h2])
  -- Extract lifted binary witnesses for each of the four 2-absorptions!
  have hlift2 : ∀ {U X : Set A} (hU : 𝒜.IsSubuniverse U),
      (𝒜.restrict U hU).Absorbs 2 {z : U | z.1 ∈ X} →
      ∃ w : (Fin 2 → A) → A, w ∈ 𝒜.clone.ops 2 ∧
        ∀ x y : A, x ∈ U → y ∈ U → (x ∈ X ∨ y ∈ X) → w ![x, y] ∈ X := by
    intro U X hU ⟨_, wU, hwU_clo, hwU_abs⟩
    obtain ⟨w, hw_term, hw_eq⟩ := FinAlg.termOp_of_restrict hU (FinAlg.mem_clone_iff.mp hwU_clo)
    refine ⟨w, FinAlg.mem_clone_iff.mpr hw_term, fun x y hxU hyU hxy => ?_⟩
    have hm : wU ![⟨x, hxU⟩, ⟨y, hyU⟩] ∈ {z : U | z.1 ∈ X} :=
      hwU_abs ![⟨x, hxU⟩, ⟨y, hyU⟩] fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hxy
        · exact hxy.symm
        · exact (hij rfl).elim
    change (wU ![⟨x, hxU⟩, ⟨y, hyU⟩]).1 ∈ X at hm
    rw [hw_eq] at hm
    convert hm using 1; congr 1; funext i; fin_cases i <;> rfl
  obtain ⟨w₁, hw₁_clo, hw₁_abs⟩ := hlift2 hUa hC2Ua
  obtain ⟨w₂, hw₂_clo, hw₂_abs⟩ := hlift2 hUb hC2Ub
  obtain ⟨w₃, hw₃_clo, hw₃_abs⟩ := hlift2 hVa hD2Va
  obtain ⟨w₄, hw₄_clo, hw₄_abs⟩ := hlift2 hVb hD2Vb
  let w₁₂ : (Fin 2 → A) → A := fun u => w₁ ![w₂ ![u 0, u 1], w₂ ![u 1, u 0]]
  have hw₁₂ := hcomb2 hw₁_clo hw₂_clo
  let w₃₄ : (Fin 2 → A) → A := fun u => w₃ ![w₄ ![u 0, u 1], w₄ ![u 1, u 0]]
  have hw₃₄ := hcomb2 hw₃_clo hw₄_clo
  let h0 : (Fin 2 → A) → A := fun u => w₁₂ ![w₃₄ ![u 0, u 1], w₃₄ ![u 1, u 0]]
  have hh0 := hcomb2 hw₁₂.1 hw₃₄.1
  have hh0_Ua : ∀ x y : A, x ∈ Ua → y ∈ Ua → (x ∈ C ∨ y ∈ C) → h0 ![x, y] ∈ C :=
    hh0.2 hUa hCUa hC2Ua (Or.inl (hw₁₂.2 hUa hCUa hC2Ua (Or.inl hw₁_abs)))
  have hh0_Ub : ∀ x y : A, x ∈ Ub → y ∈ Ub → (x ∈ C ∨ y ∈ C) → h0 ![x, y] ∈ C :=
    hh0.2 hUb hCUb hC2Ub (Or.inl (hw₁₂.2 hUb hCUb hC2Ub (Or.inr hw₂_abs)))
  have hh0_Va : ∀ x y : A, x ∈ Va → y ∈ Va → (x ∈ D ∨ y ∈ D) → h0 ![x, y] ∈ D :=
    hh0.2 hVa hDVa hD2Va (Or.inr (hw₃₄.2 hVa hDVa hD2Va (Or.inl hw₃_abs)))
  have hh0_Vb : ∀ x y : A, x ∈ Vb → y ∈ Vb → (x ∈ D ∨ y ∈ D) → h0 ![x, y] ∈ D :=
    hh0.2 hVb hDVb hD2Vb (Or.inr (hw₃₄.2 hVb hDVb hD2Vb (Or.inr hw₄_abs)))
  -- Orient `h0` (swapping coords if needed) so `h_all(C, A) ⊆ C` and `h_all(D, A) ⊆ D`!
  have hex_hall : ∃ h_all : (Fin 2 → A) → A, h_all ∈ 𝒜.clone.ops 2 ∧
      (∀ x y : A, x ∈ C → h_all ![x, y] ∈ C) ∧
      (∀ x y : A, x ∈ D → h_all ![x, y] ∈ D) ∧
      (∀ x y : A, x ∈ Ua → y ∈ Ua → (x ∈ C ∨ y ∈ C) → h_all ![x, y] ∈ C) ∧
      (∀ x y : A, x ∈ Ub → y ∈ Ub → (x ∈ C ∨ y ∈ C) → h_all ![x, y] ∈ C) ∧
      (∀ x y : A, x ∈ Va → y ∈ Va → (x ∈ D ∨ y ∈ D) → h_all ![x, y] ∈ D) ∧
      (∀ x y : A, x ∈ Vb → y ∈ Vb → (x ∈ D ∨ y ∈ D) → h_all ![x, y] ∈ D) := by
    rcases majClone_binary_eq_proj (hΦmaj 2 h0 hh0.1) with hi₀ | hi₀
    · exact ⟨h0, hh0.1,
        fun x y hx => by
          by_cases hy : y ∈ C
          · exact hC3.1.termOp (FinAlg.mem_clone_iff.mp hh0.1)
              (fun i => by fin_cases i; exacts [hx, hy])
          · exact hΦsim 2 h0 hh0.1 C hC3 ![x, y] ![true, false]
              (fun i => by fin_cases i <;> simp [hx, hy]) (by rw [hi₀]; rfl),
        fun x y hx => by
          by_cases hy : y ∈ D
          · exact hD3.1.termOp (FinAlg.mem_clone_iff.mp hh0.1)
              (fun i => by fin_cases i; exacts [hx, hy])
          · exact hΦsim 2 h0 hh0.1 D hD3 ![x, y] ![true, false]
              (fun i => by fin_cases i <;> simp [hx, hy]) (by rw [hi₀]; rfl),
        hh0_Ua, hh0_Ub, hh0_Va, hh0_Vb⟩
    · let h1 : (Fin 2 → A) → A := fun u => h0 ![u 1, u 0]
      have hh1_clo : h1 ∈ 𝒜.clone.ops 2 := by
        convert 𝒜.clone.minor (by decide : 0 < 2) (by decide : 0 < 2) hh0.1 ![1, 0] using 1
        funext u; dsimp only [h1]; congr 1; funext i; fin_cases i <;> rfl
      exact ⟨h1, hh1_clo,
        fun x y hx => by
          by_cases hy : y ∈ C
          · exact hC3.1.termOp (FinAlg.mem_clone_iff.mp hh0.1)
              (fun i => by fin_cases i; exacts [hy, hx])
          · exact hΦsim 2 h0 hh0.1 C hC3 ![y, x] ![false, true]
              (fun i => by fin_cases i <;> simp [hx, hy]) (by rw [hi₀]; rfl),
        fun x y hx => by
          by_cases hy : y ∈ D
          · exact hD3.1.termOp (FinAlg.mem_clone_iff.mp hh0.1)
              (fun i => by fin_cases i; exacts [hy, hx])
          · exact hΦsim 2 h0 hh0.1 D hD3 ![y, x] ![false, true]
              (fun i => by fin_cases i <;> simp [hx, hy]) (by rw [hi₀]; rfl),
        fun x y hx hy hxy => hh0_Ua y x hy hx hxy.symm,
        fun x y hx hy hxy => hh0_Ub y x hy hx hxy.symm,
        fun x y hx hy hxy => hh0_Va y x hy hx hxy.symm,
        fun x y hx hy hxy => hh0_Vb y x hy hx hxy.symm⟩
  obtain ⟨h_all, hhall_clo, hhall_C, hhall_D, hhall_Ua, hhall_Ub, hhall_Va, hhall_Vb⟩ := hex_hall
  -- Orient `f` (swapping coords if needed) so `f₀(C, A) ⊆ C`, `f₀(D, A) ⊆ D`, `f₀(a, b) ∈ C ∪ D`,
  -- `f₀(b, a) ∈ C ∪ D`, then set `g(x, y) := h_all(f₀(x, y), y)`!
  have hex_g : ∃ g : (Fin 2 → A) → A, g ∈ 𝒜.clone.ops 2 ∧
      (∀ x y : A, x ∈ C → g ![x, y] ∈ C) ∧
      (∀ x y : A, x ∈ D → g ![x, y] ∈ D) ∧
      (∀ y : A, y ∈ C → g ![a, y] ∈ C ∧ g ![b, y] ∈ C) ∧
      (∀ y : A, y ∈ D → g ![a, y] ∈ D ∧ g ![b, y] ∈ D) ∧
      g ![a, b] ∈ C ∪ D ∧ g ![b, a] ∈ C ∪ D := by
    have hex_f0 : ∃ f0 : (Fin 2 → A) → A, f0 ∈ 𝒜.clone.ops 2 ∧
        (∀ x y : A, x ∈ C → f0 ![x, y] ∈ C) ∧
        (∀ x y : A, x ∈ D → f0 ![x, y] ∈ D) ∧
        f0 ![a, b] ∈ C ∪ D ∧ f0 ![b, a] ∈ C ∪ D := by
      rcases majClone_binary_eq_proj (hΦmaj 2 f hf_clo) with hi₀ | hi₀
      · exact ⟨f, hf_clo,
          fun x y hx => by
            by_cases hy : y ∈ C
            · exact hC3.1.termOp (FinAlg.mem_clone_iff.mp hf_clo)
                (fun i => by fin_cases i; exacts [hx, hy])
            · exact hsimC ![x, y] ![true, false]
                (fun i => by fin_cases i <;> simp [hx, hy]) (by rw [hi₀]; rfl),
          fun x y hx => by
            by_cases hy : y ∈ D
            · exact hD3.1.termOp (FinAlg.mem_clone_iff.mp hf_clo)
                (fun i => by fin_cases i; exacts [hx, hy])
            · exact hsimD ![x, y] ![true, false]
                (fun i => by fin_cases i <;> simp [hx, hy]) (by rw [hi₀]; rfl),
          Or.inl (hfab.symm ▸ hcC), Or.inr (hfba.symm ▸ hdD)⟩
      · let f1 : (Fin 2 → A) → A := fun u => f ![u 1, u 0]
        have hf1_clo : f1 ∈ 𝒜.clone.ops 2 := by
          convert 𝒜.clone.minor (by decide : 0 < 2) (by decide : 0 < 2) hf_clo ![1, 0] using 1
          funext u; dsimp only [f1]; congr 1; funext i; fin_cases i <;> rfl
        exact ⟨f1, hf1_clo,
          fun x y hx => by
            by_cases hy : y ∈ C
            · exact hC3.1.termOp (FinAlg.mem_clone_iff.mp hf_clo)
                (fun i => by fin_cases i; exacts [hy, hx])
            · exact hsimC ![y, x] ![false, true]
                (fun i => by fin_cases i <;> simp [hx, hy]) (by rw [hi₀]; rfl),
          fun x y hx => by
            by_cases hy : y ∈ D
            · exact hD3.1.termOp (FinAlg.mem_clone_iff.mp hf_clo)
                (fun i => by fin_cases i; exacts [hy, hx])
            · exact hsimD ![y, x] ![false, true]
                (fun i => by fin_cases i <;> simp [hx, hy]) (by rw [hi₀]; rfl),
          Or.inr (by change f ![b, a] ∈ D; rw [hfba]; exact hdD),
          Or.inl (by change f ![a, b] ∈ C; rw [hfab]; exact hcC)⟩
    obtain ⟨f0, hf0_clo, hf0_C, hf0_D, hf0_ab, hf0_ba⟩ := hex_f0
    let g : (Fin 2 → A) → A := fun u => h_all ![f0 ![u 0, u 1], u 1]
    have hg_clo : g ∈ 𝒜.clone.ops 2 := by
      have hf0' : (fun u : Fin 2 → A => f0 ![u 0, u 1]) ∈ 𝒜.clone.ops 2 := by
        convert hf0_clo using 1; funext u; congr 1; funext i; fin_cases i <;> rfl
      convert 𝒜.clone.comp (by decide : 0 < 2) (by decide : 0 < 2) hhall_clo
        (g := ![fun u => f0 ![u 0, u 1], fun u => u 1])
        (fun i => by fin_cases i; exacts [hf0', 𝒜.clone.proj 1]) using 1
      funext u; dsimp only [g]; congr 1; funext i; fin_cases i <;> rfl
    refine ⟨g, hg_clo,
      fun x y hx => hhall_C _ _ (hf0_C x y hx),
      fun x y hx => hhall_D _ _ (hf0_D x y hx),
      fun y hy => ⟨hhall_Ua _ _ (hUa.termOp (FinAlg.mem_clone_iff.mp hf0_clo) (x := ![a, y])
          (fun i => by fin_cases i; exacts [haUa, hCUa hy])) (hCUa hy) (Or.inr hy),
        hhall_Ub _ _ (hUb.termOp (FinAlg.mem_clone_iff.mp hf0_clo) (x := ![b, y])
          (fun i => by fin_cases i; exacts [hbUb, hCUb hy])) (hCUb hy) (Or.inr hy)⟩,
      fun y hy => ⟨hhall_Va _ _ (hVa.termOp (FinAlg.mem_clone_iff.mp hf0_clo) (x := ![a, y])
          (fun i => by fin_cases i; exacts [haVa, hDVa hy])) (hDVa hy) (Or.inr hy),
        hhall_Vb _ _ (hVb.termOp (FinAlg.mem_clone_iff.mp hf0_clo) (x := ![b, y])
          (fun i => by fin_cases i; exacts [hbVb, hDVb hy])) (hDVb hy) (Or.inr hy)⟩,
      ?_, ?_⟩
    · rcases hf0_ab with hC' | hD'
      · exact Or.inl (hhall_C _ _ hC')
      · exact Or.inr (hhall_D _ _ hD')
    · rcases hf0_ba with hC' | hD'
      · exact Or.inl (hhall_C _ _ hC')
      · exact Or.inr (hhall_D _ _ hD')
  obtain ⟨g, hg_clo, hgC, hgD, hgabC, hgabD, hgab, hgba⟩ := hex_g
  -- Now follow `AppC-Sec5.tex:914–917`: `E := C ∪ D ∪ {a, b}` is a subuniverse (hence `= Set.univ`)
  -- and `F := C ∪ D ∪ {b}` 2-absorbs `E` by `g` (and `a ∉ F`, wait: if `a = b`, then `𝒜` is
  -- trivial, contradicting `hCnt`!).
  have hab_ne : a ≠ b := fun heq => by
    have hsing : ({a, b} : Set A) = {a} := by rw [heq]; simp
    have h1 : 𝒜.sgPair a b = {a} := by
      refine Set.Subset.antisymm (𝒜.sg_min (fun s xs hxs => by
        have : xs = fun _ => a := funext hxs; rw [this, hid s a]; rfl) (by rw [hsing]))
        (by rw [𝒜.sgPair_eq_sg, hsing]; exact 𝒜.subset_sg _)
    rw [hgen] at h1
    obtain ⟨c₀, hc₀C⟩ := hCnt.1
    have hc₀a : c₀ = a := by simpa [h1] using Set.mem_univ c₀
    exact haC (hc₀a ▸ hc₀C)
  let E : Set A := (C ∪ D) ∪ {a, b}
  have hg_CD : ∀ x y : A, x ∈ E → y ∈ E → (x ≠ y ∨ x ∈ C ∪ D) → g ![x, y] ∈ C ∪ D := by
    intro x y hx hy hcond
    rcases hx with (hxC | hxD) | (rfl | rfl)
    · exact Or.inl (hgC x y hxC)
    · exact Or.inr (hgD x y hxD)
    · rcases hy with (hyC | hyD) | (rfl | rfl)
      · exact Or.inl (hgabC y hyC).1
      · exact Or.inr (hgabD y hyD).1
      · rcases hcond with hne | hCD
        · exact (hne rfl).elim
        · exact (hCD.elim haC haD).elim
      · exact hgab
    · rcases hy with (hyC | hyD) | (rfl | rfl)
      · exact Or.inl (hgabC y hyC).2
      · exact Or.inr (hgabD y hyD).2
      · exact hgba
      · rcases hcond with hne | hCD
        · exact (hne rfl).elim
        · exact (hCD.elim hbC hbD).elim
  -- Build `s(x₁, ..., x_p)` via left-nested `g` and cyclically compose with a `p`-ary cyclic `t`!
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (Nat.card A + 1)
  obtain ⟨t, ht_clo, ht_cyc⟩ := exists_cyclic_of_isTaylor hid hMT.1 hp (by omega)
  have hpm1 : p - 1 + 1 = p := by have := hp.pos; omega
  let foldG : ∀ m : ℕ, (Fin (m + 1) → A) → A := Nat.rec (fun u => u 0)
    (fun m rec u => g ![rec (fun i => u i.castSucc), u (Fin.last (m + 1))])
  have hfoldG_clo : ∀ m : ℕ, foldG m ∈ 𝒜.clone.ops (m + 1) := by
    intro m; induction m with
    | zero => exact 𝒜.clone.proj 0
    | succ m ih =>
      have hprev := 𝒜.clone.minor (Nat.succ_pos m) (Nat.succ_pos (m + 1)) ih Fin.castSucc
      convert 𝒜.clone.comp (by decide : 0 < 2) (Nat.succ_pos (m + 1)) hg_clo
        (g := ![fun u => foldG m (fun i => u i.castSucc), fun u => u (Fin.last (m + 1))])
        (fun i => by fin_cases i; exacts [hprev, 𝒜.clone.proj (Fin.last (m + 1))]) using 1
      funext u; dsimp only [foldG]; congr 1; funext i; fin_cases i <;> rfl
  have hfoldG_E : ∀ (m : ℕ) (u : Fin (m + 1) → A), (∀ i, u i ∈ E) →
      foldG m u ∈ E ∧ ((∃ i j, u i ≠ u j) ∨ (∃ i, u i ∈ C ∪ D) → foldG m u ∈ C ∪ D) := by
    intro m; induction m with
    | zero =>
      intro u hu
      refine ⟨hu 0, ?_⟩
      rintro (⟨i, j, hij⟩ | ⟨i, hi⟩)
      · have h0 : i = 0 := Fin.ext (by omega)
        have h1 : j = 0 := Fin.ext (by omega)
        exact (hij (congrArg u (h0.trans h1.symm))).elim
      · have h0 : i = 0 := Fin.ext (by omega)
        change u 0 ∈ C ∪ D
        rwa [← h0]
    | succ m ih =>
      intro u hu
      have hprev := ih (fun i => u i.castSucc) (fun i => hu i.castSucc)
      have hlast : u (Fin.last (m + 1)) ∈ E := hu (Fin.last (m + 1))
      have hstep_CD : ((∃ i j, u i ≠ u j) ∨ (∃ i, u i ∈ C ∪ D)) → foldG (m + 1) u ∈ C ∪ D := by
        intro hcond
        rcases Classical.em (foldG m (fun i => u i.castSucc) ∈ C ∪ D) with hprev_CD | hprev_CD
        · exact hg_CD _ _ hprev.1 hlast (Or.inr hprev_CD)
        · -- Then `u 0 = u 1 = ... = u m ∉ C ∪ D`!
          have hall_eq : ∀ i : Fin (m + 1), u i.castSucc = u 0 := fun i => by
            by_contra hne
            exact hprev_CD (hprev.2 (Or.inl ⟨i, 0, hne⟩))
          have h0not : u 0 ∉ C ∪ D := fun h => hprev_CD (hprev.2 (Or.inr ⟨0, h⟩))
          have hfold_eq : foldG m (fun i => u i.castSucc) = u 0 := by
            have hconst : (fun i : Fin (m + 1) => u i.castSucc) = fun _ => u 0 := funext hall_eq
            rw [hconst]
            exact (FinAlg.mem_clone_iff.mp (hfoldG_clo m)).idempotent hid (u 0)
          have hlast_ne : u 0 ≠ u (Fin.last (m + 1)) := by
            rcases hcond with ⟨i, j, hij⟩ | ⟨i, hi⟩
            · refine Fin.lastCases ?_ (fun i' => ?_) i hij
              · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' hj => ?_) j
                rw [hall_eq j'] at hj; exact hj.symm
              · refine Fin.lastCases (fun h => ?_) (fun j' hj => ?_) j
                · rw [hall_eq i'] at h; exact h
                · rw [hall_eq i', hall_eq j'] at hj; exact (hj rfl).elim
            · refine Fin.lastCases (fun hlastCD => fun heq => h0not (heq ▸ hlastCD))
                (fun i' hi' => (h0not (hall_eq i' ▸ hi')).elim) i hi
          change g ![foldG m (fun i => u i.castSucc), u (Fin.last (m + 1))] ∈ C ∪ D
          rw [hfold_eq]
          exact hg_CD _ _ (hu 0) hlast (Or.inl hlast_ne)
      refine ⟨?_, hstep_CD⟩
      by_cases hconst : ∀ i, u i = u 0
      · have heq : u = fun _ => u 0 := funext hconst
        rw [heq, (FinAlg.mem_clone_iff.mp (hfoldG_clo (m + 1))).idempotent hid (u 0)]
        exact hu 0
      · push Not at hconst
        obtain ⟨i, hi⟩ := hconst
        exact Or.inl (hstep_CD (Or.inl ⟨i, 0, hi⟩))
  let s : (Fin p → A) → A := fun u => foldG (p - 1) (fun i => u (Fin.cast hpm1 i))
  have hs_clo : s ∈ 𝒜.clone.ops p :=
    𝒜.clone.minor (Nat.succ_pos _) hp.pos (hfoldG_clo (p - 1)) (Fin.cast hpm1)
  let h : (Fin p → A) → A := cyclicComp t s
  have hh_clo : h ∈ 𝒜.clone.ops p := cyclicComp_mem_clone ht_clo hs_clo
  have hh_cyc : IsCyclic h := cyclicComp_isCyclic ht_cyc
  have hCDsub : 𝒜.IsSubuniverse (C ∪ D) := (prop_3_abs_intersect hid hMT hC3 hD3).1
  have hEh : (FinAlg.ofOp hp.pos h).IsSubuniverse E := by
    intro s u hu
    cases s
    by_cases hconst : ∀ i : Fin p, u i = u ⟨0, hp.pos⟩
    · have heq : (fun i : Fin p => u i) = fun _ => u ⟨0, hp.pos⟩ := funext hconst
      change h (fun i : Fin p => u i) ∈ E
      rw [heq, (FinAlg.mem_clone_iff.mp hh_clo).idempotent hid (u ⟨0, hp.pos⟩)]
      exact hu ⟨0, hp.pos⟩
    · push Not at hconst
      obtain ⟨i₀, hi₀⟩ := hconst
      refine Or.inl (hCDsub.termOp (FinAlg.mem_clone_iff.mp ht_clo) fun r => ?_)
      apply (hfoldG_E (p - 1) _ (fun j => hu _)).2
      left
      let j₀ : Fin (p - 1 + 1) := Fin.cast hpm1.symm ⟨(p + i₀.1 - r.1) % p, Nat.mod_lt _ hp.pos⟩
      let j₁ : Fin (p - 1 + 1) := Fin.cast hpm1.symm ⟨(p - r.1) % p, Nat.mod_lt _ hp.pos⟩
      refine ⟨j₀, j₁, ?_⟩
      have h1 : (⟨(r.1 + (Fin.cast hpm1 j₀).1) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = i₀ := by
        apply Fin.ext; dsimp [j₀, Fin.cast]
        rw [Nat.add_mod_mod]; have := i₀.2; have := r.2
        have : r.1 + (p + i₀.1 - r.1) = p + i₀.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i₀.2]
      have h2 : (⟨(r.1 + (Fin.cast hpm1 j₁).1) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) =
        ⟨0, hp.pos⟩ := by
        apply Fin.ext; dsimp [j₁, Fin.cast]
        rw [Nat.add_mod_mod]; have := r.2
        have : r.1 + (p - r.1) = p := by omega
        rw [this, Nat.mod_self]
      rw [h1, h2]; exact hi₀
  let ℰh := (FinAlg.ofOp hp.pos h).restrict E hEh
  have hℰhid : ℰh.IsIdempotent := fun _ x =>
    Subtype.ext ((FinAlg.mem_clone_iff.mp hh_clo).idempotent hid x.1)
  have hℰhT : ℰh.IsTaylor := (thm_cyclic hℰhid).1.mpr
    ⟨p, hp.one_lt, ℰh.interp PUnit.unit, ℰh.interp_mem_clone PUnit.unit,
      fun x => Subtype.ext (hh_cyc (fun i => (x i).1))⟩
  have hEsub : 𝒜.IsSubuniverse E := ff_TMsubs hid hMT hp.pos hh_clo hEh hℰhT
  have hEuniv : E = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (fun x _ => 𝒜.sg_min hEsub (by
      rintro z (hz | hz)
      · rw [hz]; exact Or.inr (Or.inl rfl)
      · rw [hz]; exact Or.inr (Or.inr rfl))
      (show x ∈ 𝒜.sgPair a b from hgen ▸ Set.mem_univ x))
  -- Now `F := (C ∪ D) ∪ {b}` is a 2-absorbing set of `𝒜` (by `g`), hence a subuniverse, proper
  -- (avoids `a`), and 3-absorbing containing `b`!
  let F : Set A := (C ∪ D) ∪ {b}
  have hg_absF : 𝒜.AbsorbsBy F g := by
    refine ⟨hg_clo, fun u hu => ?_⟩
    have hu0E : u 0 ∈ E := hEuniv ▸ Set.mem_univ (u 0)
    have hu1E : u 1 ∈ E := hEuniv ▸ Set.mem_univ (u 1)
    have hueq : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
    rw [hueq]
    by_cases heq : u 0 = u 1
    · rw [heq]
      have hid_g : g ![u 1, u 1] = u 1 := by
        convert (FinAlg.mem_clone_iff.mp hg_clo).idempotent hid (u 1) using 1
        congr 1; funext i; fin_cases i <;> rfl
      rw [hid_g]
      rcases hu 0 1 (by decide) with h0 | h1
      · rwa [← heq]
      · exact h1
    · exact Or.inl (hg_CD (u 0) (u 1) hu0E hu1E (Or.inl heq))
  have hFsub : 𝒜.IsSubuniverse F := thm_AbsIsSubuniv hid hMT ⟨2, g, hg_absF⟩
  have hFprop : IsProper F := fun hall => by
    have haF : a ∈ F := hall ▸ Set.mem_univ a
    rcases haF with (ha' | ha') | hab'
    · exact haC ha'
    · exact haD ha'
    · exact hab_ne hab'
  exact ⟨F, hFprop, absorbs_mono_arity (by decide) (by decide) ⟨hFsub, g, hg_absF⟩,
    Or.inr (Or.inr rfl)⟩

end

end Papers.arxiv_2104_11808


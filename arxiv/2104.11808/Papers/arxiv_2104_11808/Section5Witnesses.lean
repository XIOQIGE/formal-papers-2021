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
public import Papers.arxiv_2104_11808.Section5EdgeQuotients
public import Papers.arxiv_2104_11808.Section6Omitting

import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.CyclicTerms
import Papers.arxiv_2104_11808.Section5MajClone
import Papers.arxiv_2104_11808.Section5Examples15
import Papers.arxiv_2104_11808.Section6Malcev
import Papers.arxiv_2104_11808.Section6SFree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Joint Non-Vacuity Witnesses

This module provides:
- `counterexample_fewSubpowers_exp_linear`: Formalization Note 1 (`Sec6-OmittingColors.tex:54`) —
  `(Bool; maj)` is minimal Taylor, `s`-free, and has few subpowers (`2^{O(n^c)}`), yet has at least
  `2^(n.choose 2)` subpowers of `𝒜^n` for every `n`, refuting a literal `2^{O(n)}` exponent;
- `counterexample_abelian_not_affine_nonTaylor`: Formalization Note 2 (`Sec6-OmittingColors.tex:46`)
  — the 2-element projection algebra `(Bool; id)` is finite, idempotent, abelian, and not `a`-free,
  yet has no subalgebra with a nontrivial affine module quotient;
- `nonvacuity_majBool` and `nonvacuity_orBool`: concrete non-degenerate joint non-vacuity witnesses
  for the main omitting-types and absorption theorems on nontrivial minimal Taylor algebras.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

namespace Papers.arxiv_2104_11808

public section

/-! ### Formalization Notes Counterexamples -/

/-- Formalization Note 1 (`Sec6-OmittingColors.tex:54`): the two-element majority algebra
`(Bool; maj)` is minimal Taylor, `s`-free, and has few subpowers (`2^{O(n^c)}`), yet for every `n`
the number of subpowers of `(Bool; maj)^n` is at least `2^(n.choose 2)`. In particular, no linear
exponent bound `2^(c * n + c)` holds for all `n`. -/
theorem counterexample_fewSubpowers_exp_linear :
    let 𝒜maj : FinAlg (AlgSignature.single 3 (by decide)) Bool :=
      FinAlg.ofOp (by decide : 0 < 3) FinAlg.majBoolOp
    𝒜maj.IsIdempotent ∧
    𝒜maj.IsMinimalTaylor ∧
    𝒜maj.IsSFree ∧
    𝒜maj.HasFewSubpowers ∧
    (∀ n : ℕ, 2 ^ (n.choose 2) ≤
      Nat.card {R : Set (Fin n → Bool) // 𝒜maj.IsSubpower R}) ∧
    ¬ ∃ c : ℕ, ∀ n : ℕ,
      Nat.card {R : Set (Fin n → Bool) // 𝒜maj.IsSubpower R} ≤ 2 ^ (c * n + c) := by
  let 𝒜maj : FinAlg (AlgSignature.single 3 (by decide)) Bool :=
    FinAlg.ofOp (by decide : 0 < 3) FinAlg.majBoolOp
  have hid : 𝒜maj.IsIdempotent := fun s b => by cases s; cases b <;> decide
  have hT : 𝒜maj.IsTaylor := (thm_cyclic hid).1.mpr
    ⟨3, by decide, FinAlg.majBoolOp, 𝒜maj.interp_mem_clone PUnit.unit, majBoolOp_isCyclic⟩
  have hMT : 𝒜maj.IsMinimalTaylor := by
    refine ⟨hT, fun C hClt hCT => ?_⟩
    have hCid : C.toFinAlg.IsIdempotent := fun s a =>
      (FinAlg.mem_clone_iff.mp (hClt.1 _ s.2.2)).idempotent hid a
    obtain ⟨t, htC, ht_cyc⟩ := exists_cyclic_of_isTaylor hCid hCT (by decide : Nat.Prime 5)
      (by simp)
    rw [FinAlg.toFinAlg_clone C] at htC
    have ht_maj : t ∈ majClone.ops 5 := hClt.1 5 htC
    have hmaj_eq : (fun u : Fin 3 → Bool => t (u ∘ ![0, 0, 1, 1, 2])) = FinAlg.majBoolOp :=
      funext (majClone_cyclic5_minor_maj ht_maj ht_cyc)
    have hmajC : FinAlg.majBoolOp ∈ C.ops 3 := by
      rw [← hmaj_eq]; exact C.minor (by decide) (by decide) htC ![0, 0, 1, 1, 2]
    exact hClt.2 (FinAlg.clone_le_iff.mpr fun _ => hmajC)
  have hSFree : 𝒜maj.IsSFree := by
    rintro a b ⟨θ, hθprop, f, hf_clo, h1, h2, h3, h4⟩
    have hne : a ≠ b := fun h => by
      rcases h with rfl; apply hθprop; ext u v
      have hsg : 𝒜maj.sgPair a a = {a} := Set.Subset.antisymm
        (𝒜maj.sg_min (fun s xs hxs => by
          cases s
          have : xs = fun _ => a := funext hxs
          rw [this]; exact hid PUnit.unit a) (by rintro _ (rfl | rfl) <;> rfl))
        (by rintro x hx; rw [Set.mem_singleton_iff.mp hx]; exact 𝒜maj.left_mem_sgPair a a)
      have hu : u.1 = a := (Set.ext_iff.mp hsg u.1).mp u.2
      have hv : v.1 = a := (Set.ext_iff.mp hsg v.1).mp v.2
      exact ⟨fun _ => trivial, fun _ => (Subtype.ext (hu.trans hv.symm)) ▸ θ.iseqv.refl _⟩
    have hrel_ab : ¬ θ.rel ⟨a, 𝒜maj.left_mem_sgPair a b⟩ ⟨b, 𝒜maj.right_mem_sgPair a b⟩ :=
      fun hr => by
      apply hθprop; ext u v; refine ⟨fun _ => trivial, fun _ => ?_⟩
      have h2el : ∀ z : 𝒜maj.sgPair a b,
          z = ⟨a, 𝒜maj.left_mem_sgPair a b⟩ ∨ z = ⟨b, 𝒜maj.right_mem_sgPair a b⟩ := fun z =>
        ((show ∀ x y w : Bool, x ≠ y → w = x ∨ w = y by decide) a b z.1 hne).imp
          Subtype.ext Subtype.ext
      rcases h2el u with rfl | rfl <;> rcases h2el v with rfl | rfl
      · exact θ.iseqv.refl _
      · exact hr
      · exact θ.iseqv.symm hr
      · exact θ.iseqv.refl _
    rcases majClone_binary_eq_proj hf_clo with rfl | rfl
    · exact hrel_ab h2
    · exact hrel_ab h3
  have hfew : 𝒜maj.HasFewSubpowers :=
    (thm_s_free hid hMT).2.2.mp ((thm_s_free hid hMT).2.1.mp ((thm_s_free hid hMT).1.mp hSFree))
  have hlb : ∀ n : ℕ, 2 ^ (n.choose 2) ≤
      Nat.card {R : Set (Fin n → Bool) // 𝒜maj.IsSubpower R} := by
    intro n
    let Pairs := {p : Fin n × Fin n // p.1 < p.2}
    let mkRel : Set Pairs → {R : Set (Fin n → Bool) // 𝒜maj.IsSubpower R} := fun G =>
      ⟨{x : Fin n → Bool | ∀ p ∈ G, x p.1.1 = true ∨ x p.1.2 = true}, fun s xs hxs p hp => by
        cases s
        have h0 := hxs (0 : Fin 3) p hp
        have h1 := hxs (1 : Fin 3) p hp
        have h2 := hxs (2 : Fin 3) p hp
        change FinAlg.majBoolOp (fun r => xs r p.1.1) = true ∨
          FinAlg.majBoolOp (fun r => xs r p.1.2) = true
        have hc0 : (fun r : Fin 3 => xs r p.1.1) =
            ![xs (0 : Fin 3) p.1.1, xs (1 : Fin 3) p.1.1, xs (2 : Fin 3) p.1.1] := by
          ext r; fin_cases r <;> rfl
        have hc1 : (fun r : Fin 3 => xs r p.1.2) =
            ![xs (0 : Fin 3) p.1.2, xs (1 : Fin 3) p.1.2, xs (2 : Fin 3) p.1.2] := by
          ext r; fin_cases r <;> rfl
        rw [hc0, hc1]
        have hmaj_or : ∀ a0 b0 a1 b1 a2 b2 : Bool,
            (a0 = true ∨ b0 = true) → (a1 = true ∨ b1 = true) → (a2 = true ∨ b2 = true) →
            FinAlg.majBoolOp ![a0, a1, a2] = true ∨ FinAlg.majBoolOp ![b0, b1, b2] = true := by
          decide
        exact hmaj_or _ _ _ _ _ _ h0 h1 h2⟩
    have hinj : Function.Injective mkRel := fun G₁ G₂ heq => by
      have hset : (mkRel G₁).1 = (mkRel G₂).1 := congrArg Subtype.val heq
      ext p
      let vp : Fin n → Bool := fun k => decide (k ≠ p.1.1 ∧ k ≠ p.1.2)
      have hmem : ∀ G : Set Pairs, vp ∈ (mkRel G).1 ↔ p ∉ G := fun G => by
        constructor
        · intro h hpG
          have h1 := h p hpG
          simp [vp] at h1
        · intro hnp q hqG
          by_contra hboth
          push Not at hboth
          have h1 : q.1.1 = p.1.1 ∨ q.1.1 = p.1.2 := by
            by_contra h; push Not at h
            exact hboth.1 (by simp [vp, h.1, h.2])
          have h2 : q.1.2 = p.1.1 ∨ q.1.2 = p.1.2 := by
            by_contra h; push Not at h
            exact hboth.2 (by simp [vp, h.1, h.2])
          have hqp : q = p := Subtype.ext (Prod.ext (by
            have hltq := q.2; have hltp := p.2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · rw [h1, h2] at hltq; exact (lt_irrefl _ hltq).elim
            · exact h1
            · rw [h1, h2] at hltq; exact (lt_asymm hltq hltp).elim
            · rw [h1, h2] at hltq; exact (lt_irrefl _ hltq).elim) (by
            have hltq := q.2; have hltp := p.2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · rw [h1, h2] at hltq; exact (lt_irrefl _ hltq).elim
            · exact h2
            · rw [h1, h2] at hltq; exact (lt_asymm hltq hltp).elim
            · rw [h1, h2] at hltq; exact (lt_irrefl _ hltq).elim))
          exact hnp (hqp ▸ hqG)
      have hiff : p ∉ G₁ ↔ p ∉ G₂ := by
        rw [← hmem G₁, ← hmem G₂, hset]
      exact not_iff_not.mp hiff
    have hcard_pairs : Fintype.card Pairs = n.choose 2 := by
      let S2 : Finset (Finset (Fin n)) := Finset.powersetCard 2 (Finset.univ : Finset (Fin n))
      let eP : Pairs ≃ S2 :=
        { toFun := fun p => ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩⟩
          invFun := fun s =>
            have hcard : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
            have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
            let a := s.1.min' hne
            let b := s.1.max' hne
            have hlt : a < b := by
              by_contra hge
              have hle : b ≤ a := le_of_not_gt hge
              have hab : a = b := le_antisymm (Finset.min'_le _ _ (Finset.max'_mem _ _)) hle
              have hsub : s.1 ⊆ {a} := fun x hx => Finset.mem_singleton.mpr
                (le_antisymm ((Finset.le_max' _ _ hx).trans hab.symm.le) (Finset.min'_le _ _ hx))
              have := Finset.card_le_card hsub; simp [hcard] at this
            ⟨(a, b), hlt⟩
          left_inv := fun ⟨(a, b), hlt⟩ => Subtype.ext (Prod.ext (by
            have hmin : ({a, b} : Finset (Fin n)).min' (by simp) = a := by
              apply le_antisymm (Finset.min'_le _ a (by simp))
              refine Finset.le_min' _ _ _ fun x hx => ?_
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact le_rfl
              · rw [Finset.mem_singleton.mp hx]; exact hlt.le
            exact hmin) (by
            have hmax : ({a, b} : Finset (Fin n)).max' (by simp) = b := by
              apply le_antisymm _ (Finset.le_max' _ b (by simp))
              refine Finset.max'_le _ _ _ fun x hx => ?_
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hlt.le
              · rw [Finset.mem_singleton.mp hx]
            exact hmax))
          right_inv := fun ⟨s, hs⟩ => Subtype.ext (by
            have hcard : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
            have hne : s.Nonempty := Finset.card_pos.mp (by omega)
            let a := s.min' hne; let b := s.max' hne
            have hlt : a < b := by
              by_contra hge; have hab : a = b := le_antisymm
                (Finset.min'_le _ _ (Finset.max'_mem _ _)) (le_of_not_gt hge)
              have hsub : s ⊆ {a} := fun x hx => Finset.mem_singleton.mpr
                (le_antisymm ((Finset.le_max' _ _ hx).trans hab.symm.le) (Finset.min'_le _ _ hx))
              have := Finset.card_le_card hsub; simp [hcard] at this
            have hsub : ({a, b} : Finset (Fin n)) ⊆ s := fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact Finset.min'_mem s hne
              · rw [Finset.mem_singleton.mp hx]; exact Finset.max'_mem s hne
            exact Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_pair (ne_of_lt hlt), hcard])) }
      rw [Fintype.card_congr eP, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
    have h1 := Nat.card_le_card_of_injective mkRel hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_set, hcard_pairs] at h1
    exact h1
  have hnot_lin : ¬ ∃ c : ℕ, ∀ n : ℕ,
      Nat.card {R : Set (Fin n → Bool) // 𝒜maj.IsSubpower R} ≤ 2 ^ (c * n + c) := by
    rintro ⟨c, hc⟩
    let n := 2 * c + 5
    have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((hlb n).trans (hc n))
    have hch : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
    rw [hch] at hle
    have hmul : n * (n - 1) = (2 * c + 5) * (2 * c + 4) := rfl
    rw [hmul] at hle
    have hdiv : (2 * c + 5) * (2 * c + 4) / 2 = (2 * c + 5) * (c + 2) := by
      have : (2 * c + 5) * (2 * c + 4) = 2 * ((2 * c + 5) * (c + 2)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by decide)]
    rw [hdiv] at hle
    have : c * n + c = 2 * c * c + 6 * c := by dsimp [n]; ring
    have : (2 * c + 5) * (c + 2) = 2 * c * c + 9 * c + 10 := by ring
    omega
  exact ⟨hid, hMT, hSFree, hfew, hlb, hnot_lin⟩

/-- Formalization Note 2 (`Sec6-OmittingColors.tex:46`): without a standing Taylor hypothesis,
the two-element projection algebra `(Bool; id)` is finite, idempotent, abelian, and not `a`-free,
yet no subalgebra has a nontrivial affine module quotient. -/
theorem counterexample_abelian_not_affine_nonTaylor :
    let 𝒜proj : FinAlg (AlgSignature.single 1 (by decide)) Bool :=
      FinAlg.ofOp (by decide : 0 < 1) (fun x : Fin 1 → Bool => x 0)
    𝒜proj.IsIdempotent ∧
    𝒜proj.IsAbelian ∧
    ¬ 𝒜proj.IsAFree ∧
    (∀ (B : Set Bool) (hB : 𝒜proj.IsSubuniverse B) (θ : (𝒜proj.restrict B hB).Congruence),
      θ.IsProper → ¬ ((𝒜proj.restrict B hB).quotient θ).IsAffineModule) := by
  let 𝒜proj : FinAlg (AlgSignature.single 1 (by decide)) Bool :=
    FinAlg.ofOp (by decide : 0 < 1) (fun x : Fin 1 → Bool => x 0)
  have hid : 𝒜proj.IsIdempotent := fun s _ => by cases s; rfl
  have hab : 𝒜proj.IsAbelian := ⟨{
    rel := fun p q => (p.1 = p.2 ∧ q.1 = q.2) ∨ p = q
    iseqv := ⟨fun _ => Or.inr rfl,
      fun h => h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩) (fun h => Or.inr h.symm),
      fun h1 h2 => by rcases h1 with ⟨a, b⟩ | rfl <;> rcases h2 with ⟨c, d⟩ | rfl <;>
        first | exact Or.inl ⟨a, d⟩ | exact Or.inl ⟨a, b⟩ | exact Or.inl ⟨c, d⟩ | exact Or.inr rfl⟩
    compat := fun s ps qs hpq => by
      cases s; exact hpq (0 : Fin 1) },
    fun a b => Or.inl ⟨rfl, rfl⟩,
    fun a b c h => by
      rcases h with ⟨h1, _⟩ | h2
      · exact h1
      · exact (congrArg Prod.fst h2).trans (congrArg Prod.snd h2).symm⟩
  have hnotA : ¬ 𝒜proj.IsAFree := by
    intro hA
    let θ : (𝒜proj.sgPairAlg false true).Congruence := FinAlg.Congruence.bot _
    refine hA false true ⟨θ, fun htop => ?_, ?_⟩
    · have h : θ.rel ⟨false, 𝒜proj.left_mem_sgPair false true⟩
          ⟨true, 𝒜proj.right_mem_sgPair false true⟩ := by rw [htop]; trivial
      exact Bool.noConfusion (congrArg Subtype.val h)
    · refine ⟨{
        rel := fun p q => (p.1 = p.2 ∧ q.1 = q.2) ∨ p = q
        iseqv := ⟨fun _ => Or.inr rfl,
          fun h => h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩) (fun h => Or.inr h.symm),
          fun h1 h2 => by rcases h1 with ⟨a, b⟩ | rfl <;> rcases h2 with ⟨c, d⟩ | rfl <;>
            first | exact Or.inl ⟨a, d⟩ | exact Or.inl ⟨a, b⟩ | exact Or.inl ⟨c, d⟩ |
              exact Or.inr rfl⟩
        compat := fun s ps qs hpq => by
          have h1 : ∀ w : Fin ((AlgSignature.single 1 (by decide)).arity s) → Quotient θ.toSetoid,
              ((𝒜proj.sgPairAlg false true).quotient θ).interp s w = w (0 : Fin 1) := fun w => by
            cases s
            obtain ⟨u, hu⟩ := Quotient.exists_rep (w (0 : Fin 1))
            have hw : w = fun _ => Quotient.mk θ.toSetoid u := by
              funext i; fin_cases i; exact hu.symm
            exact (congrArg _ hw).trans
              (FinAlg.quotient_interp_mk (𝒜 := 𝒜proj.sgPairAlg false true) (θ := θ) PUnit.unit
                (fun _ => u)) |>.trans hu
          have hp : ((((𝒜proj.sgPairAlg false true).quotient θ).prod
              ((𝒜proj.sgPairAlg false true).quotient θ)).interp s ps) = ps (0 : Fin 1) :=
            Prod.ext (h1 (fun i => (ps i).1)) (h1 (fun i => (ps i).2))
          have hq : ((((𝒜proj.sgPairAlg false true).quotient θ).prod
              ((𝒜proj.sgPairAlg false true).quotient θ)).interp s qs) = qs (0 : Fin 1) :=
            Prod.ext (h1 (fun i => (qs i).1)) (h1 (fun i => (qs i).2))
          rw [hp, hq]; exact hpq (0 : Fin 1) },
        fun a b => Or.inl ⟨rfl, rfl⟩,
        fun a b c h => by
          rcases h with ⟨h1, _⟩ | h2
          · exact h1
          · exact (congrArg Prod.fst h2).trans (congrArg Prod.snd h2).symm⟩
  have hnoAff : ∀ (B : Set Bool) (hB : 𝒜proj.IsSubuniverse B)
      (θ : (𝒜proj.restrict B hB).Congruence),
      θ.IsProper → ¬ ((𝒜proj.restrict B hB).quotient θ).IsAffineModule := by
    intro B hB θ hθprop ⟨instG, R, instR, instM, hclo⟩
    let _ : AddCommGroup (Quotient θ.toSetoid) := instG
    let _ : Ring R := instR
    let _ : Module R (Quotient θ.toSetoid) := instM
    let 𝒬 := (𝒜proj.restrict B hB).quotient θ
    have hQproj : ∀ {n : ℕ} {f : (Fin n → Quotient θ.toSetoid) → Quotient θ.toSetoid},
        𝒬.TermOp n f → ∃ i : Fin n, ∀ x, f x = x i := by
      intro n f hf
      induction hf with
      | proj i => exact ⟨i, fun _ => rfl⟩
      | @comp s _ _ gs _ ih =>
        cases s
        obtain ⟨i, hi⟩ := ih (0 : Fin 1)
        refine ⟨i, fun x => ?_⟩
        obtain ⟨u, hu⟩ := Quotient.exists_rep (gs (0 : Fin 1) x)
        have harg : (fun r => gs r x) = fun _ => Quotient.mk θ.toSetoid u := by
          funext r; fin_cases r; exact hu.symm
        exact (congrArg (𝒬.interp PUnit.unit) harg).trans
          (FinAlg.quotient_interp_mk (𝒜 := 𝒜proj.restrict B hB) (θ := θ) PUnit.unit
            (fun _ => u)) |>.trans (hu.trans (hi x))
    have hmal_mem : (fun x : Fin 3 → Quotient θ.toSetoid => x 0 - x 1 + x 2) ∈ 𝒬.clone.ops 3 := by
      rw [hclo, FinAlg.mem_affineModuleClone_iff _ _ (by decide)]
      refine ⟨![(1 : R), -1, 1], by simp [Fin.sum_univ_three], fun x => ?_⟩
      simp [Fin.sum_univ_three, sub_eq_add_neg]
    obtain ⟨i, hi⟩ := hQproj (FinAlg.mem_clone_iff.mp hmal_mem)
    have hnt : ∃ u v : Quotient θ.toSetoid, u ≠ v := by
      by_contra hno; push Not at hno
      apply hθprop; ext a b
      exact ⟨fun _ => trivial, fun _ => Quotient.exact (hno _ _)⟩
    obtain ⟨u, v, huv⟩ := hnt
    fin_cases i
    · have h := hi ![u, u, v]; dsimp at h; rw [sub_self, zero_add] at h; exact huv h.symm
    · have h := hi ![u, u, v]; dsimp at h; rw [sub_self, zero_add] at h; exact huv h.symm
    · have h := hi ![v, u, u]; dsimp at h; rw [sub_add_cancel] at h; exact huv h.symm
  exact ⟨hid, hab, hnotA, hnoAff⟩

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness on `(Bool; maj)`: finite, idempotent, minimal Taylor, `as`-free
(hence `a`-free and `s`-free), demonstrating joint satisfiability of `thm_as_free`, `thm_s_free`,
`thm_bin_abs`, `thm_center_abs`, and `thm_unifiededges` on a nontrivial algebra. -/
theorem nonvacuity_majBool :
    let 𝒜maj : FinAlg (AlgSignature.single 3 (by decide)) Bool :=
      FinAlg.ofOp (by decide : 0 < 3) FinAlg.majBoolOp
    Nontrivial Bool ∧ 𝒜maj.IsIdempotent ∧ 𝒜maj.IsMinimalTaylor ∧ 𝒜maj.IsASFree ∧
    (∃ f : (Fin 3 → Bool) → Bool, f ∈ 𝒜maj.clone.ops 3 ∧ IsMajorityOp f) := by
  let 𝒜maj : FinAlg (AlgSignature.single 3 (by decide)) Bool :=
    FinAlg.ofOp (by decide : 0 < 3) FinAlg.majBoolOp
  obtain ⟨hid, hMT, _, _, _, _⟩ := counterexample_fewSubpowers_exp_linear
  have hmaj : IsMajorityOp FinAlg.majBoolOp := fun x y => by cases x <;> cases y <;> decide
  have hAS : 𝒜maj.IsASFree :=
    (thm_as_free hid hMT).1.mpr ((thm_as_free hid hMT).2.mpr
      ⟨FinAlg.majBoolOp, 𝒜maj.interp_mem_clone PUnit.unit, hmaj⟩)
  exact ⟨inferInstance, hid, hMT, hAS, FinAlg.majBoolOp, 𝒜maj.interp_mem_clone PUnit.unit, hmaj⟩

/-- Joint non-vacuity witness on `(Bool; ∨)`: finite, idempotent, minimal Taylor, `m`-free and
`ℤ/2`-free, with nontrivial 2-absorbing singleton `{true}` witnessing `thm_m_free`, `thm_m2_free`,
and `thm_bin_abs`. -/
theorem nonvacuity_orBool :
    let 𝒜or : FinAlg (AlgSignature.single 2 (by decide)) Bool :=
      FinAlg.ofOp (by decide : 0 < 2) orBoolOp
    Nontrivial Bool ∧ 𝒜or.IsIdempotent ∧ 𝒜or.IsMinimalTaylor ∧
    𝒜or.IsMFree ∧ 𝒜or.IsZ2Free ∧ 𝒜or.Absorbs 2 ({true} : Set Bool) := by
  let 𝒜or : FinAlg (AlgSignature.single 2 (by decide)) Bool :=
    FinAlg.ofOp (by decide : 0 < 2) orBoolOp
  have hid : 𝒜or.IsIdempotent := fun s b => by cases s; cases b <;> decide
  have hT : 𝒜or.IsTaylor := (thm_cyclic hid).1.mpr
    ⟨2, by decide, orBoolOp, 𝒜or.interp_mem_clone PUnit.unit, orBoolOp_isCyclic⟩
  have hMT : 𝒜or.IsMinimalTaylor := by
    refine ⟨hT, fun C hClt hCT => ?_⟩
    have hCid : C.toFinAlg.IsIdempotent := fun s a =>
      (FinAlg.mem_clone_iff.mp (hClt.1 _ s.2.2)).idempotent hid a
    obtain ⟨t, htC, ht_cyc⟩ := exists_cyclic_of_isTaylor hCid hCT (by decide : Nat.Prime 3)
      (by simp)
    rw [FinAlg.toFinAlg_clone C] at htC
    have ht_any := orClone_cyclic_eq_any (by decide : 0 < 3) (hClt.1 3 htC) ht_cyc
    have hor_eq : (fun u : Fin 2 → Bool => t (u ∘ ![0, 0, 1])) = orBoolOp := by
      funext u; apply Bool.eq_iff_iff.mpr; rw [ht_any]
      change (∃ i : Fin 3, u (![0, 0, 1] i) = true) ↔ (u 0 || u 1) = true
      rw [Bool.or_eq_true]
      constructor
      · rintro ⟨i, hi⟩; fin_cases i; exacts [Or.inl hi, Or.inl hi, Or.inr hi]
      · rintro (h | h); exacts [⟨0, h⟩, ⟨2, h⟩]
    have horC : orBoolOp ∈ C.ops 2 := by
      rw [← hor_eq]; exact C.minor (by decide) (by decide) htC ![0, 0, 1]
    exact hClt.2 (FinAlg.clone_le_iff.mpr fun _ => horC)
  have hcomm : IsBinaryCommutative orBoolOp := fun x y => by cases x <;> cases y <;> decide
  have hm2 : 𝒜or.IsMFree ∧ 𝒜or.IsZ2Free :=
    (thm_m2_free hid hMT).1.mpr ⟨orBoolOp, 𝒜or.interp_mem_clone PUnit.unit, hcomm⟩
  have habs2 : 𝒜or.Absorbs 2 ({true} : Set Bool) :=
    ⟨fun s xs hxs => by
      cases s
      have h0 : xs (0 : Fin 2) = true := hxs (0 : Fin 2)
      change (xs (0 : Fin 2) || xs (1 : Fin 2)) = true; simp [h0],
     orBoolOp, 𝒜or.interp_mem_clone PUnit.unit, fun a ha => by
      rcases ha 0 1 (by decide) with h0 | h1
      · change (a 0 || a 1) = true; rw [h0]; rfl
      · change (a 0 || a 1) = true; rw [h1]; simp⟩
  exact ⟨inferInstance, hid, hMT, hm2.1, hm2.2, habs2⟩

end

end Papers.arxiv_2104_11808

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_08496.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Multinomial Block Polynomials and Partial Bell Polynomials

This module establishes the exact correspondence between the multinomial block functionals
`invDerivBlockPoly` ($R_{k,m}$) and shifted partial exponential Bell polynomials
`Combinatorics.incompleteBellPoly` ($B_{k+m,m}$).

## Main declarations

- `Papers.arxiv_2112_08496.bellShift`: zero-first-entry shift of a derivative sequence so that
  $B_{k+m, m}(\mathrm{bellShift}\, s) = R_{k, m}(s)$.
- `Papers.arxiv_2112_08496.invDerivBlockPoly_eq_incompleteBellPoly`: exact representation
  $R_{k, m}(s) = B_{k+m, m}(0, s_2, s_3, \dots)$ for all $k, m \in \mathbb{N}$.

## Source correspondence

Formalizes the multinomial block polynomial representation underlying Section II.C
(`\eqref{eq:III-5}`) of `root.tex` (`arXiv:2112.08496v1`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Finset Matrix

/-! ### Representation of $R_{k, m}$ as shifted partial Bell polynomials -/

section BlockPolyBell

/-- Sequence shift zeroing out the first derivative slot ($i \le 1$) and keeping higher
derivatives $s_i$ ($i \ge 2$). -/
def bellShift {R : Type*} [Zero R] (s : ℕ → R) : ℕ → R :=
  fun i ↦ if i ≤ 1 then 0 else s i

@[simp]
theorem bellShift_zero {R : Type*} [Zero R] (s : ℕ → R) : bellShift s 0 = 0 :=
  rfl

@[simp]
theorem bellShift_one {R : Type*} [Zero R] (s : ℕ → R) : bellShift s 1 = 0 :=
  rfl

theorem bellShift_of_two_le {R : Type*} [Zero R] (s : ℕ → R) {i : ℕ} (hi : 2 ≤ i) :
    bellShift s i = s i :=
  ite_eq_right (by omega)

private def tupleProfile {α : Type*} [Fintype α] (c : α → ℕ) (i : ℕ) : ℕ :=
  #{a : α | c a = i}

private lemma tupleProfile_one_of_mem {m k : ℕ} {c : Fin m → ℕ}
    (hc : c ∈ Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 2 (k + 1)) :
    tupleProfile c 1 = 0 := by
  rw [tupleProfile, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _
  have ha := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc a)).1
  omega

private lemma sum_tupleProfile {m k : ℕ} {c : Fin m → ℕ}
    (hc : c ∈ Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 2 (k + 1)) :
    ∑ i ∈ Finset.Icc 1 (k + 1), tupleProfile c i = m := by
  have hpart :
      ∑ i ∈ Finset.Icc 1 (k + 1), #{a : Fin m | c a = i} =
        #{a : Fin m | c a ∈ Finset.Icc 1 (k + 1)} :=
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.Icc 1 (k + 1)) c
  rw [show ∑ i ∈ Finset.Icc 1 (k + 1), tupleProfile c i =
      ∑ i ∈ Finset.Icc 1 (k + 1), #{a : Fin m | c a = i} from rfl, hpart]
  have huniv : #{a : Fin m | c a ∈ Finset.Icc 1 (k + 1)} = #{a : Fin m | True} := by
    refine congrArg Finset.card (Finset.filter_congr fun a _ ↦ ?_)
    have ha := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc a)
    simp only [Finset.mem_Icc]
    exact ⟨fun ⟨_, _⟩ ↦ trivial, fun _ ↦ ⟨by omega, ha.2⟩⟩
  rw [huniv]
  simp

private lemma sum_mul_tupleProfile {m k : ℕ} {c : Fin m → ℕ}
    (hc : c ∈ Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 2 (k + 1)) :
    ∑ i ∈ Finset.Icc 1 (k + 1), i * tupleProfile c i = ∑ a : Fin m, c a := by
  have hfib := Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.Icc 1 (k + 1)) c c
  have hleft :
      ∑ i ∈ Finset.Icc 1 (k + 1), ∑ a ∈ Finset.univ.filter (fun x ↦ c x = i), c a =
        ∑ i ∈ Finset.Icc 1 (k + 1), i * tupleProfile c i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2, Finset.sum_const,
      smul_eq_mul, mul_comm]
    rfl
  rw [← hleft, hfib]
  refine Finset.sum_congr (Finset.filter_true_of_mem fun a _ ↦ ?_) fun _ _ ↦ rfl
  have ha := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc a)
  exact Finset.mem_Icc.mpr ⟨by omega, ha.2⟩

private lemma prod_tupleProfile {M : Type*} [CommMonoid M] {m k : ℕ} {c : Fin m → ℕ}
    (hc : c ∈ Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 2 (k + 1)) (g : ℕ → M) :
    ∏ i ∈ Finset.Icc 1 (k + 1), (g i) ^ tupleProfile c i = ∏ a : Fin m, g (c a) := by
  have hfib := Finset.prod_fiberwise_eq_prod_filter Finset.univ (Finset.Icc 1 (k + 1)) c
    (fun a ↦ g (c a))
  have hleft :
      ∏ i ∈ Finset.Icc 1 (k + 1), ∏ a ∈ Finset.univ.filter (fun x ↦ c x = i), g (c a) =
        ∏ i ∈ Finset.Icc 1 (k + 1), (g i) ^ tupleProfile c i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2], Finset.prod_const]
    rfl
  rw [← hleft, hfib]
  refine Finset.prod_congr (Finset.filter_true_of_mem fun a _ ↦ ?_) fun _ _ ↦ rfl
  have ha := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc a)
  exact Finset.mem_Icc.mpr ⟨by omega, ha.2⟩

private lemma card_filter_profile_eq_multinomial (S : Finset ℕ) :
    ∀ {α : Type} [Fintype α] [DecidableEq α] {l : ℕ → ℕ},
      ∑ i ∈ S, l i = Fintype.card α →
      #{f ∈ Fintype.piFinset (fun _ : α ↦ S) | ∀ i ∈ S, #{a : α | f a = i} = l i} =
        Nat.multinomial S l := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro α _ _ l hsum
    rw [Finset.sum_empty] at hsum
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hsum.symm
    have huniq :
        (Fintype.piFinset (fun _ : α ↦ (∅ : Finset ℕ))).filter
            (fun f ↦ ∀ i ∈ (∅ : Finset ℕ), #{a : α | f a = i} = l i) =
          {fun a ↦ (hempty.elim a : ℕ)} := by
      ext f
      rw [Finset.mem_filter, Finset.mem_singleton, Fintype.mem_piFinset]
      refine ⟨fun _ ↦ funext fun a ↦ hempty.elim a, fun hf ↦ ?_⟩
      subst hf
      exact ⟨fun a ↦ hempty.elim a, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
    rw [huniq, Finset.card_singleton, Nat.multinomial_empty]
  | insert a S haS ih =>
    intro α _ _ l hsum
    rw [Finset.sum_insert haS] at hsum
    rw [Nat.multinomial_insert haS]
    let fiberOf : (α → ℕ) → Finset α := fun f ↦ Finset.univ.filter (fun x ↦ f x = a)
    let P : Finset (α → ℕ) :=
      (Fintype.piFinset (fun _ : α ↦ insert a S)).filter
        (fun f ↦ ∀ i ∈ insert a S, #{x : α | f x = i} = l i)
    have hmaps : ∀ f ∈ P, fiberOf f ∈ (Finset.univ : Finset α).powersetCard (l a) := by
      intro f hf
      rw [Finset.mem_powersetCard, Finset.subset_iff]
      refine ⟨fun x _ ↦ Finset.mem_univ x, ?_⟩
      exact (Finset.mem_filter.mp hf).2 a (Finset.mem_insert_self a S)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hconst : ∀ A ∈ (Finset.univ : Finset α).powersetCard (l a),
        #{f ∈ P | fiberOf f = A} = Nat.multinomial S l := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      let β := {x : α // x ∉ A}
      have hcard_beta : Fintype.card β = ∑ i ∈ S, l i := by
        have hcomp : #{x : α | x ∉ A} = Fintype.card α - A.card := by
          rw [Finset.filter_not, Finset.card_sdiff]
          simp
        rw [Fintype.card_subtype, hcomp, hA.2, ← hsum, Nat.add_sub_cancel_left]
      let toRest : (α → ℕ) → (β → ℕ) := fun f x ↦ f x.1
      have hcard_bij :
          #{f ∈ P | fiberOf f = A} =
            #{g ∈ Fintype.piFinset (fun _ : β ↦ S) | ∀ i ∈ S, #{x : β | g x = i} = l i} := by
        refine Finset.card_bij (fun f _ ↦ toRest f) ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter] at hf
          have hfP := Finset.mem_filter.mp hf.1
          have hfib_f : fiberOf f = A := hf.2
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun x ↦ ?_, fun i hiS ↦ ?_⟩
          · have hx_ins := Finset.mem_insert.mp (Fintype.mem_piFinset.mp hfP.1 x.1)
            rcases hx_ins with hfxa | hfxS
            · exfalso
              have hxA : x.1 ∈ A := by
                have hmem : x.1 ∈ fiberOf f := Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, hfxa⟩
                exact hfib_f ▸ hmem
              exact x.2 hxA
            · exact hfxS
          · have hi_ne : i ≠ a := fun h ↦ haS (h ▸ hiS)
            have heq_f : #{x : α | f x = i} = l i := hfP.2 i (Finset.mem_insert_of_mem hiS)
            rw [← heq_f]
            refine Finset.card_bij (fun (x : β) _ ↦ x.1) ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨Finset.mem_univ _, hx.2⟩
            · intro x₁ _ x₂ _ h
              exact Subtype.ext h
            · intro y hy
              rw [Finset.mem_filter] at hy
              have hynot : y ∉ A := by
                intro hyA
                have hya : y ∈ fiberOf f := hfib_f.symm ▸ hyA
                exact hi_ne (hy.2.symm.trans (Finset.mem_filter.mp hya).2)
              exact ⟨⟨y, hynot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩
        · intro f₁ hf₁ f₂ hf₂ heq
          rw [Finset.mem_filter] at hf₁ hf₂
          ext x
          by_cases hxA : x ∈ A
          · have h1 : f₁ x = a := by
              have hx1 : x ∈ fiberOf f₁ := hf₁.2 ▸ hxA
              exact (Finset.mem_filter.mp hx1).2
            have h2 : f₂ x = a := by
              have hx2 : x ∈ fiberOf f₂ := hf₂.2 ▸ hxA
              exact (Finset.mem_filter.mp hx2).2
            exact h1.trans h2.symm
          · exact congrFun heq ⟨x, hxA⟩
        · intro g hg
          rw [Finset.mem_filter, Fintype.mem_piFinset] at hg
          let f : α → ℕ := fun x ↦ if hx : x ∈ A then a else g ⟨x, hx⟩
          have hfib_eq : fiberOf f = A := by
            ext x
            rw [Finset.mem_filter]
            refine ⟨fun ⟨_, hfx⟩ ↦ ?_, fun hxA ↦ ⟨Finset.mem_univ x, by simp [f, hxA]⟩⟩
            by_cases hxA : x ∈ A
            · exact hxA
            · have hgS : g ⟨x, hxA⟩ ∈ S := hg.1 ⟨x, hxA⟩
              have hfa : g ⟨x, hxA⟩ = a := by simpa [f, hxA] using hfx
              exact absurd (hfa ▸ hgS) haS
          refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, fun i hi ↦ ?_⟩, hfib_eq⟩, ?_⟩
          · rw [Fintype.mem_piFinset]
            intro x
            by_cases hxA : x ∈ A
            · simp [f, hxA]
            · simp [f, hxA, Finset.mem_insert_of_mem (hg.1 ⟨x, hxA⟩)]
          · rcases Finset.mem_insert.mp hi with rfl | hiS
            · simpa [fiberOf, hA.2] using congrArg Finset.card hfib_eq
            · have hi_ne : i ≠ a := fun h ↦ haS (h ▸ hiS)
              rw [← hg.2 i hiS]
              have hx_notA : ∀ x ∈ Finset.univ.filter (fun x : α ↦ f x = i), x ∉ A := by
                intro x hx hxA
                rw [Finset.mem_filter] at hx
                have hxa : f x = a := by simp [f, hxA]
                exact hi_ne (hx.2.symm.trans hxa)
              refine Finset.card_bij
                (fun x hx ↦ (⟨x, hx_notA x hx⟩ : β)) ?_ ?_ ?_
              · intro x hx
                have hx' : x ∈ Finset.univ.filter (fun x : α ↦ f x = i) := hx
                rw [Finset.mem_filter] at hx ⊢
                exact ⟨Finset.mem_univ _, by simpa [f, hx_notA x hx'] using hx.2⟩
              · intro x₁ _ x₂ _ h
                exact congrArg Subtype.val h
              · intro y hy
                rw [Finset.mem_filter] at hy
                exact ⟨y.1,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f, y.2] using hy.2⟩,
                  Subtype.ext rfl⟩
          · ext x
            simp [toRest, f, x.2]
      rw [hcard_bij]
      exact ih hcard_beta.symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, ← hsum]

private lemma card_tupleProfile_fiber {m k : ℕ} {l : ℕ → ℕ}
    (hl : l ∈ (Finset.piAntidiag (Finset.Icc 1 (k + 1)) m).filter
      (fun l ↦ ∑ i ∈ Finset.Icc 1 (k + 1), i * l i = k + m ∧ l 1 = 0)) :
    #{c ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 2 (k + 1)) |
        ∀ i ∈ Finset.Icc 1 (k + 1), tupleProfile c i = l i} =
      Nat.multinomial (Finset.Icc 1 (k + 1)) l := by
  have hpi := Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hl).1
  have hl1 : l 1 = 0 := (Finset.mem_filter.mp hl).2.2
  have hmap : ∀ c ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 (k + 1)),
      (∀ i ∈ Finset.Icc 1 (k + 1), #{a : Fin m | c a = i} = l i) →
        c ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 2 (k + 1)) := by
    intro c hc hprof
    rw [Fintype.mem_piFinset] at hc ⊢
    intro a
    have ha := Finset.mem_Icc.mp (hc a)
    refine Finset.mem_Icc.mpr ⟨?_, ha.2⟩
    by_contra hlt
    have ha1 : c a = 1 := by omega
    have hpos : 0 < #{x : Fin m | c x = 1} :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha1⟩⟩
    have heq0 : #{x : Fin m | c x = 1} = 0 :=
      (hprof 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos k⟩)).trans hl1
    omega
  have hcongr :
      #{c ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 2 (k + 1)) |
          ∀ i ∈ Finset.Icc 1 (k + 1), tupleProfile c i = l i} =
        #{c ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 (k + 1)) |
          ∀ i ∈ Finset.Icc 1 (k + 1), #{a : Fin m | c a = i} = l i} := by
    refine Finset.card_bij (fun c _ ↦ c) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hc ⊢
      exact ⟨fun a ↦ Finset.Icc_subset_Icc_left (by decide) (hc.1 a), hc.2⟩
    · intro _ _ _ _ h
      exact h
    · intro c hc
      rw [Finset.mem_filter] at hc
      exact ⟨c, Finset.mem_filter.mpr ⟨hmap c hc.1 hc.2, hc.2⟩, rfl⟩
  rw [hcongr]
  have hsum_card : ∑ i ∈ Finset.Icc 1 (k + 1), l i = Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact hpi.1
  exact card_filter_profile_eq_multinomial (Finset.Icc 1 (k + 1)) hsum_card

/-- Exact correspondence between the multinomial block polynomial `invDerivBlockPoly k m s`
($R_{k,m}$) and the shifted partial exponential Bell polynomial
`Combinatorics.incompleteBellPoly (k + m) m (bellShift s)`. -/
theorem invDerivBlockPoly_eq_incompleteBellPoly {R : Type*} [Field R] [CharZero R]
    (k m : ℕ) (s : ℕ → R) :
    invDerivBlockPoly k m s = Combinatorics.incompleteBellPoly (k + m) m (bellShift s) := by
  classical
  by_cases hm : m = 0
  · subst hm
    simp only [invDerivBlockPoly_def, ↓reduceIte, add_zero]
    cases k with
    | zero => exact (Combinatorics.incompleteBellPoly_zero_zero (bellShift s)).symm
    | succ k => exact (Combinatorics.incompleteBellPoly_succ_zero k (bellShift s)).symm
  · rw [invDerivBlockPoly_def, ite_eq_right hm,
      Combinatorics.incompleteBellPoly_eq_sum_piAntidiag_Icc (Nat.le_add_left m k) (bellShift s),
      show k + m - m + 1 = k + 1 by omega]
    let C : Finset (Fin m → ℕ) :=
      (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 2 (k + 1)).filter
        (fun c ↦ ∑ a : Fin m, c a = k + m)
    let L0 : Finset (ℕ → ℕ) :=
      (Finset.piAntidiag (Finset.Icc 1 (k + 1)) m).filter
        (fun l ↦ ∑ i ∈ Finset.Icc 1 (k + 1), i * l i = k + m ∧ l 1 = 0)
    have hL_sub :
        ∑ l ∈ (Finset.piAntidiag (Finset.Icc 1 (k + 1)) m).filter
            (fun l ↦ ∑ i ∈ Finset.Icc 1 (k + 1), i * l i = k + m),
          algebraMap ℚ R (((k + m).factorial : ℚ) /
              (∏ i ∈ Finset.Icc 1 (k + 1), ((l i).factorial : ℚ))) *
            ∏ i ∈ Finset.Icc 1 (k + 1),
              (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * bellShift s i) ^ l i =
        ∑ l ∈ L0,
          algebraMap ℚ R (((k + m).factorial : ℚ) /
              (∏ i ∈ Finset.Icc 1 (k + 1), ((l i).factorial : ℚ))) *
            ∏ i ∈ Finset.Icc 1 (k + 1),
              (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * bellShift s i) ^ l i := by
      symm
      refine Finset.sum_subset (fun l hl ↦ ?_) fun l hl hnot ↦ ?_
      · rw [Finset.mem_filter] at hl ⊢
        exact ⟨hl.1, hl.2.1⟩
      · rw [Finset.mem_filter] at hl hnot
        have hl1 : l 1 ≠ 0 := fun h0 ↦ hnot ⟨hl.1, hl.2, h0⟩
        have h1_mem : 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos k⟩
        have hzero : ∏ i ∈ Finset.Icc 1 (k + 1),
            (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * bellShift s i) ^ l i = 0 :=
          Finset.prod_eq_zero h1_mem (by simp [bellShift_one, hl1])
        rw [hzero, mul_zero]
    rw [hL_sub]
    let fMap : (Fin m → ℕ) → (ℕ → ℕ) := fun c i ↦
      if i ∈ Finset.Icc 1 (k + 1) then tupleProfile c i else 0
    have hC_maps : ∀ c ∈ C, fMap c ∈ L0 := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.mem_filter, Finset.mem_piAntidiag]
      refine ⟨⟨?_, fun i hi ↦ ?_⟩, ?_, ?_⟩
      · have hs1 : ∑ i ∈ Finset.Icc 1 (k + 1), fMap c i =
            ∑ i ∈ Finset.Icc 1 (k + 1), tupleProfile c i :=
          Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
        rw [hs1, sum_tupleProfile hc.1]
      · dsimp [fMap] at hi
        split_ifs at hi with h
        · exact h
        · exact False.elim (hi rfl)
      · have hs2 : ∑ i ∈ Finset.Icc 1 (k + 1), i * fMap c i =
            ∑ i ∈ Finset.Icc 1 (k + 1), i * tupleProfile c i :=
          Finset.sum_congr rfl fun i hi ↦ by dsimp [fMap]; rw [ite_eq_left hi]
        rw [hs2, sum_mul_tupleProfile hc.1, hc.2]
      · have h1m : 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos k⟩
        rw [show fMap c 1 = tupleProfile c 1 from ite_eq_left h1m]
        exact tupleProfile_one_of_mem hc.1
    rw [Finset.mul_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to hC_maps
      (fun c : Fin m → ℕ ↦
        (((m.factorial : ℕ) : R)⁻¹) *
          (((((k + m).factorial : ℕ) : R) / (∏ a : Fin m, ((c a).factorial : ℕ) : R)) *
            ∏ a : Fin m, s (c a)))
    rw [← hfib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hconst :
        ∀ c ∈ C.filter (fun c ↦ fMap c = l),
          (((m.factorial : ℕ) : R)⁻¹) *
              (((((k + m).factorial : ℕ) : R) / (∏ a : Fin m, ((c a).factorial : ℕ) : R)) *
                ∏ a : Fin m, s (c a)) =
            (((m.factorial : ℕ) : R)⁻¹) *
              (((((k + m).factorial : ℕ) : R) /
                  (∏ i ∈ Finset.Icc 1 (k + 1), ((i.factorial : ℕ) : R) ^ l i)) *
                ∏ i ∈ Finset.Icc 1 (k + 1), (bellShift s i) ^ l i) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      have hcC := (Finset.mem_filter.mp hc.1).1
      have hprof : ∀ i ∈ Finset.Icc 1 (k + 1), tupleProfile c i = l i := fun i hi ↦ by
        have h1 := congrFun hc.2 i
        dsimp [fMap] at h1
        rw [ite_eq_left hi] at h1
        exact h1
      have h1 : (∏ a : Fin m, ((c a).factorial : ℕ) : R) =
          ∏ i ∈ Finset.Icc 1 (k + 1), ((i.factorial : ℕ) : R) ^ l i := by
        rw [← prod_tupleProfile hcC (fun i ↦ ((i.factorial : ℕ) : R))]
        exact Finset.prod_congr rfl fun i hi ↦ by rw [hprof i hi]
      have h2 : ∏ a : Fin m, s (c a) =
          ∏ i ∈ Finset.Icc 1 (k + 1), (bellShift s i) ^ l i := by
        have hsb : ∏ a : Fin m, s (c a) = ∏ a : Fin m, bellShift s (c a) :=
          Finset.prod_congr rfl fun a _ ↦
            (bellShift_of_two_le s (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hcC a)).1).symm
        rw [hsb, ← prod_tupleProfile hcC (bellShift s)]
        exact Finset.prod_congr rfl fun i hi ↦ by rw [hprof i hi]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_fiber :
        #{c ∈ C | fMap c = l} = Nat.multinomial (Finset.Icc 1 (k + 1)) l := by
      rw [← card_tupleProfile_fiber hl]
      refine Finset.card_bij (fun c _ ↦ c) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro c hc
        rw [Finset.mem_filter, Finset.mem_filter] at hc
        refine Finset.mem_filter.mpr ⟨hc.1.1, fun i hi ↦ ?_⟩
        have h1 := congrFun hc.2 i
        dsimp [fMap] at h1
        rw [ite_eq_left hi] at h1
        exact h1
      · intro c hc
        rw [Finset.mem_filter] at hc
        have hsum_c : ∑ a : Fin m, c a = k + m := by
          rw [← sum_mul_tupleProfile hc.1,
            Finset.sum_congr rfl fun i hi ↦ by rw [hc.2 i hi]]
          exact (Finset.mem_filter.mp hl).2.1
        have hceq : fMap c = l := by
          ext i
          dsimp [fMap]
          split_ifs with hi
          · exact hc.2 i hi
          · symm
            by_contra hne
            exact hi ((Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hl).1).2 i hne)
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc.1, hsum_c⟩, hceq⟩, rfl⟩
    rw [hcard_fiber]
    have hpi := Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hl).1
    have hspec :
        (Nat.multinomial (Finset.Icc 1 (k + 1)) l : ℚ) =
          (m.factorial : ℚ) / (∏ i ∈ Finset.Icc 1 (k + 1), ((l i).factorial : ℚ)) := by
      have hspec_nat :
          (∏ i ∈ Finset.Icc 1 (k + 1), (l i).factorial) *
              Nat.multinomial (Finset.Icc 1 (k + 1)) l = m.factorial := by
        rw [Nat.multinomial_spec, hpi.1]
      have hspec_q :
          (∏ i ∈ Finset.Icc 1 (k + 1), ((l i).factorial : ℚ)) *
              (Nat.multinomial (Finset.Icc 1 (k + 1)) l : ℚ) = (m.factorial : ℚ) := by
        exact_mod_cast hspec_nat
      have hp0 : (∏ i ∈ Finset.Icc 1 (k + 1), ((l i).factorial : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l i))
      exact eq_div_of_mul_eq hp0 (by rw [mul_comm]; exact hspec_q)
    have hprod_rhs :
        ∏ i ∈ Finset.Icc 1 (k + 1),
            (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * bellShift s i) ^ l i =
          algebraMap ℚ R ((∏ i ∈ Finset.Icc 1 (k + 1), (i.factorial : ℚ) ^ l i)⁻¹) *
            ∏ i ∈ Finset.Icc 1 (k + 1), (bellShift s i) ^ l i := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib]
      congr 1
      simp only [map_inv₀, map_prod, map_pow, map_natCast, ← inv_pow, ← Finset.prod_inv_distrib]
    have hspecR :
        (Nat.multinomial (Finset.Icc 1 (k + 1)) l : R) =
          algebraMap ℚ R ((m.factorial : ℚ) /
            (∏ i ∈ Finset.Icc 1 (k + 1), ((l i).factorial : ℚ))) := by
      rw [← map_natCast (algebraMap ℚ R), hspec]
    have hleft1 :
        (((m.factorial : ℕ) : R)⁻¹) = algebraMap ℚ R ((m.factorial : ℚ)⁻¹) := by
      rw [← map_natCast (algebraMap ℚ R), ← map_inv₀]
    have hden :
        (∏ i ∈ Finset.Icc 1 (k + 1), ((i.factorial : ℕ) : R) ^ l i) =
          algebraMap ℚ R (∏ i ∈ Finset.Icc 1 (k + 1), (i.factorial : ℚ) ^ l i) := by
      simp only [map_prod, map_pow, map_natCast]
    have hleft2 :
        ((((k + m).factorial : ℕ) : R) /
            (∏ i ∈ Finset.Icc 1 (k + 1), ((i.factorial : ℕ) : R) ^ l i)) =
          algebraMap ℚ R (((k + m).factorial : ℚ) /
            (∏ i ∈ Finset.Icc 1 (k + 1), (i.factorial : ℚ) ^ l i)) := by
      rw [hden, ← map_natCast (algebraMap ℚ R), ← map_div₀]
    rw [hprod_rhs, hspecR, hleft1, hleft2]
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hp0 : (∏ i ∈ Finset.Icc 1 (k + 1), ((l i).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l i))
    have hip0 : (∏ i ∈ Finset.Icc 1 (k + 1), ((i.factorial : ℚ) ^ l i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
    have hq_eq :
        ((m.factorial : ℚ) / (∏ i ∈ Finset.Icc 1 (k + 1), ((l i).factorial : ℚ))) *
            ((m.factorial : ℚ)⁻¹) *
            (((k + m).factorial : ℚ) / (∏ i ∈ Finset.Icc 1 (k + 1), (i.factorial : ℚ) ^ l i)) =
          (((k + m).factorial : ℚ) / (∏ i ∈ Finset.Icc 1 (k + 1), ((l i).factorial : ℚ))) *
            ((∏ i ∈ Finset.Icc 1 (k + 1), (i.factorial : ℚ) ^ l i)⁻¹) := by
      field_simp [hm0, hp0, hip0]
    calc
      algebraMap ℚ R ((m.factorial : ℚ) /
            (∏ i ∈ Finset.Icc 1 (k + 1), ((l i).factorial : ℚ))) *
          (algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
            (algebraMap ℚ R (((k + m).factorial : ℚ) /
                (∏ i ∈ Finset.Icc 1 (k + 1), (i.factorial : ℚ) ^ l i)) *
              ∏ i ∈ Finset.Icc 1 (k + 1), bellShift s i ^ l i))
        = algebraMap ℚ R (((m.factorial : ℚ) /
              (∏ i ∈ Finset.Icc 1 (k + 1), ((l i).factorial : ℚ))) *
            ((m.factorial : ℚ)⁻¹) *
            (((k + m).factorial : ℚ) / (∏ i ∈ Finset.Icc 1 (k + 1), (i.factorial : ℚ) ^ l i))) *
            ∏ i ∈ Finset.Icc 1 (k + 1), bellShift s i ^ l i := by
          simp only [map_mul]; ring
      _ = algebraMap ℚ R (((k + m).factorial : ℚ) /
              (∏ i ∈ Finset.Icc 1 (k + 1), ((l i).factorial : ℚ))) *
            (algebraMap ℚ R ((∏ i ∈ Finset.Icc 1 (k + 1), (i.factorial : ℚ) ^ l i)⁻¹) *
              ∏ i ∈ Finset.Icc 1 (k + 1), bellShift s i ^ l i) := by
          rw [hq_eq, map_mul]; ring

end BlockPolyBell


end Papers.arxiv_2112_08496

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14416.LIBettingApprox
public import Papers.arxiv_2112_14416.SidedApproxClasses

import TauCeti.Computability.RE

/-!
# Muchgale Period and Cumulative Approximation Classes

Formalization of the fixed-period `(l, i)`-betting approximation class `muchgalePeriodClass l` and
its cumulative nested union `muchgaleApproxClass l`, using `IsNondecreasingList` from `GameCore`:

1. **Definitions and nesting (`muchgalePeriodClass`, `muchgaleApproxClass`)**: monotonicity
   `muchgaleApproxClass_mono`, cumulative union identity `iUnion_muchgaleApproxClass_eq`.
2. **Uniform $\Pi^0_1$ characterizations**: bounded indexed union `REPred` lifting
   (`exists_uniform_rePred_biUnion_lt`) and uniform $\Pi^0_1$ theorems for both
   `muchgalePeriodClass l` and `muchgaleApproxClass l`.
3. **Closure properties, stage membership, and non-vacuity**: subsequence, positive scale, and
   prefix-shift closures, the ten `GameCore` class-predicate theorems, membership of `liStageRat`
   prefixes, and joint non-vacuity/non-tautology witnesses `exists_mem_and_not_mem_approxClasses`.

## Main declarations

- `Papers.arxiv_2112_14416.muchgalePeriodClass`,
  `Papers.arxiv_2112_14416.muchgaleApproxClass`,
  `Papers.arxiv_2112_14416.muchgaleApproxClass_mono`,
  `Papers.arxiv_2112_14416.iUnion_muchgaleApproxClass_eq`,
  `Papers.arxiv_2112_14416.isUniformPi01ApproxClass_muchgalePeriodClass`,
  `Papers.arxiv_2112_14416.exists_rePred_muchgaleApproxClass`,
  `Papers.arxiv_2112_14416.isUniformPi01ApproxClass_muchgaleApproxClass`,
  `Papers.arxiv_2112_14416.list_ofFn_liStageRat_mem_muchgalePeriodClass`,
  `Papers.arxiv_2112_14416.list_ofFn_liStageRat_mem_muchgaleApproxClass`,
  `Papers.arxiv_2112_14416.exists_mem_and_not_mem_approxClasses`.
- `GameCore` class predicates (`isSupermartingaleClass_*`, `isNondecreasingClass_*`,
  `isHomogeneousClass_*`, `isScaleClosedClass_*`, `isSubsequenceClosedClass_*`) for
  `muchgalePeriodClass` and `muchgaleApproxClass`.

## Source correspondence

Corresponds to `generalizebetting3combine.tex`:
- Example 4.1 (`lines 25–30`, muchgale period classes): `muchgalePeriodClass`,
  `muchgaleApproxClass`, `iUnion_muchgaleApproxClass_eq`. Note: Example 4.1
  (`generalizebetting3combine.tex:25–30`) defines `muchgalePeriodClass l`, which is not monotone
  in `l` (`not_muchgalePeriodClass_subset_succ`); `muchgaleApproxClass l` forms the cumulative
  nested union over `1 ≤ m ≤ l + 1`, satisfying
  `muchgaleApproxClass l ⊆ muchgaleApproxClass (l + 1)` and
  `⋃ l, muchgaleApproxClass l = ⋃ l, muchgalePeriodClass l` (Example 4.1 itself makes no
  monotonicity claim).
- Section `\label{singsecgen}` (`lines 59–98`, uniformly $\Pi^0_1$, nondecreasing,
  subsequence-closed, scale-closed, homogeneous classes):
  `isUniformPi01ApproxClass_muchgalePeriodClass`, `isUniformPi01ApproxClass_muchgaleApproxClass`,
  and the `GameCore` closure predicates.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability
open scoped Topology

/-! ### 1. Muchgale period and cumulative approximation classes -/

/-- Fixed-period approximation class for `(l, i)`-betting supermartingales. -/
def muchgalePeriodClass (l : ℕ) : Set (List (List Bool → ℝ)) :=
  {L | L ≠ [] ∧ (∀ M ∈ L, IsSupermartingale M) ∧ IsNondecreasingList L ∧
    ∃ i < l, ∀ M ∈ L, IsLIBetting l i M}

/-- Definitional unfolding of `muchgalePeriodClass`. -/
lemma muchgalePeriodClass_def (l : ℕ) :
    muchgalePeriodClass l =
      {L | L ≠ [] ∧ (∀ M ∈ L, IsSupermartingale M) ∧ IsNondecreasingList L ∧
        ∃ i < l, ∀ M ∈ L, IsLIBetting l i M} := by rfl

@[simp, grind =]
lemma mem_muchgalePeriodClass_iff {l : ℕ} {L : List (List Bool → ℝ)} :
    L ∈ muchgalePeriodClass l ↔
      L ≠ [] ∧ (∀ M ∈ L, IsSupermartingale M) ∧ IsNondecreasingList L ∧
        ∃ i < l, ∀ M ∈ L, IsLIBetting l i M := by rfl

@[simp]
lemma muchgalePeriodClass_zero : muchgalePeriodClass 0 = ∅ := by
  ext L; simp

/-- Cumulative nested union of `muchgalePeriodClass m` over `1 ≤ m ≤ l + 1`, so
`muchgaleApproxClass l ⊆ muchgaleApproxClass (l + 1)` and
`⋃ l, muchgaleApproxClass l = ⋃ l, muchgalePeriodClass l`. -/
def muchgaleApproxClass (l : ℕ) : Set (List (List Bool → ℝ)) :=
  ⋃ m ∈ Finset.Icc 1 (l + 1), muchgalePeriodClass m

/-- Definitional unfolding of `muchgaleApproxClass`. -/
lemma muchgaleApproxClass_def (l : ℕ) :
    muchgaleApproxClass l = ⋃ m ∈ Finset.Icc 1 (l + 1), muchgalePeriodClass m := by rfl

@[simp, grind =]
lemma mem_muchgaleApproxClass_iff {l : ℕ} {L : List (List Bool → ℝ)} :
    L ∈ muchgaleApproxClass l ↔ ∃ m ∈ Finset.Icc 1 (l + 1), L ∈ muchgalePeriodClass m := by
  simp only [muchgaleApproxClass_def, Set.mem_iUnion, exists_prop]

/-- Monotonicity of `muchgaleApproxClass` under `l₁ ≤ l₂`. -/
theorem muchgaleApproxClass_mono {l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) :
    muchgaleApproxClass l₁ ⊆ muchgaleApproxClass l₂ := by
  intro L hL
  obtain ⟨m, hm, hLm⟩ := mem_muchgaleApproxClass_iff.mp hL
  rw [Finset.mem_Icc] at hm
  exact mem_muchgaleApproxClass_iff.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm.1, by omega⟩, hLm⟩

/-- The cumulative union of `muchgaleApproxClass l` agrees with `⋃ l, muchgalePeriodClass l`. -/
theorem iUnion_muchgaleApproxClass_eq :
    (⋃ l : ℕ, muchgaleApproxClass l) = ⋃ l : ℕ, muchgalePeriodClass l := by
  ext L
  simp only [Set.mem_iUnion, mem_muchgaleApproxClass_iff, Finset.mem_Icc]
  refine ⟨fun ⟨_, m, _, hLm⟩ ↦ ⟨m, hLm⟩, fun ⟨m, hLm⟩ ↦ ?_⟩
  rcases m with _ | m
  · simp at hLm
  · exact ⟨m, m + 1, ⟨by omega, by omega⟩, hLm⟩

/-! ### 2. Uniformly $\Pi^0_1$ characterization -/

private lemma computable_zip_range {α : Type*} [Primcodable α] (a₀ : α) :
    Computable (fun p : ℕ × List α ↦ List.zip (List.range p.1) p.2) := by
  have hmin : Computable (fun p : ℕ × List α ↦ min p.1 p.2.length) :=
    Primrec.nat_min.to_comp.comp Computable.fst (Primrec.list_length.to_comp.comp Computable.snd)
  have hmap : Computable (fun p : ℕ × List α ↦
      (List.range (min p.1 p.2.length)).map fun i ↦ (i, p.2.getD i a₀)) :=
    computable_list_map' (Primrec.list_range.to_comp.comp hmin)
      (Computable.snd.pair ((Primrec.list_getD a₀).to_comp.comp
        (Computable.snd.comp Computable.fst) Computable.snd))
  exact hmap.of_eq fun p ↦ by
    apply List.ext_getElem
    · simp
    · intro i h₁ _
      simp only [List.getElem_map, List.getElem_range, List.getElem_zip]
      have hiB : i < p.2.length := by simp at h₁; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiB, Option.getD_some]

private lemma exists_uniform_rePred_biUnion_lt
    {𝓜 : ℕ → ℕ → Set (List (List Bool → ℝ))}
    {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} (hR : REPred R)
    (hspec : ∀ (l i : ℕ), i < l → ∀ (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
      (L ∉ 𝓜 l i ↔ ∃ B : RatBox (ℕ × List Bool), R (l, i, t, B) ∧ evalRatBox (approxAt L) B)) :
    ∃ R' : ℕ × ℕ × RatBox (ℕ × List Bool) → Prop, REPred R' ∧
      ∀ (l t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
        (L ∉ (⋃ i < l, 𝓜 l i) ↔
          ∃ B : RatBox (ℕ × List Bool), R' (l, t, B) ∧ evalRatBox (approxAt L) B) := by
  let itemPred : (ℕ × ℕ) × (ℕ × RatBox (ℕ × List Bool)) → Prop :=
    fun z ↦ R (z.1.1, z.2.1, z.1.2, z.2.2)
  have hitem0 := Partrec.comp hR ((Computable.fst.comp Computable.fst).pair
    ((Computable.fst.comp Computable.snd).pair
      ((Computable.snd.comp Computable.fst).pair (Computable.snd.comp Computable.snd))))
  have hitem : REPred itemPred := hitem0
  have hlist : REPred fun z : (ℕ × ℕ) × List (ℕ × RatBox (ℕ × List Bool)) ↦
      ∀ ib ∈ z.2, itemPred (z.1, ib) :=
    rePred_forall_mem_list hitem
  let Z := (ℕ × ℕ × RatBox (ℕ × List Bool)) × List (RatBox (ℕ × List Bool))
  have hzip0 := (computable_zip_range ([] : RatBox (ℕ × List Bool))).comp
    ((Computable.fst.comp Computable.fst).pair Computable.snd :
      Computable (fun z : Z ↦ (z.1.1, z.2)))
  have hzip : Computable fun z : Z ↦ List.zip (List.range z.1.1) z.2 := hzip0.of_eq fun _ ↦ rfl
  have harg0 : Computable fun z : Z ↦
      ((z.1.1, z.1.2.1), List.zip (List.range z.1.1) z.2) :=
    ((Computable.fst.comp Computable.fst).pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair hzip
  have hQ₁0 := Partrec.comp hlist harg0
  have hQ₁ : REPred fun z : Z ↦
      ∀ ib ∈ List.zip (List.range z.1.1) z.2, itemPred ((z.1.1, z.1.2.1), ib) := hQ₁0
  have hQlen : ComputablePred fun z : Z ↦ z.2.length = z.1.1 :=
    computablePred_eq (Primrec.list_length.to_comp.comp Computable.snd)
      (Computable.fst.comp Computable.fst)
  have hQflat : ComputablePred fun z : Z ↦ z.2.flatten = z.1.2.2 :=
    computablePred_eq (computable_list_flatten.comp Computable.snd)
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hQ : REPred fun z : Z ↦
      (∀ ib ∈ List.zip (List.range z.1.1) z.2, itemPred ((z.1.1, z.1.2.1), ib)) ∧
        (z.2.length = z.1.1 ∧ z.2.flatten = z.1.2.2) :=
    rePred_and hQ₁ (hQlen.and hQflat).to_re
  refine ⟨fun p ↦ ∃ Bs : List (RatBox (ℕ × List Bool)),
      (∀ ib ∈ List.zip (List.range p.1) Bs, itemPred ((p.1, p.2.1), ib)) ∧
        (Bs.length = p.1 ∧ Bs.flatten = p.2.2),
      rePred_exists hQ, fun l t L hlen ↦ ?_⟩
  simp only [Set.mem_iUnion, exists_prop]; push Not
  refine ⟨fun hall ↦ ?_, ?_⟩
  · classical
    have hex : ∀ i : Fin l, ∃ B, R (l, i.1, t, B) ∧ evalRatBox (approxAt L) B :=
      fun i ↦ (hspec l i.1 i.2 t L hlen).mp (hall i.1 i.2)
    let BOf (i : Fin l) : RatBox (ℕ × List Bool) := Classical.choose (hex i)
    let Bs : List (RatBox (ℕ × List Bool)) := List.ofFn BOf
    refine ⟨Bs.flatten, ⟨Bs, ?_, by simp [Bs], rfl⟩, ?_⟩
    · intro ib hib
      have hlen_zip : (List.zip (List.range l) Bs).length = l := by simp [Bs]
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hib
      have hkl : k < l := by omega
      have hget : (List.zip (List.range l) Bs)[k] = (k, BOf ⟨k, hkl⟩) := by simp [Bs]
      rw [hget]; exact (Classical.choose_spec (hex ⟨k, hkl⟩)).1
    · rw [evalRatBox_flatten]; intro B hB
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
      have hkl : k < l := by simp only [Bs, List.length_ofFn] at hk; exact hk
      simpa [Bs] using (Classical.choose_spec (hex ⟨k, hkl⟩)).2
  · rintro ⟨B, ⟨Bs, hitems, hBslen, hflat⟩, heval⟩ i hi
    dsimp only [itemPred] at hitems
    rw [← hflat] at heval
    rw [hspec l i hi t L hlen]
    have hiBs : i < Bs.length := by omega
    have hlt : i < (List.zip (List.range l) Bs).length := by simp [hBslen, hi]
    have hmem_zip : (i, Bs[i]) ∈ List.zip (List.range l) Bs := by
      have heq : (List.zip (List.range l) Bs)[i] = (i, Bs[i]) := by simp
      rw [← heq]; exact List.getElem_mem hlt
    exact ⟨Bs[i], hitems (i, Bs[i]) hmem_zip,
      (evalRatBox_flatten _ _).mp heval Bs[i] (List.getElem_mem hiBs)⟩

private def liBettingApproxSet (l i : ℕ) : Set (List (List Bool → ℝ)) :=
  {L | L ≠ [] ∧ (∀ M ∈ L, IsSupermartingale M) ∧ IsNondecreasingList L ∧
    ∀ M ∈ L, IsLIBetting l i M}

private lemma exists_rePred_muchgalePeriodClass :
    ∃ R : ℕ × ℕ × RatBox (ℕ × List Bool) → Prop, REPred R ∧
      ∀ (l t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
        (L ∉ muchgalePeriodClass l ↔
          ∃ B : RatBox (ℕ × List Bool), R (l, t, B) ∧ evalRatBox (approxAt L) B) := by
  obtain ⟨Rsm, hRsm, hRsm_spec⟩ := isUniformPi01ApproxClass_iff.mp
    isUniformPi01ApproxClass_supermartingaleApproxSet |>.2
  let S_nd (p : ℕ × RatBox (ℕ × List Bool)) : Prop :=
    ∃ w : (ℕ × ℕ) × List Bool × ℚ × ℚ,
      (w.1.1 ≤ w.1.2 ∧ w.1.2 ≤ p.1 ∧ w.2.2.2 < w.2.2.1) ∧
        p.2 = [((w.1.1, w.2.1), some w.2.2.1, none), ((w.1.2, w.2.1), none, some w.2.2.2)]
  let S_li (p : (ℕ × ℕ) × ℕ × RatBox (ℕ × List Bool)) : Prop :=
    ∃ w : (ℕ × List Bool × Bool) × ℚ × ℚ,
      (w.1.1 ≤ p.2.1 ∧ w.1.2.1.length % p.1.1 = p.1.2 % p.1.1 ∧ w.2.2 < w.2.1) ∧
        p.2.2 = [((w.1.1, w.1.2.1 ++ [w.1.2.2]), some w.2.1, none),
                 ((w.1.1, w.1.2.1), none, some w.2.2)]
  have hS_li : REPred S_li := by
    let W := (ℕ × List Bool × Bool) × ℚ × ℚ
    let Z := ((ℕ × ℕ) × ℕ × RatBox (ℕ × List Bool)) × W
    have hl : Primrec (fun z : Z ↦ z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hi : Primrec (fun z : Z ↦ z.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hj : Computable (fun z : Z ↦ z.2.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.snd)
    have hσ : Computable (fun z : Z ↦ z.2.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.snd))
    have hb : Computable (fun z : Z ↦ z.2.1.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.snd))
    have hq₀ : Computable (fun z : Z ↦ z.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hq₁ : Computable (fun z : Z ↦ z.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hjt : ComputablePred (fun z : Z ↦ z.2.1.1 ≤ z.1.2.1) :=
      (Primrec.nat_le.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).computablePred
    have hlenσ : Primrec (fun z : Z ↦ z.2.1.2.1.length) :=
      Primrec.list_length.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    have hmod : ComputablePred (fun z : Z ↦ z.2.1.2.1.length % z.1.1.1 = z.1.1.2 % z.1.1.1) :=
      computablePred_eq (Primrec.nat_mod.comp hlenσ hl).to_comp
        (Primrec.nat_mod.comp hi hl).to_comp
    have hq : ComputablePred (fun z : Z ↦ z.2.2.2 < z.2.2.1) :=
      computablePred_rat_lt_of hq₁ hq₀
    have hchild : Computable (fun z : Z ↦ z.2.1.2.1 ++ [z.2.1.2.2]) :=
      Computable.list_concat.comp hσ hb
    have hb₀ : Computable (fun z : Z ↦
        (((z.2.1.1, z.2.1.2.1 ++ [z.2.1.2.2]), some z.2.2.1, none) :
          RatBound (ℕ × List Bool))) :=
      (hj.pair hchild).pair ((Primrec.option_some.to_comp.comp hq₀).pair (Computable.const none))
    have hb₁ : Computable (fun z : Z ↦
        (((z.2.1.1, z.2.1.2.1), none, some z.2.2.2) : RatBound (ℕ × List Bool))) :=
      (hj.pair hσ).pair ((Computable.const none).pair (Primrec.option_some.to_comp.comp hq₁))
    have hbox : Computable (fun z : Z ↦
        [((z.2.1.1, z.2.1.2.1 ++ [z.2.1.2.2]), some z.2.2.1, none),
         ((z.2.1.1, z.2.1.2.1), none, some z.2.2.2)]) :=
      Primrec.list_cons.to_comp.comp hb₀
        (Primrec.list_cons.to_comp.comp hb₁ (Computable.const []))
    exact rePred_exists
      (((hjt.and (hmod.and hq)).and
        (computablePred_eq
          (Computable.snd.comp (Computable.snd.comp Computable.fst)) hbox)).to_re)
  let Rli (p : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool)) : Prop :=
    Rsm (p.2.2.1, p.2.2.2) ∨ S_nd (p.2.2.1, p.2.2.2) ∨ S_li ((p.1, p.2.1), p.2.2.1, p.2.2.2)
  have hRsm' : REPred fun p : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) ↦ Rsm (p.2.2.1, p.2.2.2) :=
    Partrec.comp hRsm
      ((Computable.fst.comp (Computable.snd.comp Computable.snd)).pair
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hS_nd' : REPred fun p : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) ↦ S_nd (p.2.2.1, p.2.2.2) :=
    Partrec.comp rePred_nondecreasingBox
      ((Computable.fst.comp (Computable.snd.comp Computable.snd)).pair
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hS_li' : REPred fun p : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) ↦
      S_li ((p.1, p.2.1), p.2.2.1, p.2.2.2) :=
    Partrec.comp hS_li
      (((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd)))
  have hRli : REPred Rli := rePred_or hRsm' (rePred_or hS_nd' hS_li')
  obtain ⟨R', hR', hR'spec⟩ := exists_uniform_rePred_biUnion_lt (𝓜 := liBettingApproxSet) hRli
    fun l i _ t L hlen ↦ by
      have hne : L ≠ [] := by intro h; simp [h] at hlen
      refine ⟨fun hnot ↦ ?_, fun ⟨B, hB, heval⟩ hmem ↦ ?_⟩
      · by_cases hsm : L ∈ supermartingaleApproxSet
        · have hsm' := mem_supermartingaleApproxSet_iff.mp hsm
          by_cases hnd : IsNondecreasingList L
          · have hnli : ¬ ∀ M ∈ L, IsLIBetting l i M := fun h ↦ hnot ⟨hne, hsm'.2, hnd, h⟩
            simp only [isLIBetting_iff] at hnli
            push Not at hnli
            obtain ⟨M, hM, σ, hmod, hlt⟩ := hnli
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hM
            have hlt' : ∃ b : Bool, L[j] σ < L[j] (σ ++ [b]) := by
              rcases lt_max_iff.mp hlt with h | h; exacts [⟨false, h⟩, ⟨true, h⟩]
            obtain ⟨b, hb⟩ := hlt'
            obtain ⟨q₀, q₁, hq, hq₀, hq₁⟩ := exists_rat_pair_btwn hb
            have hjt : j ≤ t := by omega
            refine ⟨_, Or.inr (Or.inr ⟨((j, σ, b), q₀, q₁), ⟨hjt, hmod, hq⟩, rfl⟩), ?_⟩
            simp [approxAt_of_lt hj, hq₀, hq₁]
          · obtain ⟨B, hB, heB⟩ := (not_isNondecreasingList_iff_ratBox hlen).mp hnd
            exact ⟨B, Or.inr (Or.inl hB), heB⟩
        · obtain ⟨B, hB, heB⟩ := (hRsm_spec t L hlen).mp hsm
          exact ⟨B, Or.inl hB, heB⟩
      · rcases hB with hBsm | hBnd | ⟨⟨⟨j, σ, b⟩, q₀, q₁⟩, ⟨hjt, hmod, hq⟩, hB⟩
        · exact (hRsm_spec t L hlen).mpr ⟨B, hBsm, heval⟩
            (mem_supermartingaleApproxSet_iff.mpr ⟨hmem.1, hmem.2.1⟩)
        · exact (not_isNondecreasingList_iff_ratBox hlen).mpr ⟨B, hBnd, heval⟩ hmem.2.2.1
        · subst hB
          dsimp only at hjt hmod hq
          have hj : j < L.length := by omega
          simp only [evalRatBox_cons, evalRatBox_nil, evalRatBound_mk, Option.mem_def,
            Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true, true_and,
            approxAt_of_lt hj] at heval
          have hliM := (isLIBetting_iff.mp (hmem.2.2.2 L[j] (List.getElem_mem hj))) σ hmod
          have h1 : (q₀ : ℝ) < L[j] (σ ++ [b]) := heval.1 _ rfl
          have h2 : L[j] σ < (q₁ : ℝ) := heval.2 _ rfl
          have hqreal : (q₁ : ℝ) < (q₀ : ℝ) := Rat.cast_lt.mpr hq
          have hb_le : L[j] (σ ++ [b]) ≤ L[j] σ := by
            cases b <;> [exact (le_max_left _ _).trans hliM; exact (le_max_right _ _).trans hliM]
          linarith
  refine ⟨R', hR', fun l t L hlen ↦ ?_⟩
  have huni : muchgalePeriodClass l = ⋃ i < l, liBettingApproxSet l i := by
    ext M
    simp only [mem_muchgalePeriodClass_iff, Set.mem_iUnion, exists_prop, liBettingApproxSet,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, b, c, i, hi, hm⟩ ↦ ⟨i, hi, a, b, c, hm⟩,
      fun ⟨i, hi, a, b, c, hm⟩ ↦ ⟨a, b, c, i, hi, hm⟩⟩
  rw [huni]
  exact hR'spec l t L hlen

/-- Uniform $\Pi^0_1$ approximation property for `muchgalePeriodClass l`, with a single `REPred`
relation uniform across all `(l, t, B)`. -/
theorem isUniformPi01ApproxClass_muchgalePeriodClass (l : ℕ) :
    IsUniformPi01ApproxClass (muchgalePeriodClass l) := by
  obtain ⟨R, hR, hspec⟩ := exists_rePred_muchgalePeriodClass
  refine isUniformPi01ApproxClass_iff.mpr ⟨fun L hL ↦ ⟨hL.1, hL.2.1⟩,
    ⟨fun p ↦ R (l, p.1, p.2), Partrec.comp hR ((Computable.const l).pair Computable.id),
      fun t L hlen ↦ hspec l t L hlen⟩⟩

/-- Uniform `REPred` characterization for `muchgaleApproxClass l` uniformly in `(l, t, B)`. -/
theorem exists_rePred_muchgaleApproxClass :
    ∃ R : ℕ × ℕ × RatBox (ℕ × List Bool) → Prop, REPred R ∧
      ∀ (l t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
        (L ∉ muchgaleApproxClass l ↔
          ∃ B : RatBox (ℕ × List Bool), R (l, t, B) ∧ evalRatBox (approxAt L) B) := by
  obtain ⟨Rp, hRp, hRpspec⟩ := exists_rePred_muchgalePeriodClass
  have hRp' : REPred fun p : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) ↦
      Rp (p.2.1 + 1, p.2.2.1, p.2.2.2) :=
    Partrec.comp hRp
      ((Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd))
  obtain ⟨R', hR', hR'spec⟩ := exists_uniform_rePred_biUnion_lt
    (𝓜 := fun _ m ↦ muchgalePeriodClass (m + 1)) hRp'
    (fun l m _ t L hlen ↦ hRpspec (m + 1) t L hlen)
  have hRfin : REPred fun p : ℕ × ℕ × RatBox (ℕ × List Bool) ↦ R' (p.1 + 1, p.2.1, p.2.2) :=
    Partrec.comp hR' ((Primrec.succ.to_comp.comp Computable.fst).pair Computable.snd)
  refine ⟨_, hRfin, fun l t L hlen ↦ ?_⟩
  have huni : muchgaleApproxClass l = ⋃ m < l + 1, muchgalePeriodClass (m + 1) := by
    ext M
    simp only [mem_muchgaleApproxClass_iff, Finset.mem_Icc, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨m, ⟨h1, hm⟩, hM⟩ ↦ ⟨m - 1, by omega, by rwa [Nat.sub_add_cancel h1]⟩,
      fun ⟨m, hm, hM⟩ ↦ ⟨m + 1, ⟨by omega, by omega⟩, hM⟩⟩
  rw [huni]
  exact hR'spec (l + 1) t L hlen

/-- Uniform $\Pi^0_1$ approximation property for `muchgaleApproxClass l`. -/
theorem isUniformPi01ApproxClass_muchgaleApproxClass (l : ℕ) :
    IsUniformPi01ApproxClass (muchgaleApproxClass l) := by
  obtain ⟨R, hR, hspec⟩ := exists_rePred_muchgaleApproxClass
  refine isUniformPi01ApproxClass_iff.mpr ⟨fun L hL ↦ ?_,
    ⟨fun p ↦ R (l, p.1, p.2), Partrec.comp hR ((Computable.const l).pair Computable.id),
      fun t L hlen ↦ hspec l t L hlen⟩⟩
  obtain ⟨m, _, hLm⟩ := mem_muchgaleApproxClass_iff.mp hL
  exact ⟨hLm.1, hLm.2.1⟩

/-! ### 3. Closure properties, stage membership, and non-vacuity witnesses -/

/-- Subsequence closure of `muchgalePeriodClass l`. -/
theorem muchgalePeriodClass_of_sublist {l : ℕ} {L₁ L₂ : List (List Bool → ℝ)}
    (hne : L₁ ≠ []) (hsub : List.Sublist L₁ L₂) (h₂ : L₂ ∈ muchgalePeriodClass l) :
    L₁ ∈ muchgalePeriodClass l :=
  ⟨hne, fun M hM ↦ h₂.2.1 M (hsub.subset hM), h₂.2.2.1.sublist hsub,
    let ⟨i, hil, hi⟩ := h₂.2.2.2
    ⟨i, hil, fun M hM ↦ hi M (hsub.subset hM)⟩⟩

/-- Positive scale closure of `muchgalePeriodClass l`. -/
theorem muchgalePeriodClass_const_mul {l : ℕ} {L : List (List Bool → ℝ)}
    (hL : L ∈ muchgalePeriodClass l) {c : ℝ} (hc : 0 < c) :
    L.map (fun M σ ↦ c * M σ) ∈ muchgalePeriodClass l :=
  ⟨mt List.map_eq_nil_iff.mp hL.1,
    fun _ hM ↦ by
      obtain ⟨M, hM', rfl⟩ := List.mem_map.mp hM
      exact (hL.2.1 M hM').smul_of_nonneg hc.le,
    hL.2.2.1.const_mul hc.le,
    let ⟨i, hil, hi⟩ := hL.2.2.2
    ⟨i, hil, fun _ hM ↦ by
      obtain ⟨M, hM', rfl⟩ := List.mem_map.mp hM
      exact (hi M hM').const_mul hc.le⟩⟩

/-- Prefix-shift homogeneity of `muchgalePeriodClass l`. -/
theorem muchgalePeriodClass_shift {l : ℕ} {L : List (List Bool → ℝ)}
    (hL : L ∈ muchgalePeriodClass l) (ρ : List Bool) :
    L.map (fun M σ ↦ M (ρ ++ σ)) ∈ muchgalePeriodClass l := by
  obtain ⟨i, hil, hi⟩ := hL.2.2.2
  have hl : 0 < l := Nat.zero_lt_of_lt hil
  refine ⟨mt List.map_eq_nil_iff.mp hL.1,
    fun _ hM ↦ by
      obtain ⟨M, hM', rfl⟩ := List.mem_map.mp hM
      exact isSupermartingale_shift (hL.2.1 M hM') ρ,
    hL.2.2.1.shift ρ, (i + l - ρ.length % l) % l, Nat.mod_lt _ hl, fun _ hM ↦ ?_⟩
  obtain ⟨M, hM', rfl⟩ := List.mem_map.mp hM
  exact (hi M hM').shift hl ρ

/-- `muchgalePeriodClass l` is a supermartingale approximation class. -/
theorem isSupermartingaleClass_muchgalePeriodClass (l : ℕ) :
    IsSupermartingaleClass (muchgalePeriodClass l) :=
  isSupermartingaleClass_iff.mpr fun _ hL ↦ ⟨hL.1, hL.2.1⟩

/-- `muchgalePeriodClass l` is a nondecreasing approximation class. -/
theorem isNondecreasingClass_muchgalePeriodClass (l : ℕ) :
    IsNondecreasingClass (muchgalePeriodClass l) :=
  isNondecreasingClass_iff.mpr fun _ hL ↦ hL.2.2.1

/-- `muchgalePeriodClass l` is a homogeneous approximation class. -/
theorem isHomogeneousClass_muchgalePeriodClass (l : ℕ) :
    IsHomogeneousClass (muchgalePeriodClass l) :=
  isHomogeneousClass_iff.mpr fun _ hL ρ ↦ muchgalePeriodClass_shift hL ρ

/-- `muchgalePeriodClass l` is a scale-closed approximation class. -/
theorem isScaleClosedClass_muchgalePeriodClass (l : ℕ) :
    IsScaleClosedClass (muchgalePeriodClass l) :=
  isScaleClosedClass_iff.mpr fun _ hL _ hc ↦ muchgalePeriodClass_const_mul hL hc

/-- `muchgalePeriodClass l` is a subsequence-closed approximation class. -/
theorem isSubsequenceClosedClass_muchgalePeriodClass (l : ℕ) :
    IsSubsequenceClosedClass (muchgalePeriodClass l) :=
  isSubsequenceClosedClass_iff.mpr fun _ _ hne hsub h₂ ↦
    muchgalePeriodClass_of_sublist hne hsub h₂

/-- Subsequence closure of `muchgaleApproxClass l`. -/
theorem muchgaleApproxClass_of_sublist {l : ℕ} {L₁ L₂ : List (List Bool → ℝ)}
    (hne : L₁ ≠ []) (hsub : List.Sublist L₁ L₂) (h₂ : L₂ ∈ muchgaleApproxClass l) :
    L₁ ∈ muchgaleApproxClass l := by
  obtain ⟨m, hm, hLm⟩ := mem_muchgaleApproxClass_iff.mp h₂
  exact mem_muchgaleApproxClass_iff.mpr ⟨m, hm, muchgalePeriodClass_of_sublist hne hsub hLm⟩

/-- Positive scale closure of `muchgaleApproxClass l`. -/
theorem muchgaleApproxClass_const_mul {l : ℕ} {L : List (List Bool → ℝ)}
    (hL : L ∈ muchgaleApproxClass l) {c : ℝ} (hc : 0 < c) :
    L.map (fun M σ ↦ c * M σ) ∈ muchgaleApproxClass l := by
  obtain ⟨m, hm, hLm⟩ := mem_muchgaleApproxClass_iff.mp hL
  exact mem_muchgaleApproxClass_iff.mpr ⟨m, hm, muchgalePeriodClass_const_mul hLm hc⟩

/-- Prefix-shift homogeneity of `muchgaleApproxClass l`. -/
theorem muchgaleApproxClass_shift {l : ℕ} {L : List (List Bool → ℝ)}
    (hL : L ∈ muchgaleApproxClass l) (ρ : List Bool) :
    L.map (fun M σ ↦ M (ρ ++ σ)) ∈ muchgaleApproxClass l := by
  obtain ⟨m, hm, hLm⟩ := mem_muchgaleApproxClass_iff.mp hL
  exact mem_muchgaleApproxClass_iff.mpr ⟨m, hm, muchgalePeriodClass_shift hLm ρ⟩

/-- `muchgaleApproxClass l` is a supermartingale approximation class. -/
theorem isSupermartingaleClass_muchgaleApproxClass (l : ℕ) :
    IsSupermartingaleClass (muchgaleApproxClass l) :=
  isSupermartingaleClass_iff.mpr fun _ hL ↦
    let ⟨_, _, hLm⟩ := mem_muchgaleApproxClass_iff.mp hL
    ⟨hLm.1, hLm.2.1⟩

/-- `muchgaleApproxClass l` is a nondecreasing approximation class. -/
theorem isNondecreasingClass_muchgaleApproxClass (l : ℕ) :
    IsNondecreasingClass (muchgaleApproxClass l) :=
  isNondecreasingClass_iff.mpr fun _ hL ↦
    let ⟨_, _, hLm⟩ := mem_muchgaleApproxClass_iff.mp hL
    hLm.2.2.1

/-- `muchgaleApproxClass l` is a homogeneous approximation class. -/
theorem isHomogeneousClass_muchgaleApproxClass (l : ℕ) :
    IsHomogeneousClass (muchgaleApproxClass l) :=
  isHomogeneousClass_iff.mpr fun _ hL ρ ↦ muchgaleApproxClass_shift hL ρ

/-- `muchgaleApproxClass l` is a scale-closed approximation class. -/
theorem isScaleClosedClass_muchgaleApproxClass (l : ℕ) :
    IsScaleClosedClass (muchgaleApproxClass l) :=
  isScaleClosedClass_iff.mpr fun _ hL _ hc ↦ muchgaleApproxClass_const_mul hL hc

/-- `muchgaleApproxClass l` is a subsequence-closed approximation class. -/
theorem isSubsequenceClosedClass_muchgaleApproxClass (l : ℕ) :
    IsSubsequenceClosedClass (muchgaleApproxClass l) :=
  isSubsequenceClosedClass_iff.mpr fun _ _ hne hsub h₂ ↦
    muchgaleApproxClass_of_sublist hne hsub h₂

/-- Every finite prefix of rational `liStageRat l i e` approximations lies in
`muchgalePeriodClass l` whenever `i < l`. -/
theorem list_ofFn_liStageRat_mem_muchgalePeriodClass {l i : ℕ} (hil : i < l) (e s : ℕ) :
    (List.ofFn fun r : Fin (s + 1) ↦ fun σ ↦ (liStageRat l i e r.1 σ : ℝ)) ∈
      muchgalePeriodClass l := by
  refine ⟨by simp, fun M hM ↦ ?_,
    isNondecreasingList_ofFn_rat (fun σ ↦ monotone_liStageRat l i e σ) s,
    i, hil, fun M hM ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hM
    simp only [liStageRat_apply]; exact isSupermartingale_liSuperEnvelope l i _
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hM
    simp only [liStageRat_apply]; exact isLIBetting_liSuperEnvelope l i _

/-- Every finite prefix of rational `liStageRat l i e` approximations lies in
`muchgaleApproxClass l` whenever `i < l`. -/
theorem list_ofFn_liStageRat_mem_muchgaleApproxClass {l i : ℕ} (hil : i < l) (e s : ℕ) :
    (List.ofFn fun r : Fin (s + 1) ↦ fun σ ↦ (liStageRat l i e r.1 σ : ℝ)) ∈
      muchgaleApproxClass l :=
  mem_muchgaleApproxClass_iff.mpr
    ⟨l, Finset.mem_Icc.mpr ⟨hil.bot_lt, Nat.le_succ l⟩,
      list_ofFn_liStageRat_mem_muchgalePeriodClass hil e s⟩

/-- Non-vacuity and non-tautology witnesses for all approximation classes. -/
theorem exists_mem_and_not_mem_approxClasses (b : Bool) :
    ([fun _ ↦ (1 : ℝ)] ∈ singleSidedApproxClass b ∧
      [fun _ ↦ (1 : ℝ)] ∈ kastergaleApproxClass ∧
      [fun _ ↦ (1 : ℝ)] ∈ muchgalePeriodClass 1 ∧
      [fun _ ↦ (1 : ℝ)] ∈ muchgaleApproxClass 0) ∧
    ([fun _ ↦ (-1 : ℝ)] ∉ singleSidedApproxClass b ∧
      [fun _ ↦ (-1 : ℝ)] ∉ kastergaleApproxClass ∧
      [fun _ ↦ (-1 : ℝ)] ∉ muchgalePeriodClass 1 ∧
      [fun _ ↦ (-1 : ℝ)] ∉ muchgaleApproxClass 0) := by
  have hsm1 : IsSupermartingale (fun _ : List Bool ↦ (1 : ℝ)) :=
    (isMartingale_const (zero_le_one' ℝ)).isSupermartingale
  have hnd1 : IsNondecreasingList [fun _ : List Bool ↦ (1 : ℝ)] :=
    IsNondecreasingList.singleton _
  have hli1 : IsLIBetting 1 0 (fun _ : List Bool ↦ (1 : ℝ)) :=
    isLIBetting_iff.mpr fun _ _ ↦ by simp
  have hneg : ¬ IsSupermartingale (fun _ : List Bool ↦ (-1 : ℝ)) :=
    fun h ↦ by linarith [h.nonneg []]
  refine ⟨⟨mem_singleSidedApproxClass_iff.mpr ⟨by simp,
      fun M hM ↦ by rw [List.mem_singleton.mp hM]; exact ⟨hsm1, isISided_const b 1⟩, hnd1⟩,
    mem_kastergaleApproxClass_iff.mpr ⟨by simp,
      fun M hM ↦ by rw [List.mem_singleton.mp hM]; exact hsm1, hnd1,
      fun _ _ M hM ↦ by rw [List.mem_singleton.mp hM]⟩,
    ⟨by simp, fun M hM ↦ by rw [List.mem_singleton.mp hM]; exact hsm1, hnd1,
      0, by omega, fun M hM ↦ by rw [List.mem_singleton.mp hM]; exact hli1⟩,
    mem_muchgaleApproxClass_iff.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
      ⟨by simp, fun M hM ↦ by rw [List.mem_singleton.mp hM]; exact hsm1, hnd1,
        0, by omega, fun M hM ↦ by rw [List.mem_singleton.mp hM]; exact hli1⟩⟩⟩,
    ⟨fun h ↦ hneg ((mem_singleSidedApproxClass_iff.mp h).2.1 _ (by simp)).1,
      fun h ↦ hneg ((mem_kastergaleApproxClass_iff.mp h).2.1 _ (by simp)),
      fun h ↦ hneg (h.2.1 _ (by simp)), fun h ↦ by
        obtain ⟨m, _, hm⟩ := mem_muchgaleApproxClass_iff.mp h; exact hneg (hm.2.1 _ (by simp))⟩⟩

end Papers.arxiv_2112_14416

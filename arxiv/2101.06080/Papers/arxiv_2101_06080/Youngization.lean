module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Vershik, N. Tsilevich, "Ergodicity and
   totality of partitions associated with the RSK correspondence", arXiv:2101.06080,
   https://arxiv.org/abs/2101.06080. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2101_06080.Defs
import PaperLib.SetTheory.Descriptive.LusinNovikov

/-!
# Youngization, Vershik–Kerov Central Measure, and Basic Partition Properties

Formalization of Sections 2 and 3 (through the first part of Theorem 1) of A. M. Vershik and
N. V. Tsilevich, *Ergodicity and totality of partitions associated with the RSK correspondence*
(`arXiv:2101.06080`).

## Main results

* `Papers.«arxiv-2101.06080».measurable_youngization`,
  `Papers.«arxiv-2101.06080».measurableSet_tableauCylinder`,
  `Papers.«arxiv-2101.06080».instStandardBorelSpaceInfiniteYoungTableau`:
  Measurability of the youngization map and cylinder sets, and the standard Borel structure on
  `YoungDiagram.InfiniteYoungTableau`.
* `Papers.«arxiv-2101.06080».bernoulliMeasure_initSeg_eq`:
  Exact cylinder mass formula for finite initial segments under `bernoulliMeasure p`.
* `Papers.«arxiv-2101.06080».measurePreserving_youngization`,
  `Papers.«arxiv-2101.06080».bernoulliMeasure_preimage_tableauCylinder`,
  `Papers.«arxiv-2101.06080».isThomaCentralMeasure_thomaCentralMeasure`,
  `Papers.«arxiv-2101.06080».isCentralMeasure_thomaCentralMeasure`,
  `Papers.«arxiv-2101.06080».eq_thomaCentralMeasure_of_isThomaCentralMeasure`,
  `Papers.«arxiv-2101.06080».thomaCentralMeasure_supported_le_k_rows`:
  The Vershik–Kerov theorem showing that `youngization` pushes `bernoulliMeasure p` forward to the
  unique central measure `thomaCentralMeasure p` with Thoma parameters `(p, 0, 0)`, supported on
  tableaux with at most `k` rows.
* `Papers.«arxiv-2101.06080».youngCylRel_refines_bernoulliCylRel`,
  `Papers.«arxiv-2101.06080».bernoulliTailRel_refines_deFinettiRel`,
  `Papers.«arxiv-2101.06080».measurePreserving_wordTail`,
  `Papers.«arxiv-2101.06080».bernoulliMeasure_inter_initSeg_wordTail`,
  `Papers.«arxiv-2101.06080».youngCylRel_class_eq_coplacticClass`:
  Refinement relations among Bernoulli, de Finetti, and Young partitions, independence of the
  Bernoulli cylinder and tail partitions, and identification of Young cylinder classes with
  coplactic classes (first assertion of Theorem 1).

## Source correspondence

* Section 2: `measurable_youngization`, `measurePreserving_youngization`,
  `bernoulliMeasure_preimage_tableauCylinder`, `isThomaCentralMeasure_thomaCentralMeasure`,
  `eq_thomaCentralMeasure_of_isThomaCentralMeasure`, `thomaCentralMeasure_supported_le_k_rows`.
* Section 3: `youngCylRel_refines_bernoulliCylRel`, `bernoulliTailRel_refines_deFinettiRel`,
  `measurePreserving_wordTail`, `bernoulliMeasure_inter_initSeg_wordTail`,
  `youngCylRel_class_eq_coplacticClass`.
-/

public section

namespace Papers.arxiv_2101_06080

open MeasureTheory

/-! ### Measurability and standard Borel structure on infinite Young tableaux -/

/-- Evaluation of an infinite Young tableau at level `n` is measurable. -/
lemma measurable_infiniteYoungTableau_eval (n : ℕ) :
    Measurable (fun T : YoungDiagram.InfiniteYoungTableau ↦ T n) :=
  (measurable_pi_apply n).comp (comap_measurable fun T : YoungDiagram.InfiniteYoungTableau ↦
    fun m ↦ T m)

/-- The youngization map `π : (ℕ → Fin k) → YoungDiagram.InfiniteYoungTableau` is measurable. -/
lemma measurable_youngization {k : ℕ} : Measurable (youngization (α := Fin k)) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (youngization (α := Fin k))
    (MeasurableSpace.comap (fun T : YoungDiagram.InfiniteYoungTableau ↦ fun n ↦ T n)
      (inferInstance : MeasurableSpace (ℕ → YoungDiagram))) ≤
      (inferInstance : MeasurableSpace (ℕ → Fin k))
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  refine measurable_pi_iff.mpr fun n ↦ ?_
  have hcomp : (fun x : ℕ → Fin k ↦ youngization x n) =
      (fun v : Fin n → Fin k ↦ rskShape (List.ofFn v)) ∘ (fun x (i : Fin n) ↦ x i.val) := by
    ext x
    simp [initSeg_def]
  change Measurable (fun x : ℕ → Fin k ↦ youngization x n)
  rw [hcomp]
  exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)

/-- Every finite-path cylinder set `tableauCylinder γ` is measurable. -/
lemma measurableSet_tableauCylinder {μ : YoungDiagram} (γ : YoungDiagram.LatticeChain μ) :
    MeasurableSet (tableauCylinder γ) := by
  have heq : tableauCylinder γ =
      ⋂ i : Fin (μ.card + 1), (fun T : YoungDiagram.InfiniteYoungTableau ↦ T i.val) ⁻¹' {γ i} := by
    ext T
    simp [mem_tableauCylinder_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (measurable_infiniteYoungTableau_eval i.val) MeasurableSet.of_discrete

/-- `YoungDiagram.InfiniteYoungTableau` is a standard Borel space. -/
scoped instance instStandardBorelSpaceInfiniteYoungTableau :
    StandardBorelSpace YoungDiagram.InfiniteYoungTableau := by
  let f : YoungDiagram.InfiniteYoungTableau → (ℕ → YoungDiagram) := fun T n ↦ T n
  have hf_inj : Function.Injective f := fun T₁ T₂ h ↦ DFunLike.ext _ _ (congrFun h)
  have hf_meas : Measurable f := comap_measurable f
  have hrange : Set.range f =
      {g : ℕ → YoungDiagram | g 0 = ⊥} ∩
        ⋂ n : ℕ, ({g : ℕ → YoungDiagram | g n ≤ g (n + 1)} ∩
          {g : ℕ → YoungDiagram | (g (n + 1)).card = (g n).card + 1}) := by
    ext g
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨T, rfl⟩
      exact ⟨T.apply_zero, fun n ↦ ⟨T.step_le n, T.step_card n⟩⟩
    · rintro ⟨h0, hstep⟩
      refine ⟨⟨g, h0, fun n ↦ (hstep n).1, fun n ↦ (hstep n).2⟩, ?_⟩
      rfl
  have hrange_meas : MeasurableSet (Set.range f) := by
    rw [hrange]
    have h0 : MeasurableSet {g : ℕ → YoungDiagram | g 0 = ⊥} :=
      (MeasurableSet.of_discrete (s := {(⊥ : YoungDiagram)})).preimage
        (measurable_pi_apply (0 : ℕ))
    refine h0.inter (MeasurableSet.iInter fun n ↦ ?_)
    have hpair : Measurable (fun g : ℕ → YoungDiagram ↦ (g n, g (n + 1))) :=
      (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
    have hle : MeasurableSet {g : ℕ → YoungDiagram | g n ≤ g (n + 1)} :=
      (MeasurableSet.of_discrete (s := {p : YoungDiagram × YoungDiagram | p.1 ≤ p.2})).preimage
        hpair
    have hcard : MeasurableSet {g : ℕ → YoungDiagram | (g (n + 1)).card = (g n).card + 1} :=
      (MeasurableSet.of_discrete
        (s := {p : YoungDiagram × YoungDiagram | p.2.card = p.1.card + 1})).preimage hpair
    exact hle.inter hcard
  have hf_emb : MeasurableEmbedding f := by
    refine ⟨hf_inj, hf_meas, fun s hs ↦ ?_⟩
    rcases hs with ⟨t, ht, rfl⟩
    rw [Set.image_preimage_eq_inter_range]
    exact ht.inter hrange_meas
  exact hf_emb.standardBorel

/-! ### Bernoulli cylinder mass formula -/

private lemma initSeg_eq_set_pi {k : ℕ} {n : ℕ} {w : List (Fin k)} (hw : w.length = n) :
    {x : ℕ → Fin k | initSeg x n = w} =
      Set.pi (Finset.range n : Set ℕ)
        (fun i ↦ if h : i < w.length then {w[i]} else Set.univ) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · intro hx i hi
    have hi' : i < w.length := hw.symm ▸ hi
    simp only [hi', ↓reduceDIte, Set.mem_singleton_iff]
    have hget := congrArg (fun l : List (Fin k) ↦ l[i]?) hx
    simp only [initSeg_def, List.getElem?_ofFn, hi, ↓reduceDIte,
      List.getElem?_eq_getElem hi'] at hget
    exact Option.some.inj hget
  · intro hx
    apply List.ext_getElem
    · rw [length_initSeg, hw]
    · intro i hi hi'
      rw [getElem_initSeg]
      have hin : i < n := by rwa [length_initSeg] at hi
      have hxi := hx i hin
      simpa [hi'] using hxi

/-- Every Bernoulli cylinder set `{x | initSeg x n = w}` is measurable. -/
lemma measurableSet_initSeg_eq {k : ℕ} (n : ℕ) (w : List (Fin k)) :
    MeasurableSet {x : ℕ → Fin k | initSeg x n = w} := by
  by_cases hw : w.length = n
  · rw [initSeg_eq_set_pi hw]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete
  · have hemp : {x : ℕ → Fin k | initSeg x n = w} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hw (by rw [← hx, length_initSeg])
    rw [hemp]
    exact MeasurableSet.empty

private lemma list_prod_map_eq_prod_pow_count {k : ℕ} (p : Fin k → ℝ) (w : List (Fin k)) :
    (w.map p).prod = ∏ a : Fin k, p a ^ w.count a := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rw [← Finset.mul_prod_erase Finset.univ (fun a : Fin k ↦ p a ^ (b :: ws).count a)
      (Finset.mem_univ b)]
    rw [← Finset.mul_prod_erase Finset.univ (fun a : Fin k ↦ p a ^ ws.count a)
      (Finset.mem_univ b)]
    have hcount_b : (b :: ws).count b = ws.count b + 1 := by simp
    have hprod_ne : ∏ a ∈ Finset.univ.erase b, p a ^ (b :: ws).count a =
        ∏ a ∈ Finset.univ.erase b, p a ^ ws.count a := by
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have hab : b ≠ a := (Finset.mem_erase.mp ha).1.symm
      simp [hab]
    rw [hcount_b, hprod_ne, pow_succ']
    ring

private lemma prod_getElem_eq_prod_pow_count {k : ℕ} (p : Fin k → ℝ) (w : List (Fin k)) :
    (∏ i ∈ Finset.range w.length, if h : i < w.length then p (w[i]'h) else 1) =
      ∏ a : Fin k, p a ^ w.count a := by
  rw [← list_prod_map_eq_prod_pow_count]
  have hmap : w.map p = List.ofFn (fun i : Fin w.length ↦ p w[i]) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp
  rw [hmap, List.prod_ofFn,
    ← Fin.prod_univ_eq_prod_range (fun i ↦ if h : i < w.length then p (w[i]'h) else 1) w.length]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

/-- Exact cylinder mass formula for finite initial segments under the Bernoulli product measure. -/
lemma bernoulliMeasure_initSeg_eq {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    (w : List (Fin k)) :
    bernoulliMeasure p {x | initSeg x w.length = w} =
      ENNReal.ofReal (∏ a : Fin k, p a ^ w.count a) := by
  have hprob : IsProbabilityMeasure (bernoulliSingleMeasure p) :=
    isProbabilityMeasure_bernoulliSingleMeasure hp
  rw [initSeg_eq_set_pi rfl, bernoulliMeasure_def,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ bernoulliSingleMeasure p)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hterm : (∏ i ∈ Finset.range w.length,
      bernoulliSingleMeasure p (if h : i < w.length then {w[i]} else Set.univ)) =
      ∏ i ∈ Finset.range w.length,
        ENNReal.ofReal (if h : i < w.length then p (w[i]'h) else 1) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : i < w.length := Finset.mem_range.mp hi
    simp [hi', bernoulliSingleMeasure_singleton]
  rw [hterm, ← ENNReal.ofReal_prod_of_nonneg]
  · rw [prod_getElem_eq_prod_pow_count]
  · intro i _
    split_ifs with h
    · exact hp.nonneg _
    · exact zero_le_one

private lemma bernoulliMeasure_initSeg_ne_zero {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    (w : List (Fin k)) : bernoulliMeasure p {x | initSeg x w.length = w} ≠ 0 := by
  rw [bernoulliMeasure_initSeg_eq hp w]
  exact (ENNReal.ofReal_pos.mpr
    (Finset.prod_pos fun a _ ↦ pow_pos (hp.pos a) _)).ne'

private lemma bernoulliMeasure_initSeg_ne_top {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    (w : List (Fin k)) : bernoulliMeasure p {x | initSeg x w.length = w} ≠ ⊤ := by
  rw [bernoulliMeasure_initSeg_eq hp w]
  exact ENNReal.ofReal_ne_top

/-! ### Vershik–Kerov theorem: youngization pushes Bernoulli measure to Thoma central measure -/

private lemma stepCell_equivLatticeChain {lam : YoungDiagram}
    (t : TauCeti.StandardYoungTableau lam) (i : Fin lam.card) :
    (TauCeti.StandardYoungTableau.equivLatticeChain lam t).stepCell i =
      (t.toTableau.symm i : ℕ × ℕ) := by
  set γ := TauCeti.StandardYoungTableau.equivLatticeChain lam t
  set c : ℕ × ℕ := (t.toTableau.symm i : ℕ × ℕ)
  have hc_mem : c ∈ lam := (YoungDiagram.mem_cells c).mp (t.toTableau.symm i).2
  have ht_apply : (t ⟨c, hc_mem⟩) = i := by
    change t.toTableau (t.toTableau.symm i) = i
    simp
  have hmem_succ : c ∈ γ i.succ := by
    rw [TauCeti.StandardYoungTableau.equivLatticeChain_apply,
      TauCeti.StandardYoungTableau.mem_subdiagramAt]
    exact ⟨hc_mem, by rw [ht_apply]; exact Nat.lt_succ_self i.val⟩
  have hnotMem_cast : c ∉ γ i.castSucc := by
    rw [TauCeti.StandardYoungTableau.equivLatticeChain_apply,
      TauCeti.StandardYoungTableau.mem_subdiagramAt]
    rintro ⟨_, hlt⟩
    rw [ht_apply] at hlt
    exact lt_irrefl _ hlt
  rcases (γ.mem_succ_iff i).mp hmem_succ with h | h
  · exact absurd h hnotMem_cast
  · exact h.symm

private lemma rowLen_latticeChain_eq_count_take {lam : YoungDiagram}
    (γ : YoungDiagram.LatticeChain lam) (m : ℕ) (hm : m ≤ lam.card) (r : ℕ) :
    (γ ⟨m, Nat.lt_succ_of_le hm⟩).rowLen r =
      (((TauCeti.StandardYoungTableau.equivLatticeChain lam).symm γ).rowWord.take m).count r := by
  set t := (TauCeti.StandardYoungTableau.equivLatticeChain lam).symm γ
  have hγ : γ = TauCeti.StandardYoungTableau.equivLatticeChain lam t := by simp [t]
  induction m with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (lam.card + 1)) = 0 := rfl
    rw [h0, γ.apply_zero, YoungDiagram.rowLen_bot]
    simp
  | succ m ih =>
    have hm' : m < lam.card := Nat.lt_of_succ_le hm
    have hstep_eq : γ ⟨m + 1, Nat.lt_succ_of_le hm⟩ =
        (γ ⟨m, Nat.lt_succ_of_le hm'.le⟩).addCell (γ.stepCell ⟨m, hm'⟩) := by
      simpa using (γ.addCell_stepCell ⟨m, hm'⟩).symm
    have hadd : (γ ⟨m, Nat.lt_succ_of_le hm'.le⟩).IsAddable (γ.stepCell ⟨m, hm'⟩) := by
      simpa using γ.isAddable_stepCell ⟨m, hm'⟩
    rw [hstep_eq, hadd.rowLen_addCell, ih hm'.le]
    have htake : t.rowWord.take (m + 1) =
        t.rowWord.take m ++ [t.rowWord[m]'(by rw [t.length_rowWord]; exact hm')] := by
      rw [List.take_add_one]
      simp [List.getElem?_eq_getElem (by rw [t.length_rowWord]; exact hm' : m < t.rowWord.length)]
    have hcell_fst : (γ.stepCell ⟨m, hm'⟩).1 =
        t.rowWord[m]'(by rw [t.length_rowWord]; exact hm') := by
      rw [hγ, stepCell_equivLatticeChain,
        TauCeti.StandardYoungTableau.getElem_rowWord, TauCeti.YoungTableau.rowIndex_def]
    rw [htake, List.count_append, List.count_singleton, hcell_fst]
    simp only [beq_iff_eq]
    split_ifs <;> omega

private lemma take_rskQWord_initSeg {α : Type*} [LinearOrder α] (x : ℕ → α) {m n : ℕ}
    (hmn : m ≤ n) : (rskQWord (initSeg x n)).take m = rskQWord (initSeg x m) := by
  have hseg : initSeg x n = initSeg x m ++ List.ofFn (fun i : Fin (n - m) ↦ x (m + i)) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi _
      simp only [getElem_initSeg, List.getElem_append, length_initSeg]
      split_ifs with him
      · simp
      · simp only [List.getElem_ofFn]; congr 1; omega
  have hpref : rskQWord (initSeg x m) <+: rskQWord (initSeg x n) := by
    rw [hseg, rskQWord_def, rskQWord_def]
    exact TauCeti.robinsonSchensted_snd_prefix_append _ _
  rcases hpref with ⟨rest, hrest⟩
  have hlen : (rskQWord (initSeg x m)).length = m := by
    rw [length_rskQWord, length_initSeg]
  rw [← hrest, List.take_left' hlen]

/-- Preimage characterization of a finite-path cylinder under `youngization` in terms of the RSK
recording lattice word. -/
lemma mem_preimage_tableauCylinder_iff {k : ℕ} {lam : YoungDiagram}
    (γ : YoungDiagram.LatticeChain lam) (x : ℕ → Fin k) :
    x ∈ youngization ⁻¹' tableauCylinder γ ↔
      rskQWord (initSeg x lam.card) =
        ((TauCeti.StandardYoungTableau.equivLatticeChain lam).symm γ).rowWord := by
  set t := (TauCeti.StandardYoungTableau.equivLatticeChain lam).symm γ
  constructor
  · intro hx
    rw [Set.mem_preimage, mem_tableauCylinder_iff] at hx
    have hlen : (rskQWord (initSeg x lam.card)).length = t.rowWord.length := by
      simp [t.length_rowWord]
    apply List.ext_getElem hlen
    intro i hi hi'
    have hi_card : i < lam.card := by simpa using hi
    have hdiff_x : ∀ r, (rskShape (initSeg x (i + 1))).rowLen r =
        (rskShape (initSeg x i)).rowLen r +
          if (rskQWord (initSeg x lam.card))[i]'hi = r then 1 else 0 := by
      intro r
      rw [rowLen_rskShape_eq_count, rowLen_rskShape_eq_count,
        ← take_rskQWord_initSeg x (Nat.succ_le_of_lt hi_card),
        ← take_rskQWord_initSeg x hi_card.le,
        List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
        List.count_append, List.count_singleton]
      simp only [beq_iff_eq]
    have hdiff_t : ∀ r, (γ ⟨i + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hi_card)⟩).rowLen r =
        (γ ⟨i, Nat.lt_succ_of_le hi_card.le⟩).rowLen r +
          if t.rowWord[i]'hi' = r then 1 else 0 := by
      intro r
      rw [rowLen_latticeChain_eq_count_take γ (i + 1) (Nat.succ_le_of_lt hi_card) r,
        rowLen_latticeChain_eq_count_take γ i hi_card.le r,
        List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
        List.count_append, List.count_singleton]
      simp only [beq_iff_eq]
    have hx_i : rskShape (initSeg x i) = γ ⟨i, Nat.lt_succ_of_le hi_card.le⟩ := by
      simpa [youngization_apply] using hx ⟨i, Nat.lt_succ_of_le hi_card.le⟩
    have hx_i1 : rskShape (initSeg x (i + 1)) =
        γ ⟨i + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hi_card)⟩ := by
      simpa [youngization_apply] using hx ⟨i + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hi_card)⟩
    have h1 := hdiff_x (t.rowWord[i]'hi')
    have h2 := hdiff_t (t.rowWord[i]'hi')
    rw [hx_i, hx_i1] at h1
    simp only [↓reduceIte] at h2
    split_ifs at h1 with hEq
    · exact hEq
    · omega
  · intro hq
    rw [Set.mem_preimage, mem_tableauCylinder_iff]
    intro i
    apply YoungDiagram.rowLen_injective
    funext r
    have hi_le : i.val ≤ lam.card := Nat.lt_succ_iff.mp i.isLt
    rw [youngization_apply, rowLen_rskShape_eq_count, ← take_rskQWord_initSeg x hi_le, hq]
    exact (rowLen_latticeChain_eq_count_take γ i.val hi_le r).symm

private lemma count_rowsReadingWord {α : Type*} [BEq α] (P : List (List α)) (a : α) :
    (TauCeti.rowsReadingWord P).count a = P.flatten.count a := by
  induction P with
  | nil => simp [TauCeti.rowsReadingWord_nil]
  | cons R Ps ih =>
    rw [TauCeti.rowsReadingWord_cons, List.flatten_cons, List.count_append, List.count_append,
      List.count_reverse, ih]

private lemma length_getD_toRows {k : ℕ} {lam : YoungDiagram} (P : TauCeti.BoundedSSYT k lam)
    (i : ℕ) : ((TauCeti.BoundedSSYT.toRows P).getD i []).length = lam.rowLen i := by
  by_cases hi : i < (TauCeti.BoundedSSYT.toRows P).length
  · rw [List.getD_eq_getElem _ _ hi, TauCeti.BoundedSSYT.getElem_toRows P i hi, List.length_ofFn]
  · rw [List.getD_eq_default _ _ (not_lt.mp hi), List.length_nil]
    rw [TauCeti.BoundedSSYT.length_toRows] at hi
    symm
    by_contra hne
    have hpos : 0 < lam.rowLen i := Nat.pos_of_ne_zero hne
    have hmem : (i, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
    exact hi (YoungDiagram.mem_iff_lt_colLen.mp hmem)

/-- Vershik–Kerov cylinder formula: the Bernoulli measure of the preimage of any finite-path
cylinder `tableauCylinder γ` equals the Schur polynomial evaluation `s_λ(p_1, ..., p_k)`. -/
theorem bernoulliMeasure_preimage_tableauCylinder {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) {lam : YoungDiagram} (γ : YoungDiagram.LatticeChain lam) :
    bernoulliMeasure p (youngization ⁻¹' tableauCylinder γ) =
      ENNReal.ofReal (MvPolynomial.eval p (TauCeti.diagramSchurPoly k ℝ lam)) := by
  set t := (TauCeti.StandardYoungTableau.equivLatticeChain lam).symm γ
  let wOf : TauCeti.BoundedSSYT k lam → List (Fin k) := fun P ↦
    TauCeti.robinsonSchenstedEquiv.symm
      ⟨(TauCeti.BoundedSSYT.toRows P, t.rowWord),
        TauCeti.BoundedSSYT.isTableauRows_toRows P,
        t.isLatticeWord_rowWord,
        fun i ↦ by rw [length_getD_toRows, t.count_rowWord]⟩
  have hrsk_wOf : ∀ P : TauCeti.BoundedSSYT k lam,
      TauCeti.robinsonSchensted (wOf P) = (TauCeti.BoundedSSYT.toRows P, t.rowWord) := by
    intro P
    have h := congrArg Subtype.val (TauCeti.robinsonSchenstedEquiv.apply_symm_apply
      ⟨(TauCeti.BoundedSSYT.toRows P, t.rowWord),
        TauCeti.BoundedSSYT.isTableauRows_toRows P,
        t.isLatticeWord_rowWord,
        fun i ↦ by rw [length_getD_toRows, t.count_rowWord]⟩)
    rw [TauCeti.robinsonSchenstedEquiv_apply_coe] at h
    exact h
  have hlen_wOf : ∀ P : TauCeti.BoundedSSYT k lam, (wOf P).length = lam.card := by
    intro P
    have h1 : (rskQWord (wOf P)).length = (wOf P).length := length_rskQWord (wOf P)
    have h2 : rskQWord (wOf P) = t.rowWord := by rw [rskQWord_def, hrsk_wOf]
    rw [h2, t.length_rowWord] at h1
    exact h1.symm
  have hwOf_inj : Function.Injective wOf := by
    intro P₁ P₂ h
    apply TauCeti.BoundedSSYT.toRows_injective
    have h1 := congrArg Prod.fst (hrsk_wOf P₁)
    have h2 := congrArg Prod.fst (hrsk_wOf P₂)
    rw [h] at h1
    exact h1.symm.trans h2
  have hpre : youngization ⁻¹' tableauCylinder γ =
      ⋃ P ∈ (Finset.univ : Finset (TauCeti.BoundedSSYT k lam)),
        {x : ℕ → Fin k | initSeg x lam.card = wOf P} := by
    ext x
    simp only [mem_preimage_tableauCylinder_iff, Set.mem_iUnion, Finset.mem_univ,
      exists_true_left, Set.mem_ofPred_eq]
    constructor
    · intro hq
      have hshape : rskShape (initSeg x lam.card) = lam := by
        apply YoungDiagram.rowLen_injective
        funext i
        rw [rowLen_rskShape_eq_count, hq, t.count_rowWord]
      have hrows : (rskP (initSeg x lam.card)).map List.length = lam.rowLens := by
        rw [← rowLens_rskShape, hshape]
      let P : TauCeti.BoundedSSYT k lam :=
        TauCeti.BoundedSSYT.ofRows (isTableauRows_rskP (initSeg x lam.card)) hrows
      refine ⟨P, TauCeti.robinsonSchensted_injective ?_⟩
      rw [hrsk_wOf P, TauCeti.BoundedSSYT.toRows_ofRows]
      exact Prod.ext (rskP_def _).symm (by rw [← rskQWord_def, hq])
    · rintro ⟨P, hxP⟩
      rw [hxP, rskQWord_def, hrsk_wOf]
  rw [hpre, measure_biUnion_finset]
  · have hterm : ∀ P : TauCeti.BoundedSSYT k lam,
        bernoulliMeasure p {x : ℕ → Fin k | initSeg x lam.card = wOf P} =
          ENNReal.ofReal (∏ a : Fin k, p a ^ TauCeti.BoundedSSYT.weight P a) := by
      intro P
      rw [← hlen_wOf P, bernoulliMeasure_initSeg_eq hp (wOf P)]
      congr 1
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      congr 1
      have hperm : (rskP (wOf P)).flatten.Perm (wOf P) := flatten_rskP_perm (wOf P)
      rw [← hperm.count_eq, rskP_def, hrsk_wOf, ← count_rowsReadingWord,
        ← TauCeti.BoundedSSYT.readingWord_def, TauCeti.BoundedSSYT.count_readingWord]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun P _ ↦
      Finset.prod_nonneg fun a _ ↦ pow_nonneg (hp.nonneg a) _),
      TauCeti.eval_diagramSchurPoly]
  · intro P₁ _ P₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hwOf_inj (hx₁.symm.trans hx₂))
  · intro P _
    exact measurableSet_initSeg_eq lam.card (wOf P)

/-- `thomaCentralMeasure p` satisfies `IsThomaCentralMeasure p`. -/
theorem isThomaCentralMeasure_thomaCentralMeasure {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) :
    IsThomaCentralMeasure p (thomaCentralMeasure p) := by
  rw [isThomaCentralMeasure_iff]
  have hprob : IsProbabilityMeasure (bernoulliMeasure p) :=
    isProbabilityMeasure_bernoulliMeasure hp
  refine ⟨?_, fun lam γ ↦ ?_⟩
  · rw [thomaCentralMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff measurable_youngization.aemeasurable).mpr hprob
  · rw [thomaCentralMeasure_def,
      Measure.map_apply measurable_youngization (measurableSet_tableauCylinder γ)]
    exact bernoulliMeasure_preimage_tableauCylinder hp γ

/-- `thomaCentralMeasure p` is a central measure on `YoungDiagram.InfiniteYoungTableau`. -/
theorem isCentralMeasure_thomaCentralMeasure {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) :
    IsCentralMeasure (thomaCentralMeasure p) :=
  (isThomaCentralMeasure_thomaCentralMeasure hp).isCentralMeasure

/-- Uniqueness of the Thoma `(p, 0, 0)` central measure on `YoungDiagram.InfiniteYoungTableau`. -/
theorem eq_thomaCentralMeasure_of_isThomaCentralMeasure {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) {μ : Measure YoungDiagram.InfiniteYoungTableau}
    (hμ : IsThomaCentralMeasure p μ) :
    μ = thomaCentralMeasure p := by
  let C : Set (Set YoungDiagram.InfiniteYoungTableau) :=
    {∅} ∪ {s | ∃ (lam : YoungDiagram) (γ : YoungDiagram.LatticeChain lam),
      s = tableauCylinder γ}
  have hgen : (instMeasurableSpaceInfiniteYoungTableau :
      MeasurableSpace YoungDiagram.InfiniteYoungTableau) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change MeasurableSpace.comap (fun T : YoungDiagram.InfiniteYoungTableau ↦ fun n ↦ T n)
        MeasurableSpace.pi ≤ MeasurableSpace.generateFrom C
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun n ↦ ?_
      rw [MeasurableSpace.comap_comp]
      intro s hs
      rcases hs with ⟨A, _, rfl⟩
      change MeasurableSet[MeasurableSpace.generateFrom C]
        ((fun T : YoungDiagram.InfiniteYoungTableau ↦ T n) ⁻¹' A)
      have hpre : (fun T : YoungDiagram.InfiniteYoungTableau ↦ T n) ⁻¹' A =
          ⋃ lam : A, {T : YoungDiagram.InfiniteYoungTableau | T n = lam.1} := by
        ext T
        simp
      rw [hpre]
      refine MeasurableSet.iUnion fun lam ↦ ?_
      by_cases hcard : lam.1.card = n
      · have hcyl : {T : YoungDiagram.InfiniteYoungTableau | T n = lam.1} =
            ⋃ γ : YoungDiagram.LatticeChain lam.1, tableauCylinder γ := by
          ext T
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_tableauCylinder_iff]
          constructor
          · intro hTn
            refine ⟨⟨fun i ↦ T i.val, T.apply_zero, ?_, fun i ↦ T.step_le i.val,
              fun i ↦ T.step_card i.val⟩, fun _ ↦ rfl⟩
            simpa [hcard] using hTn
          · rintro ⟨γ, hγ⟩
            have hlast := hγ (Fin.last lam.1.card)
            simpa [hcard, γ.apply_last] using hlast
        rw [hcyl]
        exact MeasurableSet.iUnion fun γ ↦
          MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨lam.1, γ, rfl⟩)
      · have hemp : {T : YoungDiagram.InfiniteYoungTableau | T n = lam.1} = ∅ := by
          ext T
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hTn
          exact hcard (by rw [← hTn, T.card_apply])
        rw [hemp]
        exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom C)
    · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
      rcases hs with rfl | ⟨_, γ, rfl⟩
      · exact MeasurableSet.empty
      · exact measurableSet_tableauCylinder γ
  have hpi : IsPiSystem C := by
    intro s₁ hs₁ s₂ hs₂ hne
    rcases hne with ⟨T, hT₁, hT₂⟩
    rcases hs₁ with rfl | ⟨lam₁, γ₁, rfl⟩
    · exact absurd hT₁ (Set.notMem_empty T)
    rcases hs₂ with rfl | ⟨lam₂, γ₂, rfl⟩
    · exact absurd hT₂ (Set.notMem_empty T)
    rw [mem_tableauCylinder_iff] at hT₁ hT₂
    rcases le_total lam₁.card lam₂.card with hle | hle
    · have hsub : tableauCylinder γ₂ ⊆ tableauCylinder γ₁ := by
        intro T' hT'
        rw [mem_tableauCylinder_iff] at hT' ⊢
        intro i
        have hi₂ : i.val < lam₂.card + 1 := Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hle 1)
        calc
          T' i.val = γ₂ ⟨i.val, hi₂⟩ := hT' ⟨i.val, hi₂⟩
          _ = T i.val := (hT₂ ⟨i.val, hi₂⟩).symm
          _ = γ₁ i := hT₁ i
      rw [Set.inter_eq_right.mpr hsub]
      exact Or.inr ⟨lam₂, γ₂, rfl⟩
    · have hsub : tableauCylinder γ₁ ⊆ tableauCylinder γ₂ := by
        intro T' hT'
        rw [mem_tableauCylinder_iff] at hT' ⊢
        intro i
        have hi₁ : i.val < lam₁.card + 1 := Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hle 1)
        calc
          T' i.val = γ₁ ⟨i.val, hi₁⟩ := hT' ⟨i.val, hi₁⟩
          _ = T i.val := (hT₁ ⟨i.val, hi₁⟩).symm
          _ = γ₂ i := hT₂ i
      rw [Set.inter_eq_left.mpr hsub]
      exact Or.inr ⟨lam₁, γ₁, rfl⟩
  have hthoma := isThomaCentralMeasure_thomaCentralMeasure hp
  rw [isThomaCentralMeasure_iff] at hμ hthoma
  have hprob_μ : IsProbabilityMeasure μ := hμ.1
  have hprob_th : IsProbabilityMeasure (thomaCentralMeasure p) := hthoma.1
  refine ext_of_generate_finite C hgen hpi (fun s hs ↦ ?_) (by simp)
  rcases hs with rfl | ⟨lam, γ, rfl⟩
  · simp
  · rw [hμ.2 lam γ, hthoma.2 lam γ]

/-- Vershik–Kerov homomorphism theorem: the youngization map is measure-preserving from
`(ℕ → Fin k, bernoulliMeasure p)` to `(YoungDiagram.InfiniteYoungTableau, μ)` for any central
measure `μ` with Thoma parameters `(p, 0, 0)`. -/
theorem measurePreserving_youngization_of_isThomaCentralMeasure {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) {μ : Measure YoungDiagram.InfiniteYoungTableau}
    (hμ : IsThomaCentralMeasure p μ) :
    MeasurePreserving (youngization (α := Fin k)) (bernoulliMeasure p) μ :=
  ⟨measurable_youngization, (thomaCentralMeasure_def p).symm.trans
    (eq_thomaCentralMeasure_of_isThomaCentralMeasure hp hμ).symm⟩

/-- The youngization map is measure-preserving from `(ℕ → Fin k, bernoulliMeasure p)` to
`(YoungDiagram.InfiniteYoungTableau, thomaCentralMeasure p)`. -/
theorem measurePreserving_youngization {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) :
    MeasurePreserving (youngization (α := Fin k)) (bernoulliMeasure p)
      (thomaCentralMeasure p) :=
  measurePreserving_youngization_of_isThomaCentralMeasure hp
    (isThomaCentralMeasure_thomaCentralMeasure hp)

/-- The Thoma `(p, 0, 0)` central measure on `YoungDiagram.InfiniteYoungTableau` is supported on
infinite tableaux with at most `k` rows. -/
theorem thomaCentralMeasure_supported_le_k_rows {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) :
    thomaCentralMeasure p {T | ∀ n, (T n).colLen 0 ≤ k} = 1 := by
  have hprob : IsProbabilityMeasure (bernoulliMeasure p) :=
    isProbabilityMeasure_bernoulliMeasure hp
  have hS_meas :
      MeasurableSet {T : YoungDiagram.InfiniteYoungTableau | ∀ n, (T n).colLen 0 ≤ k} := by
    have heq : {T : YoungDiagram.InfiniteYoungTableau | ∀ n, (T n).colLen 0 ≤ k} =
        ⋂ n : ℕ, (fun T : YoungDiagram.InfiniteYoungTableau ↦ T n) ⁻¹'
          {lam : YoungDiagram | lam.colLen 0 ≤ k} := by
      ext T
      simp
    rw [heq]
    exact MeasurableSet.iInter fun n ↦
      (measurable_infiniteYoungTableau_eval n) MeasurableSet.of_discrete
  have hpre :
      youngization ⁻¹' {T : YoungDiagram.InfiniteYoungTableau | ∀ n, (T n).colLen 0 ≤ k} =
        (Set.univ : Set (ℕ → Fin k)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true, youngization_apply]
    intro n
    exact colLen_zero_rskShape_le (initSeg x n)
  rw [thomaCentralMeasure_def, Measure.map_apply measurable_youngization hS_meas, hpre,
    measure_univ]

/-! ### Section 3 partition properties and Theorem 1 (first assertion) -/

/-- The Bernoulli cylinder partition `σ_n` refines the Young cylinder partition `\bar{ξ}_n`
(`\bar{ξ}_n ≺ σ_n`). -/
lemma youngCylRel_refines_bernoulliCylRel {k : ℕ} (n : ℕ) :
    Refines (youngCylRel (α := Fin k) n) (bernoulliCylRel n) := by
  rw [refines_iff]
  intro x y h
  rw [bernoulliCylRel_iff] at h
  rw [youngCylRel_iff_rskQWord, h]

/-- The de Finetti partition `ζ_n` refines the Bernoulli tail partition `τ_n` (`τ_n ≺ ζ_n`). -/
lemma bernoulliTailRel_refines_deFinettiRel {k : ℕ} (n : ℕ) :
    Refines (bernoulliTailRel (α := Fin k) n) (deFinettiRel n) := by
  rw [refines_iff]
  intro x y h
  rw [deFinettiRel_iff] at h
  rw [bernoulliTailRel_iff]
  exact h.1

/-- The `n`-step shift `wordTail · n` is measurable. -/
lemma measurable_wordTail {k : ℕ} (n : ℕ) :
    Measurable (fun x : ℕ → Fin k ↦ wordTail x n) :=
  measurable_pi_iff.mpr fun i ↦ by
    simpa [wordTail_apply] using measurable_pi_apply (X := fun _ : ℕ ↦ Fin k) (n + i)

/-- The `n`-step shift `wordTail · n` preserves `bernoulliMeasure p`. -/
lemma measurePreserving_wordTail {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) (n : ℕ) :
    MeasurePreserving (fun x : ℕ → Fin k ↦ wordTail x n)
      (bernoulliMeasure p) (bernoulliMeasure p) := by
  have hprob : IsProbabilityMeasure (bernoulliSingleMeasure p) :=
    isProbabilityMeasure_bernoulliSingleMeasure hp
  refine ⟨measurable_wordTail n, ?_⟩
  rw [bernoulliMeasure_def]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ bernoulliSingleMeasure p) fun s t ht ↦ ?_
  have hpre : (fun x : ℕ → Fin k ↦ wordTail x n) ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi ((s.image (n + ·) : Finset ℕ) : Set ℕ) (fun j ↦ t (j - n)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, wordTail_apply, Finset.mem_image]
    constructor
    · rintro hx j ⟨i, hi, rfl⟩
      simpa [Nat.add_sub_cancel_left] using hx i hi
    · intro hx i hi
      simpa [Nat.add_sub_cancel_left] using hx (n + i) ⟨i, hi, rfl⟩
  rw [Measure.map_apply (measurable_wordTail n) (MeasurableSet.pi (Finset.countable_toSet _)
    fun i _ ↦ ht i), hpre,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ bernoulliSingleMeasure p) (fun j _ ↦ ht (j - n)),
    Finset.prod_image (fun a _ b _ h ↦ Nat.add_left_cancel h)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Independence of the Bernoulli cylinder partition `σ_n` and tail partition `τ_n` under
`bernoulliMeasure p`. -/
theorem bernoulliMeasure_inter_initSeg_wordTail {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) {n : ℕ} {w : List (Fin k)} (hw : w.length = n)
    {B : Set (ℕ → Fin k)} (hB : MeasurableSet B) :
    bernoulliMeasure p ({x | initSeg x n = w} ∩ (fun x ↦ wordTail x n) ⁻¹' B) =
      bernoulliMeasure p {x | initSeg x n = w} * bernoulliMeasure p B := by
  have hprob : IsProbabilityMeasure (bernoulliSingleMeasure p) :=
    isProbabilityMeasure_bernoulliSingleMeasure hp
  set A : Set (ℕ → Fin k) := {x | initSeg x n = w}
  set c : ENNReal := bernoulliMeasure p A
  have hc0 : c ≠ 0 := by
    simpa [c, A, hw] using bernoulliMeasure_initSeg_ne_zero hp w
  have hc_top : c ≠ ⊤ := by
    simpa [c, A, hw] using bernoulliMeasure_initSeg_ne_top hp w
  let ν : Measure (ℕ → Fin k) :=
    c⁻¹ • ((bernoulliMeasure p).restrict A).map (fun x ↦ wordTail x n)
  have hν_eq : ν = bernoulliMeasure p := by
    rw [bernoulliMeasure_def]
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ bernoulliSingleMeasure p) fun s t ht ↦ ?_
    have hrect_meas : MeasurableSet (Set.pi (s : Set ℕ) t) :=
      MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ ht i
    have hdisj : Disjoint (Finset.range n) (s.image (n + ·)) := by
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      rw [Finset.mem_range] at hj₁
      rcases Finset.mem_image.mp hj₂ with ⟨i, _, rfl⟩
      omega
    have hinter : ((fun x : ℕ → Fin k ↦ wordTail x n) ⁻¹' Set.pi (s : Set ℕ) t) ∩ A =
        Set.pi ((Finset.range n ∪ s.image (n + ·) : Finset ℕ) : Set ℕ)
          (fun j ↦ if h : j < w.length then {w[j]} else t (j - n)) := by
      ext x
      rw [Set.mem_inter_iff, show A = _ from initSeg_eq_set_pi hw]
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_union, Finset.mem_range,
        Finset.mem_image, wordTail_apply]
      constructor
      · rintro ⟨hx_tail, hx_init⟩ j (hj | ⟨i, hi, rfl⟩)
        · have hjw : j < w.length := hw.symm ▸ hj
          simpa [hjw] using hx_init j hj
        · have hnot : ¬ (n + i < w.length) := by omega
          simpa [hnot, Nat.add_sub_cancel_left] using hx_tail i hi
      · intro hx
        refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
        · have hnot : ¬ (n + i < w.length) := by omega
          simpa [hnot, Nat.add_sub_cancel_left] using hx (n + i) (Or.inr ⟨i, hi, rfl⟩)
        · have hjw : j < w.length := hw.symm ▸ hj
          simpa [hjw] using hx j (Or.inl hj)
    have hA_eq : c = ∏ j ∈ Finset.range n,
        bernoulliSingleMeasure p (if h : j < w.length then {w[j]} else Set.univ) := by
      simp only [c, A, initSeg_eq_set_pi hw, bernoulliMeasure_def]
      exact Measure.infinitePi_pi (μ := fun _ : ℕ ↦ bernoulliSingleMeasure p)
        (fun _ _ ↦ MeasurableSet.of_discrete)
    have hmap_val : ((bernoulliMeasure p).restrict A).map (fun x ↦ wordTail x n)
        (Set.pi (s : Set ℕ) t) = c * ∏ i ∈ s, bernoulliSingleMeasure p (t i) := by
      rw [Measure.map_apply (measurable_wordTail n) hrect_meas,
        Measure.restrict_apply ((measurable_wordTail n) hrect_meas), hinter, bernoulliMeasure_def,
        Measure.infinitePi_pi (μ := fun _ : ℕ ↦ bernoulliSingleMeasure p) (fun j _ ↦ by
          split_ifs
          · exact MeasurableSet.of_discrete
          · exact ht (j - n)),
        Finset.prod_union hdisj, hA_eq]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjw : j < w.length := hw.symm ▸ Finset.mem_range.mp hj
        simp [hjw]
      · rw [Finset.prod_image (fun a _ b _ h ↦ Nat.add_left_cancel h)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hnot : ¬ (n + i < w.length) := by omega
        simp [hnot]
    simp only [ν, smul_apply, smul_eq_mul, hmap_val, ← mul_assoc,
      ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
  have hB_eq := congrArg (fun m : Measure (ℕ → Fin k) ↦ c * m B) hν_eq
  simp only [ν, smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hc0 hc_top, one_mul] at hB_eq
  rw [Measure.map_apply (measurable_wordTail n) hB,
    Measure.restrict_apply ((measurable_wordTail n) hB), Set.inter_comm] at hB_eq
  exact hB_eq

/-- The equivalence class of `x` in the Young cylinder partition `\bar{ξ}_n` consists of all
infinite words whose initial segment of length `n` lies in the coplactic class of `Q([x]_n)`. -/
theorem youngCylRel_class_eq_coplacticClass {k : ℕ} (n : ℕ) (x : ℕ → Fin k) :
    {y | youngCylRel n x y} =
      {y | initSeg y n ∈ coplacticClass (rskQTableau (initSeg x n)) n} := by
  ext y
  simp only [Set.mem_ofPred_eq, youngCylRel_iff_rskQWord, mem_coplacticClass_iff, length_initSeg,
    true_and, rowWord_rskQTableau, eq_comm]

end Papers.arxiv_2101_06080

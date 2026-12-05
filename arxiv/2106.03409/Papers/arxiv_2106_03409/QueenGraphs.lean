module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuel Florentin Olariu, Cristian
   Frasinaru, "Improving Lower Bounds for Equitable Chromatic Number", arXiv:2106.03409,
   https://arxiv.org/abs/2106.03409. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03409.BackgroundModels
public import Papers.arxiv_2106_03409.BoundsAndMethod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Queen's Graphs and Joint Non-Vacuity of the Two-Stage Method (`arXiv:2106.03409v1`)

Formalization of Section 4.2 (Tables 1–2, `queen k_k`) of Emanuel Florentin Olariu and
Cristian Frăsinaru, *"Improving Lower Bounds for Equitable Chromatic Number"*
(`arXiv:2106.03409v1`), on `SimpleGraph` under standard Lean axioms:

* `maxEquitableClassCard_queenGraphFin_le`: row-clique upper bound `β_=(Q_{k,k}) ≤ k`.
* `le_equitableChromaticNumber_queenGraphFin`: Lemma 3 lower bound `k ≤ χ_=(Q_{k,k})` for `1 ≤ k`.
* `equitableChromaticNumber_queenGraphFin_of_coprime_six`: exact evaluation `χ_=(Q_{k,k}) = k` and
  `β_=(Q_{k,k}) = k` for `1 ≤ k` with `Nat.Coprime k 6` (covering `k = 5, 7, 11, 13`, including
  `queen13_13` in Table 1).
* `joint_non_vacuity_two_stage_method`: joint non-vacuity and attainment across all 12 ILP/LP
  model structures in `Defs.lean` on the non-bipartite 25-vertex queen's graph `queenGraphFin 5`.
-/

public section

namespace Papers.arxiv_2106_03409

open scoped Finset
open SimpleGraph

/-- Every equitable color class of `queenGraphFin k` has cardinality at most `k`, since each of
the `k` rows is a clique. -/
theorem maxEquitableClassCard_queenGraphFin_le (k : ℕ) :
    (queenGraphFin k).maxEquitableClassCard ≤ k := by
  rw [maxEquitableClassCard_def]
  refine csSup_le' ?_
  rintro b ⟨p, c, _, i, rfl⟩
  have hinj : Set.InjOn Prod.fst (c.fiber i : Set (Fin k × Fin k)) := fun u hu v hv hrow ↦ by
    by_contra hne
    have hadj : (queenGraphFin k).Adj u v := by
      rw [Combinatorics.Chessboard.queenGraphFin_adj,
        Combinatorics.Chessboard.queenAdj_iff_sub_or_add]
      dsimp only
      refine ⟨fun h ↦ hne (Prod.ext (Fin.ext ?_) (Fin.ext ?_)),
        Or.inl (by exact_mod_cast congrArg Fin.val hrow)⟩
      · exact_mod_cast (Prod.mk.inj h).1
      · exact_mod_cast (Prod.mk.inj h).2
    exact c.valid hadj (((c.mem_fiber i u).mp hu).trans ((c.mem_fiber i v).mp hv).symm)
  exact (Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
    (by simp)

/-- **Lemma 3 lower bound on `Q_{k,k}` (`Section 4.2`, Table 2)**: on `k^2` vertices with
`β_=(Q_{k,k}) ≤ k`, Lemma 3 yields `χ_=(Q_{k,k}) ≥ ⌈k^2 / k⌉ = k`. -/
theorem le_equitableChromaticNumber_queenGraphFin {k : ℕ} (hk : 1 ≤ k) :
    k ≤ (queenGraphFin k).equitableChromaticNumber.toNat := by
  have : Nonempty (Fin k × Fin k) := ⟨⟨⟨0, hk⟩, ⟨0, hk⟩⟩⟩
  have hceil := ((queenGraphFin k).ceil_div_le_equitableChromaticNumber_of_ub fun p c hc i ↦
    Int.ofNat_le.mpr ((card_fiber_le_maxEquitableClassCard hc i).trans
      (maxEquitableClassCard_queenGraphFin_le k))).2
  have hk_qpos : (0 : ℚ) < (k : ℚ) := by positivity
  have hdiv : (Fintype.card (Fin k × Fin k) : ℚ) / (k : ℚ) = (k : ℚ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_div_cancel_right₀ _ hk_qpos.ne']
  rw [Int.cast_natCast, hdiv, Int.ceil_natCast] at hceil
  exact Int.ofNat_le.mp hceil

private lemma nat_eq_of_int_dvd_sub {k a b : ℕ} (hk : 1 ≤ k) (ha : a < k) (hb : b < k)
    (hdvd : (k : ℤ) ∣ (a : ℤ) - (b : ℤ)) : a = b := by
  obtain ⟨q, hq⟩ := hdvd
  have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
  rcases lt_trichotomy q 0 with hneg | rfl | hpos
  · have : (k : ℤ) * q ≤ (k : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · omega
  · have : (k : ℤ) * 1 ≤ (k : ℤ) * q := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

private lemma dvd_of_int_dvd_mul_coprime {k m : ℕ} {z : ℤ} (hcop : Nat.Coprime k m)
    (hdvd : (k : ℤ) ∣ (m : ℤ) * z) : (k : ℤ) ∣ z := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast] at hdvd
  rw [Int.ofNat_dvd_left]
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma add_two_mul_rowOf_mod {k i y : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    ((i + k - (2 * y) % k) % k + 2 * y) % k = i := by
  have hrem : (2 * y) % k < k := Nat.mod_lt _ hk
  have h1 : ((i + k - (2 * y) % k) % k + 2 * y) % k =
      ((i + k - (2 * y) % k) + (2 * y) % k) % k := by simp [Nat.add_mod]
  rw [h1, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma queenGraphFin_cyclic_injective {k a b c d : ℕ} (hk : 1 ≤ k)
    (hcop : Nat.Coprime k 6) (ha : a < k) (hb : b < k) (hc : c < k) (hd : d < k)
    (hmod : (a + 2 * b) % k = (c + 2 * d) % k)
    (hadj : a = c ∨ b = d ∨ (a : ℤ) - b = (c : ℤ) - d ∨ (a : ℤ) + b = (c : ℤ) + d) :
    a = c ∧ b = d := by
  have hdvd : (k : ℤ) ∣ ((a : ℤ) + 2 * (b : ℤ)) - ((c : ℤ) + 2 * (d : ℤ)) :=
    Int.dvd_of_emod_eq_zero (by rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero]; exact_mod_cast hmod)
  have hcop2 : Nat.Coprime k 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 6)
  have hcop3 : Nat.Coprime k 3 := hcop.coprime_dvd_right (by decide : 3 ∣ 6)
  rcases hadj with h1 | h2 | h3 | h4
  · refine ⟨h1, nat_eq_of_int_dvd_sub hk hb hd (dvd_of_int_dvd_mul_coprime hcop2 ?_)⟩
    have heq : ((a : ℤ) + 2 * (b : ℤ)) - ((c : ℤ) + 2 * (d : ℤ)) =
        (2 : ℕ) * ((b : ℤ) - (d : ℤ)) := by subst h1; push_cast; ring
    rwa [heq] at hdvd
  · refine ⟨nat_eq_of_int_dvd_sub hk ha hc ?_, h2⟩
    have heq : ((a : ℤ) + 2 * (b : ℤ)) - ((c : ℤ) + 2 * (d : ℤ)) =
        (a : ℤ) - (c : ℤ) := by subst h2; ring
    rwa [heq] at hdvd
  · have hbd : b = d := nat_eq_of_int_dvd_sub hk hb hd (dvd_of_int_dvd_mul_coprime hcop3 (by
      have heq : ((a : ℤ) + 2 * (b : ℤ)) - ((c : ℤ) + 2 * (d : ℤ)) =
          (3 : ℕ) * ((b : ℤ) - (d : ℤ)) := by push_cast; linarith
      rwa [heq] at hdvd))
    exact ⟨by omega, hbd⟩
  · have hbd : b = d := nat_eq_of_int_dvd_sub hk hb hd (by
      have heq : ((a : ℤ) + 2 * (b : ℤ)) - ((c : ℤ) + 2 * (d : ℤ)) =
          (b : ℤ) - (d : ℤ) := by linarith
      rwa [heq] at hdvd)
    exact ⟨by omega, hbd⟩

/-- **Exact equitable chromatic number and class size of `Q_{k,k}` for `Nat.Coprime k 6`**
(`Section 4.2`, Tables 1–2, covering `k = 5, 7, 11, 13` including `queen13_13`): the cyclic
Latin-knight coloring `(r, c) ↦ (r + 2c) mod k` partitions `Q_{k,k}` into `k` independent sets
of size `k`, so `χ_=(Q_{k,k}) = k` and `β_=(Q_{k,k}) = k`. -/
theorem equitableChromaticNumber_queenGraphFin_of_coprime_six {k : ℕ} (hk : 1 ≤ k)
    (hcop : Nat.Coprime k 6) :
    (queenGraphFin k).equitableChromaticNumber = k ∧
      (queenGraphFin k).maxEquitableClassCard = k := by
  have : Nonempty (Fin k × Fin k) := ⟨⟨⟨0, hk⟩, ⟨0, hk⟩⟩⟩
  let col : Fin k × Fin k → Fin k := fun u ↦ ⟨(u.1.1 + 2 * u.2.1) % k, Nat.mod_lt _ hk⟩
  let c : (queenGraphFin k).Coloring (Fin k) := Coloring.mk col fun {u v} hadj heq ↦ by
    rw [Combinatorics.Chessboard.queenGraphFin_adj,
      Combinatorics.Chessboard.queenAdj_iff_sub_or_add] at hadj
    dsimp only at hadj
    have hadj' : u.1.1 = v.1.1 ∨ u.2.1 = v.2.1 ∨
        (u.1.1 : ℤ) - (u.2.1 : ℤ) = (v.1.1 : ℤ) - (v.2.1 : ℤ) ∨
        (u.1.1 : ℤ) + (u.2.1 : ℤ) = (v.1.1 : ℤ) + (v.2.1 : ℤ) := by
      rcases hadj.2 with h1 | h2 | h3 | h4
      · exact Or.inl (by exact_mod_cast h1)
      · exact Or.inr (Or.inl (by exact_mod_cast h2))
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    obtain ⟨hr, hc⟩ := queenGraphFin_cyclic_injective hk hcop u.1.2 u.2.2 v.1.2 v.2.2
      (congrArg Fin.val heq) hadj'
    exact hadj.1 (by simp [hr, hc])
  have hfib_card : ∀ i : Fin k, #(c.fiber i) = k := fun i ↦ by
    let rowOf : Fin k → Fin k := fun c₀ ↦ ⟨(i.1 + k - (2 * c₀.1) % k) % k, Nat.mod_lt _ hk⟩
    let emb : Fin k ↪ Fin k × Fin k := ⟨fun c₀ ↦ (rowOf c₀, c₀), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hset : c.fiber i = (Finset.univ : Finset (Fin k)).map emb := by
      ext ⟨r, c₀⟩
      simp only [Coloring.mem_fiber, Finset.mem_map, Finset.mem_univ, true_and, emb]
      refine ⟨fun hcol ↦ ⟨c₀, Prod.ext (Fin.ext ?_) rfl⟩, ?_⟩
      · exact (queenGraphFin_cyclic_injective hk hcop r.2 c₀.2 (rowOf c₀).2 c₀.2
          ((congrArg Fin.val hcol).trans (add_two_mul_rowOf_mod hk i.2).symm)
          (Or.inr (Or.inl rfl))).1.symm
      · rintro ⟨c₁, hpair⟩
        obtain ⟨hr, hc1⟩ := Prod.mk.inj hpair
        subst hc1
        rw [← hr]
        ext
        exact add_two_mul_rowOf_mod hk i.2
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hc_eq : c.IsEquitable := Coloring.isEquitableColoring_iff_isEquitable.mp
    fun i j ↦ by rw [hfib_card i, hfib_card j]; omega
  have hχ_eq : (queenGraphFin k).equitableChromaticNumber = k := le_antisymm
    (EquitablyColorable.equitableChromaticNumber_le ⟨c, hc_eq⟩)
    ((Nat.cast_le.mpr (le_equitableChromaticNumber_queenGraphFin hk)).trans
      (queenGraphFin k).coe_toNat_equitableChromaticNumber.le)
  refine ⟨hχ_eq, ?_⟩
  rw [maxEquitableClassCard_eq_ceil_div, hχ_eq, ENat.toNat_natCast]
  calc (Fintype.card (Fin k × Fin k) + k - 1) / k
      = (k * k + (k - 1)) / k := by rw [Fintype.card_prod, Fintype.card_fin]; congr 1; omega
    _ = k + (k - 1) / k := by rw [add_comm, Nat.add_mul_div_right _ _ hk, add_comm]
    _ = k := by rw [Nat.div_eq_of_lt (by omega), add_zero]

/-- **Joint intended-domain non-vacuity across all 12 models (`Section 4`)**: on the
non-bipartite 25-vertex queen's graph `queenGraphFin 5`, the default Stage-1 parameters
`k₀ = 3`, `k = Δ(G) + 1`, `M = ⌈25 / 3⌉ = 9`, and `q = (0, 0)` are jointly consistent:
every one of the 12 integer and continuous model structures in `Defs.lean` is inhabited and
attains its sharp bound (`χ(G)` or `β_=(G) = 5`), Stage 1 lifts the lower bound from `3` to `5`,
and Stage 2 certifies `χ_=(queenGraphFin 5) = 5` via both `(M2P)` and `(M2)`. -/
theorem joint_non_vacuity_two_stage_method :
    let G := queenGraphFin 5
    let k := G.maxDegree + 1
    let q : Fin 5 × Fin 5 := (0, 0)
    Fintype.card (Fin 5 × Fin 5) = 25 ∧
      ¬ G.IsBipartite ∧
      ((3 : ℕ) : ℕ∞) ≤ G.equitableChromaticNumber ∧
      G.equitableChromaticNumber.toNat ≤ k ∧
      ⌈(Fintype.card (Fin 5 × Fin 5) : ℚ) / (3 : ℚ)⌉ = 9 ∧
      Nonempty (AsgnEquitableSol G 5) ∧
      Nonempty (RepGCPSol G) ∧
      (∃ sol : RepGCPRepairedSol G, ∑ v, sol.x v v = (G.chromaticNumber.toNat : ℤ)) ∧
      Nonempty (SetCoverEquitableSol G 5) ∧
      (∃ sol : PartialOrderGCPSol G k (by omega) q, sol.gcpObj = (G.chromaticNumber.toNat : ℤ)) ∧
      Nonempty (M1PSol G 5 (by decide)) ∧
      Nonempty (M1PReducedSol G 5 (by decide)) ∧
      (∃ sol : M1Sol G k (by omega) 9, sol.obj = 5) ∧
      Nonempty (M1RelaxedSol G k (by omega) 9) ∧
      (∃ sol : M2Sol G k 9, sol.obj (by omega) = 5) ∧
      Nonempty (M2RelaxedSol G k 9) ∧
      Nonempty (M2PSol G 5) ∧
      max 3 ⌈(Fintype.card (Fin 5 × Fin 5) : ℚ) / (5 : ℚ)⌉.toNat = 5 ∧
      Nonempty (M2Sol G 5 ⌈(Fintype.card (Fin 5 × Fin 5) : ℚ) / (5 : ℚ)⌉) ∧
      G.equitableChromaticNumber = 5 := by
  intro G k q
  obtain ⟨hχ5, hβ5⟩ :=
    equitableChromaticNumber_queenGraphFin_of_coprime_six (k := 5) (by decide) (by decide)
  have hcard : Fintype.card (Fin 5 × Fin 5) = 25 := by decide
  have hnb : ¬ G.IsBipartite := by
    rintro ⟨c⟩
    have h01 : c (0, 0) ≠ c (0, 1) := c.valid (show G.Adj (0, 0) (0, 1) by decide)
    have h02 : c (0, 0) ≠ c (0, 2) := c.valid (show G.Adj (0, 0) (0, 2) by decide)
    have h12 : c (0, 1) ≠ c (0, 2) := c.valid (show G.Adj (0, 1) (0, 2) by decide)
    have h01v : (c (0, 0)).val ≠ (c (0, 1)).val := Fin.val_ne_of_ne h01
    have h02v : (c (0, 0)).val ≠ (c (0, 2)).val := Fin.val_ne_of_ne h02
    have h12v : (c (0, 1)).val ≠ (c (0, 2)).val := Fin.val_ne_of_ne h12
    omega
  have h3le : ((3 : ℕ) : ℕ∞) ≤ G.equitableChromaticNumber := by rw [hχ5]; decide
  have hχle_k : G.equitableChromaticNumber.toNat ≤ k :=
    G.toNat_equitableChromaticNumber_le_maxDegree_add_one
  have hceil9 : ⌈(Fintype.card (Fin 5 × Fin 5) : ℚ) / (3 : ℚ)⌉ = 9 := by rw [hcard]; norm_num
  have hceil5 : ⌈(Fintype.card (Fin 5 × Fin 5) : ℚ) / (5 : ℚ)⌉ = 5 := by rw [hcard]; norm_num
  have hEq5 : G.EquitablyColorable 5 := by
    have h := G.equitablyColorable_toNat_equitableChromaticNumber
    rwa [hχ5, ENat.toNat_natCast] at h
  have h5le_k : 5 ≤ k := by
    have h := hχle_k
    rwa [hχ5, ENat.toNat_natCast] at h
  have hM9 : ⌈(Fintype.card (Fin 5 × Fin 5) : ℚ) / ((3 : ℕ) : ℚ)⌉ ≤ (9 : ℤ) := by
    simpa using hceil9.le
  obtain ⟨solM1, hobjM1⟩ := exists_m1Sol_obj_eq_maxEquitableClassCard (M := 9) (by omega)
    (by decide) h3le hM9 hχle_k
  obtain ⟨solM2, hobjM2⟩ := exists_m2Sol_obj_eq_maxEquitableClassCard (M := 9) (by omega) hχle_k
    (by decide) h3le hM9
  refine ⟨hcard, hnb, h3le, hχle_k, hceil9,
    (nonempty_asgnEquitableSol_iff_equitablyColorable (by decide) (by rw [hcard]; decide)).mpr hEq5,
    nonempty_repGCPSol G,
    exists_repGCPRepairedSol_sum_diag_eq_chromaticNumber,
    EquitablyColorable.nonempty_setCoverEquitableSol (by decide) hEq5,
    exists_partialOrderGCPSol_obj_eq_chromaticNumber (by omega) (hEq5.colorable.mono h5le_k) q,
    (nonempty_m1pSol_iff_equitablyColorable G 5 (by decide)).mpr hEq5,
    (nonempty_m1pReducedSol_iff_equitablyColorable G 5 (by decide)).mpr hEq5,
    ⟨solM1, hobjM1.trans (by exact_mod_cast hβ5)⟩,
    ⟨solM1.toRelaxed⟩,
    ⟨solM2, hobjM2.trans (by exact_mod_cast hβ5)⟩,
    ⟨solM2.toRelaxed⟩,
    (nonempty_m2pSol_iff_equitablyColorable (by decide)).mpr hEq5,
    by rw [hceil5]; decide,
    nonempty_m2Sol_self_bigM_of_equitablyColorable (by decide) hEq5,
    hχ5⟩

end Papers.arxiv_2106_03409

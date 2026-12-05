module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nart Shalqini, "N-sociable Heronian
   Triangles", arXiv:2112.05517 (v1), https://arxiv.org/abs/2112.05517. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.HeronianTriangle
public import Mathlib.Data.List.Rotate

/-!
# $N$-Sociable Heronian Cycles: Definitions, Core Invariants, and Divisibility Bounds

This module formalizes the foundational definitions and structural results of Nart Shalqini,
*$N$-sociable Heronian Triangles* (`arXiv:2112.05517v1`, Pi Mu Epsilon Journal, Vol. 15, No. 5,
pp. 303–309, 2021):

* **Canonical triangles**: the amicable pair $u = (9, 12, 15)$ and $v = (3, 25, 26)$, the equable
  triangle $w = (9, 10, 17)$, and the auxiliary triangles $(3, 4, 5)$, $(5, 5, 8)$,
  $(3, 865, 866)$, $(51, 68, 85)$, and $(17, 25, 26)$.
* **$n$-sociable Heronian cycles**: `IsSociableCycle L` formalizes a cyclic list
  $H_1, \dots, H_n$ of Heronian triangles in which at least one triangle is not equable and
  $A(H_i) = p(H_{i+1 \bmod n})$ for every index $i$, together with cyclic rotation equivalence
  `IsCycleRotated` and cyclic congruence `IsCycleCongruent`.
* **Lemma 1**: `exists_area_lt_perimeter_of_isSociableCycle` shows that every
  $n$-sociable Heronian cycle contains a triangle with $A < p$.
* **Lemma 2**: `perimeter_dvd_area_sq_of_mem_isSociableCycle` and
  `area_sq_eq_perimeter_mul_half_sortedSub_prod` prove that for any triangle in an $n$-sociable
  cycle, $p \mid A^2$ with quotient $A^2 / p = x y z / 2 \in \mathbb{N}$.
* **Theorem 1**: `sortedSubC_dvd_two_pow_mul_add_pow` proves that the largest
  sorted semiperimeter difference $z$ divides $2^{2^n} (x + y)^{2^n - 1}$.
* **Lemma 3**: `sortedSubA_le_three_and_sortedSubB_le_nine` proves that any
  Heronian triangle with $A < p$ satisfies $x \le 3$ and $y \le 9$.

## Main declarations

* `Papers.arxiv_2112_05517.triNineTwelveFifteen`,
  `Papers.arxiv_2112_05517.triThreeTwentyFiveTwentySix`,
  `Papers.arxiv_2112_05517.triNineTenSeventeen`,
  `Papers.arxiv_2112_05517.triThreeFourFive`,
  `Papers.arxiv_2112_05517.triFiveFiveEight`,
  `Papers.arxiv_2112_05517.triThreeEightSixFiveEightSixSix`: canonical Heronian triangles
  appearing in the classification.
* `Papers.arxiv_2112_05517.IsSociableCycle`,
  `Papers.arxiv_2112_05517.IsCycleRotated`,
  `Papers.arxiv_2112_05517.IsCycleCongruent`: $n$-sociable Heronian cycles and cyclic
  equivalences.
* `Papers.arxiv_2112_05517.exists_area_lt_perimeter_of_isSociableCycle`: Lemma 1.
* `Papers.arxiv_2112_05517.perimeter_dvd_area_sq_of_mem_isSociableCycle`,
  `Papers.arxiv_2112_05517.area_sq_eq_perimeter_mul_half_sortedSub_prod`: Lemma 2.
* `Papers.arxiv_2112_05517.sortedSubC_dvd_two_pow_mul_add_pow`: Theorem 1.
* `Papers.arxiv_2112_05517.sortedSubA_le_three_and_sortedSubB_le_nine`: Lemma 3.

## Source correspondence

* `thepaper.tex:43-45` (Definition): `IsSociableCycle`, `IsCycleRotated`, `IsCycleCongruent`.
* `thepaper.tex:57` (Amicable pair): `triNineTwelveFifteen`, `triThreeTwentyFiveTwentySix`,
  `areAmicable_triNineTwelveFifteen_triThreeTwentyFiveTwentySix`.
* `thepaper.tex:59-64` (`\label{lm1}`, Lemma 1): `exists_area_lt_perimeter_of_isSociableCycle`.
* `thepaper.tex:66-76` (`\label{lm2}`, Lemma 2): `two_dvd_sortedSub_prod_of_mem_isSociableCycle`,
  `perimeter_dvd_area_sq_of_mem_isSociableCycle`, `area_sq_eq_perimeter_mul_half_sortedSub_prod`.
* `thepaper.tex:78-98` (`\label{thm1}`, Theorem 1): `sortedSubC_dvd_two_pow_mul_add_pow`.
* `thepaper.tex:100-105` (`\label{lm3}`, Lemma 3): `sortedSubA_le_three_and_sortedSubB_le_nine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_05517

open EuclideanGeometry

/-! ### Canonical Heronian triangles in the paper -/

/-- The Heronian triangle $u = (9, 12, 15)$ with area $54$ and perimeter $36$. -/
def triNineTwelveFifteen : HeronianTriangle where
  a := 9
  b := 12
  c := 15
  area := 54
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  area_pos := by decide
  a_lt_b_add_c := by decide
  b_lt_a_add_c := by decide
  c_lt_a_add_b := by decide
  heron_eq := by decide

/-- The Heronian triangle $v = (3, 25, 26)$ with area $36$ and perimeter $54$. -/
def triThreeTwentyFiveTwentySix : HeronianTriangle where
  a := 3
  b := 25
  c := 26
  area := 36
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  area_pos := by decide
  a_lt_b_add_c := by decide
  b_lt_a_add_c := by decide
  c_lt_a_add_b := by decide
  heron_eq := by decide

/-- The equable Heronian triangle $w = (9, 10, 17)$ with area and perimeter $36$. -/
def triNineTenSeventeen : HeronianTriangle := HeronianTriangle.equableTriNineTenSeventeen

/-- The Heronian triangle $(3, 4, 5)$ with area $6$ and perimeter $12$. -/
def triThreeFourFive : HeronianTriangle where
  a := 3
  b := 4
  c := 5
  area := 6
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  area_pos := by decide
  a_lt_b_add_c := by decide
  b_lt_a_add_c := by decide
  c_lt_a_add_b := by decide
  heron_eq := by decide

/-- The Heronian triangle $(5, 5, 8)$ with area $12$ and perimeter $18$. -/
def triFiveFiveEight : HeronianTriangle where
  a := 5
  b := 5
  c := 8
  area := 12
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  area_pos := by decide
  a_lt_b_add_c := by decide
  b_lt_a_add_c := by decide
  c_lt_a_add_b := by decide
  heron_eq := by decide

/-- The Heronian triangle $(3, 865, 866)$ with area $1224$ and perimeter $1734$. -/
def triThreeEightSixFiveEightSixSix : HeronianTriangle where
  a := 3
  b := 865
  c := 866
  area := 1224
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  area_pos := by decide
  a_lt_b_add_c := by decide
  b_lt_a_add_c := by decide
  c_lt_a_add_b := by decide
  heron_eq := by decide

/-- The Heronian triangle $(51, 68, 85)$ with area $1734$ and perimeter $204$. -/
def triFiftyOneSixtyEightEightyFive : HeronianTriangle where
  a := 51
  b := 68
  c := 85
  area := 1734
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  area_pos := by decide
  a_lt_b_add_c := by decide
  b_lt_a_add_c := by decide
  c_lt_a_add_b := by decide
  heron_eq := by decide

/-- The Heronian triangle $(17, 25, 26)$ with area $204$ and perimeter $68$. -/
def triSeventeenTwentyFiveTwentySix : HeronianTriangle where
  a := 17
  b := 25
  c := 26
  area := 204
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  area_pos := by decide
  a_lt_b_add_c := by decide
  b_lt_a_add_c := by decide
  c_lt_a_add_b := by decide
  heron_eq := by decide

theorem areAmicable_triNineTwelveFifteen_triThreeTwentyFiveTwentySix :
    triNineTwelveFifteen.AreAmicable triThreeTwentyFiveTwentySix := ⟨rfl, rfl⟩

/-! ### Definition of $n$-sociable Heronian cycles -/

/-- A list $L = [H_1, \dots, H_n]$ of Heronian triangles forms an *$n$-sociable Heronian cycle*
if at least one triangle $H_i \in L$ is not equable and $A(H_i) = p(H_{i+1 \bmod n})$ for every
index $0 \le i < n$. -/
def IsSociableCycle (L : List HeronianTriangle) : Prop :=
  (∃ H ∈ L, ¬ H.IsEquable) ∧
    ∀ (i : ℕ) (hi : i < L.length),
      L[i].area = (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))).perimeter

theorem isSociableCycle_def (L : List HeronianTriangle) :
    IsSociableCycle L =
      ((∃ H ∈ L, ¬ H.IsEquable) ∧
        ∀ (i : ℕ) (hi : i < L.length),
          L[i].area = (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))).perimeter) := rfl

/-- Two lists of Heronian triangles represent the same cycle up to cyclic rotation. -/
def IsCycleRotated (L₁ L₂ : List HeronianTriangle) : Prop := List.IsRotated L₁ L₂

/-- Two lists of Heronian triangles represent the same cycle up to cyclic rotation and congruence
of corresponding triangles (equality of cyclic lists of sorted side-length triples). -/
def IsCycleCongruent (L₁ L₂ : List HeronianTriangle) : Prop :=
  List.IsRotated (L₁.map HeronianTriangle.sortedSides) (L₂.map HeronianTriangle.sortedSides)

theorem IsCycleCongruent.refl (L : List HeronianTriangle) : IsCycleCongruent L L :=
  List.IsRotated.refl _

theorem IsCycleCongruent.symm {L₁ L₂ : List HeronianTriangle} (h : IsCycleCongruent L₁ L₂) :
    IsCycleCongruent L₂ L₁ :=
  List.IsRotated.symm h

theorem IsCycleCongruent.trans {L₁ L₂ L₃ : List HeronianTriangle}
    (h₁ : IsCycleCongruent L₁ L₂) (h₂ : IsCycleCongruent L₂ L₃) :
    IsCycleCongruent L₁ L₃ :=
  List.IsRotated.trans h₁ h₂

/-- Every $n$-sociable Heronian cycle is nonempty ($n \ge 1$). -/
theorem IsSociableCycle.nonempty {L : List HeronianTriangle} (hL : IsSociableCycle L) :
    L ≠ [] := by
  rintro rfl
  obtain ⟨H, hmem, _⟩ := hL.1
  simp at hmem

/-- Every $n$-sociable Heronian cycle has length $n \ge 2$. -/
theorem IsSociableCycle.two_le_length {L : List HeronianTriangle} (hL : IsSociableCycle L) :
    2 ≤ L.length := by
  have hne := hL.nonempty
  by_contra hlt
  have hlen : L.length = 1 := by
    have : 0 < L.length := List.length_pos_iff.mpr hne
    omega
  obtain ⟨H, hmem, hneq⟩ := hL.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hstep := hL.2 i hi
  have hi0 : i = 0 := by omega
  have hmod : (i + 1) % L.length = i := by rw [hlen, hi0]
  simp only [hmod] at hstep
  exact hneq hstep

/-- Being an $n$-sociable Heronian cycle is invariant under cyclic rotation. -/
theorem IsSociableCycle.isRotated {L₁ L₂ : List HeronianTriangle}
    (hL : IsSociableCycle L₁) (hrot : List.IsRotated L₁ L₂) : IsSociableCycle L₂ := by
  obtain ⟨⟨H, hmem, hneq⟩, hstep⟩ := hL
  refine ⟨⟨H, hrot.mem_iff.mp hmem, hneq⟩, ?_⟩
  obtain ⟨k, _, rfl⟩ := List.isRotated_iff_mod.mp hrot
  have hlen_pos : 0 < L₁.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
  intro i hi
  rw [List.length_rotate] at hi
  simp only [List.getElem_rotate, List.length_rotate]
  have hidx : ((i + 1) % L₁.length + k) % L₁.length = ((i + k) % L₁.length + 1) % L₁.length := by
    rw [Nat.add_mod ((i + 1) % L₁.length) k, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((i + k) % L₁.length) 1, Nat.mod_mod, ← Nat.add_mod]
    ring_nf
  have hcur := hstep ((i + k) % L₁.length) (Nat.mod_lt _ hlen_pos)
  simp only [hidx]
  exact hcur

/-- Being an $n$-sociable Heronian cycle is invariant under entrywise triangle congruence. -/
theorem IsSociableCycle.of_map_sortedSides_eq {L₁ L₂ : List HeronianTriangle}
    (hL : IsSociableCycle L₁)
    (hmap : L₁.map HeronianTriangle.sortedSides = L₂.map HeronianTriangle.sortedSides) :
    IsSociableCycle L₂ := by
  have hlen : L₁.length = L₂.length := by
    simpa using congrArg List.length hmap
  have hcong : ∀ (i : ℕ) (hi₁ : i < L₁.length) (hi₂ : i < L₂.length),
      L₁[i].AreCongruent L₂[i] := by
    intro i hi₁ hi₂
    have hget := congrArg (fun xs ↦ xs[i]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.map_some, Option.some.injEq] at hget
    exact hget
  obtain ⟨⟨H, hmem, hneq⟩, hstep⟩ := hL
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hi₂ : i < L₂.length := hlen ▸ hi
  have hc_i := hcong i hi hi₂
  refine ⟨⟨L₂[i], List.getElem_mem hi₂, fun heq ↦ hneq (hc_i.isEquable_iff.mpr heq)⟩, ?_⟩
  intro j hj
  have hj₁ : j < L₁.length := hlen.symm ▸ hj
  have hsucc₁ : (j + 1) % L₁.length < L₁.length := Nat.mod_lt _ (by omega)
  have hsucc₂ : (j + 1) % L₂.length < L₂.length := Nat.mod_lt _ (by omega)
  have hc_j := hcong j hj₁ hj
  have hc_s : L₁[(j + 1) % L₁.length].AreCongruent L₂[(j + 1) % L₂.length] := by
    have hidx : (j + 1) % L₁.length = (j + 1) % L₂.length := by simp [hlen]
    have hraw := hcong ((j + 1) % L₁.length) hsucc₁ (hidx ▸ hsucc₂)
    convert hraw using 2
    exact hidx.symm
  rw [← hc_j.area_eq, ← hc_s.perimeter_eq]
  exact hstep j hj₁

/-- Being an $n$-sociable Heronian cycle is invariant under `IsCycleCongruent`. -/
theorem IsSociableCycle.isCycleCongruent {L₁ L₂ : List HeronianTriangle}
    (hL : IsSociableCycle L₁) (hc : IsCycleCongruent L₁ L₂) : IsSociableCycle L₂ := by
  obtain ⟨k, hk, hrot⟩ := List.isRotated_iff_mod.mp hc
  rw [List.length_map] at hk
  rw [← List.map_rotate] at hrot
  exact (hL.isRotated (List.isRotated_iff_mod.mpr ⟨k, hk, rfl⟩)).of_map_sortedSides_eq hrot

/-- Every triangle in an $n$-sociable cycle has a successor in the cycle whose perimeter equals
its area. -/
theorem IsSociableCycle.exists_succ {L : List HeronianTriangle} (hL : IsSociableCycle L)
    {H : HeronianTriangle} (hH : H ∈ L) :
    ∃ H' ∈ L, H.area = H'.perimeter := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH
  have hlen : 0 < L.length := by omega
  refine ⟨L[(i + 1) % L.length]'(Nat.mod_lt _ hlen), List.getElem_mem _, hL.2 i hi⟩

/-- Every triangle in an $n$-sociable cycle has a predecessor in the cycle whose area equals
its perimeter. -/
theorem IsSociableCycle.exists_pred {L : List HeronianTriangle} (hL : IsSociableCycle L)
    {H : HeronianTriangle} (hH : H ∈ L) :
    ∃ H' ∈ L, H'.area = H.perimeter := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH
  have hlen : 0 < L.length := by omega
  let j := (i + L.length - 1) % L.length
  have hj : j < L.length := Nat.mod_lt _ hlen
  have hstep := hL.2 j hj
  have hsucc : (j + 1) % L.length = i := by
    dsimp [j]
    rw [Nat.add_mod ((i + L.length - 1) % L.length) 1, Nat.mod_mod, ← Nat.add_mod]
    have heq : i + L.length - 1 + 1 = i + L.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  simp only [hsucc] at hstep
  exact ⟨L[j], List.getElem_mem hj, hstep⟩

/-! ### Lemma 1, Lemma 2, Theorem 1, and Lemma 3 -/

/-- **Lemma 1**: Every $n$-sociable Heronian cycle contains a triangle whose
perimeter is strictly greater than its area ($A < p$). -/
theorem exists_area_lt_perimeter_of_isSociableCycle {L : List HeronianTriangle}
    (hL : IsSociableCycle L) : ∃ H ∈ L, H.area < H.perimeter := by
  by_contra hall
  push Not at hall
  obtain ⟨H₀, hmem₀, hneq₀⟩ := hL.1
  obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hmem₀
  have hlen : 0 < L.length := by omega
  have hstrict : L[i₀].perimeter < L[i₀].area := by
    have hge := hall L[i₀] (List.getElem_mem hi₀)
    have hne : L[i₀].area ≠ L[i₀].perimeter := hneq₀
    omega
  have hmono : ∀ k : ℕ, L[i₀].area ≤ (L[(i₀ + k) % L.length]'(Nat.mod_lt _ hlen)).area := by
    intro k
    induction k with
    | zero =>
      simp [Nat.mod_eq_of_lt hi₀]
    | succ k ih =>
      have hk := Nat.mod_lt (i₀ + k) hlen
      have hsucc := hL.2 ((i₀ + k) % L.length) hk
      have hge := hall (L[(((i₀ + k) % L.length + 1) % L.length)]'(Nat.mod_lt _ hlen))
        (List.getElem_mem _)
      have hidx : ((i₀ + k) % L.length + 1) % L.length = (i₀ + (k + 1)) % L.length := by
        rw [Nat.add_mod ((i₀ + k) % L.length) 1, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      simp only [hidx] at hsucc hge
      omega
  have hwrap := hmono (L.length - 1)
  have hlast_idx := Nat.mod_lt (i₀ + (L.length - 1)) hlen
  have hlast_step := hL.2 ((i₀ + (L.length - 1)) % L.length) hlast_idx
  have hsucc_i₀ : ((i₀ + (L.length - 1)) % L.length + 1) % L.length = i₀ := by
    rw [Nat.add_mod ((i₀ + (L.length - 1)) % L.length) 1, Nat.mod_mod, ← Nat.add_mod]
    have heq : i₀ + (L.length - 1) + 1 = i₀ + L.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀]
  simp only [hsucc_i₀] at hlast_step
  omega

/-- **Lemma 2 (`\label{lm2}`, parity step)**: For any Heronian triangle $H$ in an $n$-sociable
cycle, the product $x y z$ of its sorted semiperimeter differences is even. -/
theorem two_dvd_sortedSub_prod_of_mem_isSociableCycle {L : List HeronianTriangle}
    (hL : IsSociableCycle L) {H : HeronianTriangle} (hH : H ∈ L) :
    2 ∣ H.sortedSubA * H.sortedSubB * H.sortedSubC := by
  obtain ⟨H', _, hAp⟩ := hL.exists_succ hH
  have heven_p : 2 ∣ H'.perimeter := by
    rw [← H'.two_mul_semiperimeter]
    exact dvd_mul_right 2 _
  have heven_A : 2 ∣ H.area := hAp ▸ heven_p
  have hfour : 4 ∣ H.area ^ 2 := by
    obtain ⟨k, hk⟩ := heven_A
    exact ⟨k ^ 2, by rw [hk]; ring⟩
  rw [← H.semiperimeter_mul_sortedSubs_eq_area_sq,
    ← H.sortedSubA_add_sortedSubB_add_sortedSubC] at hfour
  set x := H.sortedSubA
  set y := H.sortedSubB
  set z := H.sortedSubC
  by_cases hx : x % 2 = 0
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hx) y) z
  · by_cases hy : y % 2 = 0
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hy) x) z
    · by_cases hz : z % 2 = 0
      · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hz) (x * y)
      · exfalso
        have hodd : ((x + y + z) * x * y * z) % 2 = 1 := by
          simp [Nat.mul_mod, Nat.add_mod, show x % 2 = 1 by omega,
            show y % 2 = 1 by omega, show z % 2 = 1 by omega]
        omega

/-- **Lemma 2**: For any Heronian triangle $H$ in an $n$-sociable cycle,
$A^2 / p = x y z / 2 \in \mathbb{N}$. -/
theorem area_sq_eq_perimeter_mul_half_sortedSub_prod {L : List HeronianTriangle}
    (hL : IsSociableCycle L) {H : HeronianTriangle} (hH : H ∈ L) :
    H.area ^ 2 = H.perimeter * (H.sortedSubA * H.sortedSubB * H.sortedSubC / 2) := by
  obtain ⟨m, hm⟩ := two_dvd_sortedSub_prod_of_mem_isSociableCycle hL hH
  calc
    H.area ^ 2 = H.semiperimeter * H.sortedSubA * H.sortedSubB * H.sortedSubC :=
      H.semiperimeter_mul_sortedSubs_eq_area_sq.symm
    _ = H.semiperimeter * (H.sortedSubA * H.sortedSubB * H.sortedSubC) := by ring
    _ = H.semiperimeter * (2 * m) := by rw [hm]
    _ = (2 * H.semiperimeter) * m := by ring
    _ = H.perimeter * (H.sortedSubA * H.sortedSubB * H.sortedSubC / 2) := by
      rw [H.two_mul_semiperimeter, hm, Nat.mul_div_cancel_left _ (by decide)]

/-- **Lemma 2 (`\label{lm2}`, divisibility form)**: For any Heronian triangle $H$ in an
$n$-sociable cycle, $p \mid A^2$. -/
theorem perimeter_dvd_area_sq_of_mem_isSociableCycle {L : List HeronianTriangle}
    (hL : IsSociableCycle L) {H : HeronianTriangle} (hH : H ∈ L) :
    H.perimeter ∣ H.area ^ 2 :=
  ⟨H.sortedSubA * H.sortedSubB * H.sortedSubC / 2,
    area_sq_eq_perimeter_mul_half_sortedSub_prod hL hH⟩

/-- **Theorem 1**: Let $H$ be a Heronian triangle in an $n$-sociable Heronian
cycle with sorted semiperimeter differences $x \le y \le z$.
Then $z \mid 2^{2^n} (x + y)^{2^n - 1}$. -/
theorem sortedSubC_dvd_two_pow_mul_add_pow {L : List HeronianTriangle}
    (hL : IsSociableCycle L) {H : HeronianTriangle} (hH : H ∈ L) :
    H.sortedSubC ∣
      2 ^ (2 ^ L.length) * (H.sortedSubA + H.sortedSubB) ^ (2 ^ L.length - 1) := by
  obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hH
  have hlen : 0 < L.length := by omega
  have hchain : ∀ k : ℕ, 1 ≤ k →
      L[i₀].area ^ 2 ∣
        (L[(i₀ + k) % L.length]'(Nat.mod_lt _ hlen)).perimeter ^ (2 ^ k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h0 := hL.2 i₀ hi₀
      rw [h0]
      simp [pow_two]
    | succ k hk ih =>
      have hk_idx := Nat.mod_lt (i₀ + k) hlen
      have hdvd_step := perimeter_dvd_area_sq_of_mem_isSociableCycle hL (List.getElem_mem hk_idx)
      have hstep_eq := hL.2 ((i₀ + k) % L.length) hk_idx
      have hidx : ((i₀ + k) % L.length + 1) % L.length = (i₀ + (k + 1)) % L.length := by
        rw [Nat.add_mod ((i₀ + k) % L.length) 1, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      simp only [hidx] at hstep_eq
      rw [hstep_eq] at hdvd_step
      have hpow : (L[(i₀ + k) % L.length]'(Nat.mod_lt _ hlen)).perimeter ^ (2 ^ k) ∣
          ((L[(i₀ + (k + 1)) % L.length]'(Nat.mod_lt _ hlen)).perimeter ^ 2) ^ (2 ^ k) :=
        pow_dvd_pow_of_dvd hdvd_step (2 ^ k)
      rw [← pow_mul, ← pow_succ'] at hpow
      exact dvd_trans ih hpow
  have hfull := hchain L.length (by omega)
  simp only [Nat.add_mod_right, Nat.mod_eq_of_lt hi₀] at hfull
  set H₀ := L[i₀]
  have hp_eq : H₀.perimeter = 2 * H₀.semiperimeter := H₀.two_mul_semiperimeter.symm
  have hA_eq : H₀.area ^ 2 =
      H₀.semiperimeter * (H₀.sortedSubA * H₀.sortedSubB * H₀.sortedSubC) := by
    rw [← H₀.semiperimeter_mul_sortedSubs_eq_area_sq]; ring
  rw [hA_eq, hp_eq, mul_pow] at hfull
  have hpow_ge : 1 ≤ 2 ^ L.length := Nat.one_le_two_pow
  have hsplit : H₀.semiperimeter ^ (2 ^ L.length) =
      H₀.semiperimeter * H₀.semiperimeter ^ (2 ^ L.length - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpow_ge, pow_succ']
  rw [hsplit, ← mul_assoc] at hfull
  have hfull' : H₀.semiperimeter * (H₀.sortedSubA * H₀.sortedSubB * H₀.sortedSubC) ∣
      H₀.semiperimeter * (2 ^ (2 ^ L.length) * H₀.semiperimeter ^ (2 ^ L.length - 1)) := by
    convert hfull using 1 <;> ring
  have hcancel : H₀.sortedSubA * H₀.sortedSubB * H₀.sortedSubC ∣
      2 ^ (2 ^ L.length) * H₀.semiperimeter ^ (2 ^ L.length - 1) :=
    (Nat.mul_dvd_mul_iff_left H₀.semiperimeter_pos).mp hfull'
  have hzdvd : H₀.sortedSubC ∣
      2 ^ (2 ^ L.length) * H₀.semiperimeter ^ (2 ^ L.length - 1) :=
    dvd_trans (dvd_mul_left H₀.sortedSubC _) hcancel
  have hmod : H₀.semiperimeter ≡ H₀.sortedSubA + H₀.sortedSubB [MOD H₀.sortedSubC] := by
    rw [← H₀.sortedSubA_add_sortedSubB_add_sortedSubC]
    exact Nat.add_mod_right _ _
  have hmod_pow := (hmod.pow (2 ^ L.length - 1)).mul_left (2 ^ (2 ^ L.length))
  exact Nat.dvd_iff_mod_eq_zero.mpr (by
    rw [← hmod_pow]
    exact Nat.dvd_iff_mod_eq_zero.mp hzdvd)

/-- **Lemma 3**: For any Heronian triangle $H$ whose perimeter exceeds its area
($A < p$), its sorted semiperimeter differences $x \le y \le z$ satisfy $x \le 3$ and $y \le 9$.
-/
theorem sortedSubA_le_three_and_sortedSubB_le_nine {H : HeronianTriangle}
    (h : H.area < H.perimeter) : H.sortedSubA ≤ 3 ∧ H.sortedSubB ≤ 9 := by
  have hp : H.perimeter = 2 * H.semiperimeter := H.two_mul_semiperimeter.symm
  have hA : H.semiperimeter * (H.sortedSubA * H.sortedSubB * H.sortedSubC) = H.area ^ 2 := by
    rw [← H.semiperimeter_mul_sortedSubs_eq_area_sq]; ring
  have h4s : H.area ^ 2 < H.semiperimeter * (4 * H.semiperimeter) := by
    have : H.area ^ 2 < H.perimeter ^ 2 := Nat.pow_lt_pow_left h (by decide)
    rw [hp] at this
    linarith [show (2 * H.semiperimeter) ^ 2 = H.semiperimeter * (4 * H.semiperimeter) by ring]
  rw [← hA] at h4s
  have hlt : H.sortedSubA * H.sortedSubB * H.sortedSubC <
      4 * (H.sortedSubA + H.sortedSubB + H.sortedSubC) := by
    rw [H.sortedSubA_add_sortedSubB_add_sortedSubC]
    exact Nat.lt_of_mul_lt_mul_left h4s
  set x := H.sortedSubA
  set y := H.sortedSubB
  set z := H.sortedSubC
  have hx1 : 1 ≤ x := H.sortedSubA_pos
  have hxy : x ≤ y := H.sortedSubA_le_sortedSubB
  have hyz : y ≤ z := H.sortedSubB_le_sortedSubC
  have hz1 : 1 ≤ z := by omega
  have hx_le3 : x ≤ 3 := by
    by_contra hx4
    have hx : 4 ≤ x := by omega
    have hxy16 : 16 ≤ x * y := by nlinarith
    have h1 : 16 * z ≤ x * y * z := by nlinarith
    have h2 : 4 * (x + y + z) ≤ 12 * z := by omega
    omega
  refine ⟨hx_le3, ?_⟩
  by_contra hy10
  have hy : 10 ≤ y := by omega
  have hxy10 : 10 ≤ x * y := by nlinarith
  have h1 : 10 * z ≤ x * y * z := by nlinarith
  have h2 : 4 * (x + y + z) ≤ 12 + 8 * z := by omega
  have h3 : 10 ≤ z := by omega
  omega

end Papers.arxiv_2112_05517

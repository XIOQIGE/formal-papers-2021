module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "On the equality of
   Dedekind sums", arXiv:2102.06374v2, https://arxiv.org/abs/2102.06374. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06374.Criterion

import Mathlib.Data.ZMod.QuotientRing

/-!
# Concrete Moduli Computations for Dedekind Sums

This module formalizes the concrete modulus calculations from Sections 1 and 3 of Kurt Girstmair's
*On the equality of Dedekind sums* (`arXiv:2102.06374`), under standard Lean axioms:

- `b297_pos_values_card`, `b297_pos_values_real`, and `b297_pos_values_real_card`: for
  $b = 3^3 \cdot 11 = 297$, $S(c, 297)$ takes exactly $41$ distinct positive rational and real
  values over coprime arguments $c$.
- `b297_nontrivial_eq_pos_values`, `b297_nontrivial_eq_pos_values_card`, and
  `b297_nontrivial_eq_pos_values_real`: among those $41$ positive values, exactly $5$ give rise to
  nontrivial equalities (suitable pairs for $297$), namely $3076/297$, $1712/297$, $1460/297$,
  $1456/297$, and $1136/297$.
- `equalValueCount_32_455`, `equalValueCount_455_ne_eight`, and `equalValueCount_455_ne_eight_all`:
  for $b = 455 = 5 \cdot 7 \cdot 13$, $N(32, 455) = 6$ while $N(c, 455) \ne 8$ for every integer
  $c$.
- `thm3_proof_cong_count_253`: explicit $b = 11 \cdot 23 = 253$ verification of the solution
  count $2^k = 2^1 = 2$ for Eq. (2) (`\label{1.2}`) in the proof of Theorem 3 (`main.tex` line 502).

## Source correspondence

- `main.tex`:
  - Section 1, lines 207–208 ($b = 297$ positive values and nontrivial equalities):
    `b297_pos_values_card`, `b297_pos_values_real`, `b297_pos_values_real_card`,
    `b297_nontrivial_eq_pos_values`, `b297_nontrivial_eq_pos_values_real`,
    `b297_nontrivial_eq_pos_values_card`.
  - Section 3, lines 523–524 ($b = 455$ equal-value counts):
    `equalValueCount_32_455`, `equalValueCount_455_ne_eight`, `equalValueCount_455_ne_eight_all`.
  - Section 3, line 502 ($b = 253$ proof-text count verification): `thm3_proof_cong_count_253`.

## Formalization notes

- `main.tex` (Proof of Theorem 3, line 502): the text states that
  there are $2^r$ solutions $d \in \{1, \dots, b - 1\}$ to $(c - d)(c d - 1) \equiv 0 \pmod{b}$,
  whereas lines 504–505 state the actual count $2^k$ (since $d \equiv 1 \pmod{p_i}$ is forced for
  $i \in \{k + 1, \dots, r\}$). Formalized in `thm3_proof_cong_count_253` at $k = 1$, $r = 2$,
  $p_0 = 11$, $p_1 = 23$, $b = 253$, $c = 93$, where the solution set is $\{93, 185\}$ of
  cardinality $2 = 2^1 \ne 2^2 = 4$.
-/

@[expose] public section

namespace Papers.arxiv_2102_06374

open Finset

/-! ### 1. Verified Dedekind-sum recurrence table -/

section DedekindTable

private def tblChunk1 : List (ℕ × ℕ × ℤ) :=
  [(2,3,-2),(3,4,-6),(2,5,0),(3,5,0),(4,5,-12),(5,6,-20),(2,7,6),(3,7,-6),(4,7,6),(5,7,-6),
   (6,7,-30),(3,8,6),(5,8,-6),(7,8,-42),(2,9,16),(4,9,-16),(5,9,16),(7,9,-16),(8,9,-56),
   (3,10,0),(7,10,0),(9,10,-72),(2,11,30),(3,11,18),(4,11,18),(6,11,30),(7,11,-18),
   (8,11,-18),(9,11,-30),(10,11,-90),(7,12,2),(11,12,-110),(2,13,48),(3,13,12),(4,13,-12),
   (5,13,0),(6,13,-48),(9,13,12),(10,13,-12),(11,13,-48),(12,13,-132),(3,14,36),(9,14,-36),
   (13,14,-156),(2,15,70),(4,15,38),(7,15,-70),(11,15,-38),(13,15,-70),(14,15,-182),
   (5,16,-30),(9,16,18),(15,16,-210),(2,17,96),(3,17,60),(4,17,0),(5,17,12),(6,17,60),
   (8,17,-96),(11,17,-60),(13,17,0),(5,18,16),(7,18,-16),(11,18,16),(13,18,-16),(3,19,54),
   (5,19,66),(6,19,-54),(7,19,18),(10,19,126),(11,19,18),(12,19,-18),(18,19,-306),
   (11,20,42),(17,20,-90),(19,20,-342),(2,21,160),(4,21,20),(8,21,16),(11,21,160),
   (3,22,84),(3,23,126),(10,23,-6),(11,23,-198),(18,23,-42),(21,23,-198),(22,23,-462),
   (11,24,-74),(19,24,-106),(9,25,48),(11,25,-48),(18,25,0),(22,25,-120),(5,26,0),
   (7,26,48),(9,26,168),(11,26,-48),(15,26,48),(23,26,-168),(26,27,-650)]

private def tblChunk2 : List (ℕ × ℕ × ℤ) :=
  [(9,28,-162),(17,28,78),(7,29,-84),(9,29,-36),(13,29,-36),(18,29,-48),(19,30,-52),
   (29,30,-812),(7,31,78),(9,31,78),(16,31,390),(18,31,6),(20,31,-90),(26,31,-30),
   (7,32,30),(9,32,-30),(21,32,-270),(23,33,-20),(26,33,-92),(5,34,216),(25,34,-96),
   (13,35,-30),(17,35,-510),(26,35,-258),(11,37,-36),(12,37,-324),(15,37,168),(19,37,576),
   (28,37,180),(31,38,-132),(4,39,326),(8,39,286),(34,39,-286),(17,40,-150),(2,41,720),
   (5,41,120),(10,41,-240),(15,41,108),(23,41,48),(29,42,16),(39,43,-402),(41,43,-798),
   (19,45,-52),(21,46,-60),(3,47,630),(8,47,390),(15,47,-198),(31,47,-630),(19,48,-322),
   (35,48,-2),(3,49,624),(9,49,216),(13,49,96),(26,49,288),(21,50,-48),(47,50,-720),
   (14,51,178),(31,51,110),(37,52,-282),(8,53,240),(16,53,132),(32,53,408),(14,55,678),
   (17,56,-6),(4,57,560),(14,57,-560),(23,57,484),(7,58,264),(49,58,-312),(2,59,1566),
   (19,60,-142),(53,61,-336),(57,61,-660),(49,62,-180),(41,64,-126),(45,64,18),
   (37,65,-360),(51,65,-288),(26,67,-126),(29,67,66),(48,67,390),(25,68,6),(7,69,776),
   (55,69,-916),(17,70,-300),(13,71,450),(42,71,-78),(50,71,6),(57,71,630),(23,72,-362),
   (5,73,852),(39,73,492),(25,76,-1650),(69,76,-930),(20,79,1446),(30,79,138),(60,79,114),
   (57,80,-750),(51,82,-240),(24,83,318)]

private def tblChunk3 : List (ℕ × ℕ × ℤ) :=
  [(48,83,-54),(21,85,-1428),(42,85,-3360),(37,86,732),(39,86,-660),(15,88,678),(15,89,1356),
   (30,89,2436),(33,89,60),(12,91,414),(24,91,498),(21,92,78),(67,93,92),(15,94,84),
   (6,95,1542),(12,95,1350),(3,97,2784),(6,97,960),(3,98,2976),(79,99,-1906),(97,100,-2970),
   (76,101,2100),(95,101,-1740),(47,102,-884),(91,103,-570),(89,104,-1686),(85,106,1680),
   (27,107,2706),(83,107,-510),(64,109,-108),(79,109,-288),(73,112,-846),(71,113,36),
   (67,115,-750),(65,116,438),(61,118,1212),(59,119,-6726),(53,122,-336),(89,122,-192),
   (86,123,-1154),(49,124,-738),(47,125,1680),(43,127,2394),(41,128,-318),(71,128,-1218),
   (37,130,-1920),(35,131,1098),(31,133,-132),(29,134,468),(25,136,618),(23,137,3180),
   (41,138,-272),(19,139,1014),(17,140,750),(13,142,2580),(7,145,2700),(5,146,3480),
   (139,158,-1308),(109,173,36),(101,177,-3800),(99,178,3312),(71,192,-2),(69,193,2592),
   (31,212,1050),(93,253,-228),(193,262,-3756),(178,277,-5376),(173,282,-272),(2,297,43216),
   (4,297,20720),(5,297,16756),(7,297,11972),(8,297,8584),(10,297,7940),(13,297,7004),
   (14,297,4660),(16,297,4304),(17,297,5992),(19,297,4052),(20,297,4876),(23,297,5524),
   (25,297,4088),(26,297,3076),(28,297,1460),(29,297,3040),(31,297,1928),(32,297,2176),
   (34,297,2576),(35,297,5992),(37,297,-8584),(38,297,2500),(40,297,2468),(41,297,3040),
   (43,297,3980),(46,297,1460),(47,297,2284),(49,297,-2824),(50,297,5200)]

private def tblChunk4 : List (ℕ × ℕ × ℤ) :=
  [(52,297,2468),(53,297,-1460),(56,297,772),(58,297,-664),(59,297,-7220),(61,297,2252),
   (62,297,1456),(64,297,1136),(65,297,2176),(67,297,200),(68,297,448),(70,297,1712),
   (71,297,-1460),(73,297,-3076),(74,297,-20720),(76,297,3980),(79,297,-124),(80,297,3076),
   (82,297,1136),(83,297,448),(85,297,11972),(86,297,2500),(89,297,-7940),(91,297,-1456),
   (92,297,-92),(94,297,-124),(95,297,-4088),(97,297,-2824),(98,297,-8912),(100,297,8912),
   (101,297,5200),(103,297,1712),(104,297,4876),(106,297,-4660),(107,297,1456),(109,297,812),
   (112,297,2252),(113,297,-92),(115,297,1928),(116,297,-1136),(118,297,-3076),(119,297,16756),
   (122,297,772),(124,297,1712),(125,297,-4052),(127,297,-5668),(128,297,664),(130,297,4304),
   (131,297,-2576),(133,297,200),(134,297,-1136),(136,297,-1456),(137,297,-7004),
   (139,297,-2284),(140,297,-1712),(142,297,-5524),(145,297,-5668),(146,297,-7220),
   (148,297,-43216),(158,297,2284),(138,317,540),(123,332,3138),(88,367,-2310),
   (33,422,5340),(23,432,7630),(18,437,8928),(2,455,102150),(17,455,10830),(32,455,4710),
   (37,455,4710),(58,455,4710),(72,455,3870),(102,455,4710),(107,455,-10830),(122,455,1170),
   (123,455,4710),(128,455,4710),(177,455,9750),(192,455,-90),(193,455,-6210),(212,455,-2430),
   (227,455,-102150),(262,455,6210),(277,455,8490),(282,455,90),(297,455,-3870),
   (317,455,-1170),(332,455,-4710),(367,455,2430),(422,455,-6210),(432,455,-8490),
   (437,455,-9750)]

private def InTable (a b : ℕ) (v : ℤ) : Prop :=
  (a, b, v) ∈ tblChunk1 ∨ (a, b, v) ∈ tblChunk2 ∨
    (a, b, v) ∈ tblChunk3 ∨ (a, b, v) ∈ tblChunk4

private def lookupTbl (r a : ℕ) : Option ℤ :=
  let f := fun x : ℕ × ℕ × ℤ ↦ x.1 == r && x.2.1 == a
  let res := if a ≤ 27 then tblChunk1.find? f
    else if a ≤ 82 then tblChunk2.find? f
    else if a == 83 then (tblChunk2.find? f).or (tblChunk3.find? f)
    else if a ≤ 296 then tblChunk3.find? f
    else if a == 297 then (tblChunk3.find? f).or (tblChunk4.find? f)
    else tblChunk4.find? f
  res.map (fun x ↦ x.2.2)

private def checkRem (a b : ℕ) (v : ℤ) : ℕ → Bool
  | 0 => false
  | 1 => (a : ℤ) * v + (b : ℤ) * ((a : ℤ) * (a : ℤ) - 3 * (a : ℤ) + 2) ==
      (a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) + 1 - 3 * (a : ℤ) * (b : ℤ)
  | r + 2 =>
    match lookupTbl (r + 2) a with
    | none => false
    | some v' => (a : ℤ) * v + (b : ℤ) * v' ==
        (a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) + 1 - 3 * (a : ℤ) * (b : ℤ)

private def checkEntry (e : ℕ × ℕ × ℤ) : Bool :=
  (1 < e.1) && (e.1 < e.2.1) && checkRem e.1 e.2.1 e.2.2 (e.2.1 % e.1)

private lemma chunk1_valid : tblChunk1.all checkEntry = true := by decide
private lemma chunk2_valid : tblChunk2.all checkEntry = true := by decide
private lemma chunk3_valid : tblChunk3.all checkEntry = true := by decide
private lemma chunk4_valid : tblChunk4.all checkEntry = true := by decide

private lemma checkEntry_of_inTable {a b : ℕ} {v : ℤ} (h : InTable a b v) :
    checkEntry (a, b, v) = true := by
  rcases h with h | h | h | h
  · exact List.all_eq_true.mp chunk1_valid (a, b, v) h
  · exact List.all_eq_true.mp chunk2_valid (a, b, v) h
  · exact List.all_eq_true.mp chunk3_valid (a, b, v) h
  · exact List.all_eq_true.mp chunk4_valid (a, b, v) h

private lemma lookupTbl_mem {r a : ℕ} {v : ℤ} (h : lookupTbl r a = some v) : InTable r a v := by
  have find_mem : ∀ c : List (ℕ × ℕ × ℤ),
      ∀ x, c.find? (fun y : ℕ × ℕ × ℤ ↦ y.1 == r && y.2.1 == a) = some x →
      x.2.2 = v → (r, a, v) ∈ c := by
    intro c x hf rfl
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hm := List.mem_of_find?_eq_some hf
    rcases x with ⟨x1, x2, x3⟩; dsimp only at hp ⊢; obtain ⟨rfl, rfl⟩ := hp; exact hm
  simp only [lookupTbl] at h
  split_ifs at h with h1 h2 h3 h4 h5
  · obtain ⟨x, hf, hv⟩ := Option.map_eq_some_iff.mp h; exact Or.inl (find_mem tblChunk1 x hf hv)
  · obtain ⟨x, hf, hv⟩ := Option.map_eq_some_iff.mp h
    exact Or.inr (Or.inl (find_mem tblChunk2 x hf hv))
  · obtain ⟨x, hor, hv⟩ := Option.map_eq_some_iff.mp h
    rcases Option.or_eq_some_iff.mp hor with hf | ⟨_, hf⟩
    · exact Or.inr (Or.inl (find_mem tblChunk2 x hf hv))
    · exact Or.inr (Or.inr (Or.inl (find_mem tblChunk3 x hf hv)))
  · obtain ⟨x, hf, hv⟩ := Option.map_eq_some_iff.mp h
    exact Or.inr (Or.inr (Or.inl (find_mem tblChunk3 x hf hv)))
  · obtain ⟨x, hor, hv⟩ := Option.map_eq_some_iff.mp h
    rcases Option.or_eq_some_iff.mp hor with hf | ⟨_, hf⟩
    · exact Or.inr (Or.inr (Or.inl (find_mem tblChunk3 x hf hv)))
    · exact Or.inr (Or.inr (Or.inr (find_mem tblChunk4 x hf hv)))
  · obtain ⟨x, hf, hv⟩ := Option.map_eq_some_iff.mp h
    exact Or.inr (Or.inr (Or.inr (find_mem tblChunk4 x hf hv)))

private lemma dedekindRec_one_left {b : ℕ} (hb : 1 < b) :
    12 * dedekindRec 1 b = ((b : ℚ) ^ 2 - 3 * (b : ℚ) + 2) / (b : ℚ) := by
  rw [dedekindRec_def]
  have hb1 : ¬ b ≤ 1 := by omega
  have hmod1 : 1 % b = 1 := Nat.mod_eq_of_lt hb
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrec0 : dedekindRec (b % 1) 1 = 0 := by rw [dedekindRec_def]; simp
  simp [hb1, hmod1, hrec0]; field_simp; ring

private lemma dedekindTable_sound :
    ∀ a b : ℕ, ∀ v : ℤ, InTable a b v →
      12 * dedekindRec a b = (v : ℚ) / (b : ℚ) := by
  intro a b v hmem
  induction b using Nat.strong_induction_on generalizing a v with
  | ind b ih =>
    have hchk := checkEntry_of_inTable hmem
    simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨ha1, hab⟩, hrem⟩ := hchk
    have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrec_rem : 12 * dedekindRec (b % a) a =
        ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1 - 3 * (a : ℚ) * (b : ℚ) - (a : ℚ) * (v : ℚ)) /
          ((a : ℚ) * (b : ℚ)) := by
      cases hr : b % a with
      | zero => simp [hr, checkRem] at hrem
      | succ k =>
        cases k with
        | zero =>
          simp only [hr, checkRem, beq_iff_eq] at hrem
          have hremQ : (((a : ℤ) * v + (b : ℤ) * ((a : ℤ) * (a : ℤ) - 3 * (a : ℤ) + 2) : ℤ) :
              ℚ) = (((a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) + 1 -
              3 * (a : ℤ) * (b : ℤ) : ℤ) : ℚ) := by
            exact_mod_cast hrem
          push_cast at hremQ
          have hvQ : (a : ℚ) * (v : ℚ) + (b : ℚ) * ((a : ℚ) ^ 2 - 3 * (a : ℚ) + 2) =
              (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1 - 3 * (a : ℚ) * (b : ℚ) := by
            linear_combination hremQ
          rw [dedekindRec_one_left ha1]
          field_simp
          linear_combination hvQ
        | succ m =>
          simp only [hr, checkRem] at hrem
          cases hfind : lookupTbl (m + 2) a with
          | none => simp [hfind] at hrem
          | some v' =>
            rw [hfind, beq_iff_eq] at hrem
            have hih := ih a hab (m + 2) v' (lookupTbl_mem hfind)
            have hremQ : (((a : ℤ) * v + (b : ℤ) * v' : ℤ) : ℚ) =
                (((a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) + 1 -
                  3 * (a : ℤ) * (b : ℤ) : ℤ) : ℚ) := by
              exact_mod_cast hrem
            push_cast at hremQ
            have hvQ : (a : ℚ) * (v : ℚ) + (b : ℚ) * (v' : ℚ) =
                (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1 - 3 * (a : ℚ) * (b : ℚ) := by
              linear_combination hremQ
            rw [hih]
            field_simp
            linear_combination hvQ
    rw [dedekindRec_def, ite_eq_right (by omega : ¬ b ≤ 1)]; dsimp only
    rw [Nat.mod_eq_of_lt hab, ite_eq_right (by omega : a ≠ 0)]
    have hmul12 : 12 * ((((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1 - 3 * (a : ℚ) * (b : ℚ)) /
        (12 * (a : ℚ) * (b : ℚ))) - dedekindRec (b % a) a) =
        (((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1 - 3 * (a : ℚ) * (b : ℚ)) /
          ((a : ℚ) * (b : ℚ))) - 12 * dedekindRec (b % a) a := by
      field_simp
    rw [hmul12, hrec_rem]
    field_simp
    ring

end DedekindTable

/-! ### 2. Motivational calculation for `b = 297` -/

section Modulus297

private def half297 : List (ℕ × ℤ) :=
  [(1,87320),(2,43216),(4,20720),(5,16756),(7,11972),(8,8584),(10,7940),(13,7004),(14,4660),
   (16,4304),(17,5992),(19,4052),(20,4876),(23,5524),(25,4088),(26,3076),(28,1460),(29,3040),
   (31,1928),(32,2176),(34,2576),(35,5992),(37,-8584),(38,2500),(40,2468),(41,3040),(43,3980),
   (46,1460),(47,2284),(49,-2824),(50,5200),(52,2468),(53,-1460),(56,772),(58,-664),(59,-7220),
   (61,2252),(62,1456),(64,1136),(65,2176),(67,200),(68,448),(70,1712),(71,-1460),(73,-3076),
   (74,-20720),(76,3980),(79,-124),(80,3076),(82,1136),(83,448),(85,11972),(86,2500),(89,-7940),
   (91,-1456),(92,-92),(94,-124),(95,-4088),(97,-2824),(98,-8912),(100,8912),(101,5200),
   (103,1712),(104,4876),(106,-4660),(107,1456),(109,812),(112,2252),(113,-92),(115,1928),
   (116,-1136),(118,-3076),(119,16756),(122,772),(124,1712),(125,-4052),(127,-5668),(128,664),
   (130,4304),(131,-2576),(133,200),(134,-1136),(136,-1456),(137,-7004),(139,-2284),
   (140,-1712),(142,-5524),(145,-5668),(146,-7220),(148,-43216)]

private def full297 : List (ℕ × ℤ) :=
  half297 ++ half297.map (fun p ↦ (297 - p.1, -p.2))

private lemma half297_valid :
    (half297.all fun p ↦ (1 ≤ p.1) && (p.1 ≤ 148) && (p.1 % 3 != 0) && (p.1 % 11 != 0) &&
      ((p.1 == 1 && p.2 == 87320) ||
        ((p.1, 297, p.2) ∈ tblChunk3) || ((p.1, 297, p.2) ∈ tblChunk4))) = true := by
  decide

private lemma coprime_sub_self_of_coprime {a b : ℕ} (hab : a ≤ b) (h : Nat.Coprime a b) :
    Nat.Coprime (b - a) b := by
  obtain ⟨u, w, huw⟩ := h.isCoprime
  have hZ : IsCoprime ((b - a : ℕ) : ℤ) (b : ℤ) := by
    refine ⟨-u, u + w, ?_⟩
    have hcast : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := by omega
    rw [hcast]; linear_combination huw
  simpa using Int.isCoprime_iff_nat_coprime.mp hZ

private lemma coprime_297_of_mod_ne_zero {c : ℕ} (h3 : c % 3 ≠ 0) (h11 : c % 11 ≠ 0) :
    Nat.Coprime c 297 := by
  have hc3 : Nat.Coprime c 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun h ↦ h3 (Nat.mod_eq_zero_of_dvd h))).symm
  have hc11 : Nat.Coprime c 11 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun h ↦ h11 (Nat.mod_eq_zero_of_dvd h))).symm
  rw [show 297 = 3 ^ 3 * 11 by norm_num, Nat.coprime_mul_iff_right,
    Nat.coprime_pow_right_iff (by decide)]
  exact ⟨hc3, hc11⟩

private lemma full297_spec :
    ∀ p ∈ full297, 1 ≤ p.1 ∧ p.1 ≤ 296 ∧ Nat.Coprime p.1 297 ∧
      12 * dedekindRec p.1 297 = (p.2 : ℚ) / 297 := by
  intro p hp
  have half_spec : ∀ q ∈ half297, 1 ≤ q.1 ∧ q.1 ≤ 148 ∧ Nat.Coprime q.1 297 ∧
      12 * dedekindRec q.1 297 = (q.2 : ℚ) / 297 := by
    rintro ⟨q₁, q₂⟩ hq
    have hb := List.all_eq_true.mp half297_valid (q₁, q₂) hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hb
    rcases hb with ⟨⟨⟨⟨hq1, hq2⟩, hq3⟩, hq11⟩, hval⟩
    refine ⟨hq1, hq2, coprime_297_of_mod_ne_zero hq3 hq11, ?_⟩
    rcases hval with (⟨rfl, rfl⟩ | hmem) | hmem
    · have h1 := dedekindRec_one_left (by decide : 1 < 297); norm_num at h1; exact h1
    · exact dedekindTable_sound q₁ 297 q₂ (Or.inr (Or.inr (Or.inl hmem)))
    · exact dedekindTable_sound q₁ 297 q₂ (Or.inr (Or.inr (Or.inr hmem)))
  rw [full297, List.mem_append, List.mem_map] at hp
  rcases hp with hp | ⟨q, hq, rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := half_spec p hp; exact ⟨h1, by omega, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := half_spec q hq
    have hcop_sub := coprime_sub_self_of_coprime (by omega : q.1 ≤ 297) h3
    have hreal : ((12 * dedekindRec (297 - q.1) 297 : ℚ) : ℝ) =
        ((((-q.2 : ℤ) : ℚ) / 297 : ℚ) : ℝ) := by
      rw [← normalizedDedekindSum_natCast_eq_dedekindRec (by decide) hcop_sub]
      have hcast : ((297 - q.1 : ℕ) : ℤ) = -(q.1 : ℤ) + 1 * ((297 : ℕ) : ℤ) := by omega
      rw [hcast, normalizedDedekindSum_add_mul, normalizedDedekindSum_neg_left,
        normalizedDedekindSum_natCast_eq_dedekindRec (by decide) h3, h4]
      push_cast; ring
    exact ⟨by omega, by omega, hcop_sub, Rat.cast_inj.mp hreal⟩

private def checkKeys297 (keys : List ℕ) : Bool :=
  (List.range 149).all fun c ↦ (c == 0) || (c % 3 == 0) || (c % 11 == 0) || (c ∈ keys)

private lemma all_half297_keys : checkKeys297 (half297.map Prod.fst) = true := by decide

private lemma exists_mem_full297 {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 296)
    (hcop : Nat.Coprime c 297) :
    ∃ v : ℤ, (c, v) ∈ full297 := by
  have half_mem : ∀ x : ℕ, 1 ≤ x → x ≤ 148 → Nat.Coprime x 297 → ∃ v : ℤ, (x, v) ∈ half297 := by
    intro x hx1 hx2 hxcop
    have hx3 : x % 3 ≠ 0 := fun h ↦ absurd
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide : 3 ∣ 297)) (by rw [hxcop]; decide)
    have hx11 : x % 11 ≠ 0 := fun h ↦ absurd
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide : 11 ∣ 297)) (by rw [hxcop]; decide)
    have hall := List.all_eq_true.mp all_half297_keys x (List.mem_range.mpr (by omega))
    have hmem_fst : x ∈ half297.map Prod.fst := by
      simpa [checkKeys297, show x ≠ 0 by omega, hx3, hx11] using hall
    rcases List.mem_map.mp hmem_fst with ⟨⟨x', v⟩, hmem, rfl⟩; exact ⟨v, hmem⟩
  by_cases hle : c ≤ 148
  · obtain ⟨v, hv⟩ := half_mem c hc1 hle hcop; exact ⟨v, List.mem_append_left _ hv⟩
  · have hcop' := coprime_sub_self_of_coprime (by omega : c ≤ 297) hcop
    obtain ⟨v, hv⟩ := half_mem (297 - c) (by omega) (by omega) hcop'
    refine ⟨-v, List.mem_append_right _ (List.mem_map.mpr ⟨(297 - c, v), hv, ?_⟩)⟩
    exact Prod.ext (by simp; omega) (by simp)

private lemma exists_mem_u297_of_isCoprime {c : ℤ} (hc : IsCoprime c 297) :
    ∃ c₀ ∈ (Finset.Icc 1 296).filter (fun n ↦ Nat.Coprime n 297),
      (c₀ : ℤ) ≡ c [ZMOD 297] ∧
        normalizedDedekindSum c 297 = normalizedDedekindSum (c₀ : ℤ) 297 := by
  have h297_pos : (0 : ℤ) < 297 := by decide
  have hmod_nonneg : 0 ≤ c % 297 := Int.emod_nonneg c h297_pos.ne'
  have hmod_lt : c % 297 < 297 := Int.emod_lt_of_pos c h297_pos
  set c₀ : ℕ := (c % 297).toNat
  have hc₀_eq : (c₀ : ℤ) = c % 297 := Int.toNat_of_nonneg hmod_nonneg
  have hc₀_mod : (c₀ : ℤ) ≡ c [ZMOD 297] := by rw [hc₀_eq]; exact Int.mod_modEq c 297
  have hc₀_copZ : IsCoprime (c₀ : ℤ) 297 := by
    obtain ⟨u, v, huv⟩ := hc; obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hc₀_mod
    exact ⟨u, u * q + v, by linear_combination huv - u * hq⟩
  have hc₀_cop : Nat.Coprime c₀ 297 := by
    simpa using Int.isCoprime_iff_nat_coprime.mp hc₀_copZ
  have hc₀_pos : 1 ≤ c₀ := by
    by_contra h0; have hz : c₀ = 0 := by omega
    rw [hz] at hc₀_cop; exact absurd hc₀_cop (by decide)
  refine ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc₀_pos, by omega⟩, hc₀_cop⟩,
    hc₀_mod, normalizedDedekindSum_congr hc₀_mod.symm⟩

private lemma div297_injective : Function.Injective (fun k : ℤ ↦ (k : ℚ) / 297) := by
  intro k₁ k₂ h; exact Int.cast_injective ((div_left_inj₀ (by norm_num : (297 : ℚ) ≠ 0)).mp h)

private def posTargets297 : List ℤ :=
  [92,124,200,448,664,772,812,1136,1456,1460,1712,1928,2176,2252,2284,2468,2500,2576,2824,3040,
   3076,3980,4052,4088,4304,4660,4876,5200,5524,5668,5992,7004,7220,7940,8584,8912,11972,16756,
   20720,43216,87320]

private def posVals297 (tbl : List (ℕ × ℤ)) : List ℤ :=
  (tbl.filter (fun p ↦ decide (0 < p.2))).map Prod.snd

private lemma posTargets297_nodup : posTargets297.Nodup := by decide
private lemma posTargets297_eq :
    (posTargets297.all fun v ↦ v ∈ posVals297 full297) = true ∧
      ((posVals297 full297).all fun v ↦ v ∈ posTargets297) = true := by
  decide

/-- For $b = 3^3 \cdot 11 = 297$, the normalized Dedekind sum
$12 \cdot \mathrm{dedekindRec}(c, 297)$ takes $41$ distinct positive rational values over coprime
residues $c \in \{1, \dots, 296\}$. -/
theorem b297_pos_values_card :
    let U := (Finset.Icc 1 296).filter (fun c ↦ Nat.Coprime c 297)
    ((U.image (fun c ↦ 12 * dedekindRec c 297)).filter (0 < ·)).card = 41 := by
  dsimp only
  set U := (Finset.Icc 1 296).filter (fun c ↦ Nat.Coprime c 297)
  let f : ℤ → ℚ := fun k ↦ (k : ℚ) / 297
  have h297 : (0 : ℚ) < 297 := by norm_num
  have hset : ((U.image (fun c ↦ 12 * dedekindRec c 297)).filter (0 < ·)) =
      posTargets297.toFinset.image f := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset, f]
    constructor
    · rintro ⟨⟨c, hcU, rfl⟩, hpos⟩
      have hcm := Finset.mem_filter.mp hcU; have hicc := Finset.mem_Icc.mp hcm.1
      obtain ⟨v, hv_mem⟩ := exists_mem_full297 hicc.1 hicc.2 hcm.2
      have hrec := (full297_spec (c, v) hv_mem).2.2.2
      have hv_pos : 0 < v := by
        rw [hrec] at hpos; exact Int.cast_pos.mp ((div_pos_iff_of_pos_right h297).mp hpos)
      have hv_vals : v ∈ posVals297 full297 :=
        List.mem_map.mpr ⟨(c, v), List.mem_filter.mpr ⟨hv_mem, decide_eq_true hv_pos⟩, rfl⟩
      exact ⟨v, by simpa using List.all_eq_true.mp posTargets297_eq.2 v hv_vals, hrec.symm⟩
    · rintro ⟨v, hv_targ, rfl⟩
      have hv_vals : v ∈ posVals297 full297 := by
        simpa using List.all_eq_true.mp posTargets297_eq.1 v hv_targ
      rcases List.mem_map.mp hv_vals with ⟨⟨c, v'⟩, hv_filt, rfl⟩
      rcases List.mem_filter.mp hv_filt with ⟨hv_mem, hv_pos⟩
      obtain ⟨hc1, hc2, hcop, hrec⟩ := full297_spec (c, v') hv_mem
      have hcU : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hc2⟩, hcop⟩
      exact ⟨⟨c, hcU, hrec⟩, div_pos (Int.cast_pos.mpr (decide_eq_true_eq.mp hv_pos)) h297⟩
  rw [hset, Finset.card_image_of_injective _ div297_injective,
    List.toFinset_card_of_nodup posTargets297_nodup]
  decide

/-- Bridge identifying the positive values of `normalizedDedekindSum c 297` over coprime integers
$c$ with the $41$-element rational image set from `b297_pos_values_card`. -/
theorem b297_pos_values_real :
    let U := (Finset.Icc 1 296).filter (fun c ↦ Nat.Coprime c 297)
    let P := (U.image (fun d ↦ 12 * dedekindRec d 297)).filter (0 < ·)
    (∀ c : ℤ, IsCoprime c 297 → 0 < normalizedDedekindSum c 297 →
      ∃ q ∈ P, normalizedDedekindSum c 297 = (q : ℝ)) ∧
    (∀ q ∈ P, ∃ c ∈ U, normalizedDedekindSum (c : ℤ) 297 = (q : ℝ)) := by
  dsimp only
  set U := (Finset.Icc 1 296).filter (fun c ↦ Nat.Coprime c 297)
  set P := (U.image (fun d ↦ 12 * dedekindRec d 297)).filter (0 < ·)
  constructor
  · intro c hc hpos
    obtain ⟨c₀, hc₀U, _, hSc⟩ := exists_mem_u297_of_isCoprime hc
    have hc₀_cop : Nat.Coprime c₀ 297 := (Finset.mem_filter.mp hc₀U).2
    have hrec : normalizedDedekindSum (c₀ : ℤ) 297 =
        ((12 * dedekindRec c₀ 297 : ℚ) : ℝ) :=
      normalizedDedekindSum_natCast_eq_dedekindRec (by decide) hc₀_cop
    set q : ℚ := 12 * dedekindRec c₀ 297
    have hq_real : normalizedDedekindSum c 297 = (q : ℝ) := hSc.trans hrec
    have hq_pos : 0 < q := by rw [hq_real] at hpos; exact Rat.cast_pos.mp hpos
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c₀, hc₀U, rfl⟩, hq_pos⟩, hq_real⟩
  · intro q hqP
    obtain ⟨c, hcU, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hqP).1
    exact ⟨c, hcU, normalizedDedekindSum_natCast_eq_dedekindRec (by decide)
      (Finset.mem_filter.mp hcU).2⟩

/-- For $b = 3^3 \cdot 11 = 297$, the set of distinct positive real values taken by $S(c, 297)$
over coprime integers $c$ has cardinality $41$. -/
theorem b297_pos_values_real_card :
    {x : ℝ | ∃ c : ℤ, IsCoprime c 297 ∧ 0 < normalizedDedekindSum c 297 ∧
      normalizedDedekindSum c 297 = x}.ncard = 41 := by
  set U := (Finset.Icc 1 296).filter (fun c ↦ Nat.Coprime c 297)
  set P := (U.image (fun d ↦ 12 * dedekindRec d 297)).filter (0 < ·)
  obtain ⟨h1, h2⟩ := b297_pos_values_real
  have hset : {x : ℝ | ∃ c : ℤ, IsCoprime c 297 ∧ 0 < normalizedDedekindSum c 297 ∧
      normalizedDedekindSum c 297 = x} =
      ((P.image (fun q : ℚ ↦ (q : ℝ)) : Finset ℝ) : Set ℝ) := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, hpos, rfl⟩
      obtain ⟨q, hqP, hSc⟩ := h1 c hc hpos
      exact ⟨q, hqP, hSc.symm⟩
    · rintro ⟨q, hqP, rfl⟩
      have hq_pos : 0 < q := (Finset.mem_filter.mp hqP).2
      obtain ⟨c, hcU, hSc⟩ := h2 q hqP
      exact ⟨(c : ℤ), Int.isCoprime_iff_nat_coprime.mpr (Finset.mem_filter.mp hcU).2,
        hSc ▸ Rat.cast_pos.mpr hq_pos, hSc⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ Rat.cast_injective,
    b297_pos_values_card]

private def coprimeMod297NeOne (a b : ℕ) : Bool :=
  !(((a % 27) * (b % 27)) % 27 == 1 && ((a % 11) * (b % 11)) % 11 == 1)

private lemma coprimeMod297NeOne_of_mod_ne_one {a b : ℕ} (h : (a * b) % 297 ≠ 1) :
    coprimeMod297NeOne a b = true := by
  by_contra hfalse
  simp only [coprimeMod297NeOne, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
    beq_iff_eq] at hfalse
  obtain ⟨h27, h11⟩ := hfalse
  have hd27 : (27 : ℤ) ∣ (a : ℤ) * (b : ℤ) - 1 := by
    have hz : ((a % 27 * (b % 27) % 27 : ℕ) : ZMod 27) = (1 : ZMod 27) := by
      rw [h27, Nat.cast_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp (by simpa using sub_eq_zero.mpr hz)
  have hd11 : (11 : ℤ) ∣ (a : ℤ) * (b : ℤ) - 1 := by
    have hz : ((a % 11 * (b % 11) % 11 : ℕ) : ZMod 11) = (1 : ZMod 11) := by
      rw [h11, Nat.cast_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp (by simpa using sub_eq_zero.mpr hz)
  have hd297 : (297 : ℤ) ∣ (a : ℤ) * (b : ℤ) - 1 := by
    simpa [show (27 : ℤ) * 11 = 297 by norm_num] using
      (Int.isCoprime_iff_nat_coprime.mpr (by decide) : IsCoprime (27 : ℤ) 11).mul_dvd hd27 hd11
  have hmodN : (a * b : ℕ) ≡ 1 [MOD 297] :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hd297))
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by decide : 1 < 297)] at hmodN
  exact h hmodN

private def hasNontrivialPair297 (tbl : List (ℕ × ℤ)) (c : ℕ) (k : ℤ) : Bool :=
  tbl.any fun p ↦ (p.2 == k) && (p.1 != c) && coprimeMod297NeOne c p.1

private def b297NontrivialTable (tbl : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  tbl.filter fun p ↦ decide (0 < p.2) && hasNontrivialPair297 tbl p.1 p.2

private lemma b297NontrivialTable_mem_target :
    ((b297NontrivialTable full297).all fun p ↦
      p.2 ∈ ([3076, 1712, 1460, 1456, 1136] : List ℤ)) = true := by
  decide

private lemma b297_suitable_witness {c d : ℕ} {val : ℤ} (hc_mem : (c, val) ∈ full297)
    (hd_mem : (d, val) ∈ full297) (hnot_eq : ¬ (c : ℤ) ≡ (d : ℤ) [ZMOD 297])
    (hnot_mul : ¬ (c : ℤ) * (d : ℤ) ≡ 1 [ZMOD 297]) (hval_pos : 0 < val) :
    0 < (val : ℚ) / 297 ∧ (∃ x y : ℤ, IsSuitablePair 297 x y ∧
      normalizedDedekindSum x 297 = (((val : ℚ) / 297 : ℚ) : ℝ)) := by
  obtain ⟨_, _, hcop_c, hrec_c⟩ := full297_spec (c, val) hc_mem
  obtain ⟨_, _, hcop_d, hrec_d⟩ := full297_spec (d, val) hd_mem
  set q : ℚ := (val : ℚ) / 297
  have hq_pos : 0 < q := div_pos (Int.cast_pos.mpr hval_pos) (by norm_num)
  have hSc : normalizedDedekindSum (c : ℤ) 297 = (q : ℝ) := by
    rw [normalizedDedekindSum_natCast_eq_dedekindRec (by decide) hcop_c, hrec_c]
  have hSd : normalizedDedekindSum (d : ℤ) 297 = (q : ℝ) := by
    rw [normalizedDedekindSum_natCast_eq_dedekindRec (by decide) hcop_d, hrec_d]
  have hnz : normalizedDedekindSum (c : ℤ) 297 ≠ 0 := by
    rw [hSc]; exact Rat.cast_ne_zero.mpr hq_pos.ne'
  exact ⟨hq_pos, (c : ℤ), (d : ℤ), ⟨by decide, hcop_c.isCoprime, hcop_d.isCoprime,
    hnot_eq, hnot_mul, hSc.trans hSd.symm, hnz⟩, hSc⟩

/-- For $b = 297$, a positive rational $q > 0$ is achieved by a suitable pair
$(c, d)$ (`IsSuitablePair 297 c d`) if and only if
$q \in \{3076/297, 1712/297, 1460/297, 1456/297, 1136/297\}$. -/
theorem b297_nontrivial_eq_pos_values (q : ℚ) :
    0 < q ∧ (∃ c d : ℤ, IsSuitablePair 297 c d ∧ normalizedDedekindSum c 297 = (q : ℝ)) ↔
      q ∈ ({3076 / 297, 1712 / 297, 1460 / 297, 1456 / 297, 1136 / 297} : Finset ℚ) := by
  have h297 : (0 : ℚ) < 297 := by norm_num
  constructor
  · rintro ⟨hq_pos, c, d, hsuit, hSc⟩
    obtain ⟨c₀, hc₀U, hc₀_mod, hSc₀⟩ := exists_mem_u297_of_isCoprime hsuit.coprime_left
    obtain ⟨d₀, hd₀U, hd₀_mod, hSd₀⟩ := exists_mem_u297_of_isCoprime hsuit.coprime_right
    have hc₀_m := Finset.mem_filter.mp hc₀U; have hd₀_m := Finset.mem_filter.mp hd₀U
    have hc₀_icc := Finset.mem_Icc.mp hc₀_m.1; have hd₀_icc := Finset.mem_Icc.mp hd₀_m.1
    have hne : c₀ ≠ d₀ := by rintro rfl; exact hsuit.not_modEq (hc₀_mod.symm.trans hd₀_mod)
    have hmul : (c₀ * d₀) % 297 ≠ 1 := by
      intro hmod1
      have hmul_mod : (c₀ : ℤ) * (d₀ : ℤ) ≡ 1 [ZMOD 297] :=
        Int.natCast_modEq_iff.mpr (by rw [Nat.ModEq, hmod1])
      exact hsuit.not_mul_modEq_one ((hc₀_mod.symm.mul hd₀_mod.symm).trans hmul_mod)
    obtain ⟨k, hk_mem⟩ := exists_mem_full297 hc₀_icc.1 hc₀_icc.2 hc₀_m.2
    obtain ⟨k', hk'_mem⟩ := exists_mem_full297 hd₀_icc.1 hd₀_icc.2 hd₀_m.2
    have hrec_c₀ := (full297_spec (c₀, k) hk_mem).2.2.2
    have hrec_d₀ := (full297_spec (d₀, k') hk'_mem).2.2.2
    have hq_eq : q = (k : ℚ) / 297 := by
      have hreal : (q : ℝ) = (((k : ℚ) / 297 : ℚ) : ℝ) := by
        rw [← hSc, hSc₀, normalizedDedekindSum_natCast_eq_dedekindRec (by decide) hc₀_m.2, hrec_c₀]
      exact Rat.cast_inj.mp hreal
    have hk_eq : k' = k := by
      have hreal : (((k' : ℚ) / 297 : ℚ) : ℝ) = (((k : ℚ) / 297 : ℚ) : ℝ) := by
        rw [← hrec_d₀, ← normalizedDedekindSum_natCast_eq_dedekindRec (by decide) hd₀_m.2,
          ← hSd₀, ← hsuit.eq_dedekind, hSc, hq_eq]
      exact div297_injective (Rat.cast_inj.mp hreal)
    rw [hk_eq] at hk'_mem
    have hk_pos : 0 < k := by
      rw [hq_eq] at hq_pos; exact Int.cast_pos.mp ((div_pos_iff_of_pos_right h297).mp hq_pos)
    have hany : hasNontrivialPair297 full297 c₀ k = true := by
      rw [hasNontrivialPair297, List.any_eq_true]
      refine ⟨(d₀, k), hk'_mem, ?_⟩
      simp [hne.symm, coprimeMod297NeOne_of_mod_ne_one hmul]
    have hnt_mem : (c₀, k) ∈ b297NontrivialTable full297 := by
      rw [b297NontrivialTable, List.mem_filter]; exact ⟨hk_mem, by simp [hk_pos, hany]⟩
    have hmem_list : k ∈ ([3076, 1712, 1460, 1456, 1136] : List ℤ) := by
      simpa using List.all_eq_true.mp b297NontrivialTable_mem_target (c₀, k) hnt_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_list
    rcases hmem_list with rfl | rfl | rfl | rfl | rfl <;> simp [hq_eq]
  · intro hq
    have h179 : (179, (3076 : ℤ)) ∈ full297 :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(118, -3076), by decide, by decide⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact b297_suitable_witness (c := 26) (d := 179) (val := 3076)
        (List.mem_append_left _ (by decide)) h179 (by decide) (by decide) (by omega)
    · exact b297_suitable_witness (c := 70) (d := 103) (val := 1712)
        (List.mem_append_left _ (by decide)) (List.mem_append_left _ (by decide))
        (by decide) (by decide) (by omega)
    · exact b297_suitable_witness (c := 28) (d := 46) (val := 1460)
        (List.mem_append_left _ (by decide)) (List.mem_append_left _ (by decide))
        (by decide) (by decide) (by omega)
    · exact b297_suitable_witness (c := 62) (d := 107) (val := 1456)
        (List.mem_append_left _ (by decide)) (List.mem_append_left _ (by decide))
        (by decide) (by decide) (by omega)
    · exact b297_suitable_witness (c := 64) (d := 82) (val := 1136)
        (List.mem_append_left _ (by decide)) (List.mem_append_left _ (by decide))
        (by decide) (by decide) (by omega)

/-- Real-valued characterization for $b = 297$: a positive real number $x > 0$ is achieved
by a suitable pair $(c, d)$ (`IsSuitablePair 297 c d`) if and only if
$x \in \{3076/297, 1712/297, 1460/297, 1456/297, 1136/297\}$. -/
theorem b297_nontrivial_eq_pos_values_real (x : ℝ) :
    0 < x ∧ (∃ c d : ℤ, IsSuitablePair 297 c d ∧ normalizedDedekindSum c 297 = x) ↔
      x ∈ ({3076 / 297, 1712 / 297, 1460 / 297, 1456 / 297, 1136 / 297} : Finset ℝ) := by
  constructor
  · rintro ⟨hx_pos, c, d, hsuit, hSc⟩
    have hpos : 0 < normalizedDedekindSum c 297 := hSc ▸ hx_pos
    obtain ⟨q, _, hq_eq⟩ := b297_pos_values_real.1 c hsuit.coprime_left hpos
    have hx_eq : x = (q : ℝ) := hSc.symm.trans hq_eq
    have hq_pos : 0 < q := Rat.cast_pos.mp (hx_eq ▸ hx_pos)
    have hq_mem : q ∈ ({3076 / 297, 1712 / 297, 1460 / 297, 1456 / 297, 1136 / 297} : Finset ℚ) :=
      (b297_nontrivial_eq_pos_values q).mp ⟨hq_pos, c, d, hsuit, hq_eq⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl <;> simp [hx_eq]
  · intro hx
    have from_rat : ∀ q : ℚ,
        q ∈ ({3076 / 297, 1712 / 297, 1460 / 297, 1456 / 297, 1136 / 297} : Finset ℚ) →
        x = (q : ℝ) →
        0 < x ∧ (∃ c d : ℤ, IsSuitablePair 297 c d ∧ normalizedDedekindSum c 297 = x) := by
      rintro q hq rfl
      obtain ⟨hq_pos, hsuit⟩ := (b297_nontrivial_eq_pos_values q).mpr hq
      exact ⟨Rat.cast_pos.mpr hq_pos, hsuit⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact from_rat (3076 / 297) (by simp) (by push_cast; rfl)
    · exact from_rat (1712 / 297) (by simp) (by push_cast; rfl)
    · exact from_rat (1460 / 297) (by simp) (by push_cast; rfl)
    · exact from_rat (1456 / 297) (by simp) (by push_cast; rfl)
    · exact from_rat (1136 / 297) (by simp) (by push_cast; rfl)

/-- For $b = 3^3 \cdot 11 = 297$, the set of distinct positive real values of $S(c, 297)$
admitting nontrivial equalities (suitable pairs for $297$) has cardinality $5$. -/
theorem b297_nontrivial_eq_pos_values_card :
    {x : ℝ | 0 < x ∧ ∃ c d : ℤ, IsSuitablePair 297 c d ∧
      normalizedDedekindSum c 297 = x}.ncard = 5 := by
  have hset : {x : ℝ | 0 < x ∧ ∃ c d : ℤ, IsSuitablePair 297 c d ∧
      normalizedDedekindSum c 297 = x} =
      (({3076 / 297, 1712 / 297, 1460 / 297, 1456 / 297, 1136 / 297} : Finset ℝ) : Set ℝ) := by
    ext x
    exact b297_nontrivial_eq_pos_values_real x
  rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]

end Modulus297

/-! ### 3. Concrete modulus calculations for `b = 455` and `b = 253` -/

section Moduli455And253

private lemma crt_pair_unique {p q : ℕ} (hcop : IsCoprime (p : ℤ) (q : ℤ))
    {a b : ℕ} (ha : a < p * q) (hb : b < p * q)
    (hp : (a : ZMod p) = (b : ZMod p)) (hq : (a : ZMod q) = (b : ZMod q)) : a = b := by
  have hdp : (p : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; exact sub_eq_zero.mpr hp)
  have hdq : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by push_cast; exact sub_eq_zero.mpr hq)
  have hdpq : ((p * q : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    push_cast; exact hcop.mul_dvd hdp hdq
  obtain ⟨k, hk⟩ := hdpq
  have haZ : (a : ℤ) < ((p * q : ℕ) : ℤ) := Int.ofNat_lt.mpr ha
  have hbZ : (b : ℤ) < ((p * q : ℕ) : ℤ) := Int.ofNat_lt.mpr hb
  have hk0 : k = 0 := by nlinarith
  subst hk0; simp at hk; omega

private lemma crt_455_unique {a b : ℕ} (ha : a ≤ 454) (hb : b ≤ 454)
    (h5 : (a : ZMod 5) = (b : ZMod 5)) (h7 : (a : ZMod 7) = (b : ZMod 7))
    (h13 : (a : ZMod 13) = (b : ZMod 13)) : a = b := by
  have h35 : (a : ZMod 35) = (b : ZMod 35) := by
    have ha5 : ((a % 35 : ℕ) : ZMod 5) = (a : ZMod 5) := by
      rw [← ZMod.natCast_mod, Nat.mod_mod_of_dvd a (by decide : 5 ∣ 35), ZMod.natCast_mod]
    have hb5 : ((b % 35 : ℕ) : ZMod 5) = (b : ZMod 5) := by
      rw [← ZMod.natCast_mod, Nat.mod_mod_of_dvd b (by decide : 5 ∣ 35), ZMod.natCast_mod]
    have ha7 : ((a % 35 : ℕ) : ZMod 7) = (a : ZMod 7) := by
      rw [← ZMod.natCast_mod, Nat.mod_mod_of_dvd a (by decide : 7 ∣ 35), ZMod.natCast_mod]
    have hb7 : ((b % 35 : ℕ) : ZMod 7) = (b : ZMod 7) := by
      rw [← ZMod.natCast_mod, Nat.mod_mod_of_dvd b (by decide : 7 ∣ 35), ZMod.natCast_mod]
    have heq := crt_pair_unique
      (Int.isCoprime_iff_nat_coprime.mpr (by decide) : IsCoprime (5 : ℤ) 7)
      (by omega : a % 35 < 5 * 7) (by omega : b % 35 < 5 * 7)
      (ha5.trans (h5.trans hb5.symm)) (ha7.trans (h7.trans hb7.symm))
    rw [← ZMod.natCast_mod a 35, ← ZMod.natCast_mod b 35, heq]
  exact crt_pair_unique (Int.isCoprime_iff_nat_coprime.mpr (by decide) : IsCoprime (35 : ℤ) 13)
    (show a < 35 * 13 from Nat.lt_of_le_of_lt ha (by decide))
    (show b < 35 * 13 from Nat.lt_of_le_of_lt hb (by decide)) h35 h13

private lemma crt_253_unique {a b : ℕ} (ha : a ≤ 252) (hb : b ≤ 252)
    (h11 : (a : ZMod 11) = (b : ZMod 11)) (h23 : (a : ZMod 23) = (b : ZMod 23)) : a = b :=
  crt_pair_unique (Int.isCoprime_iff_nat_coprime.mpr (by decide) : IsCoprime (11 : ℤ) 23)
    (show a < 11 * 23 from Nat.lt_of_le_of_lt ha (by decide))
    (show b < 11 * 23 from Nat.lt_of_le_of_lt hb (by decide)) h11 h23

private lemma zmod_inv_eq_of_mul_eq_one {p : ℕ} (hp : p.Prime) {a b : ZMod p}
    (h : a * b = 1) : a⁻¹ = b := by
  have : Fact p.Prime := ⟨hp⟩
  exact inv_eq_of_mul_eq_one_right h

private lemma zmod_mem_pair_of_dvd {b p : ℕ} (hp : p.Prime) {c : ℤ} {d : ℕ}
    (hdiv : (p : ℤ) ∣ (b : ℤ)) (hdvd : (b : ℤ) ∣ (c - (d : ℤ)) * (c * (d : ℤ) - 1)) :
    (d : ZMod p) ∈ ({(c : ZMod p), (c : ZMod p)⁻¹} : Finset (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd := dvd_trans hdiv hdvd
  have hz : ((c : ZMod p) - (d : ZMod p)) * ((c : ZMod p) * (d : ZMod p) - 1) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
  rw [mem_insert, mem_singleton]
  rcases mul_eq_zero.mp hz with h1 | h2
  · left; exact (sub_eq_zero.mp h1).symm
  · right; exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h2)

private lemma normDedekind_455_eq {a : ℕ} {v : ℤ} (ha : Nat.Coprime a 455)
    (hmem : (a, 455, v) ∈ tblChunk4) :
    normalizedDedekindSum (a : ℤ) 455 = (((v : ℚ) / 455 : ℚ) : ℝ) := by
  rw [normalizedDedekindSum_natCast_eq_dedekindRec (by decide) ha,
    dedekindTable_sound a 455 v (Or.inr (Or.inr (Or.inr hmem)))]
  norm_num

/-- For the square-free three-prime modulus $b = 455 = 5 \cdot 7 \cdot 13$, the equal-value count
at $c = 32$ is $N(32, 455) = 6$. -/
theorem equalValueCount_32_455 : equalValueCount 32 455 = 6 := by
  rw [equalValueCount_def]
  have hnorm32 : normalizedDedekindSum 32 455 = (((4710 : ℚ) / 455 : ℚ) : ℝ) :=
    normDedekind_455_eq (by decide) (by decide)
  have hfilt : (Finset.Icc 1 454).filter (fun d : ℕ ↦
      Nat.Coprime d 455 ∧ normalizedDedekindSum (d : ℤ) 455 = normalizedDedekindSum 32 455) =
      {32, 37, 58, 102, 123, 128} := by
    ext d
    simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨_, hd454⟩, hdcop, hd_eq⟩
      have hdvd : (455 : ℤ) ∣ (32 - (d : ℤ)) * (32 * (d : ℤ) - 1) :=
        normalizedDedekindSum_dvd_of_eq (by decide)
          (Int.isCoprime_iff_nat_coprime.mpr (by decide)) hdcop.isCoprime hd_eq.symm
      have zmod_pair : ∀ (p : ℕ), p.Prime → ∀ (r₁ r₂ : ZMod p),
          (p : ℤ) ∣ 455 → ((32 : ℤ) : ZMod p) = r₁ → r₁ * r₂ = 1 →
          (d : ZMod p) = r₁ ∨ (d : ZMod p) = r₂ := by
        intro p hp r₁ r₂ hdiv hr₁ hmul
        have hm := zmod_mem_pair_of_dvd hp hdiv hdvd
        rw [hr₁, zmod_inv_eq_of_mul_eq_one hp hmul, mem_insert, mem_singleton] at hm
        exact hm
      have h5 := zmod_pair 5 (by decide) 2 3 (by decide) (by decide) (by decide)
      have h7 := zmod_pair 7 (by decide) 4 2 (by decide) (by decide) (by decide)
      have h13 := zmod_pair 13 (by decide) 6 11 (by decide) (by decide) (by decide)
      rcases h5 with h5 | h5 <;> rcases h7 with h7 | h7 <;> rcases h13 with h13 | h13
      · exact Or.inl (crt_455_unique (b := 32) hd454 (by decide)
          (h5.trans (by decide)) (h7.trans (by decide)) (h13.trans (by decide)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (crt_455_unique (b := 102) hd454 (by decide)
          (h5.trans (by decide)) (h7.trans (by decide)) (h13.trans (by decide))))))
      · exfalso
        have hd422 : d = 422 := crt_455_unique (b := 422) hd454 (by decide)
          (h5.trans (by decide)) (h7.trans (by decide)) (h13.trans (by decide))
        subst hd422
        rw [normDedekind_455_eq (v := -6210) (by decide) (by decide), hnorm32,
          Rat.cast_inj] at hd_eq
        norm_num at hd_eq
      · exact Or.inr (Or.inl (crt_455_unique (b := 37) hd454 (by decide)
          (h5.trans (by decide)) (h7.trans (by decide)) (h13.trans (by decide))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (crt_455_unique (b := 123) hd454 (by decide)
          (h5.trans (by decide)) (h7.trans (by decide)) (h13.trans (by decide)))))))
      · exfalso
        have hd193 : d = 193 := crt_455_unique (b := 193) hd454 (by decide)
          (h5.trans (by decide)) (h7.trans (by decide)) (h13.trans (by decide))
        subst hd193
        rw [normDedekind_455_eq (v := -6210) (by decide) (by decide), hnorm32,
          Rat.cast_inj] at hd_eq
        norm_num at hd_eq
      · exact Or.inr (Or.inr (Or.inl (crt_455_unique (b := 58) hd454 (by decide)
          (h5.trans (by decide)) (h7.trans (by decide)) (h13.trans (by decide)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (crt_455_unique (b := 128) hd454 (by decide)
          (h5.trans (by decide)) (h7.trans (by decide)) (h13.trans (by decide)))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨by decide, by decide⟩, by decide, rfl⟩
      · exact ⟨⟨by decide, by decide⟩, by decide, by
          rw [normDedekind_455_eq (v := 4710) (by decide) (by decide), hnorm32]; norm_num⟩
      · exact ⟨⟨by decide, by decide⟩, by decide, by
          rw [normDedekind_455_eq (v := 4710) (by decide) (by decide), hnorm32]; norm_num⟩
      · exact ⟨⟨by decide, by decide⟩, by decide, by
          rw [normDedekind_455_eq (v := 4710) (by decide) (by decide), hnorm32]; norm_num⟩
      · exact ⟨⟨by decide, by decide⟩, by decide, by
          rw [normDedekind_455_eq (v := 4710) (by decide) (by decide), hnorm32]; norm_num⟩
      · exact ⟨⟨by decide, by decide⟩, by decide, by
          rw [normDedekind_455_eq (v := 4710) (by decide) (by decide), hnorm32]; norm_num⟩
  rw [hfilt]; decide

private lemma zmod_pair_mem {p : ℕ} (hp : p.Prime) {x y : ZMod p} (h : x * y = 1) :
    x ∈ ({x, x⁻¹} : Finset (ZMod p)) ∧ y ∈ ({x, x⁻¹} : Finset (ZMod p)) := by
  rw [zmod_inv_eq_of_mul_eq_one hp h]; simp

private lemma absurd_inv_self {p : ℕ} (hp : p.Prime) {x : ZMod p}
    (hxinv : x ≠ x⁻¹) (h : x * x = 1) : False :=
  hxinv (zmod_inv_eq_of_mul_eq_one hp h).symm

private lemma zmod5_pair_cases (x : ZMod 5) (hx0 : x ≠ 0) (hxinv : x ≠ x⁻¹) :
    (2 : ZMod 5) ∈ ({x, x⁻¹} : Finset (ZMod 5)) ∧ (3 : ZMod 5) ∈ ({x, x⁻¹} : Finset (ZMod 5)) := by
  fin_cases x
  · exact absurd rfl hx0
  · exact False.elim (absurd_inv_self (p := 5) (by decide) hxinv (by decide))
  · exact zmod_pair_mem (p := 5) (by decide) (by decide)
  · exact (zmod_pair_mem (p := 5) (by decide) (by decide)).symm
  · exact False.elim (absurd_inv_self (p := 5) (by decide) hxinv (by decide))

private lemma zmod7_pair_cases (x : ZMod 7) (hx0 : x ≠ 0) (hxinv : x ≠ x⁻¹) :
    ((2 : ZMod 7) ∈ ({x, x⁻¹} : Finset (ZMod 7)) ∧ (4 : ZMod 7) ∈ ({x, x⁻¹} : Finset (ZMod 7))) ∨
    ((3 : ZMod 7) ∈ ({x, x⁻¹} : Finset (ZMod 7)) ∧
      (5 : ZMod 7) ∈ ({x, x⁻¹} : Finset (ZMod 7))) := by
  fin_cases x
  · exact absurd rfl hx0
  · exact False.elim (absurd_inv_self (p := 7) (by decide) hxinv (by decide))
  · exact Or.inl (zmod_pair_mem (p := 7) (by decide) (by decide))
  · exact Or.inr (zmod_pair_mem (p := 7) (by decide) (by decide))
  · exact Or.inl (zmod_pair_mem (p := 7) (by decide) (by decide)).symm
  · exact Or.inr (zmod_pair_mem (p := 7) (by decide) (by decide)).symm
  · exact False.elim (absurd_inv_self (p := 7) (by decide) hxinv (by decide))

private lemma zmod13_pair_cases (x : ZMod 13) (hx0 : x ≠ 0) (hxinv : x ≠ x⁻¹) :
    ((2 : ZMod 13) ∈ ({x, x⁻¹} : Finset (ZMod 13)) ∧
      (7 : ZMod 13) ∈ ({x, x⁻¹} : Finset (ZMod 13))) ∨
    ((3 : ZMod 13) ∈ ({x, x⁻¹} : Finset (ZMod 13)) ∧
      (9 : ZMod 13) ∈ ({x, x⁻¹} : Finset (ZMod 13))) ∨
    ((4 : ZMod 13) ∈ ({x, x⁻¹} : Finset (ZMod 13)) ∧
      (10 : ZMod 13) ∈ ({x, x⁻¹} : Finset (ZMod 13))) ∨
    ((5 : ZMod 13) ∈ ({x, x⁻¹} : Finset (ZMod 13)) ∧
      (8 : ZMod 13) ∈ ({x, x⁻¹} : Finset (ZMod 13))) ∨
    ((6 : ZMod 13) ∈ ({x, x⁻¹} : Finset (ZMod 13)) ∧
      (11 : ZMod 13) ∈ ({x, x⁻¹} : Finset (ZMod 13))) := by
  fin_cases x
  · exact absurd rfl hx0
  · exact False.elim (absurd_inv_self (p := 13) (by decide) hxinv (by decide))
  · exact Or.inl (zmod_pair_mem (p := 13) (by decide) (by decide))
  · exact Or.inr (Or.inl (zmod_pair_mem (p := 13) (by decide) (by decide)))
  · exact Or.inr (Or.inr (Or.inl (zmod_pair_mem (p := 13) (by decide) (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (zmod_pair_mem (p := 13) (by decide) (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (zmod_pair_mem (p := 13) (by decide) (by decide)))))
  · exact Or.inl (zmod_pair_mem (p := 13) (by decide) (by decide)).symm
  · exact Or.inr (Or.inr (Or.inr (Or.inl (zmod_pair_mem (p := 13) (by decide) (by decide)).symm)))
  · exact Or.inr (Or.inl (zmod_pair_mem (p := 13) (by decide) (by decide)).symm)
  · exact Or.inr (Or.inr (Or.inl (zmod_pair_mem (p := 13) (by decide) (by decide)).symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (zmod_pair_mem (p := 13) (by decide) (by decide)).symm)))
  · exact False.elim (absurd_inv_self (p := 13) (by decide) hxinv (by decide))

private lemma zmod_ne_zero_of_isCoprime {b p : ℕ} (hp : p.Prime) {c : ℤ}
    (hc : IsCoprime c (b : ℤ)) (hdiv : (p : ℤ) ∣ (b : ℤ)) : (c : ZMod p) ≠ 0 := by
  intro h0
  have hpc : (p : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0
  obtain ⟨u, v, huv⟩ := hc
  have hp1 : (p : ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right hpc u) (dvd_mul_of_dvd_right hdiv v)
  have hp_le : p ≤ 1 := by exact_mod_cast Int.le_of_dvd zero_lt_one hp1
  have hp_ge := hp.two_le; omega

private def pairs455 : List (ℕ × ℕ × ℤ × ℤ) :=
  [(2,72,102150,3870),(107,282,-10830,90),(212,277,-2430,8490),(317,177,-1170,9750),
   (422,37,-6210,4710),(262,332,6210,-4710),(367,432,2430,-8490),(17,192,10830,-90),
   (122,437,1170,-9750),(227,297,-102150,-3870)]

private lemma pairs455_valid :
    (pairs455.all fun t ↦ (1 ≤ t.1) && (t.1 ≤ 454) && (1 ≤ t.2.1) && (t.2.1 ≤ 454) &&
      (t.2.2.1 != t.2.2.2) && ((t.1, 455, t.2.2.1) ∈ tblChunk4) &&
      ((t.2.1, 455, t.2.2.2) ∈ tblChunk4)) = true := by
  decide

/-- For $b = 455 = 5 \cdot 7 \cdot 13$, there is no coprime argument $c$ with $N(c, 455) = 8$. -/
theorem equalValueCount_455_ne_eight : ∀ c : ℤ, IsCoprime c 455 → equalValueCount c 455 ≠ 8 := by
  intro c hc h8
  rw [equalValueCount_def] at h8
  set S : Finset ℕ := (Finset.Icc 1 454).filter fun d : ℕ ↦
    Nat.Coprime d 455 ∧ normalizedDedekindSum (d : ℤ) 455 = normalizedDedekindSum c 455
  let φ : ℕ → ZMod 5 × ZMod 7 × ZMod 13 := fun d ↦ ((d : ZMod 5), (d : ZMod 7), (d : ZMod 13))
  have hinj : Set.InjOn φ S := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 := mem_Icc.mp (mem_filter.mp hd₁).1; have h2 := mem_Icc.mp (mem_filter.mp hd₂).1
    exact crt_455_unique h1.2 h2.2 (congrArg Prod.fst heq)
      (congrArg (Prod.fst ∘ Prod.snd) heq) (congrArg (Prod.snd ∘ Prod.snd) heq)
  let A5 : Finset (ZMod 5) := {(c : ZMod 5), (c : ZMod 5)⁻¹}
  let A7 : Finset (ZMod 7) := {(c : ZMod 7), (c : ZMod 7)⁻¹}
  let A13 : Finset (ZMod 13) := {(c : ZMod 13), (c : ZMod 13)⁻¹}
  have hsub : S.image φ ⊆ A5 ×ˢ (A7 ×ˢ A13) := by
    intro x hx; rcases mem_image.mp hx with ⟨d, hdS, rfl⟩; have hdm := mem_filter.mp hdS
    have hdvd : (455 : ℤ) ∣ (c - (d : ℤ)) * (c * (d : ℤ) - 1) :=
      normalizedDedekindSum_dvd_of_eq (by decide) hc hdm.2.1.isCoprime hdm.2.2.symm
    exact mem_product.mpr ⟨zmod_mem_pair_of_dvd (by decide) (by decide) hdvd,
      mem_product.mpr ⟨zmod_mem_pair_of_dvd (by decide) (by decide) hdvd,
        zmod_mem_pair_of_dvd (by decide) (by decide) hdvd⟩⟩
  have hcard_img : (S.image φ).card = 8 := by rw [Finset.card_image_of_injOn hinj, h8]
  have hle_prod : 8 ≤ A5.card * (A7.card * A13.card) := by
    simpa [hcard_img, Finset.card_product] using Finset.card_le_card hsub
  have hc5 : A5.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hc7 : A7.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hc13 : A13.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hcards : A5.card = 2 ∧ A7.card = 2 ∧ A13.card = 2 := by
    have h713 := Nat.mul_le_mul hc7 hc13; have h513 := Nat.mul_le_mul hc5 hc13
    have h57 := Nat.mul_le_mul hc5 hc7; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have himg_eq : S.image φ = A5 ×ˢ (A7 ×ˢ A13) :=
    Finset.eq_of_subset_of_card_le hsub (by
      simp [Finset.card_product, hcards.1, hcards.2.1, hcards.2.2, hcard_img])
  have hmem_S : ∀ w : ℕ, 1 ≤ w → w ≤ 454 →
      (w : ZMod 5) ∈ A5 → (w : ZMod 7) ∈ A7 → (w : ZMod 13) ∈ A13 → w ∈ S := by
    intro w _ hw2 hw5 hw7 hw13
    have hw_img : φ w ∈ S.image φ := by
      rw [himg_eq]; exact mem_product.mpr ⟨hw5, mem_product.mpr ⟨hw7, hw13⟩⟩
    rcases mem_image.mp hw_img with ⟨d, hdS, hdφ⟩
    have hd_icc := mem_Icc.mp (mem_filter.mp hdS).1
    have hwd : d = w := crt_455_unique hd_icc.2 hw2 (congrArg Prod.fst hdφ)
      (congrArg (Prod.fst ∘ Prod.snd) hdφ) (congrArg (Prod.snd ∘ Prod.snd) hdφ)
    rwa [← hwd]
  have hcontra : ∀ (w₁ w₂ : ℕ) (v₁ v₂ : ℤ), (w₁, w₂, v₁, v₂) ∈ pairs455 →
      (w₁ : ZMod 5) ∈ A5 → (w₁ : ZMod 7) ∈ A7 → (w₁ : ZMod 13) ∈ A13 →
      (w₂ : ZMod 5) ∈ A5 → (w₂ : ZMod 7) ∈ A7 → (w₂ : ZMod 13) ∈ A13 → False := by
    intro w₁ w₂ v₁ v₂ hmem_p h15 h17 h113 h25 h27 h213
    have hv := List.all_eq_true.mp pairs455_valid (w₁, w₂, v₁, v₂) hmem_p
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨h1a, h1b⟩, h2a⟩, h2b⟩, hvne⟩, hm1_tbl⟩, hm2_tbl⟩
    have hm1 := mem_filter.mp (hmem_S w₁ h1a h1b h15 h17 h113)
    have hm2 := mem_filter.mp (hmem_S w₂ h2a h2b h25 h27 h213)
    have hSeq : normalizedDedekindSum (w₁ : ℤ) 455 = normalizedDedekindSum (w₂ : ℤ) 455 :=
      hm1.2.2.trans hm2.2.2.symm
    rw [normDedekind_455_eq hm1.2.1 hm1_tbl, normDedekind_455_eq hm2.2.1 hm2_tbl,
      Rat.cast_inj] at hSeq
    have hv_eq : (v₁ : ℚ) = (v₂ : ℚ) := by linarith
    exact hvne (Int.cast_injective hv_eq)
  have hc5_inv : (c : ZMod 5) ≠ (c : ZMod 5)⁻¹ := fun h ↦ by
    have : A5.card = 1 := by dsimp [A5]; rw [← h, Finset.pair_eq_singleton, Finset.card_singleton]
    omega
  have hc7_inv : (c : ZMod 7) ≠ (c : ZMod 7)⁻¹ := fun h ↦ by
    have : A7.card = 1 := by dsimp [A7]; rw [← h, Finset.pair_eq_singleton, Finset.card_singleton]
    omega
  have hc13_inv : (c : ZMod 13) ≠ (c : ZMod 13)⁻¹ := fun h ↦ by
    have : A13.card = 1 := by
      dsimp [A13]; rw [← h, Finset.pair_eq_singleton, Finset.card_singleton]
    omega
  have h5_23 := zmod5_pair_cases (c : ZMod 5)
    (zmod_ne_zero_of_isCoprime (by decide) hc (by decide)) hc5_inv
  have h7_cases := zmod7_pair_cases (c : ZMod 7)
    (zmod_ne_zero_of_isCoprime (by decide) hc (by decide)) hc7_inv
  have h13_cases := zmod13_pair_cases (c : ZMod 13)
    (zmod_ne_zero_of_isCoprime (by decide) hc (by decide)) hc13_inv
  rcases h7_cases with ⟨h7a, h7b⟩ | ⟨h7a, h7b⟩ <;>
    rcases h13_cases with ⟨h13a, h13b⟩ | ⟨h13a, h13b⟩ | ⟨h13a, h13b⟩ |
      ⟨h13a, h13b⟩ | ⟨h13a, h13b⟩
  · exact hcontra 2 72 102150 3870 (by decide) h5_23.1 h7a h13a h5_23.1 h7a h13b
  · exact hcontra 107 282 (-10830) 90 (by decide) h5_23.1 h7a h13a h5_23.1 h7a h13b
  · exact hcontra 212 277 (-2430) 8490 (by decide) h5_23.1 h7a h13a h5_23.1 h7b h13a
  · exact hcontra 317 177 (-1170) 9750 (by decide) h5_23.1 h7a h13a h5_23.1 h7a h13b
  · exact hcontra 422 37 (-6210) 4710 (by decide) h5_23.1 h7a h13a h5_23.1 h7a h13b
  · exact hcontra 262 332 6210 (-4710) (by decide) h5_23.1 h7a h13a h5_23.1 h7a h13b
  · exact hcontra 367 432 2430 (-8490) (by decide) h5_23.1 h7a h13a h5_23.1 h7b h13a
  · exact hcontra 17 192 10830 (-90) (by decide) h5_23.1 h7a h13a h5_23.1 h7a h13b
  · exact hcontra 122 437 1170 (-9750) (by decide) h5_23.1 h7a h13a h5_23.1 h7a h13b
  · exact hcontra 227 297 (-102150) (-3870) (by decide) h5_23.1 h7a h13a h5_23.1 h7a h13b

/-- Unconditional form of `equalValueCount_455_ne_eight`: for every integer $c$ (without assuming
$\gcd(c, 455) = 1$), $N(c, 455) \ne 8$. -/
theorem equalValueCount_455_ne_eight_all : ∀ c : ℤ, equalValueCount c 455 ≠ 8 := by
  intro c h8
  rw [equalValueCount_def] at h8
  set S : Finset ℕ := (Icc 1 454).filter fun d : ℕ ↦
    Nat.Coprime d 455 ∧ normalizedDedekindSum (d : ℤ) 455 = normalizedDedekindSum c 455
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hd₀_m := mem_filter.mp hd₀
  have heq : equalValueCount c 455 = equalValueCount (d₀ : ℤ) 455 := by
    simp only [equalValueCount_def, hd₀_m.2.2]
  exact equalValueCount_455_ne_eight (d₀ : ℤ) hd₀_m.2.1.isCoprime
    (heq ▸ (by simpa [equalValueCount_def] using h8))

private lemma zmod23_eq_one_of_one_sub_mul {x : ZMod 23} (h : (1 - x) * (1 * x - 1) = 0) :
    x = 1 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  rcases mul_eq_zero.mp h with h1 | h2
  · exact (sub_eq_zero.mp h1).symm
  · rw [one_mul] at h2; exact sub_eq_zero.mp h2

private lemma b253_cong_card {c s₁ s₂ : ℕ} (hs₁ : s₁ ≤ 252) (hs₂ : s₂ ≤ 252)
    (h11 : ∀ x : ZMod 11, ((c : ZMod 11) - x) * ((c : ZMod 11) * x - 1) = 0 →
      x = (s₁ : ZMod 11) ∨ x = (s₂ : ZMod 11))
    (hc23 : (c : ZMod 23) = 1) (hs₁23 : (s₁ : ZMod 23) = 1) (hs₂23 : (s₂ : ZMod 23) = 1)
    (hmem₁ : 1 ≤ s₁ ∧ (253 : ℤ) ∣ ((c : ℤ) - (s₁ : ℤ)) * ((c : ℤ) * (s₁ : ℤ) - 1))
    (hmem₂ : 1 ≤ s₂ ∧ (253 : ℤ) ∣ ((c : ℤ) - (s₂ : ℤ)) * ((c : ℤ) * (s₂ : ℤ) - 1))
    (hne : s₁ ≠ s₂) :
    ((Finset.Icc 1 252).filter fun d : ℕ ↦
      (253 : ℤ) ∣ ((c : ℤ) - (d : ℤ)) * ((c : ℤ) * (d : ℤ) - 1)).card = 2 := by
  have hfilt : (Finset.Icc 1 252).filter (fun d : ℕ ↦
      (253 : ℤ) ∣ ((c : ℤ) - (d : ℤ)) * ((c : ℤ) * (d : ℤ) - 1)) = {s₁, s₂} := by
    ext d
    simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨_, hd252⟩, hdvd⟩
      have hd11 : (11 : ℤ) ∣ ((c : ℤ) - (d : ℤ)) * ((c : ℤ) * (d : ℤ) - 1) :=
        dvd_trans (by decide) hdvd
      have hd23 : (23 : ℤ) ∣ ((c : ℤ) - (d : ℤ)) * ((c : ℤ) * (d : ℤ) - 1) :=
        dvd_trans (by decide) hdvd
      have hz11 : ((c : ZMod 11) - (d : ZMod 11)) * ((c : ZMod 11) * (d : ZMod 11) - 1) = 0 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hd11
      have hz23 : ((c : ZMod 23) - (d : ZMod 23)) * ((c : ZMod 23) * (d : ZMod 23) - 1) = 0 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mpr hd23
      rw [hc23] at hz23
      have hd_23 : (d : ZMod 23) = 1 := zmod23_eq_one_of_one_sub_mul hz23
      rcases h11 (d : ZMod 11) hz11 with hd11' | hd11'
      · exact Or.inl (crt_253_unique hd252 hs₁ hd11' (hd_23.trans hs₁23.symm))
      · exact Or.inr (crt_253_unique hd252 hs₂ hd11' (hd_23.trans hs₂23.symm))
    · rintro (rfl | rfl)
      · exact ⟨⟨hmem₁.1, hs₁⟩, hmem₁.2⟩
      · exact ⟨⟨hmem₂.1, hs₂⟩, hmem₂.2⟩
  rw [hfilt, Finset.card_pair hne]

/-- Explicit $b = 253 = 11 \cdot 23$ verification at $k = 1$, $r = 2$, $p_0 = 11$, $p_1 = 23$,
and $c = 93$ ($93 \equiv 5 \equiv (3 + 7) / 2 \pmod{11}$ with $7^2 \equiv 5 \pmod{11}$, and
$93 \equiv 1 \pmod{23}$): there are exactly $2 = 2^k$ solutions $d \in \{1, \dots, 252\}$ to
$253 \mid (93 - d)(93 d - 1)$, namely $93$ and $185$ (rather than $2^r = 4$). -/
theorem thm3_proof_cong_count_253 :
    let p : Fin 2 → ℕ := ![11, 23]
    (∀ i, (p i).Prime) ∧ Function.Injective p ∧
      ((p 0 : ℤ) ≡ 1 [ZMOD 5]) ∧ ((p 1 : ℤ) ≡ 1 [ZMOD (p 0 : ℤ)]) ∧
      ((7 : ℤ) ^ 2 ≡ 5 [ZMOD 11]) ∧ ((93 : ℤ) ≡ 5 [ZMOD 11]) ∧ ((93 : ℤ) ≡ 1 [ZMOD 23]) ∧
      normalizedDedekindSum 93 253 = ((23 : ℝ) ^ 2 + 2) / 253 - 3 ∧
      ((Finset.Icc 1 252).filter fun d : ℕ ↦
        (253 : ℤ) ∣ (93 - (d : ℤ)) * (93 * (d : ℤ) - 1)).card = 2 ∧
      (2 : ℕ) ^ 2 ≠ 2 := by
  have hp_prime : ∀ i : Fin 2, ((![11, 23] : Fin 2 → ℕ) i).Prime := by
    intro i; fin_cases i <;> decide
  have hp_inj : Function.Injective (![11, 23] : Fin 2 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hS93 : normalizedDedekindSum 93 253 = ((23 : ℝ) ^ 2 + 2) / 253 - 3 := by
    have hrec : 12 * dedekindRec 93 253 = (-228 : ℚ) / 253 :=
      dedekindTable_sound 93 253 (-228) (Or.inr (Or.inr (Or.inl (by decide))))
    rw [show (93 : ℤ) = ((93 : ℕ) : ℤ) from rfl,
      normalizedDedekindSum_natCast_eq_dedekindRec (a := 93) (b := 253) (by decide) (by decide),
      hrec]
    norm_num
  have hcnt : ((Finset.Icc 1 252).filter fun d : ℕ ↦
      (253 : ℤ) ∣ (93 - (d : ℤ)) * (93 * (d : ℤ) - 1)).card = 2 :=
    b253_cong_card (c := 93) (s₁ := 93) (s₂ := 185) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      ⟨by decide, ⟨0, by norm_num⟩⟩ ⟨by decide, ⟨-6256, by norm_num⟩⟩ (by decide)
  exact ⟨hp_prime, hp_inj, by decide, by decide, by decide, by decide, by decide, hS93, hcnt,
    by decide⟩

end Moduli455And253

end Papers.arxiv_2102_06374

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mira Gonen, Michael Langberg, Alex
   Sprintson, "Minimizing the alphabet size in codes with restricted error sets",
   arXiv:2102.02608 (v1), https://arxiv.org/abs/2102.02608, DOI:
   https://doi.org/10.1109/tit.2024.3352052. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02608.LehmanTable

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Canonical Indexing and Symmetry Normalization for $G_{3,2}$

This module provides fast tree-backed indexing (`canonVecTree`), canonical color-normalization
(`canonVec9`, `canonIdx`), and binary-recursive bounded quantification (`allRangeAux`) for the
280 canonical balanced ternary vectors of length 9 (`canonVecAt`) in the proof of
Proposition 3 (`\label{prop:gap}`) of Gonen, Langberg, and Sprintson, *Minimizing the alphabet
size in codes with restricted error sets*.

## Main declarations

* `Papers.«arxiv-2102.02608».Vec9`, `Papers.«arxiv-2102.02608».VecTree`,
  `Papers.«arxiv-2102.02608».canonVecTree`: balanced 4-ary lookup tree for the 280 canonical
  balanced ternary vectors of length 9.
* `Papers.«arxiv-2102.02608».canonVec9`, `Papers.«arxiv-2102.02608».canonIdx`,
  `Papers.«arxiv-2102.02608».canonIdx_spec`: canonical index computation and proof that every
  balanced vector `v : Fin 9 → Fin 3` equals a color permutation of `canonVecAt (canonIdx v)`.
* `Papers.«arxiv-2102.02608».allRangeAux`, `Papers.«arxiv-2102.02608».allRangeAux_true`:
  logarithmic-depth universal range checker for kernel reduction.

## Source correspondence

* `CodedCooperative31.tex`:
  `\label{prop:gap}` (canonical indexing for symmetry reduction on $G_{3,2}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_02608

/-- Nine-coordinate vector over `ℕ` representing a ternary balanced word of length `9`. -/
structure Vec9 where
  /-- Coordinate 0. -/
  c0 : ℕ
  /-- Coordinate 1. -/
  c1 : ℕ
  /-- Coordinate 2. -/
  c2 : ℕ
  /-- Coordinate 3. -/
  c3 : ℕ
  /-- Coordinate 4. -/
  c4 : ℕ
  /-- Coordinate 5. -/
  c5 : ℕ
  /-- Coordinate 6. -/
  c6 : ℕ
  /-- Coordinate 7. -/
  c7 : ℕ
  /-- Coordinate 8. -/
  c8 : ℕ

/-- Coordinate lookup in a `Vec9`. -/
@[expose] def Vec9.get (v : Vec9) : ℕ → ℕ
  | 0 => v.c0
  | 1 => v.c1
  | 2 => v.c2
  | 3 => v.c3
  | 4 => v.c4
  | 5 => v.c5
  | 6 => v.c6
  | 7 => v.c7
  | _ => v.c8

/-- Convert a `Vec9` to a `9`-element list. -/
@[expose] def Vec9.toList (v : Vec9) : List ℕ :=
  [v.c0, v.c1, v.c2, v.c3, v.c4, v.c5, v.c6, v.c7, v.c8]

/-- Balanced 4-ary lookup tree storing `Vec9` entries indexed by `ℕ`. -/
inductive VecTree where
  /-- Leaf holding four entries split at `s1, s2, s3`. -/
  | leaf4 (s1 s2 s3 : ℕ) (a b c d : Vec9)
  /-- Binary internal node splitting at `s`. -/
  | node (s : ℕ) (l r : VecTree)
  /-- Quaternary internal node splitting at `s1, s2, s3`. -/
  | node4 (s1 s2 s3 : ℕ) (a b c d : VecTree)

/-- Lookup entry `i` in a `VecTree`. -/
@[expose] def VecTree.lookup : VecTree → ℕ → Vec9
  | .leaf4 s1 s2 s3 a b c d, i =>
    if i < s2 then (if i < s1 then a else b) else (if i < s3 then c else d)
  | .node s l r, i => if i < s then l.lookup i else r.lookup i
  | .node4 s1 s2 s3 a b c d, i =>
    if i < s2 then (if i < s1 then a.lookup i else b.lookup i)
    else (if i < s3 then c.lookup i else d.lookup i)

/-- Precomputed 4-ary lookup tree of the 280 canonical balanced vectors in `canonVecAt`. -/
@[expose] def canonVecTree : VecTree :=
  let m := Vec9.mk
  let q := VecTree.leaf4
  let n := VecTree.node
  let d := VecTree.node4
  (n 256
    (d 64 128 192
      (d 16 32 48
        (d 4 8 12
          (q 1 2 3 (m 0 0 0 1 1 1 2 2 2) (m 0 0 0 1 1 2 1 2 2)
            (m 0 0 0 1 1 2 2 1 2) (m 0 0 0 1 1 2 2 2 1))
          (q 5 6 7 (m 0 0 0 1 2 1 1 2 2) (m 0 0 0 1 2 1 2 1 2)
            (m 0 0 0 1 2 1 2 2 1) (m 0 0 0 1 2 2 1 1 2))
          (q 9 10 11 (m 0 0 0 1 2 2 1 2 1) (m 0 0 0 1 2 2 2 1 1)
            (m 0 0 1 0 1 1 2 2 2) (m 0 0 1 0 1 2 1 2 2))
          (q 13 14 15 (m 0 0 1 0 1 2 2 1 2) (m 0 0 1 0 1 2 2 2 1)
            (m 0 0 1 0 2 1 1 2 2) (m 0 0 1 0 2 1 2 1 2)))
        (d 20 24 28
          (q 17 18 19 (m 0 0 1 0 2 1 2 2 1) (m 0 0 1 0 2 2 1 1 2)
            (m 0 0 1 0 2 2 1 2 1) (m 0 0 1 0 2 2 2 1 1))
          (q 21 22 23 (m 0 0 1 1 0 1 2 2 2) (m 0 0 1 1 0 2 1 2 2)
            (m 0 0 1 1 0 2 2 1 2) (m 0 0 1 1 0 2 2 2 1))
          (q 25 26 27 (m 0 0 1 2 0 1 1 2 2) (m 0 0 1 2 0 1 2 1 2)
            (m 0 0 1 2 0 1 2 2 1) (m 0 0 1 2 0 2 1 1 2))
          (q 29 30 31 (m 0 0 1 2 0 2 1 2 1) (m 0 0 1 2 0 2 2 1 1)
            (m 0 0 1 1 1 0 2 2 2) (m 0 0 1 1 2 0 1 2 2)))
        (d 36 40 44
          (q 33 34 35 (m 0 0 1 1 2 0 2 1 2) (m 0 0 1 1 2 0 2 2 1)
            (m 0 0 1 2 1 0 1 2 2) (m 0 0 1 2 1 0 2 1 2))
          (q 37 38 39 (m 0 0 1 2 1 0 2 2 1) (m 0 0 1 2 2 0 1 1 2)
            (m 0 0 1 2 2 0 1 2 1) (m 0 0 1 2 2 0 2 1 1))
          (q 41 42 43 (m 0 0 1 1 1 2 0 2 2) (m 0 0 1 1 2 1 0 2 2)
            (m 0 0 1 1 2 2 0 1 2) (m 0 0 1 1 2 2 0 2 1))
          (q 45 46 47 (m 0 0 1 2 1 1 0 2 2) (m 0 0 1 2 1 2 0 1 2)
            (m 0 0 1 2 1 2 0 2 1) (m 0 0 1 2 2 1 0 1 2)))
        (d 52 56 60
          (q 49 50 51 (m 0 0 1 2 2 1 0 2 1) (m 0 0 1 2 2 2 0 1 1)
            (m 0 0 1 1 1 2 2 0 2) (m 0 0 1 1 2 1 2 0 2))
          (q 53 54 55 (m 0 0 1 1 2 2 1 0 2) (m 0 0 1 1 2 2 2 0 1)
            (m 0 0 1 2 1 1 2 0 2) (m 0 0 1 2 1 2 1 0 2))
          (q 57 58 59 (m 0 0 1 2 1 2 2 0 1) (m 0 0 1 2 2 1 1 0 2)
            (m 0 0 1 2 2 1 2 0 1) (m 0 0 1 2 2 2 1 0 1))
          (q 61 62 63 (m 0 0 1 1 1 2 2 2 0) (m 0 0 1 1 2 1 2 2 0)
            (m 0 0 1 1 2 2 1 2 0) (m 0 0 1 1 2 2 2 1 0))))
      (d 80 96 112
        (d 68 72 76
          (q 65 66 67 (m 0 0 1 2 1 1 2 2 0) (m 0 0 1 2 1 2 1 2 0)
            (m 0 0 1 2 1 2 2 1 0) (m 0 0 1 2 2 1 1 2 0))
          (q 69 70 71 (m 0 0 1 2 2 1 2 1 0) (m 0 0 1 2 2 2 1 1 0)
            (m 0 1 0 0 1 1 2 2 2) (m 0 1 0 0 1 2 1 2 2))
          (q 73 74 75 (m 0 1 0 0 1 2 2 1 2) (m 0 1 0 0 1 2 2 2 1)
            (m 0 1 0 0 2 1 1 2 2) (m 0 1 0 0 2 1 2 1 2))
          (q 77 78 79 (m 0 1 0 0 2 1 2 2 1) (m 0 1 0 0 2 2 1 1 2)
            (m 0 1 0 0 2 2 1 2 1) (m 0 1 0 0 2 2 2 1 1)))
        (d 84 88 92
          (q 81 82 83 (m 0 1 0 1 0 1 2 2 2) (m 0 1 0 1 0 2 1 2 2)
            (m 0 1 0 1 0 2 2 1 2) (m 0 1 0 1 0 2 2 2 1))
          (q 85 86 87 (m 0 1 0 2 0 1 1 2 2) (m 0 1 0 2 0 1 2 1 2)
            (m 0 1 0 2 0 1 2 2 1) (m 0 1 0 2 0 2 1 1 2))
          (q 89 90 91 (m 0 1 0 2 0 2 1 2 1) (m 0 1 0 2 0 2 2 1 1)
            (m 0 1 0 1 1 0 2 2 2) (m 0 1 0 1 2 0 1 2 2))
          (q 93 94 95 (m 0 1 0 1 2 0 2 1 2) (m 0 1 0 1 2 0 2 2 1)
            (m 0 1 0 2 1 0 1 2 2) (m 0 1 0 2 1 0 2 1 2)))
        (d 100 104 108
          (q 97 98 99 (m 0 1 0 2 1 0 2 2 1) (m 0 1 0 2 2 0 1 1 2)
            (m 0 1 0 2 2 0 1 2 1) (m 0 1 0 2 2 0 2 1 1))
          (q 101 102 103 (m 0 1 0 1 1 2 0 2 2) (m 0 1 0 1 2 1 0 2 2)
            (m 0 1 0 1 2 2 0 1 2) (m 0 1 0 1 2 2 0 2 1))
          (q 105 106 107 (m 0 1 0 2 1 1 0 2 2) (m 0 1 0 2 1 2 0 1 2)
            (m 0 1 0 2 1 2 0 2 1) (m 0 1 0 2 2 1 0 1 2))
          (q 109 110 111 (m 0 1 0 2 2 1 0 2 1) (m 0 1 0 2 2 2 0 1 1)
            (m 0 1 0 1 1 2 2 0 2) (m 0 1 0 1 2 1 2 0 2)))
        (d 116 120 124
          (q 113 114 115 (m 0 1 0 1 2 2 1 0 2) (m 0 1 0 1 2 2 2 0 1)
            (m 0 1 0 2 1 1 2 0 2) (m 0 1 0 2 1 2 1 0 2))
          (q 117 118 119 (m 0 1 0 2 1 2 2 0 1) (m 0 1 0 2 2 1 1 0 2)
            (m 0 1 0 2 2 1 2 0 1) (m 0 1 0 2 2 2 1 0 1))
          (q 121 122 123 (m 0 1 0 1 1 2 2 2 0) (m 0 1 0 1 2 1 2 2 0)
            (m 0 1 0 1 2 2 1 2 0) (m 0 1 0 1 2 2 2 1 0))
          (q 125 126 127 (m 0 1 0 2 1 1 2 2 0) (m 0 1 0 2 1 2 1 2 0)
            (m 0 1 0 2 1 2 2 1 0) (m 0 1 0 2 2 1 1 2 0))))
      (d 144 160 176
        (d 132 136 140
          (q 129 130 131 (m 0 1 0 2 2 1 2 1 0) (m 0 1 0 2 2 2 1 1 0)
            (m 0 1 1 0 0 1 2 2 2) (m 0 1 1 0 0 2 1 2 2))
          (q 133 134 135 (m 0 1 1 0 0 2 2 1 2) (m 0 1 1 0 0 2 2 2 1)
            (m 0 1 2 0 0 1 1 2 2) (m 0 1 2 0 0 1 2 1 2))
          (q 137 138 139 (m 0 1 2 0 0 1 2 2 1) (m 0 1 2 0 0 2 1 1 2)
            (m 0 1 2 0 0 2 1 2 1) (m 0 1 2 0 0 2 2 1 1))
          (q 141 142 143 (m 0 1 1 0 1 0 2 2 2) (m 0 1 1 0 2 0 1 2 2)
            (m 0 1 1 0 2 0 2 1 2) (m 0 1 1 0 2 0 2 2 1)))
        (d 148 152 156
          (q 145 146 147 (m 0 1 2 0 1 0 1 2 2) (m 0 1 2 0 1 0 2 1 2)
            (m 0 1 2 0 1 0 2 2 1) (m 0 1 2 0 2 0 1 1 2))
          (q 149 150 151 (m 0 1 2 0 2 0 1 2 1) (m 0 1 2 0 2 0 2 1 1)
            (m 0 1 1 0 1 2 0 2 2) (m 0 1 1 0 2 1 0 2 2))
          (q 153 154 155 (m 0 1 1 0 2 2 0 1 2) (m 0 1 1 0 2 2 0 2 1)
            (m 0 1 2 0 1 1 0 2 2) (m 0 1 2 0 1 2 0 1 2))
          (q 157 158 159 (m 0 1 2 0 1 2 0 2 1) (m 0 1 2 0 2 1 0 1 2)
            (m 0 1 2 0 2 1 0 2 1) (m 0 1 2 0 2 2 0 1 1)))
        (d 164 168 172
          (q 161 162 163 (m 0 1 1 0 1 2 2 0 2) (m 0 1 1 0 2 1 2 0 2)
            (m 0 1 1 0 2 2 1 0 2) (m 0 1 1 0 2 2 2 0 1))
          (q 165 166 167 (m 0 1 2 0 1 1 2 0 2) (m 0 1 2 0 1 2 1 0 2)
            (m 0 1 2 0 1 2 2 0 1) (m 0 1 2 0 2 1 1 0 2))
          (q 169 170 171 (m 0 1 2 0 2 1 2 0 1) (m 0 1 2 0 2 2 1 0 1)
            (m 0 1 1 0 1 2 2 2 0) (m 0 1 1 0 2 1 2 2 0))
          (q 173 174 175 (m 0 1 1 0 2 2 1 2 0) (m 0 1 1 0 2 2 2 1 0)
            (m 0 1 2 0 1 1 2 2 0) (m 0 1 2 0 1 2 1 2 0)))
        (d 180 184 188
          (q 177 178 179 (m 0 1 2 0 1 2 2 1 0) (m 0 1 2 0 2 1 1 2 0)
            (m 0 1 2 0 2 1 2 1 0) (m 0 1 2 0 2 2 1 1 0))
          (q 181 182 183 (m 0 1 1 1 0 0 2 2 2) (m 0 1 1 2 0 0 1 2 2)
            (m 0 1 1 2 0 0 2 1 2) (m 0 1 1 2 0 0 2 2 1))
          (q 185 186 187 (m 0 1 2 1 0 0 1 2 2) (m 0 1 2 1 0 0 2 1 2)
            (m 0 1 2 1 0 0 2 2 1) (m 0 1 2 2 0 0 1 1 2))
          (q 189 190 191 (m 0 1 2 2 0 0 1 2 1) (m 0 1 2 2 0 0 2 1 1)
            (m 0 1 1 1 0 2 0 2 2) (m 0 1 1 2 0 1 0 2 2))))
      (d 208 224 240
        (d 196 200 204
          (q 193 194 195 (m 0 1 1 2 0 2 0 1 2) (m 0 1 1 2 0 2 0 2 1)
            (m 0 1 2 1 0 1 0 2 2) (m 0 1 2 1 0 2 0 1 2))
          (q 197 198 199 (m 0 1 2 1 0 2 0 2 1) (m 0 1 2 2 0 1 0 1 2)
            (m 0 1 2 2 0 1 0 2 1) (m 0 1 2 2 0 2 0 1 1))
          (q 201 202 203 (m 0 1 1 1 0 2 2 0 2) (m 0 1 1 2 0 1 2 0 2)
            (m 0 1 1 2 0 2 1 0 2) (m 0 1 1 2 0 2 2 0 1))
          (q 205 206 207 (m 0 1 2 1 0 1 2 0 2) (m 0 1 2 1 0 2 1 0 2)
            (m 0 1 2 1 0 2 2 0 1) (m 0 1 2 2 0 1 1 0 2)))
        (d 212 216 220
          (q 209 210 211 (m 0 1 2 2 0 1 2 0 1) (m 0 1 2 2 0 2 1 0 1)
            (m 0 1 1 1 0 2 2 2 0) (m 0 1 1 2 0 1 2 2 0))
          (q 213 214 215 (m 0 1 1 2 0 2 1 2 0) (m 0 1 1 2 0 2 2 1 0)
            (m 0 1 2 1 0 1 2 2 0) (m 0 1 2 1 0 2 1 2 0))
          (q 217 218 219 (m 0 1 2 1 0 2 2 1 0) (m 0 1 2 2 0 1 1 2 0)
            (m 0 1 2 2 0 1 2 1 0) (m 0 1 2 2 0 2 1 1 0))
          (q 221 222 223 (m 0 1 1 1 2 0 0 2 2) (m 0 1 1 2 1 0 0 2 2)
            (m 0 1 1 2 2 0 0 1 2) (m 0 1 1 2 2 0 0 2 1)))
        (d 228 232 236
          (q 225 226 227 (m 0 1 2 1 1 0 0 2 2) (m 0 1 2 1 2 0 0 1 2)
            (m 0 1 2 1 2 0 0 2 1) (m 0 1 2 2 1 0 0 1 2))
          (q 229 230 231 (m 0 1 2 2 1 0 0 2 1) (m 0 1 2 2 2 0 0 1 1)
            (m 0 1 1 1 2 0 2 0 2) (m 0 1 1 2 1 0 2 0 2))
          (q 233 234 235 (m 0 1 1 2 2 0 1 0 2) (m 0 1 1 2 2 0 2 0 1)
            (m 0 1 2 1 1 0 2 0 2) (m 0 1 2 1 2 0 1 0 2))
          (q 237 238 239 (m 0 1 2 1 2 0 2 0 1) (m 0 1 2 2 1 0 1 0 2)
            (m 0 1 2 2 1 0 2 0 1) (m 0 1 2 2 2 0 1 0 1)))
        (d 244 248 252
          (q 241 242 243 (m 0 1 1 1 2 0 2 2 0) (m 0 1 1 2 1 0 2 2 0)
            (m 0 1 1 2 2 0 1 2 0) (m 0 1 1 2 2 0 2 1 0))
          (q 245 246 247 (m 0 1 2 1 1 0 2 2 0) (m 0 1 2 1 2 0 1 2 0)
            (m 0 1 2 1 2 0 2 1 0) (m 0 1 2 2 1 0 1 2 0))
          (q 249 250 251 (m 0 1 2 2 1 0 2 1 0) (m 0 1 2 2 2 0 1 1 0)
            (m 0 1 1 1 2 2 0 0 2) (m 0 1 1 2 1 2 0 0 2))
          (q 253 254 255 (m 0 1 1 2 2 1 0 0 2) (m 0 1 1 2 2 2 0 0 1)
            (m 0 1 2 1 1 2 0 0 2) (m 0 1 2 1 2 1 0 0 2)))))
    (n 272
      (d 260 264 268
        (q 257 258 259 (m 0 1 2 1 2 2 0 0 1) (m 0 1 2 2 1 1 0 0 2)
          (m 0 1 2 2 1 2 0 0 1) (m 0 1 2 2 2 1 0 0 1))
        (q 261 262 263 (m 0 1 1 1 2 2 0 2 0) (m 0 1 1 2 1 2 0 2 0)
          (m 0 1 1 2 2 1 0 2 0) (m 0 1 1 2 2 2 0 1 0))
        (q 265 266 267 (m 0 1 2 1 1 2 0 2 0) (m 0 1 2 1 2 1 0 2 0)
          (m 0 1 2 1 2 2 0 1 0) (m 0 1 2 2 1 1 0 2 0))
        (q 269 270 271 (m 0 1 2 2 1 2 0 1 0) (m 0 1 2 2 2 1 0 1 0)
          (m 0 1 1 1 2 2 2 0 0) (m 0 1 1 2 1 2 2 0 0)))
      (n 276
        (q 273 274 275 (m 0 1 1 2 2 1 2 0 0) (m 0 1 1 2 2 2 1 0 0)
          (m 0 1 2 1 1 2 2 0 0) (m 0 1 2 1 2 1 2 0 0))
        (q 277 278 279 (m 0 1 2 1 2 2 1 0 0) (m 0 1 2 2 1 1 2 0 0)
          (m 0 1 2 2 1 2 1 0 0) (m 0 1 2 2 2 1 1 0 0)))))

/-- Logarithmic-depth fuel-bounded checker for `∀ i ∈ [lo, hi), p i = true`. -/
@[expose] def allRangeAux (p : ℕ → Bool) (lo hi : ℕ) : ℕ → Bool
  | 0 => if hi ≤ lo then true else p lo
  | fuel + 1 =>
    if hi ≤ lo then true
    else if lo + 1 = hi then p lo
    else
      let mid := (lo + hi) / 2
      allRangeAux p lo mid fuel && allRangeAux p mid hi fuel

/-- Soundness of `allRangeAux` whenever `hi - lo ≤ 2 ^ fuel`. -/
theorem allRangeAux_true (p : ℕ → Bool) :
    ∀ (fuel lo hi : ℕ), hi - lo ≤ 2 ^ fuel →
      allRangeAux p lo hi fuel = true → ∀ i, lo ≤ i → i < hi → p i = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle htrue i hlo hhi
    dsimp only [allRangeAux] at htrue
    have hnot : ¬ hi ≤ lo := by omega
    simp only [hnot, ↓reduceIte] at htrue
    obtain rfl : i = lo := by omega
    exact htrue
  | succ fuel ih =>
    intro lo hi hle htrue i hlo hhi
    dsimp only [allRangeAux] at htrue
    split_ifs at htrue with h1 h2
    · omega
    · obtain rfl : i = lo := by omega
      exact htrue
    · rw [Bool.and_eq_true] at htrue
      have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [pow_succ, mul_two]
      by_cases hi_mid : i < (lo + hi) / 2
      · exact ih lo ((lo + hi) / 2) (by omega) htrue.1 i hlo hi_mid
      · exact ih ((lo + hi) / 2) hi (by omega) htrue.2 i (by omega) hhi

/-- Chunk starting offset for `a1 ∈ 0..6`. -/
@[expose] def chunkOff : ℕ → ℕ
  | 0 => 0
  | 1 => 70
  | 2 => 130
  | 3 => 180
  | 4 => 220
  | 5 => 250
  | _ => 270

/-- Subchunk offset within a `(x1, x2)` block for `b1 ∈ 0..3`. -/
@[expose] def pairOff : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | 2 => 7
  | _ => 9

/-- Single-step coordinate scanner for `canonVec9`. -/
@[expose] def scanStep (c0 c1 : ℕ) (i u : ℕ) (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (zcnt, x1, x2, ocnt, q1, q2) := st
  if u == c0 then
    if zcnt == 0 then (1, i, x2, ocnt, q1, q2) else (2, x1, i, ocnt, q1, q2)
  else if u == c1 then
    let k := i - 1 - zcnt
    if ocnt == 0 then (zcnt, x1, x2, 1, q1, q2)
    else if ocnt == 1 then (zcnt, x1, x2, 2, k, q2)
    else (zcnt, x1, x2, 3, q1, k)
  else st

/-- Compute the canonical index `0..279` of a 9-element balanced ternary vector `u0..u8`. -/
@[expose] def canonVec9 (u0 u1 u2 u3 u4 u5 u6 u7 u8 : ℕ) : ℕ :=
  let c0 := u0
  let c1 := if u1 != c0 then u1 else if u2 != c0 then u2 else if u3 != c0 then u3
    else if u4 != c0 then u4 else if u5 != c0 then u5 else if u6 != c0 then u6
    else if u7 != c0 then u7 else u8
  let st := (0, 0, 0, 0, 0, 0)
  let st := scanStep c0 c1 1 u1 st
  let st := scanStep c0 c1 2 u2 st
  let st := scanStep c0 c1 3 u3 st
  let st := scanStep c0 c1 4 u4 st
  let st := scanStep c0 c1 5 u5 st
  let st := scanStep c0 c1 6 u6 st
  let st := scanStep c0 c1 7 u7 st
  let st := scanStep c0 c1 8 u8 st
  let (_, x1, x2, _, q1, q2) := st
  chunkOff (x1 - 1) + 10 * (x2 - x1 - 1) + pairOff (q1 - 1) + (q2 - q1 - 1)

/-- Canonical index in `Fin 280` for a vector `v : Fin 9 → Fin 3`. -/
@[expose] def canonIdx (v : Fin 9 → Fin 3) : Fin 280 :=
  let raw := canonVec9 (v 0).1 (v 1).1 (v 2).1 (v 3).1 (v 4).1 (v 5).1 (v 6).1 (v 7).1 (v 8).1
  if h : raw < 280 then ⟨raw, h⟩ else 0

/-- Definitional equation for `canonIdx`. -/
theorem canonIdx_def (v : Fin 9 → Fin 3) :
    canonIdx v =
      (let raw := canonVec9 (v 0).1 (v 1).1 (v 2).1 (v 3).1 (v 4).1 (v 5).1 (v 6).1 (v 7).1
        (v 8).1
      if h : raw < 280 then ⟨raw, h⟩ else 0) := rfl

private def decodeIdx (idx : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a1, off) :=
    if idx < 70 then (0, idx)
    else if idx < 130 then (1, idx - 70)
    else if idx < 180 then (2, idx - 130)
    else if idx < 220 then (3, idx - 180)
    else if idx < 250 then (4, idx - 220)
    else if idx < 270 then (5, idx - 250)
    else (6, idx - 270)
  let d2 := off / 10
  let rem10 := off % 10
  let (b1, e2) :=
    if rem10 < 4 then (0, rem10)
    else if rem10 < 7 then (1, rem10 - 4)
    else if rem10 < 9 then (2, rem10 - 7)
    else (3, 0)
  (a1, d2, b1, e2)

private def remOf (x1 x2 : ℕ) : List ℕ :=
  (List.range 9).filter fun i ↦ i != 0 && i != x1 && i != x2

private def mkCanonList (a1 d2 b1 e2 : ℕ) : List ℕ :=
  let x1 := a1 + 1
  let x2 := x1 + 1 + d2
  let rem := remOf x1 x2
  let y0 := rem.getD 0 0
  let y1 := rem.getD (b1 + 1) 0
  let y2 := rem.getD (b1 + 2 + e2) 0
  (List.range 9).map fun i ↦
    if i == 0 || i == x1 || i == x2 then 0
    else if i == y0 || i == y1 || i == y2 then 1
    else 2

private def expectedChunk (a1 : ℕ) : List (List ℕ) :=
  ((List.range (7 - a1)).map fun d2 ↦
    ((List.range 4).map fun b1 ↦
      (List.range (4 - b1)).map fun e2 ↦ mkCanonList a1 d2 b1 e2).flatten).flatten

private lemma chunks_eq :
    ([0, 1, 2, 3, 4, 5, 6].all fun k ↦ canonVecsFor k == expectedChunk k) = true := rfl

private lemma chunk_eq_of_mem {k : ℕ} (hk : k ∈ [0, 1, 2, 3, 4, 5, 6]) :
    canonVecsFor k = expectedChunk k :=
  beq_iff_eq.mp (List.all_eq_true.mp chunks_eq k hk)

private lemma chunk_tree_0 :
    expectedChunk 0 = (List.range 70).map fun j ↦ (canonVecTree.lookup j).toList :=
  beq_iff_eq.mp (rfl : (expectedChunk 0 ==
    (List.range 70).map fun j ↦ (canonVecTree.lookup j).toList) = true)

private lemma chunk_tree_1 :
    expectedChunk 1 = (List.range 60).map fun j ↦ (canonVecTree.lookup (70 + j)).toList :=
  beq_iff_eq.mp (rfl : (expectedChunk 1 ==
    (List.range 60).map fun j ↦ (canonVecTree.lookup (70 + j)).toList) = true)

private lemma chunk_tree_2 :
    expectedChunk 2 = (List.range 50).map fun j ↦ (canonVecTree.lookup (130 + j)).toList :=
  beq_iff_eq.mp (rfl : (expectedChunk 2 ==
    (List.range 50).map fun j ↦ (canonVecTree.lookup (130 + j)).toList) = true)

private lemma chunk_tree_3 :
    expectedChunk 3 = (List.range 40).map fun j ↦ (canonVecTree.lookup (180 + j)).toList :=
  beq_iff_eq.mp (rfl : (expectedChunk 3 ==
    (List.range 40).map fun j ↦ (canonVecTree.lookup (180 + j)).toList) = true)

private lemma chunk_tree_4 :
    expectedChunk 4 = (List.range 30).map fun j ↦ (canonVecTree.lookup (220 + j)).toList :=
  beq_iff_eq.mp (rfl : (expectedChunk 4 ==
    (List.range 30).map fun j ↦ (canonVecTree.lookup (220 + j)).toList) = true)

private lemma chunk_tree_5 :
    expectedChunk 5 = (List.range 20).map fun j ↦ (canonVecTree.lookup (250 + j)).toList :=
  beq_iff_eq.mp (rfl : (expectedChunk 5 ==
    (List.range 20).map fun j ↦ (canonVecTree.lookup (250 + j)).toList) = true)

private lemma chunk_tree_6 :
    expectedChunk 6 = (List.range 10).map fun j ↦ (canonVecTree.lookup (270 + j)).toList :=
  beq_iff_eq.mp (rfl : (expectedChunk 6 ==
    (List.range 10).map fun j ↦ (canonVecTree.lookup (270 + j)).toList) = true)

private lemma canonVecTree_eq_decode_check :
    allRangeAux (fun i ↦ let p := decodeIdx i
      (canonVecTree.lookup i).toList == mkCanonList p.1 p.2.1 p.2.2.1 p.2.2.2) 0 280 9 = true :=
  rfl

private lemma canonVecTree_all_lt3_check :
    allRangeAux (fun i ↦ (canonVecTree.lookup i).toList.all fun x ↦ x < 3) 0 280 9 = true := rfl

/-- Lookup the `idx`-th canonical balanced vector as a function `Fin 9 → Fin 3`. -/
def vecOfIdx (idx : Fin 280) : Fin 9 → Fin 3 :=
  toVec32 (canonVecTree.lookup idx.1).toList

/-- `vecOfIdx idx` equals `toVec32 (canonVecAt idx.1)`. -/
theorem vecOfIdx_eq (idx : Fin 280) :
    vecOfIdx idx = toVec32 (canonVecAt idx.1) := by
  have hcanon : canonVecAt idx.1 = (canonVecTree.lookup idx.1).toList := by
    rw [canonVecAt_def]
    by_cases h0 : idx.1 < 70
    · simp only [h0, ↓reduceIte, chunk_eq_of_mem (k := 0) (by decide), chunk_tree_0,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h0, Option.map_some,
        Option.getD_some]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : idx.1 < 130
      · have hj : idx.1 - 70 < 60 := by omega
        simp only [h1, ↓reduceIte, chunk_eq_of_mem (k := 1) (by decide), chunk_tree_1,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
          Option.getD_some, show 70 + (idx.1 - 70) = idx.1 by omega]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : idx.1 < 180
        · have hj : idx.1 - 130 < 50 := by omega
          simp only [h2, ↓reduceIte, chunk_eq_of_mem (k := 2) (by decide), chunk_tree_2,
            List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
            Option.getD_some, show 130 + (idx.1 - 130) = idx.1 by omega]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : idx.1 < 220
          · have hj : idx.1 - 180 < 40 := by omega
            simp only [h3, ↓reduceIte, chunk_eq_of_mem (k := 3) (by decide), chunk_tree_3,
              List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
              Option.map_some, Option.getD_some, show 180 + (idx.1 - 180) = idx.1 by omega]
          · simp only [h3, ↓reduceIte]
            by_cases h4 : idx.1 < 250
            · have hj : idx.1 - 220 < 30 := by omega
              simp only [h4, ↓reduceIte, chunk_eq_of_mem (k := 4) (by decide), chunk_tree_4,
                List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
                Option.map_some, Option.getD_some, show 220 + (idx.1 - 220) = idx.1 by omega]
            · simp only [h4, ↓reduceIte]
              by_cases h5 : idx.1 < 270
              · have hj : idx.1 - 250 < 20 := by omega
                simp only [h5, ↓reduceIte, chunk_eq_of_mem (k := 5) (by decide), chunk_tree_5,
                  List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
                  Option.map_some, Option.getD_some, show 250 + (idx.1 - 250) = idx.1 by omega]
              · have hj : idx.1 - 270 < 10 := by omega
                simp only [h5, ↓reduceIte, chunk_eq_of_mem (k := 6) (by decide), chunk_tree_6,
                  List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
                  Option.map_some, Option.getD_some, show 270 + (idx.1 - 270) = idx.1 by omega]
  exact congrArg toVec32 hcanon.symm

private lemma vecOfIdx_eq_mkCanon (idx : Fin 280) :
    vecOfIdx idx = toVec32 (let p := decodeIdx idx.1; mkCanonList p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h := allRangeAux_true _ 9 0 280 (by decide) canonVecTree_eq_decode_check idx.1
    (Nat.zero_le _) idx.2
  exact congrArg toVec32 (beq_iff_eq.mp h)

/-- Coordinate `j` of `canonVecTree.lookup idx.1` matches `(vecOfIdx idx j).1`. -/
theorem vecTree_get_eq (idx : Fin 280) (j : Fin 9) :
    (canonVecTree.lookup idx.1).get j.1 = (vecOfIdx idx j).1 := by
  have hall := allRangeAux_true _ 9 0 280 (by decide) canonVecTree_all_lt3_check idx.1
    (Nat.zero_le _) idx.2
  have hmem : (canonVecTree.lookup idx.1).get j.1 ∈ (canonVecTree.lookup idx.1).toList := by
    fin_cases j <;> simp [Vec9.get, Vec9.toList]
  have hlt3 := of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  have hget : (canonVecTree.lookup idx.1).toList.getD j.1 0 =
      (canonVecTree.lookup idx.1).get j.1 := by
    fin_cases j <;> rfl
  simp only [vecOfIdx, toVec32_def, hget, Nat.mod_eq_of_lt hlt3]

private lemma encode_decode_check :
    (List.range 7).all (fun a1 ↦
      (List.range 7).all fun d2 ↦
        (List.range 4).all fun b1 ↦
          (List.range 4).all fun e2 ↦
            if d2 < 7 - a1 && e2 < 4 - b1 then
              let raw := chunkOff a1 + 10 * d2 + pairOff b1 + e2
              (raw < 280) && (decodeIdx raw == (a1, d2, b1, e2))
            else true) = true := rfl

private lemma encode_decode_valid {a1 d2 b1 e2 : ℕ} (ha : a1 < 7) (hd : d2 < 7 - a1)
    (hb : b1 < 4) (he : e2 < 4 - b1) :
    let raw := chunkOff a1 + 10 * d2 + pairOff b1 + e2
    raw < 280 ∧ decodeIdx raw = (a1, d2, b1, e2) := by
  have h1 := List.all_eq_true.mp encode_decode_check a1 (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 d2 (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 b1 (List.mem_range.mpr hb)
  have h4 := List.all_eq_true.mp h3 e2 (List.mem_range.mpr (by omega))
  have hcond : (d2 < 7 - a1 && e2 < 4 - b1) = true := by simp [hd, he]
  simp only [hcond, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h4
  exact h4

private def remAt (x1 x2 : ℕ) (k : Fin 6) : Fin 9 :=
  ⟨(remOf x1 x2).getD k.1 0 % 9, Nat.mod_lt _ (by decide)⟩

private def remPropsCheck : Bool :=
  (List.range 9).all fun x1 ↦
    (List.range 9).all fun x2 ↦
      if 0 < x1 && x1 < x2 then
        let rem := remOf x1 x2
        (rem.length == 6) &&
        (rem.all fun z ↦ z < 9) &&
        ((List.range 6).all fun k1 ↦
          (List.range 6).all fun k2 ↦
            if k1 < k2 then rem.getD k1 0 % 9 < rem.getD k2 0 % 9 else true) &&
        ((List.range 9).all fun i ↦
          (i != 0 && i != x1 && i != x2) ==
            ((List.range 6).any fun k ↦ rem.getD k 0 % 9 == i)) &&
        ((List.range 6).all fun k ↦
          let r := rem.getD k 0 % 9
          k == r - 1 - (if x1 < r then 1 else 0) - (if x2 < r then 1 else 0))
      else true

private lemma remPropsCheck_eq_true : remPropsCheck = true := rfl

private lemma remProps {x1 x2 : Fin 9} (hx0 : 0 < x1.1) (hx12 : x1.1 < x2.1) :
    (remOf x1.1 x2.1).length = 6 ∧
    (∀ k : Fin 6, (remOf x1.1 x2.1).getD k.1 0 = (remAt x1.1 x2.1 k).1) ∧
    (∀ k1 k2 : Fin 6, k1 < k2 → remAt x1.1 x2.1 k1 < remAt x1.1 x2.1 k2) ∧
    (∀ i : Fin 9, (i ≠ 0 ∧ i ≠ x1 ∧ i ≠ x2) ↔ ∃ k : Fin 6, remAt x1.1 x2.1 k = i) ∧
    (∀ k : Fin 6,
      k.1 = (remAt x1.1 x2.1 k).1 - 1 - (if x1 < remAt x1.1 x2.1 k then 1 else 0) -
        (if x2 < remAt x1.1 x2.1 k then 1 else 0)) := by
  have h1 := List.all_eq_true.mp remPropsCheck_eq_true x1.1 (List.mem_range.mpr x1.2)
  have h2 := List.all_eq_true.mp h1 x2.1 (List.mem_range.mpr x2.2)
  have hcond : (0 < x1.1 && x1.1 < x2.1) = true := by simp [hx0, hx12]
  dsimp only at h2
  simp only [hcond, ↓reduceIte, Bool.and_eq_true] at h2
  obtain ⟨⟨⟨⟨hlen, hlt9⟩, hmono⟩, hmem⟩, hidx⟩ := h2
  refine ⟨beq_iff_eq.mp hlen, ?_, ?_, ?_, ?_⟩
  · intro k
    have hk_len : k.1 < (remOf x1.1 x2.1).length := by rw [beq_iff_eq.mp hlen]; exact k.2
    have hget : (remOf x1.1 x2.1).getD k.1 0 = (remOf x1.1 x2.1)[k.1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_len]
    have hzk : (remOf x1.1 x2.1).getD k.1 0 < 9 := by
      rw [hget]
      exact of_decide_eq_true (List.all_eq_true.mp hlt9 _ (List.getElem_mem hk_len))
    exact (Nat.mod_eq_of_lt hzk).symm
  · intro k1 k2 hk
    have ha := List.all_eq_true.mp
      (List.all_eq_true.mp hmono k1.1 (List.mem_range.mpr k1.2))
      k2.1 (List.mem_range.mpr k2.2)
    have hlt : k1.1 < k2.1 := hk
    simpa [remAt, Fin.lt_def, hlt] using ha
  · intro i
    have hi := List.all_eq_true.mp hmem i.1 (List.mem_range.mpr i.2)
    rw [beq_iff_eq] at hi
    constructor
    · intro ⟨hi0, hi1, hi2⟩
      have hn0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have hn1 : i.1 ≠ x1.1 := fun h ↦ hi1 (Fin.ext h)
      have hn2 : i.1 ≠ x2.1 := fun h ↦ hi2 (Fin.ext h)
      have hL : (i.1 != 0 && i.1 != x1.1 && i.1 != x2.1) = true := by simp [hn0, hn1, hn2]
      rw [hL] at hi
      obtain ⟨k, hk_lt, hk⟩ := List.any_eq_true.mp hi.symm
      rw [List.mem_range] at hk_lt
      exact ⟨⟨k, hk_lt⟩, Fin.ext (beq_iff_eq.mp hk)⟩
    · rintro ⟨k, rfl⟩
      have hR : ((List.range 6).any fun m ↦ (remOf x1.1 x2.1).getD m 0 % 9 ==
          (remAt x1.1 x2.1 k).1) = true :=
        List.any_eq_true.mpr ⟨k.1, List.mem_range.mpr k.2, beq_self_eq_true _⟩
      rw [hR] at hi
      simp only [Bool.and_eq_true, bne_iff_ne] at hi
      exact ⟨fun h ↦ hi.1.1 (congrArg Fin.val h), fun h ↦ hi.1.2 (congrArg Fin.val h),
        fun h ↦ hi.2 (congrArg Fin.val h)⟩
  · intro k
    have hk := List.all_eq_true.mp hidx k.1 (List.mem_range.mpr k.2)
    exact beq_iff_eq.mp hk

private def firstNonEq (v : Fin 9 → Fin 3) (c0 : Fin 3) : Fin 9 :=
  ((List.finRange 9).find? fun i ↦ v i != c0).getD 0

private def thirdColor (c0 c1 : Fin 3) : Fin 3 :=
  ([0, 1, 2].find? fun x : Fin 3 ↦ x != c0 && x != c1).getD 0

private def normColor (c0 c1 c : Fin 3) : Fin 3 :=
  if c == c0 then 0 else if c == c1 then 1 else 2

private def invNormColor (c0 c1 c : Fin 3) : Fin 3 :=
  if c == 0 then c0 else if c == 1 then c1 else thirdColor c0 c1

private def scanPrefix (v : Fin 9 → Fin 3) (c0 c1 : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0, 0, 0)
  | m + 1 => scanStep c0 c1 (m + 1) (v (Fin.ofNat 9 (m + 1))).1 (scanPrefix v c0 c1 m)

private lemma filter_finRange_length_eq_ncard {n : ℕ} (P : Fin n → Bool) :
    ((List.finRange n).filter P).length = {i : Fin n | P i = true}.ncard := by
  have hcoe : (((List.finRange n).filter P).toFinset : Set (Fin n)) =
      {i : Fin n | P i = true} := by
    ext i; simp
  rw [← hcoe, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((List.nodup_finRange n).filter P)]

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

private lemma list_fin_length_three {n : ℕ} {l : List (Fin (n + 1))}
    (hl : l.length = 3) (hp : l.Pairwise (· < ·)) (h0 : (0 : Fin (n + 1)) ∈ l) :
    ∃ b c : Fin (n + 1), l = [0, b, c] ∧ 0 < b.1 ∧ b.1 < c.1 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | rest⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
    obtain ⟨habc, hbc⟩ := List.pairwise_cons.mp hp
    have hlt_bc : b < c := (List.pairwise_cons.mp hbc).1 c (List.mem_singleton.mpr rfl)
    have ha0 : a = 0 := by
      rcases h0 with rfl | rfl | rfl
      · rfl
      · exact absurd (habc 0 (List.mem_cons_self ..)) (Fin.not_lt_zero _)
      · exact absurd (habc 0 (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
          (Fin.not_lt_zero _)
    subst ha0
    exact ⟨b, c, rfl, habc b (List.mem_cons_self ..), hlt_bc⟩
  · simp at hl

private lemma firstNonEq_spec {v : Fin 9 → Fin 3} (hex : ∃ i : Fin 9, v i ≠ v 0) :
    v (firstNonEq v (v 0)) ≠ v 0 ∧ ∀ j : Fin 9, j < firstNonEq v (v 0) → v j = v 0 := by
  unfold firstNonEq
  cases hfind : (List.finRange 9).find? (fun i ↦ v i != v 0) with
  | none =>
    obtain ⟨i, hi⟩ := hex
    have hfalse := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    have htrue : (v i != v 0) = true := bne_iff_ne.mpr hi
    exact absurd htrue hfalse
  | some r =>
    simp only [Option.getD_some]
    obtain ⟨hpr, before, after, hsplit, hbefore⟩ := List.find?_eq_some_iff_append.mp hfind
    refine ⟨bne_iff_ne.mp hpr, fun j hj ↦ ?_⟩
    have hmem : j ∈ before ++ r :: after := by rw [← hsplit]; exact List.mem_finRange j
    simp only [List.mem_append, List.mem_cons] at hmem
    rcases hmem with hjb | rfl | hja
    · by_contra hne
      have htrue : (v j != v 0) = true := bne_iff_ne.mpr hne
      have hfb := hbefore j hjb
      rw [htrue] at hfb
      cases hfb
    · exact absurd hj (lt_irrefl _)
    · have hp : (before ++ r :: after).Pairwise (· < ·) := by
        rw [← hsplit]; exact pairwise_lt_finRange 9
      have hp_ra : (r :: after).Pairwise (· < ·) := (List.pairwise_append.mp hp).2.1
      have hrj : r < j := (List.pairwise_cons.mp hp_ra).1 j hja
      exact absurd (lt_trans hj hrj) (lt_irrefl j)

private lemma firstNonEq_chain (v : Fin 9 → Fin 3) (c0 : Fin 3) (i1 : Fin 9)
    (hne : v i1 ≠ c0) (hmin : ∀ j : Fin 9, j < i1 → v j = c0) (hc0 : v 0 = c0) :
    (if (v 1).1 != c0.1 then (v 1).1
      else if (v 2).1 != c0.1 then (v 2).1
      else if (v 3).1 != c0.1 then (v 3).1
      else if (v 4).1 != c0.1 then (v 4).1
      else if (v 5).1 != c0.1 then (v 5).1
      else if (v 6).1 != c0.1 then (v 6).1
      else if (v 7).1 != c0.1 then (v 7).1
      else (v 8).1) = (v i1).1 := by
  have hlt_eq : ∀ j : Fin 9, j < i1 → ((v j).1 != c0.1) = false := fun j hj ↦ by
    simp [hmin j hj]
  have hne_i1 : ((v i1).1 != c0.1) = true := bne_iff_ne.mpr (Fin.val_ne_of_ne hne)
  fin_cases i1
  · exact absurd hc0 hne
  · simp [show ((v 1).1 != c0.1) = true from hne_i1]
  · simp [show ((v 1).1 != c0.1) = false from hlt_eq 1 (by decide),
      show ((v 2).1 != c0.1) = true from hne_i1]
  · simp [show ((v 1).1 != c0.1) = false from hlt_eq 1 (by decide),
      show ((v 2).1 != c0.1) = false from hlt_eq 2 (by decide),
      show ((v 3).1 != c0.1) = true from hne_i1]
  · simp [show ((v 1).1 != c0.1) = false from hlt_eq 1 (by decide),
      show ((v 2).1 != c0.1) = false from hlt_eq 2 (by decide),
      show ((v 3).1 != c0.1) = false from hlt_eq 3 (by decide),
      show ((v 4).1 != c0.1) = true from hne_i1]
  · simp [show ((v 1).1 != c0.1) = false from hlt_eq 1 (by decide),
      show ((v 2).1 != c0.1) = false from hlt_eq 2 (by decide),
      show ((v 3).1 != c0.1) = false from hlt_eq 3 (by decide),
      show ((v 4).1 != c0.1) = false from hlt_eq 4 (by decide),
      show ((v 5).1 != c0.1) = true from hne_i1]
  · simp [show ((v 1).1 != c0.1) = false from hlt_eq 1 (by decide),
      show ((v 2).1 != c0.1) = false from hlt_eq 2 (by decide),
      show ((v 3).1 != c0.1) = false from hlt_eq 3 (by decide),
      show ((v 4).1 != c0.1) = false from hlt_eq 4 (by decide),
      show ((v 5).1 != c0.1) = false from hlt_eq 5 (by decide),
      show ((v 6).1 != c0.1) = true from hne_i1]
  · simp [show ((v 1).1 != c0.1) = false from hlt_eq 1 (by decide),
      show ((v 2).1 != c0.1) = false from hlt_eq 2 (by decide),
      show ((v 3).1 != c0.1) = false from hlt_eq 3 (by decide),
      show ((v 4).1 != c0.1) = false from hlt_eq 4 (by decide),
      show ((v 5).1 != c0.1) = false from hlt_eq 5 (by decide),
      show ((v 6).1 != c0.1) = false from hlt_eq 6 (by decide),
      show ((v 7).1 != c0.1) = true from hne_i1]
  · simp [show ((v 1).1 != c0.1) = false from hlt_eq 1 (by decide),
      show ((v 2).1 != c0.1) = false from hlt_eq 2 (by decide),
      show ((v 3).1 != c0.1) = false from hlt_eq 3 (by decide),
      show ((v 4).1 != c0.1) = false from hlt_eq 4 (by decide),
      show ((v 5).1 != c0.1) = false from hlt_eq 5 (by decide),
      show ((v 6).1 != c0.1) = false from hlt_eq 6 (by decide),
      show ((v 7).1 != c0.1) = false from hlt_eq 7 (by decide)]

private lemma normColor_equiv {c0 c1 : Fin 3} (hne : c0 ≠ c1) :
    Function.LeftInverse (invNormColor c0 c1) (normColor c0 c1) ∧
    Function.RightInverse (invNormColor c0 c1) (normColor c0 c1) := by
  fin_cases c0 <;> fin_cases c1 <;> first
    | exact absurd rfl hne
    | exact ⟨fun x ↦ by fin_cases x <;> rfl, fun y ↦ by fin_cases y <;> rfl⟩

private lemma normColor_eq_zero_iff (c0 c1 c : Fin 3) :
    normColor c0 c1 c = 0 ↔ c = c0 := by
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c <;> decide

private lemma normColor_eq_one_iff {c0 c1 : Fin 3} (hne : c0 ≠ c1) (c : Fin 3) :
    normColor c0 c1 c = 1 ↔ c = c1 := by
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c <;>
    first | exact absurd rfl hne | decide

private lemma scanPrefix_eq (v : Fin 9 → Fin 3) (c0 c1 : Fin 3)
    (x1 x2 y0 y1 y2 : Fin 9) (q1 q2 : Fin 6)
    (hx0 : 0 < x1.1) (hx12 : x1.1 < x2.1)
    (hy0_pos : 0 < y0.1) (hy01 : y0.1 < y1.1) (hy12 : y1.1 < y2.1)
    (hy0_ne : y0 ≠ x1 ∧ y0 ≠ x2) (hy1_ne : y1 ≠ x1 ∧ y1 ≠ x2) (hy2_ne : y2 ≠ x1 ∧ y2 ≠ x2)
    (hrem_y1 : q1.1 = y1.1 - 1 - (if x1 < y1 then 1 else 0) - (if x2 < y1 then 1 else 0))
    (hrem_y2 : q2.1 = y2.1 - 1 - (if x1 < y2 then 1 else 0) - (if x2 < y2 then 1 else 0))
    (hv0 : ∀ i : Fin 9, i ≠ 0 → (v i = c0 ↔ i = x1 ∨ i = x2))
    (hv1 : ∀ i : Fin 9, v i = c1 ↔ i = y0 ∨ i = y1 ∨ i = y2) :
    scanPrefix v c0.1 c1.1 8 = (2, x1.1, x2.1, 3, q1.1, q2.1) := by
  let inv (m : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
    ( (if x1.1 ≤ m then 1 else 0) + (if x2.1 ≤ m then 1 else 0),
      if x1.1 ≤ m then x1.1 else 0,
      if x2.1 ≤ m then x2.1 else 0,
      (if y0.1 ≤ m then 1 else 0) + (if y1.1 ≤ m then 1 else 0) + (if y2.1 ≤ m then 1 else 0),
      if y1.1 ≤ m then q1.1 else 0,
      if y2.1 ≤ m then q2.1 else 0 )
  have hinv : ∀ m ≤ 8, scanPrefix v c0.1 c1.1 m = inv m := by
    intro m hm
    induction m with
    | zero =>
      dsimp only [scanPrefix, inv]
      have hx1n : ¬ x1.1 ≤ 0 := by omega
      have hx2n : ¬ x2.1 ≤ 0 := by omega
      have hy0n : ¬ y0.1 ≤ 0 := by omega
      have hy1n : ¬ y1.1 ≤ 0 := by omega
      have hy2n : ¬ y2.1 ≤ 0 := by omega
      simp [hx1n, hx2n, hy0n, hy1n, hy2n]
    | succ m ih =>
      have hpre := ih (by omega)
      dsimp only [scanPrefix]
      rw [hpre]
      let idx : Fin 9 := Fin.ofNat 9 (m + 1)
      have hidx_val : idx.1 = m + 1 := Nat.mod_eq_of_lt (by omega)
      have hidx_ne0 : idx ≠ 0 := by intro h; have := congrArg Fin.val h; omega
      have hv0_iff : (v idx).1 = c0.1 ↔ idx = x1 ∨ idx = x2 := by
        rw [Fin.val_inj]; exact hv0 idx hidx_ne0
      have hv1_iff : (v idx).1 = c1.1 ↔ idx = y0 ∨ idx = y1 ∨ idx = y2 := by
        rw [Fin.val_inj]; exact hv1 idx
      dsimp only [inv, scanStep]
      change (if (v idx).1 == c0.1 then _ else if (v idx).1 == c1.1 then _ else _) = _
      by_cases hix1 : idx = x1
      · have hm1 : m + 1 = x1.1 := hidx_val ▸ congrArg Fin.val hix1
        have hc0t : ((v idx).1 == c0.1) = true := beq_iff_eq.mpr (hv0_iff.mpr (Or.inl hix1))
        have hx1m : ¬ x1.1 ≤ m := by omega
        have hx2m : ¬ x2.1 ≤ m := by omega
        have hx1s : x1.1 ≤ m + 1 := by omega
        have hx2s : ¬ x2.1 ≤ m + 1 := by omega
        have hy0_iff : y0.1 ≤ m + 1 ↔ y0.1 ≤ m := by
          have : y0.1 ≠ m + 1 := fun h ↦ hy0_ne.1 (Fin.ext (h.trans hm1))
          omega
        have hy1_iff : y1.1 ≤ m + 1 ↔ y1.1 ≤ m := by
          have : y1.1 ≠ m + 1 := fun h ↦ hy1_ne.1 (Fin.ext (h.trans hm1))
          omega
        have hy2_iff : y2.1 ≤ m + 1 ↔ y2.1 ≤ m := by
          have : y2.1 ≠ m + 1 := fun h ↦ hy2_ne.1 (Fin.ext (h.trans hm1))
          omega
        simp only [hc0t, ↓reduceIte, hx1m, hx2m, add_zero, BEq.rfl, hx1s, hx2s,
          hy0_iff, hy1_iff, hy2_iff, Prod.mk.injEq, and_true, true_and]
        exact hm1
      · by_cases hix2 : idx = x2
        · have hm2 : m + 1 = x2.1 := hidx_val ▸ congrArg Fin.val hix2
          have hc0t : ((v idx).1 == c0.1) = true := beq_iff_eq.mpr (hv0_iff.mpr (Or.inr hix2))
          have hx1m : x1.1 ≤ m := by omega
          have hx2m : ¬ x2.1 ≤ m := by omega
          have hx1s : x1.1 ≤ m + 1 := by omega
          have hx2s : x2.1 ≤ m + 1 := by omega
          have hy0_iff : y0.1 ≤ m + 1 ↔ y0.1 ≤ m := by
            have : y0.1 ≠ m + 1 := fun h ↦ hy0_ne.2 (Fin.ext (h.trans hm2))
            omega
          have hy1_iff : y1.1 ≤ m + 1 ↔ y1.1 ≤ m := by
            have : y1.1 ≠ m + 1 := fun h ↦ hy1_ne.2 (Fin.ext (h.trans hm2))
            omega
          have hy2_iff : y2.1 ≤ m + 1 ↔ y2.1 ≤ m := by
            have : y2.1 ≠ m + 1 := fun h ↦ hy2_ne.2 (Fin.ext (h.trans hm2))
            omega
          simp only [hc0t, ↓reduceIte, hx1m, hx2m, add_zero, Nat.reduceBEq,
            Bool.false_eq_true, hx1s, hx2s, Nat.reduceAdd, hy0_iff, hy1_iff, hy2_iff,
            Prod.mk.injEq, and_true, true_and]
          exact hm2
        · have hc0f : ((v idx).1 == c0.1) = false :=
            beq_false_of_ne (fun h ↦ (hv0_iff.mp h).elim hix1 hix2)
          have hx1_iff : x1.1 ≤ m + 1 ↔ x1.1 ≤ m := by
            have : x1.1 ≠ m + 1 := fun h ↦ hix1 (Fin.ext (hidx_val.trans h.symm))
            omega
          have hx2_iff : x2.1 ≤ m + 1 ↔ x2.1 ≤ m := by
            have : x2.1 ≠ m + 1 := fun h ↦ hix2 (Fin.ext (hidx_val.trans h.symm))
            omega
          by_cases hiy0 : idx = y0
          · have hm0 : m + 1 = y0.1 := hidx_val ▸ congrArg Fin.val hiy0
            have hc1t : ((v idx).1 == c1.1) = true :=
              beq_iff_eq.mpr (hv1_iff.mpr (Or.inl hiy0))
            have hy0m : ¬ y0.1 ≤ m := by omega
            have hy1m : ¬ y1.1 ≤ m := by omega
            have hy2m : ¬ y2.1 ≤ m := by omega
            have hy0s : y0.1 ≤ m + 1 := by omega
            have hy1s : ¬ y1.1 ≤ m + 1 := by omega
            have hy2s : ¬ y2.1 ≤ m + 1 := by omega
            simp [hc0f, hc1t, hx1_iff, hx2_iff, hy0m, hy1m, hy2m, hy0s, hy1s, hy2s]
          · by_cases hiy1 : idx = y1
            · have hm1 : m + 1 = y1.1 := hidx_val ▸ congrArg Fin.val hiy1
              have hc1t : ((v idx).1 == c1.1) = true :=
                beq_iff_eq.mpr (hv1_iff.mpr (Or.inr (Or.inl hiy1)))
              have hy0m : y0.1 ≤ m := by omega
              have hy1m : ¬ y1.1 ≤ m := by omega
              have hy2m : ¬ y2.1 ≤ m := by omega
              have hy0s : y0.1 ≤ m + 1 := by omega
              have hy1s : y1.1 ≤ m + 1 := by omega
              have hy2s : ¬ y2.1 ≤ m + 1 := by omega
              have hx1_ne : x1.1 ≠ y1.1 := Fin.val_ne_of_ne hy1_ne.1.symm
              have hx2_ne : x2.1 ≠ y1.1 := Fin.val_ne_of_ne hy1_ne.2.symm
              have hk_eq : m - ((if x1.1 ≤ m then 1 else 0) +
                  (if x2.1 ≤ m then 1 else 0)) = q1.1 := by
                rw [hrem_y1]
                simp only [Fin.lt_def]
                split_ifs <;> omega
              simp [hc0f, hc1t, hx1_iff, hx2_iff, hy0m, hy1m, hy2m, hy0s, hy1s, hy2s, hk_eq]
            · by_cases hiy2 : idx = y2
              · have hm2 : m + 1 = y2.1 := hidx_val ▸ congrArg Fin.val hiy2
                have hc1t : ((v idx).1 == c1.1) = true :=
                  beq_iff_eq.mpr (hv1_iff.mpr (Or.inr (Or.inr hiy2)))
                have hy0m : y0.1 ≤ m := by omega
                have hy1m : y1.1 ≤ m := by omega
                have hy2m : ¬ y2.1 ≤ m := by omega
                have hy0s : y0.1 ≤ m + 1 := by omega
                have hy1s : y1.1 ≤ m + 1 := by omega
                have hy2s : y2.1 ≤ m + 1 := by omega
                have hx1_ne : x1.1 ≠ y2.1 := Fin.val_ne_of_ne hy2_ne.1.symm
                have hx2_ne : x2.1 ≠ y2.1 := Fin.val_ne_of_ne hy2_ne.2.symm
                have hk_eq : m - ((if x1.1 ≤ m then 1 else 0) +
                    (if x2.1 ≤ m then 1 else 0)) = q2.1 := by
                  rw [hrem_y2]
                  simp only [Fin.lt_def]
                  split_ifs <;> omega
                simp [hc0f, hc1t, hx1_iff, hx2_iff, hy0m, hy1m, hy2m, hy0s, hy1s, hy2s, hk_eq]
              · have hc1f : ((v idx).1 == c1.1) = false :=
                  beq_false_of_ne (fun h ↦ by
                    rcases hv1_iff.mp h with rfl | rfl | rfl
                    · exact hiy0 rfl
                    · exact hiy1 rfl
                    · exact hiy2 rfl)
                have hy0_iff : y0.1 ≤ m + 1 ↔ y0.1 ≤ m := by
                  have : y0.1 ≠ m + 1 := fun h ↦ hiy0 (Fin.ext (hidx_val.trans h.symm))
                  omega
                have hy1_iff : y1.1 ≤ m + 1 ↔ y1.1 ≤ m := by
                  have : y1.1 ≠ m + 1 := fun h ↦ hiy1 (Fin.ext (hidx_val.trans h.symm))
                  omega
                have hy2_iff : y2.1 ≤ m + 1 ↔ y2.1 ≤ m := by
                  have : y2.1 ≠ m + 1 := fun h ↦ hiy2 (Fin.ext (hidx_val.trans h.symm))
                  omega
                simp [hc0f, hc1f, hx1_iff, hx2_iff, hy0_iff, hy1_iff, hy2_iff]
  have hx1_8 : x1.1 ≤ 8 := by omega
  have hx2_8 : x2.1 ≤ 8 := by omega
  have hy0_8 : y0.1 ≤ 8 := by omega
  have hy1_8 : y1.1 ≤ 8 := by omega
  have hy2_8 : y2.1 ≤ 8 := by omega
  rw [hinv 8 (le_refl 8)]
  simp [inv, hx1_8, hx2_8, hy0_8, hy1_8, hy2_8]

/-- Soundness of `canonIdx`: every balanced vector `v : Fin 9 → Fin 3` agrees with
`toVec32 (canonVecAt (canonIdx v).1)` up to a color permutation `τ : Equiv.Perm (Fin 3)`. -/
theorem canonIdx_spec (v : Fin (3 ^ 2) → Fin 3) (hv : isBalancedVec 3 2 v) :
    ∃ τ : Equiv.Perm (Fin 3), toVec32 (canonVecAt (canonIdx v).1) = τ ∘ v := by
  have hv9 : ∀ j : Fin 3, {i : Fin 9 | v i = j}.ncard = 3 := hv
  let c0 := v 0
  have hex : ∃ i : Fin 9, v i ≠ c0 := by
    by_contra hall; push Not at hall
    have huniv : {i : Fin 9 | v i = c0} = Set.univ := Set.eq_univ_iff_forall.mpr hall
    have h9 := hv9 c0
    rw [huniv, Set.ncard_univ, Nat.card_fin] at h9
    omega
  obtain ⟨hi1_ne, hi1_min⟩ := firstNonEq_spec hex
  let i1 := firstNonEq v c0
  let c1 := v i1
  obtain ⟨hL, hR⟩ := normColor_equiv (c0 := c0) (c1 := c1) hi1_ne.symm
  let τ : Equiv.Perm (Fin 3) := ⟨normColor c0 c1, invNormColor c0 c1, hL, hR⟩
  refine ⟨τ, ?_⟩
  let w : Fin 9 → Fin 3 := τ ∘ v
  have hw0 : w 0 = 0 := by simp [w, τ, normColor, c0]
  have hwi1 : w i1 = 1 := by
    change normColor c0 c1 c1 = 1
    exact (normColor_eq_one_iff hi1_ne.symm c1).mpr rfl
  have hw_min : ∀ j : Fin 9, j < i1 → w j = 0 := fun j hj ↦ by
    change normColor c0 c1 (v j) = 0
    exact (normColor_eq_zero_iff c0 c1 (v j)).mpr (hi1_min j hj)
  have hw_bal : ∀ j : Fin 3, {i : Fin 9 | w i = j}.ncard = 3 := by
    intro j
    have heq : {i : Fin 9 | w i = j} = {i : Fin 9 | v i = τ.symm j} := by
      ext i; simp [w, Equiv.eq_symm_apply]
    rw [heq]; exact hv9 (τ.symm j)
  let zeros := (List.finRange 9).filter fun i ↦ w i == 0
  have hz_len : zeros.length = 3 := by
    rw [filter_finRange_length_eq_ncard]
    simpa [beq_iff_eq] using hw_bal 0
  have hz_pw : zeros.Pairwise (· < ·) := (pairwise_lt_finRange 9).filter _
  have hz_mem0 : (0 : Fin 9) ∈ zeros :=
    List.mem_filter.mpr ⟨List.mem_finRange 0, beq_iff_eq.mpr hw0⟩
  obtain ⟨x1, x2, hz_eq, hx0, hx12⟩ := list_fin_length_three hz_len hz_pw hz_mem0
  have hw_zero_iff : ∀ i : Fin 9, w i = 0 ↔ i = 0 ∨ i = x1 ∨ i = x2 := by
    intro i
    have hmem : i ∈ zeros ↔ w i = 0 := by simp [zeros, List.mem_finRange]
    rw [← hmem, hz_eq]
    simp
  obtain ⟨_, hrem_get, hrem_mono, hrem_mem, hrem_idx⟩ := remProps hx0 hx12
  have hrem_inj : Function.Injective (remAt x1.1 x2.1) := by
    intro k1 k2 heq
    rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (hrem_mono k1 k2 hlt))
    · rfl
    · exact absurd heq.symm (ne_of_lt (hrem_mono k2 k1 hgt))
  have hw_rem_ne0 : ∀ k : Fin 6, w (remAt x1.1 x2.1 k) ≠ 0 := fun k ↦ by
    have h1 := (hrem_mem (remAt x1.1 x2.1 k)).mpr ⟨k, rfl⟩
    intro h0; rw [hw_zero_iff] at h0
    rcases h0 with h | h | h
    · exact h1.1 h
    · exact h1.2.1 h
    · exact h1.2.2 h
  have hk0_eq : remAt x1.1 x2.1 0 = i1 := by
    have hi1_ne0 : i1 ≠ 0 ∧ i1 ≠ x1 ∧ i1 ≠ x2 := by
      have h0 := (hw_zero_iff i1).not.mp (by rw [hwi1]; decide)
      push Not at h0; exact h0
    obtain ⟨k0, hk0⟩ := (hrem_mem i1).mp hi1_ne0
    by_cases hk_z : k0 = 0
    · subst hk_z; exact hk0
    · have hlt0 : (0 : Fin 6) < k0 := Fin.pos_iff_ne_zero.mpr hk_z
      have hlt_i1 : remAt x1.1 x2.1 0 < i1 := hk0 ▸ hrem_mono 0 k0 hlt0
      exact absurd (hw_min (remAt x1.1 x2.1 0) hlt_i1) (hw_rem_ne0 0)
  have hw_rem0 : w (remAt x1.1 x2.1 0) = 1 := by rw [hk0_eq, hwi1]
  let onesIdx := (List.finRange 6).filter fun k : Fin 6 ↦ w (remAt x1.1 x2.1 k) == 1
  have ho_len : onesIdx.length = 3 := by
    rw [filter_finRange_length_eq_ncard]
    have himg : (remAt x1.1 x2.1) '' {k : Fin 6 | (w (remAt x1.1 x2.1 k) == 1) = true} =
        {i : Fin 9 | w i = 1} := by
      ext i; constructor
      · rintro ⟨k, hk, rfl⟩; exact beq_iff_eq.mp hk
      · intro hi1
        have hne0 : i ≠ 0 ∧ i ≠ x1 ∧ i ≠ x2 := by
          have h0 := (hw_zero_iff i).not.mp (by rw [hi1]; decide)
          push Not at h0; exact h0
        obtain ⟨k, hk⟩ := (hrem_mem i).mp hne0
        refine ⟨k, beq_iff_eq.mpr ?_, hk⟩
        rw [hk]; exact hi1
    rw [← Set.ncard_image_of_injective _ hrem_inj, himg]
    exact hw_bal 1
  have ho_pw : onesIdx.Pairwise (· < ·) := (pairwise_lt_finRange 6).filter _
  have ho_mem0 : (0 : Fin 6) ∈ onesIdx :=
    List.mem_filter.mpr ⟨List.mem_finRange 0, beq_iff_eq.mpr hw_rem0⟩
  obtain ⟨q1, q2, ho_eq, hq0, hq12⟩ := list_fin_length_three ho_len ho_pw ho_mem0
  have hw_one_iff : ∀ k : Fin 6, w (remAt x1.1 x2.1 k) = 1 ↔ k = 0 ∨ k = q1 ∨ k = q2 := by
    intro k
    have hmem : k ∈ onesIdx ↔ w (remAt x1.1 x2.1 k) = 1 := by simp [onesIdx, List.mem_finRange]
    rw [← hmem, ho_eq]
    simp
  let y0 := remAt x1.1 x2.1 0
  let y1 := remAt x1.1 x2.1 q1
  let y2 := remAt x1.1 x2.1 q2
  have hv0_iff : ∀ i : Fin 9, i ≠ 0 → (v i = c0 ↔ i = x1 ∨ i = x2) := fun i hi0 ↦ by
    rw [← normColor_eq_zero_iff c0 c1 (v i)]
    change w i = 0 ↔ _
    rw [hw_zero_iff]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 hi0) id, Or.inr⟩
  have hv1_iff : ∀ i : Fin 9, v i = c1 ↔ i = y0 ∨ i = y1 ∨ i = y2 := fun i ↦ by
    rw [← normColor_eq_one_iff hi1_ne.symm (v i)]
    change w i = 1 ↔ _
    constructor
    · intro hi1
      have hne0 : i ≠ 0 ∧ i ≠ x1 ∧ i ≠ x2 := by
        have h0 := (hw_zero_iff i).not.mp (by rw [hi1]; decide)
        push Not at h0; exact h0
      obtain ⟨k, hk⟩ := (hrem_mem i).mp hne0
      rcases (hw_one_iff k).mp (hk ▸ hi1) with rfl | rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
      · exact Or.inr (Or.inr hk.symm)
    · rintro (rfl | rfl | rfl)
      · exact (hw_one_iff 0).mpr (Or.inl rfl)
      · exact (hw_one_iff q1).mpr (Or.inr (Or.inl rfl))
      · exact (hw_one_iff q2).mpr (Or.inr (Or.inr rfl))
  have hc1_eq := firstNonEq_chain v c0 i1 hi1_ne hi1_min rfl
  have hscan8 := scanPrefix_eq v c0 c1 x1 x2 y0 y1 y2 q1 q2 hx0 hx12
    (Fin.pos_iff_ne_zero.mpr ((hrem_mem y0).mpr ⟨0, rfl⟩).1)
    (hrem_mono 0 q1 hq0) (hrem_mono q1 q2 hq12)
    ((hrem_mem y0).mpr ⟨0, rfl⟩).2 ((hrem_mem y1).mpr ⟨q1, rfl⟩).2
    ((hrem_mem y2).mpr ⟨q2, rfl⟩).2 (hrem_idx q1) (hrem_idx q2) hv0_iff hv1_iff
  let a1 := x1.1 - 1; let d2 := x2.1 - x1.1 - 1
  let b1 := q1.1 - 1; let e2 := q2.1 - q1.1 - 1
  have ha1_lt : a1 < 7 := by have := x2.2; omega
  have hd2_lt : d2 < 7 - a1 := by have := x2.2; omega
  have hb1_lt : b1 < 4 := by have := q2.2; omega
  have he2_lt : e2 < 4 - b1 := by have := q2.2; omega
  obtain ⟨hraw_lt, hdec_eq⟩ := encode_decode_valid ha1_lt hd2_lt hb1_lt he2_lt
  have hraw_eq : canonVec9 (v 0).1 (v 1).1 (v 2).1 (v 3).1 (v 4).1 (v 5).1 (v 6).1 (v 7).1
      (v 8).1 = chunkOff a1 + 10 * d2 + pairOff b1 + e2 := by
    have hfold :
        (let st := (0, 0, 0, 0, 0, 0)
         let st := scanStep c0.1 c1.1 1 (v 1).1 st
         let st := scanStep c0.1 c1.1 2 (v 2).1 st
         let st := scanStep c0.1 c1.1 3 (v 3).1 st
         let st := scanStep c0.1 c1.1 4 (v 4).1 st
         let st := scanStep c0.1 c1.1 5 (v 5).1 st
         let st := scanStep c0.1 c1.1 6 (v 6).1 st
         let st := scanStep c0.1 c1.1 7 (v 7).1 st
         scanStep c0.1 c1.1 8 (v 8).1 st) = scanPrefix v c0.1 c1.1 8 := by
      dsimp only [scanPrefix]; rfl
    have hc1_eq' : (if (v 1).1 != c0.1 then (v 1).1
      else if (v 2).1 != c0.1 then (v 2).1
      else if (v 3).1 != c0.1 then (v 3).1
      else if (v 4).1 != c0.1 then (v 4).1
      else if (v 5).1 != c0.1 then (v 5).1
      else if (v 6).1 != c0.1 then (v 6).1
      else if (v 7).1 != c0.1 then (v 7).1
      else (v 8).1) = c1.1 := hc1_eq
    have hstep1 :
        canonVec9 (v 0).1 (v 1).1 (v 2).1 (v 3).1 (v 4).1 (v 5).1 (v 6).1 (v 7).1 (v 8).1 =
          let (_, x1', x2', _, q1', q2') :=
            (let st := (0, 0, 0, 0, 0, 0)
             let st := scanStep c0.1 c1.1 1 (v 1).1 st
             let st := scanStep c0.1 c1.1 2 (v 2).1 st
             let st := scanStep c0.1 c1.1 3 (v 3).1 st
             let st := scanStep c0.1 c1.1 4 (v 4).1 st
             let st := scanStep c0.1 c1.1 5 (v 5).1 st
             let st := scanStep c0.1 c1.1 6 (v 6).1 st
             let st := scanStep c0.1 c1.1 7 (v 7).1 st
             scanStep c0.1 c1.1 8 (v 8).1 st)
          chunkOff (x1' - 1) + 10 * (x2' - x1' - 1) + pairOff (q1' - 1) + (q2' - q1' - 1) := by
      rw [canonVec9, hc1_eq']
    rw [hstep1, hfold, hscan8]
  have hcanonIdx_val : (canonIdx v).1 = chunkOff a1 + 10 * d2 + pairOff b1 + e2 := by
    dsimp only [canonIdx]
    rw [hraw_eq, dite_eq_left hraw_lt]
  have hvec_eq : toVec32 (canonVecAt (canonIdx v).1) = vecOfIdx (canonIdx v) :=
    (vecOfIdx_eq (canonIdx v)).symm
  rw [hvec_eq, vecOfIdx_eq_mkCanon (canonIdx v), hcanonIdx_val, hdec_eq]
  funext i
  have htoVec := toVec32_def (mkCanonList a1 d2 b1 e2) i
  rw [htoVec]
  dsimp only [mkCanonList]
  have hx1_eq : a1 + 1 = x1.1 := by omega
  have hx2_eq : x1.1 + 1 + d2 = x2.1 := by omega
  have hq1_eq : b1 + 1 = q1.1 := by omega
  have hq2_eq : b1 + 2 + e2 = q2.1 := by omega
  apply Fin.ext
  change (let rem := remOf (a1 + 1) (a1 + 1 + 1 + d2)
    let y0 := rem.getD 0 0
    let y1 := rem.getD (b1 + 1) 0
    let y2 := rem.getD (b1 + 2 + e2) 0
    ((List.range 9).map fun j ↦
      if j == 0 || j == a1 + 1 || j == a1 + 1 + 1 + d2 then 0
      else if j == y0 || j == y1 || j == y2 then 1
      else 2).getD i.1 0 % 3) = (w i).1
  rw [hx1_eq, hx2_eq, hq1_eq, hq2_eq]
  have hgetD : ∀ f : ℕ → ℕ, ((List.range 9).map f).getD i.1 0 = f i.1 := fun f ↦ by
    simp [List.getD_eq_getElem?_getD]
  dsimp only
  have hrem0 : (remOf x1.1 x2.1).getD 0 0 = (remAt x1.1 x2.1 0).1 := hrem_get 0
  rw [hgetD, hrem0, hrem_get q1, hrem_get q2]
  by_cases hiz : i = 0 ∨ i = x1 ∨ i = x2
  · have hcond0 : (i.1 == 0 || i.1 == x1.1 || i.1 == x2.1) = true := by
      rcases hiz with rfl | rfl | rfl <;> simp
    simp only [hcond0, ↓reduceIte]
    have hwi0 : w i = 0 := (hw_zero_iff i).mpr hiz
    rw [hwi0]; rfl
  · have hcond0 : (i.1 == 0 || i.1 == x1.1 || i.1 == x2.1) = false := by
      push Not at hiz
      simp [hiz.1, Fin.val_ne_of_ne hiz.2.1, Fin.val_ne_of_ne hiz.2.2]
    simp only [hcond0, Bool.false_eq_true, ↓reduceIte]
    push Not at hiz
    obtain ⟨k, rfl⟩ := (hrem_mem i).mp hiz
    by_cases hk1 : k = 0 ∨ k = q1 ∨ k = q2
    · have hcond1 : ((remAt x1.1 x2.1 k).1 == (remAt x1.1 x2.1 0).1 ||
          (remAt x1.1 x2.1 k).1 == (remAt x1.1 x2.1 q1).1 ||
          (remAt x1.1 x2.1 k).1 == (remAt x1.1 x2.1 q2).1) = true := by
        rcases hk1 with rfl | rfl | rfl <;> simp
      simp only [hcond1, ↓reduceIte]
      have hwi1 : w (remAt x1.1 x2.1 k) = 1 := (hw_one_iff k).mpr hk1
      rw [hwi1]; rfl
    · have hcond1 : ((remAt x1.1 x2.1 k).1 == (remAt x1.1 x2.1 0).1 ||
          (remAt x1.1 x2.1 k).1 == (remAt x1.1 x2.1 q1).1 ||
          (remAt x1.1 x2.1 k).1 == (remAt x1.1 x2.1 q2).1) = false := by
        push Not at hk1
        have hn0 : (remAt x1.1 x2.1 k).1 ≠ (remAt x1.1 x2.1 0).1 :=
          Fin.val_ne_of_ne (hrem_inj.ne hk1.1)
        have hn1 : (remAt x1.1 x2.1 k).1 ≠ (remAt x1.1 x2.1 q1).1 :=
          Fin.val_ne_of_ne (hrem_inj.ne hk1.2.1)
        have hn2 : (remAt x1.1 x2.1 k).1 ≠ (remAt x1.1 x2.1 q2).1 :=
          Fin.val_ne_of_ne (hrem_inj.ne hk1.2.2)
        simp [hn0, hn1, hn2]
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte]
      have hne0 : w (remAt x1.1 x2.1 k) ≠ 0 := hw_rem_ne0 k
      have hne1 : w (remAt x1.1 x2.1 k) ≠ 1 := (hw_one_iff k).not.mpr hk1
      have hwi2 : w (remAt x1.1 x2.1 k) = 2 := by
        rcases hval : w (remAt x1.1 x2.1 k) with ⟨_ | _ | _ | _, _⟩
        · exact absurd hval hne0
        · exact absurd hval hne1
        · rfl
        · omega
      rw [hwi2]; rfl

end Papers.arxiv_2102_02608

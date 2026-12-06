module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijing Zheng, Haibin Kan, Yanjun Li, Jie
   Peng, Deng Tang, "Constructing New APN Functions Through Relative Trace Functions",
   arXiv:2101.11535v1, https://arxiv.org/abs/2101.11535v1, DOI:
   https://doi.org/10.1109/tit.2022.3186899. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11535.GoldType.Theorem31
public import Papers.arxiv_2101_11535.GoldType.Remarks
public import Papers.arxiv_2101_11535.BinomialType

import Papers.arxiv_2101_11535.ConcreteFields

/-!
# Concrete `GF(2^{10})` Examples, Universal `m = 5` Theorems, and Joint Non-Vacuity Witnesses

Formalization of the `GF(2^{10})` (`m = 5`) examples and tables in `arXiv:2101.11535v1`
(Section 3.2, Example 1 and Table III; Section 3.1, Remark 3.6):

- `exists_example1_isAPN_galoisField_two_ten` and `example1_isAPN_of_root`: existence and
  universal root-quantified APN verification for `cubicBinomialPairFn 5 a 1 z (z ^ 369) 2`
  whenever `z` is a root of the Conway polynomial `X^10 + X^6 + X^5 + X^3 + X^2 + X + 1` in any
  finite field `E` of order `2^10` and `a ∉ subFieldHalf E 5`.
- `exists_example1_not_isAPN_galoisField_two_ten` and `example1_not_isAPN_of_root`: existence
  and universal root-quantified counterexample for `cubicBinomialPairFn 5 a 1 z (z ^ 369) 2`
  whenever `z` is a root of `X^10 + X^3 + 1` in any finite field `E` of order `2^10` and
  `a ∉ subFieldHalf E 5` (discrepancy item 5 in `README.md#formalization-notes`).
- `exists_propPMSubTwo_galoisField_two_ten`, `propPMSubTwo_of_mem_propPCandidateSet_two_pow_ten`,
  `goldType_isAPN_of_mem_propPCandidateSet_two_pow_ten`, and `goldType_f5_table3_isAPN`: universal
  verification over any finite field `E` of order `2 ^ (2 * 5) = 1024` that every primitive
  `1023`-rd root `z` and every pair `(b, c)` with `b ≠ 0`, `IsCube b`, and
  `c ^ 4 / b ∈ propPCandidateSet E 5 z` satisfies `PropPMSubTwo E 5 b c` and yields an APN
  quadrinomial `goldPairFn 5 a b c 3` for all `a ∉ subFieldHalf E 5`, including Table III row 12
  `goldPairFn 5 α 1 (α ^ 11) 3` for every primitive element `α` (Remark 3.6,
  lines 549–550, and Table III, line 784).
- `exists_gammaSet_nonempty_galoisField_two_ten`: nonemptiness of `gammaSetOne`, `gammaSetTwo`, and
  `gammaSet` over `GaloisField 2 10` (`m = 5`, Remark 3.11, lines 624–630).
- `exists_binomialType_isAPN_galoisField_two_ten`: joint non-vacuity of both Corollary 1 APN
  families over `GaloisField 2 10` (`m = 5`).
- `exists_goldType_isAPN_all_satisfiable_cases_galoisField_two_ten`: joint non-vacuity of all six
  satisfiable cases `(i), (ii), (iii), (v), (vi), (vii)` of Theorem 3.3 over `GaloisField 2 10`.
-/

public section

namespace Papers.arxiv_2101_11535

open Polynomial FiniteField

section ConcreteTen

private def p10 : ℕ := 0x46f

private def q10 : ℕ := 0x409

/-- Depth-10 binary lookup tree for `O(10)` kernel-reduction table access over `0 ≤ idx < 1024`. -/
private inductive PowTree
  | leaf (v : ℕ)
  | node (l r : PowTree)

private def PowTree.get : PowTree → ℕ → ℕ
  | .leaf v, _ => v
  | .node l r, idx => if idx &&& 1 = 0 then l.get (idx >>> 1) else r.get (idx >>> 1)

private def p10PowTree : PowTree := .node (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.leaf 1) (.leaf 428)) (.node (.leaf 68) (.leaf 230))) (.node (.node (.leaf 10)
  (.leaf 649)) (.node (.leaf 680) (.leaf 659)))) (.node (.node (.node (.leaf 756) (.leaf 6))
  (.node (.leaf 298) (.leaf 408))) (.node (.node (.leaf 1012) (.leaf 60)) (.node (.leaf 986)
  (.leaf 833))))) (.node (.node (.node (.node (.leaf 162) (.leaf 110)) (.node (.leaf 430) (.leaf
  858))) (.node (.node (.leaf 59) (.leaf 940)) (.node (.leaf 669) (.leaf 361)))) (.node (.node
  (.node (.leaf 178) (.leaf 972)) (.node (.leaf 385) (.leaf 395))) (.node (.node (.leaf 155)
  (.leaf 154)) (.node (.leaf 955) (.leaf 1023)))))) (.node (.node (.node (.node (.node (.leaf
  674) (.leaf 26)) (.node (.leaf 33) (.leaf 647))) (.node (.node (.leaf 488) (.leaf 228)) (.node
  (.leaf 330) (.leaf 138)))) (.node (.node (.node (.leaf 46) (.leaf 893)) (.node (.leaf 998)
  (.leaf 198))) (.node (.node (.leaf 300) (.leaf 31)) (.node (.leaf 414) (.leaf 979))))) (.node
  (.node (.node (.node (.leaf 678) (.leaf 709)) (.node (.leaf 305) (.leaf 287))) (.node (.node
  (.leaf 448) (.leaf 542)) (.node (.leaf 820) (.leaf 536)))) (.node (.node (.node (.leaf 800)
  (.leaf 869)) (.node (.leaf 801) (.leaf 713))) (.node (.node (.leaf 589) (.leaf 239)) (.node
  (.leaf 583) (.leaf 614))))))) (.node (.node (.node (.node (.node (.node (.leaf 256) (.leaf
  58)) (.node (.leaf 752) (.leaf 729))) (.node (.node (.leaf 734) (.leaf 420)) (.node (.leaf
  988) (.leaf 710)))) (.node (.node (.node (.leaf 78) (.leaf 623)) (.node (.leaf 772) (.leaf
  657))) (.node (.node (.leaf 748) (.leaf 629)) (.node (.leaf 805) (.leaf 22))))) (.node (.node
  (.node (.node (.leaf 41) (.leaf 854)) (.node (.leaf 570) (.leaf 628))) (.node (.node (.leaf
  282) (.leaf 273)) (.node (.leaf 119) (.leaf 667)))) (.node (.node (.node (.leaf 405) (.leaf
  246)) (.node (.leaf 755) (.leaf 45))) (.node (.node (.leaf 819) (.leaf 563)) (.node (.leaf
  962) (.leaf 306)))))) (.node (.node (.node (.node (.node (.leaf 258) (.leaf 866)) (.node
  (.leaf 632) (.leaf 789))) (.node (.node (.leaf 714) (.leaf 217)) (.node (.leaf 739) (.leaf
  911)))) (.node (.node (.node (.leaf 457) (.leaf 611)) (.node (.leaf 336) (.leaf 417))) (.node
  (.node (.leaf 363) (.leaf 525)) (.node (.leaf 254) (.leaf 763))))) (.node (.node (.node (.node
  (.leaf 365) (.leaf 906)) (.node (.leaf 358) (.leaf 175))) (.node (.node (.leaf 364) (.leaf
  550)) (.node (.leaf 290) (.leaf 73)))) (.node (.node (.node (.leaf 241) (.leaf 769)) (.node
  (.leaf 497) (.leaf 827))) (.node (.node (.leaf 517) (.leaf 775)) (.node (.leaf 219) (.leaf
  675)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 930)) (.node
  (.leaf 47) (.leaf 721))) (.node (.node (.leaf 160) (.leaf 822)) (.node (.leaf 294) (.leaf
  662)))) (.node (.node (.node (.leaf 137) (.leaf 96)) (.node (.leaf 796) (.leaf 226))) (.node
  (.node (.leaf 309) (.leaf 960)) (.node (.leaf 981) (.leaf 699))))) (.node (.node (.node (.node
  (.leaf 766) (.leaf 655)) (.node (.leaf 898) (.leaf 779))) (.node (.node (.leaf 944) (.leaf
  218)) (.node (.leaf 630) (.leaf 835)))) (.node (.node (.node (.leaf 1022) (.leaf 693)) (.node
  (.leaf 370) (.leaf 466))) (.node (.node (.leaf 366) (.leaf 382)) (.node (.leaf 426) (.leaf
  389)))))) (.node (.node (.node (.node (.node (.leaf 390) (.leaf 416)) (.node (.leaf 528)
  (.leaf 982))) (.node (.node (.leaf 909) (.leaf 753)) (.node (.leaf 371) (.leaf 126)))) (.node
  (.node (.node (.leaf 736) (.leaf 379)) (.node (.leaf 21) (.leaf 209))) (.node (.node (.leaf
  892) (.leaf 496)) (.node (.leaf 130) (.leaf 837))))) (.node (.node (.node (.node (.leaf 454)
  (.leaf 921)) (.node (.leaf 684) (.leaf 76))) (.node (.node (.leaf 269) (.leaf 664)) (.node
  (.leaf 388) (.leaf 760)))) (.node (.node (.node (.leaf 196) (.leaf 251)) (.node (.leaf 212)
  (.leaf 857))) (.node (.node (.leaf 967) (.leaf 577)) (.node (.leaf 871) (.leaf 375)))))))
  (.node (.node (.node (.node (.node (.node (.leaf 444) (.leaf 928)) (.node (.leaf 201) (.leaf
  601))) (.node (.node (.leaf 553) (.leaf 802)) (.node (.leaf 949) (.leaf 937)))) (.node (.node
  (.node (.leaf 143) (.leaf 487)) (.node (.leaf 644) (.leaf 694))) (.node (.node (.leaf 265)
  (.leaf 71)) (.node (.leaf 148) (.leaf 352))))) (.node (.node (.node (.node (.leaf 656) (.leaf
  971)) (.node (.leaf 216) (.leaf 87))) (.node (.node (.leaf 28) (.leaf 172)) (.node (.leaf 799)
  (.leaf 534)))) (.node (.node (.node (.leaf 50) (.leaf 977)) (.node (.leaf 249) (.leaf 720)))
  (.node (.node (.leaf 500) (.leaf 72)) (.node (.leaf 597) (.leaf 668)))))) (.node (.node (.node
  (.node (.node (.leaf 412) (.leaf 139)) (.node (.leaf 151) (.leaf 916))) (.node (.node (.leaf
  873) (.leaf 289)) (.node (.leaf 505) (.leaf 746)))) (.node (.node (.node (.leaf 413) (.leaf
  295)) (.node (.leaf 211) (.leaf 882))) (.node (.node (.leaf 867) (.leaf 936)) (.node (.leaf
  849) (.leaf 121))))) (.node (.node (.node (.node (.leaf 771) (.leaf 698)) (.node (.leaf 947)
  (.leaf 558))) (.node (.node (.leaf 787) (.leaf 280)) (.node (.leaf 924) (.leaf 255)))) (.node
  (.node (.node (.leaf 929) (.leaf 724)) (.node (.leaf 541) (.leaf 372))) (.node (.node (.leaf
  808) (.leaf 692)) (.node (.leaf 257) (.leaf 406))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.leaf 4) (.leaf 735)) (.node (.leaf 272) (.leaf 920))) (.node (.node
  (.leaf 40) (.leaf 762)) (.node (.leaf 638) (.leaf 658)))) (.node (.node (.node (.leaf 782)
  (.leaf 24)) (.node (.leaf 199) (.leaf 527))) (.node (.node (.leaf 865) (.leaf 240)) (.node
  (.leaf 985) (.leaf 437))))) (.node (.node (.node (.node (.leaf 648) (.leaf 440)) (.node (.leaf
  727) (.leaf 473))) (.node (.node (.leaf 236) (.leaf 513)) (.node (.leaf 682) (.leaf 459))))
  (.node (.node (.node (.leaf 712) (.leaf 897)) (.node (.leaf 619) (.leaf 579))) (.node (.node
  (.leaf 620) (.leaf 616)) (.node (.leaf 605) (.leaf 845)))))) (.node (.node (.node (.node
  (.node (.leaf 598) (.leaf 104)) (.node (.leaf 132) (.leaf 706))) (.node (.node (.leaf 975)
  (.leaf 912)) (.node (.leaf 327) (.leaf 552)))) (.node (.node (.node (.leaf 184) (.leaf 325))
  (.node (.leaf 809) (.leaf 792))) (.node (.node (.leaf 223) (.leaf 124)) (.node (.leaf 535)
  (.leaf 1021))))) (.node (.node (.node (.node (.leaf 582) (.leaf 970)) (.node (.leaf 171)
  (.leaf 19))) (.node (.node (.leaf 879) (.leaf 166)) (.node (.leaf 97) (.leaf 190)))) (.node
  (.node (.node (.leaf 49) (.leaf 293)) (.node (.leaf 53) (.leaf 1018))) (.node (.node (.leaf
  490) (.leaf 956)) (.node (.leaf 450) (.leaf 326))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 111) (.leaf 232)) (.node (.leaf 798) (.leaf 954))) (.node (.node (.leaf 934)
  (.leaf 767)) (.node (.leaf 961) (.leaf 966)))) (.node (.node (.node (.leaf 312) (.leaf 354))
  (.node (.leaf 161) (.leaf 666))) (.node (.node (.leaf 878) (.leaf 266)) (.node (.leaf 37)
  (.leaf 88))))) (.node (.node (.node (.node (.leaf 164) (.leaf 489)) (.node (.leaf 54) (.leaf
  270))) (.node (.node (.leaf 7) (.leaf 43)) (.node (.leaf 476) (.leaf 690)))) (.node (.node
  (.node (.leaf 571) (.leaf 984)) (.node (.leaf 786) (.leaf 180))) (.node (.node (.leaf 125)
  (.leaf 18)) (.node (.leaf 953) (.leaf 167)))))) (.node (.node (.node (.node (.node (.leaf 103)
  (.leaf 313)) (.node (.leaf 318) (.leaf 229))) (.node (.node (.leaf 1014) (.leaf 868)) (.node
  (.leaf 850) (.leaf 653)))) (.node (.node (.node (.leaf 843) (.leaf 338)) (.node (.leaf 303)
  (.leaf 747))) (.node (.node (.leaf 451) (.leaf 234)) (.node (.leaf 1016) (.leaf 818)))))
  (.node (.node (.node (.node (.leaf 475) (.leaf 665)) (.node (.leaf 503) (.leaf 700))) (.node
  (.node (.leaf 479) (.leaf 70)) (.node (.leaf 231) (.leaf 292)))) (.node (.node (.node (.leaf
  964) (.leaf 181)) (.node (.leaf 939) (.leaf 93))) (.node (.node (.leaf 202) (.leaf 173))
  (.node (.leaf 876) (.leaf 594)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  64) (.leaf 569)) (.node (.leaf 188) (.leaf 922))) (.node (.node (.leaf 640) (.leaf 105))
  (.node (.leaf 247) (.leaf 646)))) (.node (.node (.node (.leaf 548) (.leaf 384)) (.node (.leaf
  193) (.leaf 904))) (.node (.node (.leaf 187) (.leaf 945)) (.node (.leaf 997) (.leaf 562)))))
  (.node (.node (.node (.node (.leaf 806) (.leaf 738)) (.node (.leaf 697) (.leaf 157))) (.node
  (.node (.leaf 625) (.leaf 872)) (.node (.leaf 262) (.leaf 445)))) (.node (.node (.node (.leaf
  841) (.leaf 522)) (.node (.leaf 423) (.leaf 807))) (.node (.node (.leaf 471) (.leaf 407))
  (.node (.leaf 711) (.leaf 635)))))) (.node (.node (.node (.node (.node (.leaf 631) (.leaf
  751)) (.node (.leaf 158) (.leaf 1001))) (.node (.node (.leaf 645) (.leaf 794)) (.node (.leaf
  419) (.leaf 504)))) (.node (.node (.node (.leaf 862) (.leaf 387)) (.node (.leaf 84) (.leaf
  836))) (.node (.node (.leaf 321) (.leaf 943)) (.node (.leaf 520) (.leaf 421))))) (.node (.node
  (.node (.node (.leaf 887) (.leaf 725)) (.node (.leaf 622) (.leaf 304))) (.node (.node (.leaf
  91) (.leaf 702)) (.node (.leaf 639) (.leaf 830)))) (.node (.node (.node (.leaf 784) (.leaf
  1004)) (.node (.leaf 848) (.leaf 469))) (.node (.node (.leaf 941) (.leaf 474)) (.node (.leaf
  301) (.leaf 435))))))) (.node (.node (.node (.node (.node (.node (.leaf 671) (.leaf 561))
  (.node (.leaf 804) (.leaf 442))) (.node (.node (.leaf 122) (.leaf 57)) (.node (.leaf 613)
  (.leaf 533)))) (.node (.node (.node (.leaf 572) (.leaf 1011)) (.node (.leaf 718) (.leaf 518)))
  (.node (.node (.leaf 75) (.leaf 284)) (.node (.leaf 592) (.leaf 495))))) (.node (.node (.node
  (.node (.leaf 670) (.leaf 925)) (.node (.leaf 864) (.leaf 348))) (.node (.node (.leaf 112)
  (.leaf 688)) (.node (.leaf 205) (.leaf 134)))) (.node (.node (.node (.leaf 200) (.leaf 1013))
  (.node (.leaf 996) (.leaf 926))) (.node (.node (.leaf 959) (.leaf 288)) (.node (.leaf 394)
  (.leaf 686)))))) (.node (.node (.node (.node (.node (.leaf 543) (.leaf 556)) (.node (.leaf
  604) (.leaf 737))) (.node (.node (.leaf 277) (.leaf 235)) (.node (.leaf 907) (.leaf 886))))
  (.node (.node (.node (.leaf 539) (.leaf 243)) (.node (.leaf 844) (.leaf 377))) (.node (.node
  (.leaf 317) (.leaf 529)) (.node (.leaf 501) (.leaf 484))))) (.node (.node (.node (.node (.leaf
  189) (.leaf 566)) (.node (.leaf 637) (.leaf 102))) (.node (.node (.leaf 253) (.leaf 15))
  (.node (.leaf 705) (.leaf 1020)))) (.node (.node (.node (.leaf 565) (.leaf 910)) (.node (.leaf
  170) (.leaf 447))) (.node (.node (.leaf 17) (.leaf 526)) (.node (.leaf 107) (.leaf
  567)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf
  856)) (.node (.leaf 136) (.leaf 460))) (.node (.node (.leaf 20) (.leaf 381)) (.node (.leaf
  319) (.leaf 329)))) (.node (.node (.node (.leaf 391) (.leaf 12)) (.node (.leaf 596) (.leaf
  816))) (.node (.node (.leaf 903) (.leaf 120)) (.node (.leaf 987) (.leaf 749))))) (.node (.node
  (.node (.node (.leaf 324) (.leaf 220)) (.node (.leaf 860) (.leaf 731))) (.node (.node (.leaf
  118) (.leaf 823)) (.node (.leaf 341) (.leaf 722)))) (.node (.node (.node (.leaf 356) (.leaf
  1015)) (.node (.leaf 770) (.leaf 790))) (.node (.node (.leaf 310) (.leaf 308)) (.node (.leaf
  793) (.leaf 913)))))) (.node (.node (.node (.node (.node (.leaf 299) (.leaf 52)) (.node (.leaf
  66) (.leaf 353))) (.node (.node (.leaf 976) (.leaf 456)) (.node (.leaf 660) (.leaf 276))))
  (.node (.node (.node (.leaf 92) (.leaf 661)) (.node (.leaf 931) (.leaf 396))) (.node (.node
  (.leaf 600) (.leaf 62)) (.node (.leaf 828) (.leaf 969))))) (.node (.node (.node (.node (.leaf
  291) (.leaf 485)) (.node (.leaf 610) (.leaf 574))) (.node (.node (.leaf 896) (.leaf 83))
  (.node (.leaf 519) (.leaf 95)))) (.node (.node (.node (.leaf 559) (.leaf 677)) (.node (.leaf
  557) (.leaf 509))) (.node (.node (.leaf 245) (.leaf 478)) (.node (.leaf 225) (.leaf 163)))))))
  (.node (.node (.node (.node (.node (.node (.leaf 512) (.leaf 116)) (.node (.leaf 399) (.leaf
  477))) (.node (.node (.leaf 467) (.leaf 840)) (.node (.leaf 983) (.leaf 483)))) (.node (.node
  (.node (.leaf 156) (.leaf 177)) (.node (.leaf 615) (.leaf 333))) (.node (.node (.leaf 439)
  (.leaf 133)) (.node (.leaf 549) (.leaf 44))))) (.node (.node (.node (.node (.leaf 82) (.leaf
  707)) (.node (.leaf 27) (.leaf 135))) (.node (.node (.leaf 564) (.leaf 546)) (.node (.leaf
  238) (.leaf 345)))) (.node (.node (.node (.leaf 810) (.leaf 492)) (.node (.leaf 393) (.leaf
  90))) (.node (.node (.leaf 521) (.leaf 9)) (.node (.leaf 1003) (.leaf 612)))))) (.node (.node
  (.node (.node (.node (.leaf 516) (.leaf 683)) (.node (.leaf 159) (.leaf 581))) (.node (.node
  (.leaf 507) (.leaf 434)) (.node (.leaf 425) (.leaf 881)))) (.node (.node (.node (.leaf 914)
  (.leaf 169)) (.node (.leaf 672) (.leaf 834))) (.node (.node (.leaf 726) (.leaf 117)) (.node
  (.leaf 508) (.leaf 409))))) (.node (.node (.node (.node (.leaf 730) (.leaf 891)) (.node (.leaf
  716) (.leaf 350))) (.node (.node (.leaf 728) (.leaf 35)) (.node (.leaf 580) (.leaf 146))))
  (.node (.node (.node (.leaf 482) (.leaf 621)) (.node (.leaf 994) (.leaf 537))) (.node (.node
  (.leaf 101) (.leaf 609)) (.node (.leaf 438) (.leaf 297)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.leaf 32) (.leaf 811)) (.node (.leaf 94) (.leaf 461))) (.node (.node
  (.leaf 320) (.leaf 515)) (.node (.leaf 588) (.leaf 323)))) (.node (.node (.node (.leaf 274)
  (.leaf 192)) (.node (.leaf 599) (.leaf 452))) (.node (.node (.leaf 618) (.leaf 1007)) (.node
  (.leaf 965) (.leaf 281))))) (.node (.node (.node (.node (.leaf 403) (.leaf 369)) (.node (.leaf
  875) (.leaf 633))) (.node (.node (.leaf 783) (.leaf 436)) (.node (.leaf 131) (.leaf 745))))
  (.node (.node (.node (.leaf 915) (.leaf 261)) (.node (.leaf 740) (.leaf 932))) (.node (.node
  (.leaf 732) (.leaf 764)) (.node (.leaf 852) (.leaf 778)))))) (.node (.node (.node (.node
  (.node (.leaf 780) (.leaf 832)) (.node (.leaf 79) (.leaf 963))) (.node (.node (.leaf 885)
  (.leaf 397)) (.node (.leaf 742) (.leaf 252)))) (.node (.node (.node (.leaf 431) (.leaf 758))
  (.node (.leaf 42) (.leaf 418))) (.node (.node (.leaf 663) (.leaf 992)) (.node (.leaf 260)
  (.leaf 741))))) (.node (.node (.node (.node (.leaf 908) (.leaf 861)) (.node (.leaf 311) (.leaf
  152))) (.node (.node (.leaf 538) (.leaf 351)) (.node (.leaf 776) (.leaf 415)))) (.node (.node
  (.node (.leaf 392) (.leaf 502)) (.node (.leaf 424) (.leaf 733))) (.node (.node (.leaf 993)
  (.leaf 237)) (.node (.leaf 673) (.leaf 750))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 888) (.leaf 815)) (.node (.leaf 402) (.leaf 221))) (.node (.node (.leaf 61) (.leaf
  555)) (.node (.leaf 773) (.leaf 829)))) (.node (.node (.node (.leaf 286) (.leaf 974)) (.node
  (.leaf 359) (.leaf 259))) (.node (.node (.leaf 530) (.leaf 142)) (.node (.leaf 296) (.leaf
  704))))) (.node (.node (.node (.node (.leaf 335) (.leaf 1017)) (.node (.leaf 432) (.leaf
  174))) (.node (.node (.leaf 56) (.leaf 344)) (.node (.leaf 593) (.leaf 67)))) (.node (.node
  (.node (.leaf 100) (.leaf 973)) (.node (.leaf 498) (.leaf 463))) (.node (.node (.leaf 1000)
  (.leaf 144)) (.node (.leaf 197) (.leaf 343)))))) (.node (.node (.node (.node (.node (.leaf
  824) (.leaf 278)) (.node (.leaf 302) (.leaf 839))) (.node (.node (.leaf 701) (.leaf 578))
  (.node (.leaf 1010) (.leaf 443)))) (.node (.node (.node (.leaf 826) (.leaf 590)) (.node (.leaf
  422) (.leaf 651))) (.node (.node (.leaf 681) (.leaf 831)) (.node (.leaf 717) (.leaf 242)))))
  (.node (.node (.node (.node (.leaf 617) (.leaf 283)) (.node (.leaf 777) (.leaf 51))) (.node
  (.node (.leaf 585) (.leaf 560)) (.node (.leaf 855) (.leaf 510)))) (.node (.node (.node (.leaf
  813) (.leaf 455)) (.node (.leaf 85) (.leaf 744))) (.node (.node (.leaf 575) (.leaf 263))
  (.node (.leaf 514) (.leaf 812))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 8) (.leaf 465)) (.node (.leaf 544) (.leaf 863))) (.node (.node (.leaf 80) (.leaf 411))
  (.node (.leaf 147) (.leaf 331)))) (.node (.node (.node (.leaf 627) (.leaf 48)) (.node (.leaf
  398) (.leaf 113))) (.node (.node (.leaf 685) (.leaf 480)) (.node (.leaf 989) (.leaf 874)))))
  (.node (.node (.node (.node (.leaf 383) (.leaf 880)) (.node (.leaf 449) (.leaf 946))) (.node
  (.node (.leaf 472) (.leaf 109)) (.node (.leaf 315) (.leaf 918)))) (.node (.node (.node (.leaf
  511) (.leaf 877)) (.node (.leaf 185) (.leaf 233))) (.node (.node (.leaf 183) (.leaf 191))
  (.node (.leaf 213) (.leaf 757)))))) (.node (.node (.node (.node (.node (.leaf 195) (.leaf
  208)) (.node (.leaf 264) (.leaf 491))) (.node (.node (.leaf 1009) (.leaf 847)) (.node (.leaf
  654) (.leaf 63)))) (.node (.node (.node (.leaf 368) (.leaf 650)) (.node (.leaf 573) (.leaf
  607))) (.node (.node (.leaf 446) (.leaf 248)) (.node (.leaf 65) (.leaf 917))))) (.node (.node
  (.node (.node (.leaf 227) (.leaf 1019)) (.node (.leaf 342) (.leaf 38))) (.node (.node (.leaf
  689) (.leaf 332)) (.node (.leaf 194) (.leaf 380)))) (.node (.node (.node (.leaf 98) (.leaf
  586)) (.node (.leaf 106) (.leaf 923))) (.node (.node (.leaf 980) (.leaf 791)) (.node (.leaf
  900) (.leaf 652))))))) (.node (.node (.node (.node (.node (.node (.leaf 222) (.leaf 464))
  (.node (.leaf 595) (.leaf 795))) (.node (.node (.leaf 803) (.leaf 401)) (.node (.leaf 1005)
  (.leaf 995)))) (.node (.node (.node (.leaf 624) (.leaf 708)) (.node (.leaf 322) (.leaf 347)))
  (.node (.node (.leaf 691) (.leaf 532)) (.node (.leaf 74) (.leaf 176))))) (.node (.node (.node
  (.node (.leaf 328) (.leaf 978)) (.node (.leaf 108) (.leaf 540))) (.node (.node (.leaf 14)
  (.leaf 86)) (.node (.leaf 952) (.leaf 267)))) (.node (.node (.node (.leaf 25) (.leaf 991))
  (.node (.leaf 587) (.leaf 360))) (.node (.node (.leaf 250) (.leaf 36)) (.node (.leaf 797)
  (.leaf 334)))))) (.node (.node (.node (.node (.node (.leaf 206) (.leaf 626)) (.node (.leaf
  636) (.leaf 458))) (.node (.node (.leaf 899) (.leaf 679)) (.node (.leaf 715) (.leaf 373))))
  (.node (.node (.node (.leaf 761) (.leaf 676)) (.node (.leaf 606) (.leaf 441))) (.node (.node
  (.leaf 902) (.leaf 468)) (.node (.leaf 927) (.leaf 523))))) (.node (.node (.node (.node (.leaf
  950) (.leaf 349)) (.node (.leaf 1006) (.leaf 279))) (.node (.node (.leaf 958) (.leaf 140))
  (.node (.leaf 462) (.leaf 584)))) (.node (.node (.node (.leaf 999) (.leaf 362)) (.node (.leaf
  825) (.leaf 186))) (.node (.node (.leaf 404) (.leaf 346)) (.node (.leaf 695) (.leaf
  203)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 128) (.leaf 29)) (.node
  (.leaf 376) (.leaf 859))) (.node (.node (.leaf 367) (.leaf 210)) (.node (.leaf 494) (.leaf
  355)))) (.node (.node (.node (.leaf 39) (.leaf 768)) (.node (.leaf 386) (.leaf 895))) (.node
  (.node (.leaf 374) (.leaf 781)) (.node (.leaf 933) (.leaf 11))))) (.node (.node (.node (.node
  (.leaf 547) (.leaf 427)) (.node (.leaf 285) (.leaf 314))) (.node (.node (.leaf 141) (.leaf
  703)) (.node (.leaf 524) (.leaf 890)))) (.node (.node (.node (.leaf 765) (.leaf 123)) (.node
  (.leaf 846) (.leaf 545))) (.node (.node (.leaf 942) (.leaf 814)) (.node (.leaf 481) (.leaf
  153)))))) (.node (.node (.node (.node (.node (.leaf 129) (.leaf 433)) (.node (.leaf 316)
  (.leaf 957))) (.node (.node (.leaf 357) (.leaf 603)) (.node (.leaf 838) (.leaf 1008)))) (.node
  (.node (.node (.leaf 723) (.leaf 774)) (.node (.leaf 168) (.leaf 743))) (.node (.node (.leaf
  642) (.leaf 817)) (.node (.leaf 127) (.leaf 842))))) (.node (.node (.node (.node (.leaf 641)
  (.leaf 453)) (.node (.leaf 179) (.leaf 608))) (.node (.node (.leaf 182) (.leaf 275)) (.node
  (.leaf 145) (.leaf 531)))) (.node (.node (.node (.leaf 591) (.leaf 951)) (.node (.leaf 719)
  (.leaf 938))) (.node (.node (.leaf 821) (.leaf 948)) (.node (.leaf 602) (.leaf 870)))))))
  (.node (.node (.node (.node (.node (.node (.leaf 337) (.leaf 13)) (.node (.leaf 551) (.leaf
  884))) (.node (.node (.leaf 244) (.leaf 114)) (.node (.leaf 165) (.leaf 69)))) (.node (.node
  (.node (.leaf 23) (.leaf 905)) (.node (.leaf 499) (.leaf 99))) (.node (.node (.leaf 150)
  (.leaf 568)) (.node (.leaf 207) (.leaf 990))))) (.node (.node (.node (.node (.leaf 339) (.leaf
  853)) (.node (.leaf 687) (.leaf 696))) (.node (.node (.leaf 224) (.leaf 271)) (.node (.leaf
  410) (.leaf 268)))) (.node (.node (.node (.leaf 400) (.leaf 901)) (.node (.leaf 935) (.leaf
  851))) (.node (.node (.leaf 785) (.leaf 576)) (.node (.leaf 788) (.leaf 307)))))) (.node
  (.node (.node (.node (.node (.leaf 81) (.leaf 55)) (.node (.leaf 215) (.leaf 429))) (.node
  (.node (.leaf 554) (.leaf 470)) (.node (.leaf 889) (.leaf 643)))) (.node (.node (.node (.leaf
  89) (.leaf 486)) (.node (.leaf 759) (.leaf 754))) (.node (.node (.leaf 634) (.leaf 77)) (.node
  (.leaf 1002) (.leaf 968))))) (.node (.node (.node (.node (.leaf 378) (.leaf 3)) (.node (.leaf
  149) (.leaf 204))) (.node (.node (.leaf 506) (.leaf 30)) (.node (.leaf 493) (.leaf 919))))
  (.node (.node (.node (.leaf 5) (.leaf 883)) (.node (.leaf 340) (.leaf 894))) (.node (.node
  (.leaf 34) (.leaf 115)) (.node (.leaf 214) (.leaf 0))))))))))

private def p10LogTree : PowTree := .node (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.leaf 0) (.leaf 9)) (.node (.leaf 8) (.leaf 583))) (.node (.node (.leaf 7)
  (.leaf 134)) (.node (.leaf 582) (.leaf 177)))) (.node (.node (.node (.leaf 6) (.leaf 751))
  (.node (.leaf 133) (.leaf 533))) (.node (.node (.leaf 581) (.leaf 973)) (.node (.leaf 176)
  (.leaf 708))))) (.node (.node (.node (.node (.leaf 5) (.leaf 259)) (.node (.leaf 750) (.leaf
  112))) (.node (.node (.leaf 132) (.leaf 345)) (.node (.leaf 532) (.leaf 524)))) (.node (.node
  (.node (.leaf 580) (.leaf 823)) (.node (.leaf 972) (.leaf 302))) (.node (.node (.leaf 175)
  (.leaf 84)) (.node (.leaf 707) (.leaf 725)))))) (.node (.node (.node (.node (.node (.leaf 4)
  (.leaf 276)) (.node (.leaf 258) (.leaf 118))) (.node (.node (.leaf 749) (.leaf 44)) (.node
  (.leaf 111) (.leaf 658)))) (.node (.node (.node (.leaf 131) (.leaf 462)) (.node (.leaf 344)
  (.leaf 374))) (.node (.node (.leaf 531) (.leaf 876)) (.node (.leaf 523) (.leaf 145))))) (.node
  (.node (.node (.node (.leaf 579) (.leaf 701)) (.node (.leaf 822) (.leaf 833))) (.node (.node
  (.leaf 971) (.leaf 686)) (.node (.leaf 301) (.leaf 164)))) (.node (.node (.node (.leaf 174)
  (.leaf 75)) (.node (.leaf 83) (.leaf 547))) (.node (.node (.leaf 706) (.leaf 264)) (.node
  (.leaf 724) (.leaf 919))))))) (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 470))
  (.node (.leaf 275) (.leaf 437))) (.node (.node (.leaf 257) (.leaf 34)) (.node (.leaf 117)
  (.leaf 838)))) (.node (.node (.node (.leaf 748) (.leaf 955)) (.node (.leaf 43) (.leaf 649)))
  (.node (.node (.leaf 110) (.leaf 98)) (.node (.leaf 657) (.leaf 991))))) (.node (.node (.node
  (.node (.leaf 130) (.leaf 914)) (.node (.leaf 461) (.leaf 252))) (.node (.node (.leaf 343)
  (.leaf 384)) (.node (.leaf 373) (.leaf 732)))) (.node (.node (.node (.leaf 530) (.leaf 738))
  (.node (.leaf 875) (.leaf 678))) (.node (.node (.leaf 522) (.leaf 893)) (.node (.leaf 144)
  (.leaf 237)))))) (.node (.node (.node (.node (.node (.leaf 578) (.leaf 944)) (.node (.leaf
  700) (.leaf 850))) (.node (.node (.leaf 821) (.leaf 692)) (.node (.leaf 832) (.leaf 770))))
  (.node (.node (.node (.leaf 970) (.leaf 209)) (.node (.leaf 685) (.leaf 513))) (.node (.node
  (.leaf 300) (.leaf 185)) (.node (.leaf 163) (.leaf 618))))) (.node (.node (.node (.node (.leaf
  173) (.leaf 719)) (.node (.leaf 74) (.leaf 29))) (.node (.node (.leaf 82) (.leaf 815)) (.node
  (.leaf 546) (.leaf 427)))) (.node (.node (.node (.leaf 705) (.leaf 280)) (.node (.leaf 263)
  (.leaf 13))) (.node (.node (.leaf 723) (.leaf 948)) (.node (.leaf 918) (.leaf 474))))))))
  (.node (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf 25)) (.node (.leaf 469)
  (.leaf 328))) (.node (.node (.leaf 274) (.leaf 332)) (.node (.leaf 436) (.leaf 499)))) (.node
  (.node (.node (.leaf 256) (.leaf 441)) (.node (.leaf 33) (.leaf 854))) (.node (.node (.leaf
  116) (.leaf 587)) (.node (.leaf 837) (.leaf 122))))) (.node (.node (.node (.node (.leaf 747)
  (.leaf 70)) (.node (.leaf 954) (.leaf 270))) (.node (.node (.leaf 42) (.leaf 603)) (.node
  (.leaf 648) (.leaf 869)))) (.node (.node (.node (.leaf 109) (.leaf 1001)) (.node (.leaf 97)
  (.leaf 666))) (.node (.node (.leaf 656) (.leaf 357)) (.node (.leaf 990) (.leaf 366))))))
  (.node (.node (.node (.node (.node (.leaf 129) (.leaf 715)) (.node (.leaf 913) (.leaf 495)))
  (.node (.node (.leaf 460) (.leaf 401)) (.node (.leaf 251) (.leaf 796)))) (.node (.node (.node
  (.leaf 342) (.leaf 321)) (.node (.leaf 383) (.leaf 485))) (.node (.node (.leaf 372) (.leaf
  636)) (.node (.leaf 731) (.leaf 243))))) (.node (.node (.node (.node (.leaf 529) (.leaf 169))
  (.node (.leaf 737) (.leaf 432))) (.node (.node (.leaf 874) (.leaf 764)) (.node (.leaf 677)
  (.leaf 759)))) (.node (.node (.node (.leaf 521) (.leaf 808)) (.node (.leaf 892) (.leaf 783)))
  (.node (.node (.leaf 143) (.leaf 64)) (.node (.leaf 236) (.leaf 192))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 577) (.leaf 423)) (.node (.leaf 943) (.leaf 21))) (.node
  (.node (.leaf 699) (.leaf 1011)) (.node (.leaf 849) (.leaf 53)))) (.node (.node (.node (.leaf
  820) (.leaf 389)) (.node (.leaf 691) (.leaf 350))) (.node (.node (.leaf 831) (.leaf 313))
  (.node (.leaf 769) (.leaf 608))))) (.node (.node (.node (.node (.leaf 969) (.leaf 542)) (.node
  (.leaf 208) (.leaf 1021))) (.node (.node (.leaf 684) (.leaf 308)) (.node (.leaf 512) (.leaf
  672)))) (.node (.node (.node (.leaf 299) (.leaf 226)) (.node (.leaf 184) (.leaf 506))) (.node
  (.node (.leaf 162) (.leaf 200)) (.node (.leaf 617) (.leaf 630)))))) (.node (.node (.node
  (.node (.node (.leaf 172) (.leaf 811)) (.node (.leaf 718) (.leaf 324))) (.node (.node (.leaf
  73) (.leaf 1004)) (.node (.leaf 28) (.leaf 444)))) (.node (.node (.node (.leaf 81) (.leaf
  286)) (.node (.leaf 814) (.leaf 289))) (.node (.node (.leaf 545) (.leaf 229)) (.node (.leaf
  426) (.leaf 392))))) (.node (.node (.node (.node (.leaf 704) (.leaf 78)) (.node (.leaf 279)
  (.leaf 465))) (.node (.node (.leaf 262) (.leaf 826)) (.node (.leaf 12) (.leaf 754)))) (.node
  (.node (.node (.leaf 722) (.leaf 283)) (.node (.leaf 947) (.leaf 212))) (.node (.node (.leaf
  917) (.leaf 741)) (.node (.leaf 473) (.leaf 958))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.leaf 1) (.leaf 509)) (.node (.leaf 24) (.leaf 353))) (.node (.node
  (.leaf 468) (.leaf 215)) (.node (.leaf 327) (.leaf 292)))) (.node (.node (.node (.leaf 273)
  (.leaf 669)) (.node (.leaf 331) (.leaf 857))) (.node (.node (.leaf 435) (.leaf 786)) (.node
  (.leaf 498) (.leaf 488))))) (.node (.node (.node (.node (.leaf 255) (.leaf 681)) (.node (.leaf
  440) (.leaf 652))) (.node (.node (.leaf 32) (.leaf 16)) (.node (.leaf 853) (.leaf 516))))
  (.node (.node (.node (.leaf 115) (.leaf 305)) (.node (.leaf 586) (.leaf 536))) (.node (.node
  (.leaf 836) (.leaf 550)) (.node (.leaf 121) (.leaf 377)))))) (.node (.node (.node (.node
  (.node (.leaf 746) (.leaf 205)) (.node (.leaf 69) (.leaf 362))) (.node (.node (.leaf 953)
  (.leaf 898)) (.node (.leaf 269) (.leaf 89)))) (.node (.node (.node (.leaf 41) (.leaf 1018))
  (.node (.leaf 602) (.leaf 410))) (.node (.node (.leaf 647) (.leaf 929)) (.node (.leaf 868)
  (.leaf 555))))) (.node (.node (.node (.node (.leaf 108) (.leaf 966)) (.node (.leaf 1000)
  (.leaf 986))) (.node (.node (.leaf 96) (.leaf 938)) (.node (.leaf 665) (.leaf 803)))) (.node
  (.node (.node (.leaf 655) (.leaf 539)) (.node (.leaf 356) (.leaf 860))) (.node (.node (.leaf
  989) (.leaf 863)) (.node (.leaf 365) (.leaf 413))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 128) (.leaf 614)) (.node (.leaf 714) (.leaf 997))) (.node (.node (.leaf 912)
  (.leaf 595)) (.node (.leaf 494) (.leaf 568)))) (.node (.node (.node (.leaf 459) (.leaf 627))
  (.node (.leaf 400) (.leaf 983))) (.node (.node (.leaf 250) (.leaf 152)) (.node (.leaf 795)
  (.leaf 562))))) (.node (.node (.node (.node (.leaf 341) (.leaf 159)) (.node (.leaf 320) (.leaf
  105))) (.node (.node (.leaf 382) (.leaf 418)) (.node (.leaf 484) (.leaf 887)))) (.node (.node
  (.node (.leaf 371) (.leaf 197)) (.node (.leaf 635) (.leaf 963))) (.node (.node (.leaf 730)
  (.leaf 924)) (.node (.leaf 242) (.leaf 479)))))) (.node (.node (.node (.node (.node (.leaf
  528) (.leaf 181)) (.node (.leaf 168) (.leaf 662))) (.node (.node (.leaf 736) (.leaf 842))
  (.node (.leaf 431) (.leaf 774)))) (.node (.node (.node (.leaf 873) (.leaf 503)) (.node (.leaf
  763) (.leaf 800))) (.node (.node (.leaf 676) (.leaf 57)) (.node (.leaf 758) (.leaf 448)))))
  (.node (.node (.node (.node (.leaf 520) (.leaf 296)) (.node (.leaf 807) (.leaf 93))) (.node
  (.node (.leaf 891) (.leaf 572)) (.node (.leaf 782) (.leaf 778)))) (.node (.node (.node (.leaf
  142) (.leaf 223)) (.node (.leaf 63) (.leaf 935))) (.node (.node (.leaf 235) (.leaf 642))
  (.node (.leaf 191) (.leaf 882)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  576) (.leaf 846)) (.node (.leaf 422) (.leaf 599))) (.node (.node (.leaf 942) (.leaf 902))
  (.node (.leaf 20) (.leaf 219)))) (.node (.node (.node (.leaf 698) (.leaf 50)) (.node (.leaf
  1010) (.leaf 407))) (.node (.node (.leaf 848) (.leaf 904)) (.node (.leaf 52) (.leaf 906)))))
  (.node (.node (.node (.node (.leaf 819) (.leaf 696)) (.node (.leaf 388) (.leaf 38))) (.node
  (.node (.leaf 690) (.leaf 48)) (.node (.leaf 349) (.leaf 138)))) (.node (.node (.node (.leaf
  830) (.leaf 1008)) (.node (.leaf 312) (.leaf 1015))) (.node (.node (.leaf 768) (.leaf 405))
  (.node (.leaf 607) (.leaf 336)))))) (.node (.node (.node (.node (.node (.leaf 968) (.leaf
  940)) (.node (.leaf 541) (.leaf 865))) (.node (.node (.leaf 207) (.leaf 900)) (.node (.leaf
  1020) (.leaf 931)))) (.node (.node (.node (.leaf 683) (.leaf 18)) (.node (.leaf 307) (.leaf
  552))) (.node (.node (.leaf 511) (.leaf 217)) (.node (.leaf 671) (.leaf 788))))) (.node (.node
  (.node (.node (.leaf 298) (.leaf 574)) (.node (.leaf 225) (.leaf 644))) (.node (.node (.leaf
  183) (.leaf 844)) (.node (.leaf 505) (.leaf 59)))) (.node (.node (.node (.leaf 161) (.leaf
  420)) (.node (.leaf 199) (.leaf 926))) (.node (.node (.leaf 616) (.leaf 597)) (.node (.leaf
  629) (.leaf 154))))))) (.node (.node (.node (.node (.node (.node (.leaf 171) (.leaf 766))
  (.node (.leaf 810) (.leaf 66))) (.node (.node (.leaf 717) (.leaf 403)) (.node (.leaf 323)
  (.leaf 638)))) (.node (.node (.node (.leaf 72) (.leaf 605)) (.node (.leaf 1003) (.leaf 359)))
  (.node (.node (.leaf 27) (.leaf 334)) (.node (.leaf 443) (.leaf 589))))) (.node (.node (.node
  (.node (.leaf 80) (.leaf 828)) (.node (.leaf 285) (.leaf 743))) (.node (.node (.leaf 813)
  (.leaf 1006)) (.node (.leaf 288) (.leaf 231)))) (.node (.node (.node (.leaf 544) (.leaf 310))
  (.node (.leaf 228) (.leaf 202))) (.node (.node (.leaf 425) (.leaf 1013)) (.node (.leaf 391)
  (.leaf 315)))))) (.node (.node (.node (.node (.node (.leaf 703) (.leaf 688)) (.node (.leaf 77)
  (.leaf 266))) (.node (.node (.leaf 278) (.leaf 46)) (.node (.leaf 464) (.leaf 878)))) (.node
  (.node (.node (.leaf 261) (.leaf 347)) (.node (.leaf 825) (.leaf 86))) (.node (.node (.leaf
  11) (.leaf 136)) (.node (.leaf 753) (.leaf 975))))) (.node (.node (.node (.node (.leaf 721)
  (.leaf 817)) (.node (.leaf 282) (.leaf 950))) (.node (.node (.leaf 946) (.leaf 694)) (.node
  (.leaf 211) (.leaf 187)))) (.node (.node (.node (.leaf 916) (.leaf 386)) (.node (.leaf 740)
  (.leaf 895))) (.node (.node (.leaf 472) (.leaf 36)) (.node (.leaf 957) (.leaf 100))))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 674)) (.node
  (.leaf 508) (.leaf 632))) (.node (.node (.leaf 23) (.leaf 55)) (.node (.leaf 352) (.leaf
  610)))) (.node (.node (.node (.leaf 467) (.leaf 756)) (.node (.leaf 214) (.leaf 960))) (.node
  (.node (.leaf 326) (.leaf 446)) (.node (.leaf 291) (.leaf 394))))) (.node (.node (.node (.node
  (.leaf 272) (.leaf 871)) (.node (.leaf 668) (.leaf 368))) (.node (.node (.leaf 330) (.leaf
  501)) (.node (.leaf 856) (.leaf 124)))) (.node (.node (.node (.leaf 434) (.leaf 761)) (.node
  (.leaf 785) (.leaf 194))) (.node (.node (.leaf 497) (.leaf 798)) (.node (.leaf 487) (.leaf
  245)))))) (.node (.node (.node (.node (.node (.leaf 254) (.leaf 734)) (.node (.leaf 680)
  (.leaf 239))) (.node (.node (.leaf 439) (.leaf 840)) (.node (.leaf 651) (.leaf 993)))) (.node
  (.node (.node (.leaf 31) (.leaf 429)) (.node (.leaf 15) (.leaf 476))) (.node (.node (.leaf
  852) (.leaf 772)) (.node (.leaf 515) (.leaf 620))))) (.node (.node (.node (.node (.leaf 114)
  (.leaf 526)) (.node (.leaf 304) (.leaf 727))) (.node (.node (.leaf 585) (.leaf 179)) (.node
  (.leaf 535) (.leaf 710)))) (.node (.node (.node (.leaf 835) (.leaf 166)) (.node (.leaf 549)
  (.leaf 921))) (.node (.node (.leaf 120) (.leaf 660)) (.node (.leaf 376) (.leaf 147)))))))
  (.node (.node (.node (.node (.node (.node (.leaf 745) (.leaf 233)) (.node (.leaf 204) (.leaf
  317))) (.node (.node (.leaf 68) (.leaf 640)) (.node (.leaf 361) (.leaf 591)))) (.node (.node
  (.node (.leaf 952) (.leaf 189)) (.node (.leaf 897) (.leaf 102))) (.node (.node (.leaf 268)
  (.leaf 880)) (.node (.leaf 88) (.leaf 977))))) (.node (.node (.node (.node (.leaf 40) (.leaf
  140)) (.node (.leaf 1017) (.leaf 338))) (.node (.node (.leaf 601) (.leaf 221)) (.node (.leaf
  409) (.leaf 908)))) (.node (.node (.node (.leaf 646) (.leaf 61)) (.node (.leaf 928) (.leaf
  156))) (.node (.node (.leaf 867) (.leaf 933)) (.node (.leaf 554) (.leaf 790)))))) (.node
  (.node (.node (.node (.node (.leaf 107) (.leaf 889)) (.node (.leaf 965) (.leaf 481))) (.node
  (.node (.leaf 999) (.leaf 570)) (.node (.leaf 985) (.leaf 564)))) (.node (.node (.node (.leaf
  95) (.leaf 780)) (.node (.leaf 937) (.leaf 884))) (.node (.node (.leaf 664) (.leaf 776))
  (.node (.leaf 802) (.leaf 450))))) (.node (.node (.node (.node (.leaf 654) (.leaf 518)) (.node
  (.leaf 538) (.leaf 379))) (.node (.node (.leaf 355) (.leaf 294)) (.node (.leaf 859) (.leaf
  490)))) (.node (.node (.node (.leaf 988) (.leaf 805)) (.node (.leaf 862) (.leaf 415))) (.node
  (.node (.leaf 364) (.leaf 91)) (.node (.leaf 412) (.leaf 557)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.leaf 127) (.leaf 248)) (.node (.leaf 613) (.leaf 397))) (.node
  (.node (.leaf 713) (.leaf 150)) (.node (.leaf 996) (.leaf 623)))) (.node (.node (.node (.leaf
  911) (.leaf 793)) (.node (.leaf 594) (.leaf 980))) (.node (.node (.leaf 493) (.leaf 560))
  (.node (.leaf 567) (.leaf 453))))) (.node (.node (.node (.node (.leaf 458) (.leaf 457)) (.node
  (.leaf 626) (.leaf 456))) (.node (.node (.leaf 399) (.leaf 625)) (.node (.leaf 982) (.leaf
  455)))) (.node (.node (.node (.leaf 249) (.leaf 398)) (.node (.leaf 151) (.leaf 624))) (.node
  (.node (.leaf 794) (.leaf 981)) (.node (.leaf 561) (.leaf 454)))))) (.node (.node (.node
  (.node (.node (.leaf 340) (.leaf 910)) (.node (.leaf 158) (.leaf 792))) (.node (.node (.leaf
  319) (.leaf 593)) (.node (.leaf 104) (.leaf 979)))) (.node (.node (.node (.leaf 381) (.leaf
  492)) (.node (.leaf 417) (.leaf 559))) (.node (.node (.leaf 483) (.leaf 566)) (.node (.leaf
  886) (.leaf 452))))) (.node (.node (.node (.node (.leaf 370) (.leaf 126)) (.node (.leaf 196)
  (.leaf 247))) (.node (.node (.leaf 634) (.leaf 612)) (.node (.leaf 962) (.leaf 396)))) (.node
  (.node (.node (.leaf 729) (.leaf 712)) (.node (.leaf 923) (.leaf 149))) (.node (.node (.leaf
  241) (.leaf 995)) (.node (.leaf 478) (.leaf 622))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 527) (.leaf 728)) (.node (.leaf 180) (.leaf 711))) (.node (.node (.leaf 167)
  (.leaf 922)) (.node (.leaf 661) (.leaf 148)))) (.node (.node (.node (.leaf 735) (.leaf 240))
  (.node (.leaf 841) (.leaf 994))) (.node (.node (.leaf 430) (.leaf 477)) (.node (.leaf 773)
  (.leaf 621))))) (.node (.node (.node (.node (.leaf 872) (.leaf 369)) (.node (.leaf 502) (.leaf
  125))) (.node (.node (.leaf 762) (.leaf 195)) (.node (.leaf 799) (.leaf 246)))) (.node (.node
  (.node (.leaf 675) (.leaf 633)) (.node (.leaf 56) (.leaf 611))) (.node (.node (.leaf 757)
  (.leaf 961)) (.node (.leaf 447) (.leaf 395)))))) (.node (.node (.node (.node (.node (.leaf
  519) (.leaf 380)) (.node (.leaf 295) (.leaf 491))) (.node (.node (.leaf 806) (.leaf 416))
  (.node (.leaf 92) (.leaf 558)))) (.node (.node (.node (.leaf 890) (.leaf 482)) (.node (.leaf
  571) (.leaf 565))) (.node (.node (.leaf 781) (.leaf 885)) (.node (.leaf 777) (.leaf 451)))))
  (.node (.node (.node (.node (.leaf 141) (.leaf 339)) (.node (.leaf 222) (.leaf 909))) (.node
  (.node (.leaf 62) (.leaf 157)) (.node (.leaf 934) (.leaf 791)))) (.node (.node (.node (.leaf
  234) (.leaf 318)) (.node (.leaf 641) (.leaf 592))) (.node (.node (.leaf 190) (.leaf 103))
  (.node (.leaf 881) (.leaf 978))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 575) (.leaf 645)) (.node (.leaf 845) (.leaf 60))) (.node (.node (.leaf 421) (.leaf
  927)) (.node (.leaf 598) (.leaf 155)))) (.node (.node (.node (.leaf 941) (.leaf 866)) (.node
  (.leaf 901) (.leaf 932))) (.node (.node (.leaf 19) (.leaf 553)) (.node (.leaf 218) (.leaf
  789))))) (.node (.node (.node (.node (.leaf 697) (.leaf 39)) (.node (.leaf 49) (.leaf 139)))
  (.node (.node (.leaf 1009) (.leaf 1016)) (.node (.leaf 406) (.leaf 337)))) (.node (.node
  (.node (.leaf 847) (.leaf 600)) (.node (.leaf 903) (.leaf 220))) (.node (.node (.leaf 51)
  (.leaf 408)) (.node (.leaf 905) (.leaf 907)))))) (.node (.node (.node (.node (.node (.leaf
  818) (.leaf 951)) (.node (.leaf 695) (.leaf 188))) (.node (.node (.leaf 387) (.leaf 896))
  (.node (.leaf 37) (.leaf 101)))) (.node (.node (.node (.leaf 689) (.leaf 267)) (.node (.leaf
  47) (.leaf 879))) (.node (.node (.leaf 348) (.leaf 87)) (.node (.leaf 137) (.leaf 976)))))
  (.node (.node (.node (.node (.leaf 829) (.leaf 744)) (.node (.leaf 1007) (.leaf 232))) (.node
  (.node (.leaf 311) (.leaf 203)) (.node (.leaf 1014) (.leaf 316)))) (.node (.node (.node (.leaf
  767) (.leaf 67)) (.node (.leaf 404) (.leaf 639))) (.node (.node (.leaf 606) (.leaf 360))
  (.node (.leaf 335) (.leaf 590))))))) (.node (.node (.node (.node (.node (.node (.leaf 967)
  (.leaf 987)) (.node (.leaf 939) (.leaf 804))) (.node (.node (.leaf 540) (.leaf 861)) (.node
  (.leaf 864) (.leaf 414)))) (.node (.node (.node (.leaf 206) (.leaf 363)) (.node (.leaf 899)
  (.leaf 90))) (.node (.node (.leaf 1019) (.leaf 411)) (.node (.leaf 930) (.leaf 556))))) (.node
  (.node (.node (.node (.leaf 682) (.leaf 653)) (.node (.leaf 17) (.leaf 517))) (.node (.node
  (.leaf 306) (.leaf 537)) (.node (.leaf 551) (.leaf 378)))) (.node (.node (.node (.leaf 510)
  (.leaf 354)) (.node (.leaf 216) (.leaf 293))) (.node (.node (.leaf 670) (.leaf 858)) (.node
  (.leaf 787) (.leaf 489)))))) (.node (.node (.node (.node (.node (.leaf 297) (.leaf 94)) (.node
  (.leaf 573) (.leaf 779))) (.node (.node (.leaf 224) (.leaf 936)) (.node (.leaf 643) (.leaf
  883)))) (.node (.node (.node (.leaf 182) (.leaf 663)) (.node (.leaf 843) (.leaf 775))) (.node
  (.node (.leaf 504) (.leaf 801)) (.node (.leaf 58) (.leaf 449))))) (.node (.node (.node (.node
  (.leaf 160) (.leaf 106)) (.node (.leaf 419) (.leaf 888))) (.node (.node (.leaf 198) (.leaf
  964)) (.node (.leaf 925) (.leaf 480)))) (.node (.node (.node (.leaf 615) (.leaf 998)) (.node
  (.leaf 596) (.leaf 569))) (.node (.node (.leaf 628) (.leaf 984)) (.node (.leaf 153) (.leaf
  563)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 170) (.leaf 433)) (.node
  (.leaf 765) (.leaf 760))) (.node (.node (.leaf 809) (.leaf 784)) (.node (.leaf 65) (.leaf
  193)))) (.node (.node (.node (.leaf 716) (.leaf 496)) (.node (.leaf 402) (.leaf 797))) (.node
  (.node (.leaf 322) (.leaf 486)) (.node (.leaf 637) (.leaf 244))))) (.node (.node (.node (.node
  (.leaf 71) (.leaf 271)) (.node (.leaf 604) (.leaf 870))) (.node (.node (.leaf 1002) (.leaf
  667)) (.node (.leaf 358) (.leaf 367)))) (.node (.node (.node (.leaf 26) (.leaf 329)) (.node
  (.leaf 333) (.leaf 500))) (.node (.node (.leaf 442) (.leaf 855)) (.node (.leaf 588) (.leaf
  123)))))) (.node (.node (.node (.node (.node (.leaf 79) (.leaf 466)) (.node (.leaf 827) (.leaf
  755))) (.node (.node (.leaf 284) (.leaf 213)) (.node (.leaf 742) (.leaf 959)))) (.node (.node
  (.node (.leaf 812) (.leaf 325)) (.node (.leaf 1005) (.leaf 445))) (.node (.node (.leaf 287)
  (.leaf 290)) (.node (.leaf 230) (.leaf 393))))) (.node (.node (.node (.node (.leaf 543) (.leaf
  1022)) (.node (.leaf 309) (.leaf 673))) (.node (.node (.leaf 227) (.leaf 507)) (.node (.leaf
  201) (.leaf 631)))) (.node (.node (.node (.leaf 424) (.leaf 22)) (.node (.leaf 1012) (.leaf
  54))) (.node (.node (.leaf 390) (.leaf 351)) (.node (.leaf 314) (.leaf 609))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 702) (.leaf 834)) (.node (.leaf 687) (.leaf 165)))
  (.node (.node (.leaf 76) (.leaf 548)) (.node (.leaf 265) (.leaf 920)))) (.node (.node (.node
  (.leaf 277) (.leaf 119)) (.node (.leaf 45) (.leaf 659))) (.node (.node (.leaf 463) (.leaf
  375)) (.node (.leaf 877) (.leaf 146))))) (.node (.node (.node (.node (.leaf 260) (.leaf 113))
  (.node (.leaf 346) (.leaf 525))) (.node (.node (.leaf 824) (.leaf 303)) (.node (.leaf 85)
  (.leaf 726)))) (.node (.node (.node (.leaf 10) (.leaf 584)) (.node (.leaf 135) (.leaf 178)))
  (.node (.node (.leaf 752) (.leaf 534)) (.node (.leaf 974) (.leaf 709)))))) (.node (.node
  (.node (.node (.node (.leaf 720) (.leaf 30)) (.node (.leaf 816) (.leaf 428))) (.node (.node
  (.leaf 281) (.leaf 14)) (.node (.leaf 949) (.leaf 475)))) (.node (.node (.node (.leaf 945)
  (.leaf 851)) (.node (.leaf 693) (.leaf 771))) (.node (.node (.leaf 210) (.leaf 514)) (.node
  (.leaf 186) (.leaf 619))))) (.node (.node (.node (.node (.leaf 915) (.leaf 253)) (.node (.leaf
  385) (.leaf 733))) (.node (.node (.leaf 739) (.leaf 679)) (.node (.leaf 894) (.leaf 238))))
  (.node (.node (.node (.leaf 471) (.leaf 438)) (.node (.leaf 35) (.leaf 839))) (.node (.node
  (.leaf 956) (.leaf 650)) (.node (.leaf 99) (.leaf 992))))))))))

private def ex1CheckR (kx4Mask kx128Mask b1 b2 r : ℕ) : Bool :=
  let m1 := if kx4Mask == 0 then 0 else p10PowTree.get ((2 * r + b1) % 1023)
  let m2 := if kx128Mask == 0 then 0 else p10PowTree.get ((126 * r + b2) % 1023)
  let sMask := m1 ^^^ m2
  sMask != 0 && p10LogTree.get sMask % 33 != 0

private def ex1CheckExp (kx : ℕ) : Bool :=
  if kx == 0 then true
  else
    let c0Mask := p10PowTree.get kx ^^^ p10PowTree.get ((2 * kx) % 1023)
    let kc0 := p10LogTree.get c0Mask
    if kc0 % 3 != 0 then true
    else
      let kc0Inv := (1023 - kc0) % 1023
      let kx4Mask := p10PowTree.get kx ^^^ p10PowTree.get ((4 * kx) % 1023)
      let kx128Mask := p10PowTree.get kx ^^^ p10PowTree.get ((128 * kx) % 1023)
      let b1 := (1 + p10LogTree.get kx4Mask + kc0Inv) % 1023
      let b2 := (369 + p10LogTree.get kx128Mask + kc0Inv) % 1023
      let r0 := (11 - (kc0 / 3) % 11) % 11
      ex1CheckR kx4Mask kx128Mask b1 b2 r0 &&
      ex1CheckR kx4Mask kx128Mask b1 b2 (r0 + 11) &&
      ex1CheckR kx4Mask kx128Mask b1 b2 (r0 + 22)

private def propPCheckExp (kx : ℕ) : Bool :=
  if kx == 0 then true
  else
    let c0Mask := p10PowTree.get kx ^^^ p10PowTree.get ((2 * kx) % 1023)
    let kc0 := p10LogTree.get c0Mask
    let numMask :=
      p10PowTree.get ((32 * kx) % 1023) ^^^ p10PowTree.get ((4 * kx) % 1023)
    if numMask == 0 then true
    else
      let kRatio := (44 + p10LogTree.get numMask + (1023 - kc0)) % 1023
      if kRatio % 33 != 0 then true
      else kc0 % 3 != 0

private lemma p10_fermat : gfPow p10 10 2 1024 = 2 :=
  gfPow_of_checkPowTrace [(1, 2), (2, 4), (4, 16), (8, 256), (16, 674), (32, 162),
    (64, 756), (128, 10), (256, 68), (512, 428), (1024, 2)] (by decide) rfl (by decide)

private lemma p10_ord_top : gfPow p10 10 2 1023 = 1 :=
  gfPow_of_checkPowTrace [(1, 2), (3, 8), (7, 128), (15, 337), (31, 81), (63, 378),
    (127, 5), (255, 34), (511, 214), (1023, 1)] (by decide) rfl (by decide)

private lemma p10_bezout1 :
    polyMulNat 1 p10 ^^^ polyMulNat 42 (gfPow p10 10 2 341 ^^^ 1) = 1 := by
  have h : gfPow p10 10 2 341 = 42 :=
    gfPow_of_checkPowTrace [(1, 2), (2, 4), (5, 32), (10, 111), (21, 780), (42, 164),
      (85, 431), (170, 7), (341, 42)] (by decide) rfl (by decide)
  rw [h]; decide

private lemma p10_bezout2 :
    polyMulNat 232 p10 ^^^ polyMulNat 367 (gfPow p10 10 2 93 ^^^ 1) = 1 := by
  have h : gfPow p10 10 2 93 = 826 :=
    gfPow_of_checkPowTrace [(1, 2), (2, 4), (5, 32), (11, 222), (23, 129), (46, 670),
      (93, 826)] (by decide) rfl (by decide)
  rw [h]; decide

private lemma p10_bezout3 :
    polyMulNat 188 p10 ^^^ polyMulNat 593 (gfPow p10 10 2 33 ^^^ 1) = 1 := by
  have h : gfPow p10 10 2 33 = 324 :=
    gfPow_of_checkPowTrace [(1, 2), (2, 4), (4, 16), (8, 256), (16, 674), (33, 324)]
      (by decide) rfl (by decide)
  rw [h]; decide

private lemma p10_tables_ok :
    (p10PowTree.get 0 == 1 &&
     allBelow (fun k ↦ p10PowTree.get (k + 1) == gfMulStep p10 10 (p10PowTree.get k)) 1022 &&
     allBelow (fun m ↦ m == 0 ||
       (p10LogTree.get m < 1023 && p10PowTree.get (p10LogTree.get m) == m)) 1024) = true := by
  decide

private lemma ex1Check_o0 :
    allRangePow2 (fun i ↦ if i < 1023 then ex1CheckExp i else true) 7 0 = true := by decide
private lemma ex1Check_o1 :
    allRangePow2 (fun i ↦ if i < 1023 then ex1CheckExp i else true) 7 128 = true := by decide
private lemma ex1Check_o2 :
    allRangePow2 (fun i ↦ if i < 1023 then ex1CheckExp i else true) 7 256 = true := by decide
private lemma ex1Check_o3 :
    allRangePow2 (fun i ↦ if i < 1023 then ex1CheckExp i else true) 7 384 = true := by decide
private lemma ex1Check_o4 :
    allRangePow2 (fun i ↦ if i < 1023 then ex1CheckExp i else true) 7 512 = true := by decide
private lemma ex1Check_o5 :
    allRangePow2 (fun i ↦ if i < 1023 then ex1CheckExp i else true) 7 640 = true := by decide
private lemma ex1Check_o6 :
    allRangePow2 (fun i ↦ if i < 1023 then ex1CheckExp i else true) 7 768 = true := by decide
private lemma ex1Check_o7 :
    allRangePow2 (fun i ↦ if i < 1023 then ex1CheckExp i else true) 7 896 = true := by decide

private lemma ex1Check_all_exp :
    allBelow (fun kx ↦ ex1CheckExp kx) 1023 = true :=
  allBelow_of_octiles ex1Check_o0 ex1Check_o1 ex1Check_o2 ex1Check_o3
    ex1Check_o4 ex1Check_o5 ex1Check_o6 ex1Check_o7

private lemma propPCheck_o0 :
    allRangePow2 (fun i ↦ if i < 1023 then propPCheckExp i else true) 7 0 = true := by decide
private lemma propPCheck_o1 :
    allRangePow2 (fun i ↦ if i < 1023 then propPCheckExp i else true) 7 128 = true := by decide
private lemma propPCheck_o2 :
    allRangePow2 (fun i ↦ if i < 1023 then propPCheckExp i else true) 7 256 = true := by decide
private lemma propPCheck_o3 :
    allRangePow2 (fun i ↦ if i < 1023 then propPCheckExp i else true) 7 384 = true := by decide
private lemma propPCheck_o4 :
    allRangePow2 (fun i ↦ if i < 1023 then propPCheckExp i else true) 7 512 = true := by decide
private lemma propPCheck_o5 :
    allRangePow2 (fun i ↦ if i < 1023 then propPCheckExp i else true) 7 640 = true := by decide
private lemma propPCheck_o6 :
    allRangePow2 (fun i ↦ if i < 1023 then propPCheckExp i else true) 7 768 = true := by decide
private lemma propPCheck_o7 :
    allRangePow2 (fun i ↦ if i < 1023 then propPCheckExp i else true) 7 896 = true := by decide

private lemma propPCheck_all_exp :
    allBelow (fun kx ↦ propPCheckExp kx) 1023 = true :=
  allBelow_of_octiles propPCheck_o0 propPCheck_o1 propPCheck_o2 propPCheck_o3
    propPCheck_o4 propPCheck_o5 propPCheck_o6 propPCheck_o7

private lemma exists_p10_root :
    ∃ z : GaloisField 2 10,
      Polynomial.aeval z (polyOfMask p10) = 0 ∧
      IsPrimitiveRoot z 1023 ∧
      Function.Bijective (fun m : Fin 1024 ↦ evalMask z m.val) ∧
      (∀ m : Fin 1024, m.val ≠ 0 → ∃ k : Fin 1023, gfPow p10 10 2 k.val = m.val) ∧
      (∀ k < 1023, evalMask z (p10PowTree.get k) = z ^ k) ∧
      (∀ k < 1023, p10PowTree.get k < 1024) ∧
      (∀ m < 1024, m ≠ 0 → p10LogTree.get m < 1023 ∧ z ^ p10LogTree.get m = evalMask z m) := by
  have hd10 : (10 : ℕ) ≤ 14 := by omega
  have hp10_lt : p10 < 2 ^ (10 + 1) := by decide
  have hp10_bit : p10.testBit 10 = true := by decide
  obtain ⟨z, hz⟩ := exists_root_polyOfMask (p := p10) (d := 10) hd10 (by omega)
    hp10_lt hp10_bit p10_fermat
  obtain ⟨hprim, hbij, hsurj⟩ := prim_and_bijective_ten hp10_lt hp10_bit p10_ord_top
    (by omega) (by omega) p10_bezout1
    (by omega) (by omega) p10_bezout2
    (by omega) (by omega) p10_bezout3 hz
  have htab1 := Bool.and_eq_true_iff.mp p10_tables_ok
  have htab0 := Bool.and_eq_true_iff.mp htab1.1
  have hpow0 : p10PowTree.get 0 = 1 := beq_iff_eq.mp htab0.1
  have hpow_step : ∀ k < 1022, p10PowTree.get (k + 1) = gfMulStep p10 10 (p10PowTree.get k) :=
    fun k hk ↦ beq_iff_eq.mp (allBelow_spec htab0.2 k hk)
  have hpow_both : ∀ k < 1023, evalMask z (p10PowTree.get k) = z ^ k ∧ p10PowTree.get k < 1024 := by
    intro k
    induction k with
    | zero =>
      intro _; rw [hpow0, evalMask_one, pow_zero]; exact ⟨rfl, by omega⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨hev_k, hlt_k⟩
      rw [hpow_step k (by omega)]
      refine ⟨?_, gfMulStep_lt hp10_lt hp10_bit hlt_k⟩
      rw [evalMask_gfMulStep hd10 hlt_k hz, hev_k, pow_succ]
  have hpow_ok : ∀ k < 1023, evalMask z (p10PowTree.get k) = z ^ k := fun k hk ↦ (hpow_both k hk).1
  have hpow_lt : ∀ k < 1023, p10PowTree.get k < 1024 := fun k hk ↦ (hpow_both k hk).2
  have hlog_ok : ∀ m < 1024, m ≠ 0 →
      p10LogTree.get m < 1023 ∧ z ^ p10LogTree.get m = evalMask z m := by
    intro m hm hm0
    have h1 := allBelow_spec htab1.2 m hm
    have hm_false : (m == 0) = false := beq_eq_false_iff_ne.mpr hm0
    rw [hm_false, Bool.false_or, Bool.and_eq_true] at h1
    refine ⟨decide_eq_true_eq.mp h1.1, ?_⟩
    have heq : p10PowTree.get (p10LogTree.get m) = m := beq_iff_eq.mp h1.2
    rw [← hpow_ok _ (decide_eq_true_eq.mp h1.1), heq]
  exact ⟨z, hz, hprim, hbij, hsurj, hpow_ok, hpow_lt, hlog_ok⟩

private lemma pow_eq_pow_mod_1023 {z : GaloisField 2 10} (hprim : IsPrimitiveRoot z 1023)
    (e : ℕ) : z ^ e = z ^ (e % 1023) := by
  have hdiv := Nat.div_add_mod e 1023
  conv_lhs => rw [← hdiv, pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]

private lemma mem_subFieldHalf_ten_iff_dvd {z : GaloisField 2 10} (hprim : IsPrimitiveRoot z 1023)
    (e : ℕ) : z ^ e ∈ subFieldHalf (GaloisField 2 10) 5 ↔ 33 ∣ e := by
  rw [mem_subFieldHalf, show (2 ^ 5 : ℕ) = 32 by rfl]
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have hp := hprim.pow_eq_one; rw [h0, zero_pow (by omega)] at hp; exact zero_ne_one hp
  constructor
  · intro h32
    have h31 : (z ^ e) ^ 31 = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero e hz0)
      rw [← pow_succ, h32, one_mul]
    rw [← pow_mul] at h31
    have hdvd := hprim.dvd_of_pow_eq_one (e * 31) h31
    rw [show 1023 = 33 * 31 by rfl] at hdvd
    exact (Nat.mul_dvd_mul_iff_right (by omega)).mp hdvd
  · rintro ⟨q, rfl⟩
    rw [← pow_mul, show 33 * q * 32 = 1023 * q + 33 * q by ring, pow_add, pow_mul,
      hprim.pow_eq_one, one_pow, one_mul]

private lemma polyOfMask_p10 :
    polyOfMask p10 = X ^ 10 + X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 + X + 1 := by
  have hflt : (Finset.range 32).filter (fun i ↦ p10.testBit i) = {0, 1, 2, 3, 5, 6, 10} := by
    decide
  rw [polyOfMask_def, ← Finset.sum_filter, hflt]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

private lemma polyOfMask_q10 :
    polyOfMask q10 = X ^ 10 + X ^ 3 + 1 := by
  have hflt : (Finset.range 32).filter (fun i ↦ q10.testBit i) = {0, 3, 10} := by decide
  rw [polyOfMask_def, ← Finset.sum_filter, hflt]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma aeval_p10_iff {E : Type*} [CommRing E] [Algebra (ZMod 2) E] (z : E) :
    Polynomial.aeval z (polyOfMask p10) = 0 ↔
      z ^ 10 + z ^ 6 + z ^ 5 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
  rw [polyOfMask_p10]; simp [add_assoc]

private lemma aeval_q10_iff {E : Type*} [CommRing E] [Algebra (ZMod 2) E] (z : E) :
    Polynomial.aeval z (polyOfMask q10) = 0 ↔ z ^ 10 + z ^ 3 + 1 = 0 := by
  rw [polyOfMask_q10]; simp [add_assoc]

private lemma isAPN_conj_algEquiv {F E : Type*} [Field F] [Field E] [Finite F] [Finite E]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) E] (e : F ≃ₐ[ZMod 2] E) (f : F → F) {g : E → E}
    (hfg : ∀ x : F, g (e x) = e (f x)) :
    Function.IsAPN g ↔ Function.IsAPN f := by
  have heq : Function.IsEAEquiv g f := by
    refine ⟨e.symm.toLinearEquiv.toAffineEquiv, e.toLinearEquiv.toAffineEquiv, 0, fun x ↦ ?_⟩
    have hx := hfg (e.symm x)
    rw [e.apply_symm_apply] at hx
    simpa using hx
  exact heq.isAPN_iff

private lemma cubicBinomialPairFn_algEquiv {F E : Type*} [Field F] [Field E]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) E] (e : F ≃ₐ[ZMod 2] E)
    (m : ℕ) (a b g k : F) (s : ℕ) (x : F) :
    cubicBinomialPairFn m (e a) (e b) (e g) (e k) s (e x) =
      e (cubicBinomialPairFn m a b g k s x) := by
  simp [cubicBinomialPairFn_apply, relativeTracePairFn_apply, relTraceHalf_apply]

/-- There exists a primitive element `z : GaloisField 2 10` that is a root of
`X^10 + X^6 + X^5 + X^3 + X^2 + X + 1` such that for every
`a ∉ subFieldHalf (GaloisField 2 10) 5`, the hexanomial `cubicBinomialPairFn 5 a 1 z (z ^ 369) 2`
is APN over `GaloisField 2 10`. -/
theorem exists_example1_isAPN_galoisField_two_ten :
    ∃ z : GaloisField 2 10,
      z ^ 10 + z ^ 6 + z ^ 5 + z ^ 3 + z ^ 2 + z + 1 = 0 ∧
      IsPrimitiveRoot z 1023 ∧
      ∀ a ∉ subFieldHalf (GaloisField 2 10) 5,
        Function.IsAPN (cubicBinomialPairFn 5 a 1 z (z ^ 369) 2) := by
  obtain ⟨z, hz, hprim, hbij, hsurj, hpow_ok, hpow_lt, hlog_ok⟩ := exists_p10_root
  refine ⟨z, (aeval_p10_iff z).mp hz, hprim, fun a ha ↦ ?_⟩
  have hE : Nat.card (GaloisField 2 10) = 2 ^ (2 * 5) := GaloisField.card 2 10 (by omega)
  rw [isAPN_cubicBinomialPairFn_iff hE ha 1 z (z ^ 369) 2]
  intro d hd0 x hF hG
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hx0, hx1⟩
  obtain ⟨md, hmd⟩ := hbij.2 d
  obtain ⟨mx, hmx⟩ := hbij.2 x
  have hmd_ev : evalMask z md.val = d := hmd
  have hmx_ev : evalMask z mx.val = x := hmx
  have hmd0 : md.val ≠ 0 := fun h0 ↦ hd0 (by rw [← hmd_ev, h0, evalMask_zero])
  have hmx0 : mx.val ≠ 0 := fun h0 ↦ hx0 (by rw [← hmx_ev, h0, evalMask_zero])
  have hmx1 : mx.val ≠ 1 := fun h1 ↦ hx1 (by rw [← hmx_ev, h1, evalMask_one])
  obtain ⟨n, hn⟩ := hsurj md hmd0
  have hd_pow : d = z ^ n.val := by
    have hd10 : (10 : ℕ) ≤ 14 := by omega
    have hp10_lt : p10 < 2 ^ (10 + 1) := by decide
    have hp10_bit : p10.testBit 10 = true := by decide
    have h2_10 : (2 : ℕ) < 2 ^ 10 := by omega
    have h1 := evalMask_gfPow (by omega) hd10 hp10_lt hp10_bit h2_10 hz
      (n := n.val) (by omega)
    rw [evalMask_two, hn, hmd_ev] at h1; exact h1
  obtain ⟨hkx_lt, hkx_pow⟩ := hlog_ok mx.val mx.isLt hmx0
  rw [hmx_ev] at hkx_pow
  let kx : ℕ := p10LogTree.get mx.val
  have hkx_ne0 : kx ≠ 0 := fun h0 ↦ hx1 (by rw [← hkx_pow]; change z ^ kx = 1; rw [h0, pow_zero])
  let r : Fin 33 := ⟨n.val % 33, Nat.mod_lt n.val (by omega)⟩
  let q' : ℕ := n.val / 33
  let k : GaloisField 2 10 := (z ^ 33) ^ q'
  let v : GaloisField 2 10 := z ^ r.val
  have hdv : d = k * v := by
    dsimp only [k, v, r, q']
    rw [hd_pow, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have hk_mem : k ∈ subFieldHalf (GaloisField 2 10) 5 := by
    dsimp only [k]; rw [← pow_mul, mem_subFieldHalf_ten_iff_dvd hprim]
    exact dvd_mul_right 33 q'
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have hp := hprim.pow_eq_one; rw [h0, zero_pow (by omega)] at hp; exact zero_ne_one hp
  have hk0 : k ≠ 0 := pow_ne_zero q' (pow_ne_zero 33 hz0)
  have hc0_ne : x + x ^ 2 ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp (by linear_combination h0 : x * (x + 1) = 0) with rfl | h1
    · exact hx0 rfl
    · exact hx1 (CharTwo.add_eq_zero.mp h1)
  have hv3_mem : v ^ 3 * (x + x ^ 2) ∈ subFieldHalf (GaloisField 2 10) 5 := by
    rw [one_mul, hdv] at hF
    have heq : v ^ 3 * (x + x ^ 2) = (k * v) ^ 3 * (x + x ^ 2) / k ^ 3 := by
      field_simp [hk0]
    rw [heq]; exact div_mem hF (pow_mem hk_mem 3)
  have hG_div : z * v ^ 2 * ((x + x ^ 4) / (x + x ^ 2)) +
      z ^ 369 * v ^ 126 * ((x + x ^ 128) / (x + x ^ 2)) ∈ subFieldHalf (GaloisField 2 10) 5 := by
    rw [hdv, show 2 ^ 2 + 1 = 5 by rfl, show 2 ^ (2 + 5) + 1 = 129 by rfl,
      show 2 ^ 2 = 4 by rfl, show 2 ^ (2 + 5) = 128 by rfl] at hG
    have heq : z * v ^ 2 * ((x + x ^ 4) / (x + x ^ 2)) +
        z ^ 369 * v ^ 126 * ((x + x ^ 128) / (x + x ^ 2)) =
        (z * (k * v) ^ 5 * (x + x ^ 4) + z ^ 369 * (k * v) ^ 129 * (x + x ^ 128)) /
          (k ^ 2 * (k ^ 3 * (v ^ 3 * (x + x ^ 2)))) := by
      have hk129 : k ^ 129 = k ^ 5 := by
        have hk32 : k ^ 32 = k := by
          have := mem_subFieldHalf.mp hk_mem; rwa [show (2 ^ 5 : ℕ) = 32 by rfl] at this
        calc k ^ 129 = (k ^ 32) ^ 4 * k := by ring
          _ = k ^ 4 * k := by rw [hk32]
          _ = k ^ 5 := by ring
      have hv129 : v ^ 129 = v ^ 3 * v ^ 126 := by rw [← pow_add]
      rw [mul_pow k v 5, mul_pow k v 129, hk129, hv129]
      field_simp [hk0, pow_ne_zero 3 hz0, hc0_ne]
    rw [heq]
    exact div_mem hG (mul_mem (pow_mem hk_mem 2) (mul_mem (pow_mem hk_mem 3) hv3_mem))
  have hchk0 := allBelow_spec ex1Check_all_exp kx hkx_lt
  dsimp only [ex1CheckExp] at hchk0
  rw [ite_eq_right (by simp [hkx_ne0])] at hchk0
  let c0Mask := p10PowTree.get kx ^^^ p10PowTree.get ((2 * kx) % 1023)
  have hc0_ev : evalMask z c0Mask = x + x ^ 2 := by
    dsimp only [c0Mask]
    rw [evalMask_xor, hpow_ok kx hkx_lt, hpow_ok _ (Nat.mod_lt _ (by omega)),
      ← pow_eq_pow_mod_1023 hprim, show x = z ^ kx from hkx_pow.symm, ← pow_mul, mul_comm kx 2]
  have hc0Mask_lt : c0Mask < 1024 := show c0Mask < 2 ^ 10 from
    Nat.xor_lt_two_pow (hpow_lt kx hkx_lt) (hpow_lt _ (Nat.mod_lt _ (by omega)))
  have hc0Mask_ne0 : c0Mask ≠ 0 := fun h0 ↦ hc0_ne (by rw [← hc0_ev, h0, evalMask_zero])
  obtain ⟨hkc0_lt, hkc0_pow⟩ := hlog_ok c0Mask hc0Mask_lt hc0Mask_ne0
  rw [hc0_ev] at hkc0_pow
  let kc0 : ℕ := p10LogTree.get c0Mask
  have hdvd33 : 33 ∣ (3 * r.val + kc0) := by
    have hv3_eq : v ^ 3 * (x + x ^ 2) = z ^ (3 * r.val + kc0) := by
      dsimp only [v]
      rw [← pow_mul, mul_comm r.val 3, show x + x ^ 2 = z ^ kc0 from hkc0_pow.symm, ← pow_add]
    rw [hv3_eq, mem_subFieldHalf_ten_iff_dvd hprim] at hv3_mem
    exact hv3_mem
  obtain ⟨q33, hq33⟩ := hdvd33
  have hkc0_mod3 : (kc0 % 3 != 0) = false := by
    have h0 : kc0 % 3 = 0 := by omega
    simp [kc0, c0Mask, h0]
  rw [ite_eq_right (by exact fun h ↦ Bool.false_ne_true (hkc0_mod3.symm.trans h))] at hchk0
  let kx4Mask := p10PowTree.get kx ^^^ p10PowTree.get ((4 * kx) % 1023)
  let kx128Mask := p10PowTree.get kx ^^^ p10PowTree.get ((128 * kx) % 1023)
  let b1 := (1 + p10LogTree.get kx4Mask + (1023 - kc0) % 1023) % 1023
  let b2 := (369 + p10LogTree.get kx128Mask + (1023 - kc0) % 1023) % 1023
  let r0 := (11 - (kc0 / 3) % 11) % 11
  have hr_cases : r.val = r0 ∨ r.val = r0 + 11 ∨ r.val = r0 + 22 := by
    dsimp only [r0]; have := r.isLt; omega
  have hchk0' :
      (ex1CheckR kx4Mask kx128Mask b1 b2 r0 &&
       ex1CheckR kx4Mask kx128Mask b1 b2 (r0 + 11) &&
       ex1CheckR kx4Mask kx128Mask b1 b2 (r0 + 22)) = true := hchk0
  simp only [Bool.and_eq_true] at hchk0'
  have hchk : ex1CheckR kx4Mask kx128Mask b1 b2 r.val = true := by
    rcases hr_cases with hr | hr | hr <;> rw [hr]
    · exact hchk0'.1.1
    · exact hchk0'.1.2
    · exact hchk0'.2
  dsimp only [ex1CheckR, b1, b2] at hchk
  have h_inv_pow : (x + x ^ 2)⁻¹ = z ^ ((1023 - kc0) % 1023) := by
    apply mul_right_cancel₀ hc0_ne
    rw [inv_mul_cancel₀ hc0_ne, show x + x ^ 2 = z ^ kc0 from hkc0_pow.symm, ← pow_add]
    have hkc0_lt' : kc0 < 1023 := hkc0_lt
    by_cases hkc0_0 : kc0 = 0
    · simp [hkc0_0]
    · have hsum : (1023 - kc0) % 1023 + kc0 = 1023 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hsum, hprim.pow_eq_one]
  have hkx4_lt : kx4Mask < 1024 := show kx4Mask < 2 ^ 10 from
    Nat.xor_lt_two_pow (hpow_lt kx hkx_lt) (hpow_lt _ (Nat.mod_lt _ (by omega)))
  have hkx128_lt : kx128Mask < 1024 := show kx128Mask < 2 ^ 10 from
    Nat.xor_lt_two_pow (hpow_lt kx hkx_lt) (hpow_lt _ (Nat.mod_lt _ (by omega)))
  have hkx4_ev : evalMask z kx4Mask = x + x ^ 4 := by
    dsimp only [kx4Mask]
    rw [evalMask_xor, hpow_ok kx hkx_lt, hpow_ok _ (Nat.mod_lt _ (by omega)),
      ← pow_eq_pow_mod_1023 hprim, show x = z ^ kx from hkx_pow.symm, ← pow_mul, mul_comm kx 4]
  have hkx128_ev : evalMask z kx128Mask = x + x ^ 128 := by
    dsimp only [kx128Mask]
    rw [evalMask_xor, hpow_ok kx hkx_lt, hpow_ok _ (Nat.mod_lt _ (by omega)),
      ← pow_eq_pow_mod_1023 hprim, show x = z ^ kx from hkx_pow.symm, ← pow_mul, mul_comm kx 128]
  let m1 : ℕ :=
    if kx4Mask == 0 then 0
    else p10PowTree.get
      ((2 * r.val + (1 + p10LogTree.get kx4Mask + (1023 - kc0) % 1023) % 1023) % 1023)
  let m2 : ℕ :=
    if kx128Mask == 0 then 0
    else p10PowTree.get
      ((126 * r.val + (369 + p10LogTree.get kx128Mask + (1023 - kc0) % 1023) % 1023) % 1023)
  have hm1_ev : evalMask z m1 = z * v ^ 2 * ((x + x ^ 4) / (x + x ^ 2)) := by
    dsimp only [m1]
    split_ifs with h0
    · have h0' : kx4Mask = 0 := beq_iff_eq.mp h0
      rw [h0', evalMask_zero] at hkx4_ev
      rw [evalMask_zero, ← hkx4_ev, zero_div, mul_zero]
    · have hne : kx4Mask ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h0)
      obtain ⟨_, hlog4⟩ := hlog_ok kx4Mask hkx4_lt hne
      rw [hkx4_ev] at hlog4
      rw [hpow_ok _ (Nat.mod_lt _ (by omega)), ← pow_eq_pow_mod_1023 hprim, pow_add,
        ← pow_eq_pow_mod_1023 hprim, pow_add, pow_add, pow_one, hlog4, ← h_inv_pow]
      dsimp only [v]
      rw [← pow_mul, mul_comm r.val 2, div_eq_mul_inv]
      ring
  have hm2_ev : evalMask z m2 = z ^ 369 * v ^ 126 * ((x + x ^ 128) / (x + x ^ 2)) := by
    dsimp only [m2]
    split_ifs with h0
    · have h0' : kx128Mask = 0 := beq_iff_eq.mp h0
      rw [h0', evalMask_zero] at hkx128_ev
      rw [evalMask_zero, ← hkx128_ev, zero_div, mul_zero]
    · have hne : kx128Mask ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h0)
      obtain ⟨_, hlog128⟩ := hlog_ok kx128Mask hkx128_lt hne
      rw [hkx128_ev] at hlog128
      rw [hpow_ok _ (Nat.mod_lt _ (by omega)), ← pow_eq_pow_mod_1023 hprim, pow_add,
        ← pow_eq_pow_mod_1023 hprim, pow_add, pow_add, hlog128, ← h_inv_pow]
      dsimp only [v]
      rw [← pow_mul, mul_comm r.val 126, div_eq_mul_inv]
      ring
  have hs_ev : evalMask z (m1 ^^^ m2) =
      z * v ^ 2 * ((x + x ^ 4) / (x + x ^ 2)) +
      z ^ 369 * v ^ 126 * ((x + x ^ 128) / (x + x ^ 2)) := by
    rw [evalMask_xor, hm1_ev, hm2_ev]
  have hm1_lt : m1 < 1024 := by
    dsimp only [m1]; split_ifs
    · omega
    · exact hpow_lt _ (Nat.mod_lt _ (by omega))
  have hm2_lt : m2 < 1024 := by
    dsimp only [m2]; split_ifs
    · omega
    · exact hpow_lt _ (Nat.mod_lt _ (by omega))
  have hsMask_lt : (m1 ^^^ m2) < 1024 := show (m1 ^^^ m2) < 2 ^ 10 from
    Nat.xor_lt_two_pow hm1_lt hm2_lt
  rw [Bool.and_eq_true] at hchk
  have hs_ne0 : (m1 ^^^ m2) ≠ 0 := bne_iff_ne.mp hchk.1
  obtain ⟨_, hlog_s⟩ := hlog_ok (m1 ^^^ m2) hsMask_lt hs_ne0
  rw [hs_ev] at hlog_s
  have hdvd_s : 33 ∣ p10LogTree.get (m1 ^^^ m2) := by
    rw [← mem_subFieldHalf_ten_iff_dvd hprim, hlog_s]
    exact hG_div
  have hmod_s : (p10LogTree.get (m1 ^^^ m2) % 33 != 0) = false := by
    simp [Nat.mod_eq_zero_of_dvd hdvd_s]
  rw [hmod_s] at hchk
  exact Bool.false_ne_true hchk.2

/-- Over any finite field `E` of order `2 ^ (2 * 5) = 1024`, every root `z : E` of the Conway
polynomial `X^10 + X^6 + X^5 + X^3 + X^2 + X + 1` is a primitive `1023`-rd root of unity and
yields an APN hexanomial `cubicBinomialPairFn 5 a 1 z (z ^ 369) 2` for every
`a ∉ subFieldHalf E 5` (Section 3.2, Example 1, lines 734–738). -/
theorem example1_isAPN_of_root {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (hE : Nat.card E = 2 ^ (2 * 5)) {z : E}
    (hz : z ^ 10 + z ^ 6 + z ^ 5 + z ^ 3 + z ^ 2 + z + 1 = 0) :
    IsPrimitiveRoot z 1023 ∧
      ∀ a ∉ subFieldHalf E 5,
        Function.IsAPN (cubicBinomialPairFn 5 a 1 z (z ^ 369) 2) := by
  obtain ⟨z₀, hz₀_poly, hprim₀, hAPN₀⟩ := exists_example1_isAPN_galoisField_two_ten
  have hdeg : (polyOfMask p10).natDegree = 10 :=
    polyOfMask_natDegree (by decide) (by decide) (by decide)
  obtain ⟨e, he⟩ := algEquiv_of_primitive_root_ten hE hdeg
    ((aeval_p10_iff z₀).mpr hz₀_poly) hprim₀ ((aeval_p10_iff z).mpr hz)
  refine ⟨he ▸ hprim₀.map_of_injective e.injective, fun a ha ↦ ?_⟩
  have ha₀ : e.symm a ∉ subFieldHalf (GaloisField 2 10) 5 := fun hm ↦ ha <| by
    rw [mem_subFieldHalf] at hm ⊢
    simpa [map_pow] using congrArg e hm
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  rw [isAPN_conj_algEquiv e (cubicBinomialPairFn 5 (e.symm a) 1 z₀ (z₀ ^ 369) 2) (fun x ↦ by
    have hc := cubicBinomialPairFn_algEquiv e 5 (e.symm a) 1 z₀ (z₀ ^ 369) 2 x
    rwa [e.apply_symm_apply, map_one, map_pow, he] at hc)]
  exact hAPN₀ (e.symm a) ha₀

private lemma q10_fermat : gfPow q10 10 2 1024 = 2 :=
  gfPow_of_checkPowTrace [(1, 2), (2, 4), (4, 16), (8, 256), (16, 576), (32, 310),
    (64, 861), (128, 551), (256, 270), (512, 532), (1024, 2)] (by decide) rfl (by decide)

private lemma q10_ord_top : gfPow q10 10 2 1023 = 1 :=
  gfPow_of_checkPowTrace [(1, 2), (3, 8), (7, 128), (15, 288), (31, 155), (63, 938),
    (127, 791), (255, 135), (511, 266), (1023, 1)] (by decide) rfl (by decide)

private lemma q10_bezout1 :
    polyMulNat 21 q10 ^^^ polyMulNat 237 (gfPow q10 10 2 341 ^^^ 1) = 1 := by
  have h : gfPow q10 10 2 341 = 237 :=
    gfPow_of_checkPowTrace [(1, 2), (2, 4), (5, 32), (10, 9), (21, 130), (42, 148),
      (85, 768), (170, 850), (341, 237)] (by decide) rfl (by decide)
  rw [h]; decide

private lemma q10_bezout2 :
    polyMulNat 313 q10 ^^^ polyMulNat 654 (gfPow q10 10 2 93 ^^^ 1) = 1 := by
  have h : gfPow q10 10 2 93 = 713 :=
    gfPow_of_checkPowTrace [(1, 2), (2, 4), (5, 32), (11, 18), (23, 520), (46, 338),
      (93, 713)] (by decide) rfl (by decide)
  rw [h]; decide

private lemma q10_bezout3 :
    polyMulNat 386 q10 ^^^ polyMulNat 855 (gfPow q10 10 2 33 ^^^ 1) = 1 := by
  have h : gfPow q10 10 2 33 = 620 :=
    gfPow_of_checkPowTrace [(1, 2), (2, 4), (4, 16), (8, 256), (16, 576), (33, 620)]
      (by decide) rfl (by decide)
  rw [h]; decide

private lemma q10_witness_f :
    gfPow q10 10 (992 ^^^ gfMul q10 10 992 992) 32 = 992 ^^^ gfMul q10 10 992 992 := by
  have hw : 992 ^^^ gfMul q10 10 992 992 = 15 := by decide
  rw [hw]
  exact gfPow_of_checkPowTrace [(1, 15), (2, 85), (4, 309), (8, 856), (16, 566), (32, 15)]
    (by decide) rfl (by decide)

private lemma q10_witness_g :
    let e := gfPow q10 10 2 369
    let t1 := gfMul q10 10 2 (992 ^^^ gfPow q10 10 992 4)
    let t2 := gfMul q10 10 e (992 ^^^ gfPow q10 10 992 128)
    gfPow q10 10 (t1 ^^^ t2) 32 = t1 ^^^ t2 := by
  dsimp only
  have he : gfPow q10 10 2 369 = 93 :=
    gfPow_of_checkPowTrace [(1, 2), (2, 4), (5, 32), (11, 18), (23, 520), (46, 338),
      (92, 864), (184, 895), (369, 93)] (by decide) rfl (by decide)
  have hx4 : gfPow q10 10 992 4 = 954 :=
    gfPow_of_checkPowTrace [(1, 992), (2, 1007), (4, 954)] (by decide) rfl (by decide)
  have hx128 : gfPow q10 10 992 128 = 955 :=
    gfPow_of_checkPowTrace [(1, 992), (2, 1007), (4, 954), (8, 655), (16, 471), (32, 993),
      (64, 1006), (128, 955)] (by decide) rfl (by decide)
  have ht12 : gfMul q10 10 2 (992 ^^^ 954) ^^^ gfMul q10 10 93 (992 ^^^ 955) = 15 := by
    decide
  rw [he, hx4, hx128, ht12]
  exact gfPow_of_checkPowTrace [(1, 15), (2, 85), (4, 309), (8, 856), (16, 566), (32, 15)]
    (by decide) rfl (by decide)

/-- There exists a primitive element `z : GaloisField 2 10` that is a root of `X^10 + X^3 + 1`
such that `cubicBinomialPairFn 5 a 1 z (z ^ 369) 2` is not APN for any
`a ∉ subFieldHalf (GaloisField 2 10) 5`, showing dependence on the minimal polynomial of `z`. -/
theorem exists_example1_not_isAPN_galoisField_two_ten :
    ∃ z : GaloisField 2 10,
      z ^ 10 + z ^ 3 + 1 = 0 ∧
      IsPrimitiveRoot z 1023 ∧
      ∀ a ∉ subFieldHalf (GaloisField 2 10) 5,
        ¬ Function.IsAPN (cubicBinomialPairFn 5 a 1 z (z ^ 369) 2) := by
  have hd10 : (10 : ℕ) ≤ 14 := by omega
  have hq10_lt : q10 < 2 ^ (10 + 1) := by decide
  have hq10_bit : q10.testBit 10 = true := by decide
  have h2_10 : (2 : ℕ) < 2 ^ 10 := by omega
  have h992_10 : (992 : ℕ) < 2 ^ 10 := by omega
  obtain ⟨z, hz⟩ := exists_root_polyOfMask (p := q10) (d := 10) hd10 (by omega)
    hq10_lt hq10_bit q10_fermat
  obtain ⟨hprim, hbij, _⟩ := prim_and_bijective_ten hq10_lt hq10_bit q10_ord_top
    (by omega) (by omega) q10_bezout1
    (by omega) (by omega) q10_bezout2
    (by omega) (by omega) q10_bezout3 hz
  refine ⟨z, (aeval_q10_iff z).mp hz, hprim, fun a ha hapn ↦ ?_⟩
  have hE : Nat.card (GaloisField 2 10) = 2 ^ (2 * 5) := GaloisField.card 2 10 (by omega)
  rw [isAPN_cubicBinomialPairFn_iff hE ha 1 z (z ^ 369) 2] at hapn
  let x : GaloisField 2 10 := evalMask z 992
  have hF : (1 : GaloisField 2 10) * (1 : GaloisField 2 10) ^ 3 * (x + x ^ 2) ∈
      subFieldHalf (GaloisField 2 10) 5 := by
    rw [mem_subFieldHalf, one_pow, one_mul, one_mul, show (2 ^ 5 : ℕ) = 32 by rfl]
    have hx_mask : x + x ^ 2 = evalMask z (992 ^^^ gfMul q10 10 992 992) := by
      dsimp only [x]
      rw [sq, evalMask_xor, evalMask_gfMul hd10 hq10_lt hq10_bit h992_10 h992_10 hz]
    have hlt_992sq : (992 ^^^ gfMul q10 10 992 992) < 2 ^ 10 :=
      Nat.xor_lt_two_pow h992_10 (gfMul_lt hd10 hq10_lt hq10_bit h992_10 h992_10)
    rw [hx_mask,
      ← evalMask_gfPow (by omega) hd10 hq10_lt hq10_bit hlt_992sq hz (n := 32) (by omega),
      q10_witness_f]
  have hG : z * (1 : GaloisField 2 10) ^ (2 ^ 2 + 1) * (x + x ^ (2 ^ 2)) +
      z ^ 369 * (1 : GaloisField 2 10) ^ (2 ^ (2 + 5) + 1) * (x + x ^ (2 ^ (2 + 5))) ∈
      subFieldHalf (GaloisField 2 10) 5 := by
    rw [mem_subFieldHalf, one_pow, one_pow, mul_one, mul_one,
      show (2 ^ 2 : ℕ) = 4 by rfl, show (2 ^ (2 + 5) : ℕ) = 128 by rfl,
      show (2 ^ 5 : ℕ) = 32 by rfl]
    let e := gfPow q10 10 2 369
    let t1 := gfMul q10 10 2 (992 ^^^ gfPow q10 10 992 4)
    let t2 := gfMul q10 10 e (992 ^^^ gfPow q10 10 992 128)
    have hlt_e : e < 2 ^ 10 :=
      (polyOfMask_gfPow (by omega) hd10 hq10_lt hq10_bit h2_10 (n := 369) (by omega)).2
    have hlt_x4 : gfPow q10 10 992 4 < 2 ^ 10 :=
      (polyOfMask_gfPow (by omega) hd10 hq10_lt hq10_bit h992_10 (n := 4) (by omega)).2
    have hlt_x128 : gfPow q10 10 992 128 < 2 ^ 10 :=
      (polyOfMask_gfPow (by omega) hd10 hq10_lt hq10_bit h992_10 (n := 128) (by omega)).2
    have hg_mask : z * (x + x ^ 4) + z ^ 369 * (x + x ^ 128) = evalMask z (t1 ^^^ t2) := by
      dsimp only [x, t1, t2, e]
      rw [evalMask_xor,
        evalMask_gfMul hd10 hq10_lt hq10_bit h2_10 (Nat.xor_lt_two_pow h992_10 hlt_x4) hz,
        evalMask_gfMul hd10 hq10_lt hq10_bit hlt_e (Nat.xor_lt_two_pow h992_10 hlt_x128) hz,
        evalMask_xor, evalMask_xor,
        evalMask_gfPow (by omega) hd10 hq10_lt hq10_bit h992_10 hz (n := 4) (by omega),
        evalMask_gfPow (by omega) hd10 hq10_lt hq10_bit h992_10 hz (n := 128) (by omega),
        evalMask_gfPow (by omega) hd10 hq10_lt hq10_bit h2_10 hz (n := 369) (by omega),
        evalMask_two]
    have hlt_t12 : t1 ^^^ t2 < 2 ^ 10 := Nat.xor_lt_two_pow
      (gfMul_lt hd10 hq10_lt hq10_bit h2_10 (Nat.xor_lt_two_pow h992_10 hlt_x4))
      (gfMul_lt hd10 hq10_lt hq10_bit hlt_e (Nat.xor_lt_two_pow h992_10 hlt_x128))
    rw [hg_mask, ← evalMask_gfPow (by omega) hd10 hq10_lt hq10_bit hlt_t12 hz (n := 32) (by omega),
      q10_witness_g]
  rcases hapn 1 one_ne_zero x hF hG with hx0 | hx1
  · rw [← evalMask_zero z] at hx0
    exact absurd (mask_eq_of_evalMask_eq hbij.1 h992_10 (by omega) hx0) (by omega)
  · rw [← evalMask_one z] at hx1
    exact absurd (mask_eq_of_evalMask_eq hbij.1 h992_10 (by omega) hx1) (by omega)

/-- Over any finite field `E` of order `2 ^ (2 * 5) = 1024`, every root `z : E` of `X^10 + X^3 + 1`
is a primitive `1023`-rd root of unity for which `cubicBinomialPairFn 5 a 1 z (z ^ 369) 2` is not
APN for any `a ∉ subFieldHalf E 5`, showing dependence on the minimal polynomial of `z`. -/
theorem example1_not_isAPN_of_root {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (hE : Nat.card E = 2 ^ (2 * 5)) {z : E}
    (hz : z ^ 10 + z ^ 3 + 1 = 0) :
    IsPrimitiveRoot z 1023 ∧
      ∀ a ∉ subFieldHalf E 5,
        ¬ Function.IsAPN (cubicBinomialPairFn 5 a 1 z (z ^ 369) 2) := by
  obtain ⟨z₀, hz₀_poly, hprim₀, hnot₀⟩ := exists_example1_not_isAPN_galoisField_two_ten
  have hdeg : (polyOfMask q10).natDegree = 10 :=
    polyOfMask_natDegree (by decide) (by decide) (by decide)
  obtain ⟨e, he⟩ := algEquiv_of_primitive_root_ten hE hdeg
    ((aeval_q10_iff z₀).mpr hz₀_poly) hprim₀ ((aeval_q10_iff z).mpr hz)
  refine ⟨he ▸ hprim₀.map_of_injective e.injective, fun a ha ↦ ?_⟩
  have ha₀ : e.symm a ∉ subFieldHalf (GaloisField 2 10) 5 := fun hm ↦ ha <| by
    rw [mem_subFieldHalf] at hm ⊢
    simpa [map_pow] using congrArg e hm
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  rw [isAPN_conj_algEquiv e (cubicBinomialPairFn 5 (e.symm a) 1 z₀ (z₀ ^ 369) 2) (fun x ↦ by
    have hc := cubicBinomialPairFn_algEquiv e 5 (e.symm a) 1 z₀ (z₀ ^ 369) 2 x
    rwa [e.apply_symm_apply, map_one, map_pow, he] at hc)]
  exact hnot₀ (e.symm a) ha₀

/-- Over `GaloisField 2 10` (`m = 5`), there exists a primitive element `z` such that
`(z ^ 11) ^ 4 / 1 ∈ propPCandidateSet _ 5 z`, `PropPMSubTwo (GaloisField 2 10) 5 1 (z ^ 11)`,
and `goldPairFn 5 a 1 (z ^ 11) (5 - 2)` is APN for every `a ∉ subFieldHalf _ 5`. -/
theorem exists_propPMSubTwo_galoisField_two_ten :
    ∃ z : GaloisField 2 10, IsPrimitiveRoot z 1023 ∧
      (z ^ 11) ^ 4 / 1 ∈ propPCandidateSet (GaloisField 2 10) 5 z ∧
      PropPMSubTwo (GaloisField 2 10) 5 1 (z ^ 11) ∧
      ∀ a ∉ subFieldHalf (GaloisField 2 10) 5,
        Function.IsAPN (goldPairFn 5 a 1 (z ^ 11) (5 - 2)) := by
  obtain ⟨z, _, hprim, hbij, _, hpow_ok, hpow_lt, hlog_ok⟩ := exists_p10_root
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have hp := hprim.pow_eq_one; rw [h0, zero_pow (by omega)] at hp; exact zero_ne_one hp
  have hE : Nat.card (GaloisField 2 10) = 2 ^ (2 * 5) := GaloisField.card 2 10 (by omega)
  have hpropP : PropPMSubTwo (GaloisField 2 10) 5 1 (z ^ 11) := by
    rw [propPMSubTwo_iff]
    refine ⟨one_ne_zero, ⟨1, one_pow 3⟩, pow_ne_zero 11 hz0, fun x hx0 hx1 hratio hcube ↦ ?_⟩
    obtain ⟨mx, hmx⟩ := hbij.2 x
    have hmx_ev : evalMask z mx.val = x := hmx
    have hmx0 : mx.val ≠ 0 := fun h0 ↦ hx0 (by rw [← hmx_ev, h0, evalMask_zero])
    have hmx1 : mx.val ≠ 1 := fun h1 ↦ hx1 (by rw [← hmx_ev, h1, evalMask_one])
    have hc0_ne : x + x ^ 2 ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp (by linear_combination h0 : x * (x + 1) = 0) with rfl | h1
      · exact hx0 rfl
      · exact hx1 (CharTwo.add_eq_zero.mp h1)
    obtain ⟨hkx_lt, hkx_pow⟩ := hlog_ok mx.val mx.isLt hmx0
    rw [hmx_ev] at hkx_pow
    let kx : ℕ := p10LogTree.get mx.val
    have hkx_ne0 : kx ≠ 0 := fun h0 ↦ hx1 (by rw [← hkx_pow]; change z ^ kx = 1; rw [h0, pow_zero])
    have hchk := allBelow_spec propPCheck_all_exp kx hkx_lt
    dsimp only [propPCheckExp] at hchk
    rw [ite_eq_right (by simp [hkx_ne0])] at hchk
    let c0Mask := p10PowTree.get kx ^^^ p10PowTree.get ((2 * kx) % 1023)
    have hc0_ev : evalMask z c0Mask = x + x ^ 2 := by
      dsimp only [c0Mask]
      rw [evalMask_xor, hpow_ok kx hkx_lt, hpow_ok _ (Nat.mod_lt _ (by omega)),
        ← pow_eq_pow_mod_1023 hprim, show x = z ^ kx from hkx_pow.symm, ← pow_mul, mul_comm kx 2]
    have hc0Mask_lt : c0Mask < 1024 := show c0Mask < 2 ^ 10 from
      Nat.xor_lt_two_pow (hpow_lt kx hkx_lt) (hpow_lt _ (Nat.mod_lt _ (by omega)))
    have hc0Mask_ne0 : c0Mask ≠ 0 := fun h0 ↦ hc0_ne (by rw [← hc0_ev, h0, evalMask_zero])
    obtain ⟨hkc0_lt, hkc0_pow⟩ := hlog_ok c0Mask hc0Mask_lt hc0Mask_ne0
    rw [hc0_ev] at hkc0_pow
    let kc0 : ℕ := p10LogTree.get c0Mask
    let numMask :=
      p10PowTree.get ((32 * kx) % 1023) ^^^ p10PowTree.get ((4 * kx) % 1023)
    have hnum_lt : numMask < 1024 := show numMask < 2 ^ 10 from
      Nat.xor_lt_two_pow (hpow_lt _ (Nat.mod_lt _ (by omega))) (hpow_lt _ (Nat.mod_lt _ (by omega)))
    have hnum_ev : evalMask z numMask = x ^ 32 + x ^ 4 := by
      dsimp only [numMask]
      rw [evalMask_xor, hpow_ok _ (Nat.mod_lt _ (by omega)), hpow_ok _ (Nat.mod_lt _ (by omega)),
        ← pow_eq_pow_mod_1023 hprim, ← pow_eq_pow_mod_1023 hprim,
        show x = z ^ kx from hkx_pow.symm, ← pow_mul, ← pow_mul, mul_comm kx 32, mul_comm kx 4]
    have hnum_ne0 : numMask ≠ 0 := by
      intro h0
      rw [h0, evalMask_zero] at hnum_ev
      have h32_4 : x ^ 32 = x ^ 4 := by
        have hsub : x ^ 32 - x ^ 4 = x ^ 32 + x ^ 4 := by rw [sub_eq_add_neg, CharTwo.neg_eq]
        exact sub_eq_zero.mp (hsub.trans hnum_ev.symm)
      have hx28 : x ^ 28 = 1 := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hx0)
        rw [← pow_add, show 28 + 4 = 32 by rfl, h32_4, one_mul]
      have hx1023 : x ^ 1023 = 1 := by
        rw [show x = z ^ kx from hkx_pow.symm, ← pow_mul, mul_comm kx 1023, pow_mul,
          hprim.pow_eq_one, one_pow]
      have hord1 : orderOf x = 1 :=
        Nat.eq_one_of_dvd_one (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx28)
          (orderOf_dvd_of_pow_eq_one hx1023))
      exact hx1 (by rw [← pow_one x, ← hord1, pow_orderOf_eq_one])
    rw [ite_eq_right (by simp [numMask, hnum_ne0])] at hchk
    obtain ⟨_, hlog_num⟩ := hlog_ok numMask hnum_lt hnum_ne0
    rw [hnum_ev] at hlog_num
    have h_inv_pow : (x + x ^ 2)⁻¹ = z ^ (1023 - kc0) := by
      apply mul_right_cancel₀ hc0_ne
      rw [inv_mul_cancel₀ hc0_ne, show x + x ^ 2 = z ^ kc0 from hkc0_pow.symm, ← pow_add]
      have hsum : (1023 - kc0) + kc0 = 1023 := by omega
      rw [hsum, hprim.pow_eq_one]
    let kRatio : ℕ := (44 + p10LogTree.get numMask + (1023 - kc0)) % 1023
    have hrat_pow : ((z ^ 11) ^ 4 / 1) * ((x ^ (2 ^ 5) + x ^ 4) / (x + x ^ 2)) = z ^ kRatio := by
      dsimp only [kRatio]
      rw [← pow_eq_pow_mod_1023 hprim, pow_add, pow_add, ← pow_mul, div_one, div_eq_mul_inv,
        show (2 ^ 5 : ℕ) = 32 by rfl, hlog_num, h_inv_pow]
      ring
    have hdvd33 : 33 ∣ kRatio := by
      rw [← mem_subFieldHalf_ten_iff_dvd hprim, ← hrat_pow]
      exact hratio
    rw [ite_eq_right
      (by simp [kRatio, kc0, c0Mask, numMask, Nat.mod_eq_zero_of_dvd hdvd33])] at hchk
    rcases hcube with ⟨y, hy⟩
    have hy0 : y ≠ 0 := fun h0 ↦ hc0_ne (by rw [← hy, h0, zero_pow (by omega)])
    have hy1023 : y ^ 1023 = 1 := by
      let _ : Fintype (GaloisField 2 10) := Fintype.ofFinite (GaloisField 2 10)
      have hfc : Fintype.card (GaloisField 2 10) = 2 ^ 10 := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 10 (by omega)
      simpa [hfc] using FiniteField.pow_card_sub_one_eq_one y hy0
    have hzc0_341 : (z ^ kc0) ^ 341 = 1 := by
      rw [hkc0_pow, ← hy, ← pow_mul, show 3 * 341 = 1023 by rfl, hy1023]
    rw [← pow_mul] at hzc0_341
    have hdvd1023 := hprim.dvd_of_pow_eq_one (kc0 * 341) hzc0_341
    have hdvd3 : 3 ∣ kc0 := by
      rw [show 1023 = 3 * 341 by rfl] at hdvd1023
      exact (Nat.mul_dvd_mul_iff_right (by omega)).mp hdvd1023
    have hmod3 : (kc0 % 3 != 0) = false := by
      simp [kc0, c0Mask, Nat.mod_eq_zero_of_dvd hdvd3]
    rw [hmod3] at hchk
    exact Bool.false_ne_true hchk
  refine ⟨z, hprim, ?_, hpropP, fun a ha ↦
    goldType_isAPN_of_propPMSubTwo ⟨2, rfl⟩ (by omega) hE ha hpropP⟩
  rw [mem_propPCandidateSet]
  exact ⟨4, by decide, by omega, by omega, by rw [div_one]; rfl⟩

/-- Over any finite field `E` of order `2 ^ (2 * 5) = 1024`, for every primitive `1023`-rd root of
unity `z : E` and every pair `(b, c)` with `b ≠ 0`, `IsCube b`, and
`c ^ 4 / b ∈ propPCandidateSet E 5 z`, the property `PropPMSubTwo E 5 b c` holds. -/
theorem propPMSubTwo_of_mem_propPCandidateSet_two_pow_ten {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (hE : Nat.card E = 2 ^ (2 * 5)) {z b c : E}
    (hz : IsPrimitiveRoot z 1023) (hb0 : b ≠ 0) (hb_cube : IsCube b)
    (hu : c ^ 4 / b ∈ propPCandidateSet E 5 z) :
    PropPMSubTwo E 5 b c := by
  classical
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype (GaloisField 2 10) := Fintype.ofFinite (GaloisField 2 10)
  have hcard : Fintype.card (GaloisField 2 10) = Fintype.card E := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      GaloisField.card 2 10 (by decide), hE]
  let e : GaloisField 2 10 ≃ₐ[ZMod 2] E := FiniteField.algEquivOfCardEq 2 hcard
  obtain ⟨z₀, hz₀_prim, _, hz₀_prop, _⟩ := exists_propPMSubTwo_galoisField_two_ten
  have hez₀_prim : IsPrimitiveRoot (e z₀) (2 ^ (2 * 5) - 1) :=
    hz₀_prim.map_of_injective e.injective
  have hez₀_prop : PropPMSubTwo E 5 1 ((e z₀) ^ ((2 ^ 5 + 1) / 3)) := by
    change PropPMSubTwo E 5 1 ((e z₀) ^ 11)
    rw [propPMSubTwo_iff] at hz₀_prop ⊢
    obtain ⟨_, _, hc0, hforall⟩ := hz₀_prop
    refine ⟨one_ne_zero, IsCube.one, ?_, fun x hx0 hx1 hmem ⟨y, hy⟩ ↦ ?_⟩
    · rw [← map_pow]
      exact fun h ↦ hc0 (e.injective (by simpa using h))
    · have hx'0 : e.symm x ≠ 0 := fun h ↦ hx0 (by simpa using congrArg e h)
      have hx'1 : e.symm x ≠ 1 := fun h ↦ hx1 (by simpa using congrArg e h)
      have hmem' : ((z₀ ^ 11) ^ 4 / 1) *
          (((e.symm x) ^ (2 ^ 5) + (e.symm x) ^ 4) / (e.symm x + (e.symm x) ^ 2)) ∈
          subFieldHalf (GaloisField 2 10) 5 := by
        rw [mem_subFieldHalf] at hmem ⊢
        apply e.injective
        simpa [map_mul, map_div₀, map_add, map_pow] using hmem
      have hcube' : IsCube (e.symm x + (e.symm x) ^ 2) :=
        ⟨e.symm y, by apply e.injective; simpa [map_add, map_pow] using hy⟩
      exact hforall (e.symm x) hx'0 hx'1 hmem' hcube'
  exact propPMSubTwo_of_mem_propPCandidateSet ⟨2, rfl⟩ hE hez₀_prim hez₀_prop hz hb0 hb_cube hu

/-- Over any finite field `E` of order `2 ^ (2 * 5) = 1024`, for every primitive `1023`-rd root of
unity `z : E`, every `a ∉ subFieldHalf E 5`, and every pair `(b, c)` with `b ≠ 0`, `IsCube b`, and
`c ^ 4 / b ∈ propPCandidateSet E 5 z`, the quadrinomial `goldPairFn 5 a b c 3` is APN over `E`. -/
theorem goldType_isAPN_of_mem_propPCandidateSet_two_pow_ten {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (hE : Nat.card E = 2 ^ (2 * 5)) {z a b c : E}
    (hz : IsPrimitiveRoot z 1023) (ha : a ∉ subFieldHalf E 5)
    (hb0 : b ≠ 0) (hb_cube : IsCube b) (hu : c ^ 4 / b ∈ propPCandidateSet E 5 z) :
    Function.IsAPN (goldPairFn 5 a b c 3) :=
  goldType_isAPN_of_propPMSubTwo ⟨2, rfl⟩ (by decide) hE ha
    (propPMSubTwo_of_mem_propPCandidateSet_two_pow_ten hE hz hb0 hb_cube hu)

/-- Over any finite field `E` of order `2 ^ (2 * 5) = 1024`, for every primitive `1023`-rd root of
unity `α : E`, the quadrinomial `goldPairFn 5 α 1 (α ^ 11) 3` is APN over `E`. -/
theorem goldType_f5_table3_isAPN {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (hE : Nat.card E = 2 ^ (2 * 5)) {α : E} (hα : IsPrimitiveRoot α 1023) :
    Function.IsAPN (goldPairFn 5 α 1 (α ^ 11) 3) := by
  have hα0 : α ≠ 0 := fun h0 ↦ by
    have hp := hα.pow_eq_one; rw [h0, zero_pow (by decide)] at hp; exact zero_ne_one hp
  have hα_not_sub : α ∉ subFieldHalf E 5 := by
    intro hmem
    have h32 : α ^ 32 = α := mem_subFieldHalf.mp hmem
    have h31 : α ^ 31 = 1 := mul_right_cancel₀ hα0 (by rw [← pow_succ, h32, one_mul])
    exact absurd (Nat.le_of_dvd (by decide) (hα.dvd_of_pow_eq_one 31 h31)) (by decide)
  have hu : (α ^ 11) ^ 4 / 1 ∈ propPCandidateSet E 5 α := by
    rw [mem_propPCandidateSet]
    exact ⟨4, by decide, by decide, by decide, by rw [div_one]; rfl⟩
  exact goldType_isAPN_of_mem_propPCandidateSet_two_pow_ten hE hα hα_not_sub
    one_ne_zero IsCube.one hu

/-- Over `GaloisField 2 10`, `gammaSetOne`, `gammaSetTwo`, and `gammaSet` are all nonempty, so the
normalized root-free cubic theorems on `gammaSet` are non-vacuously inhabited on `𝔽_{2^{10}}`. -/
theorem exists_gammaSet_nonempty_galoisField_two_ten :
    (gammaSetOne (GaloisField 2 10) 5).Nonempty ∧
    (gammaSetTwo (GaloisField 2 10) 5).Nonempty ∧
    (gammaSet (GaloisField 2 10) 5).Nonempty := by
  obtain ⟨z, _, hprim, _, _, hpow_ok, _, hlog_ok⟩ := exists_p10_root
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have hp := hprim.pow_eq_one; rw [h0, zero_pow (by omega)] at hp; exact zero_ne_one hp
  let _ : Fintype (GaloisField 2 10) := Fintype.ofFinite (GaloisField 2 10)
  have hfc : Fintype.card (GaloisField 2 10) = 2 ^ 10 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 10 (by omega)
  have hnot_cube_of_ndvd : ∀ k : ℕ, ¬ 3 ∣ k → ¬ IsCube (z ^ k) := by
    intro k hnd ⟨y, hy⟩
    have hy0 : y ≠ 0 := fun h0 ↦ pow_ne_zero k hz0 (by rw [← hy, h0, zero_pow (by omega)])
    have hy1023 : y ^ 1023 = 1 := by simpa [hfc] using FiniteField.pow_card_sub_one_eq_one y hy0
    have hzk : (z ^ k) ^ 341 = 1 := by rw [← hy, ← pow_mul, show 3 * 341 = 1023 by rfl, hy1023]
    rw [← pow_mul] at hzk
    have hd := hprim.dvd_of_pow_eq_one (k * 341) hzk
    rw [show 1023 = 3 * 341 by rfl] at hd
    exact hnd ((Nat.mul_dvd_mul_iff_right (by omega)).mp hd)
  have hnum_id : ∀ w : GaloisField 2 10,
      (w + w ^ 32) + (w + w ^ 2) + (w + w ^ 2) ^ 2 = w ^ 32 + w ^ 4 := fun w ↦ by
    rw [CharTwo.add_sq, ← pow_mul]
    linear_combination (w + w ^ 2) * CharTwo.two_eq_zero (R := GaloisField 2 10)
  have h1 : z ^ 330 ∈ gammaSetOne (GaloisField 2 10) 5 := by
    rw [mem_gammaSetOne]
    have hc_ev : z ^ 15 + (z ^ 15) ^ 2 = z ^ 359 := by
      let m := p10PowTree.get 15 ^^^ p10PowTree.get 30
      have hm1 : p10LogTree.get m = 359 := by decide
      have hlt : m < 1024 := by decide
      have hne : m ≠ 0 := by decide
      obtain ⟨_, hlog⟩ := hlog_ok m hlt hne
      rw [hm1, evalMask_xor, hpow_ok 15 (by omega), hpow_ok 30 (by omega)] at hlog
      rw [← pow_mul, show 15 * 2 = 30 by rfl, ← hlog]
    refine ⟨(mem_subFieldHalf_ten_iff_dvd hprim 330).mpr ⟨10, rfl⟩, pow_ne_zero 330 hz0,
      z ^ 15, fun hm ↦ absurd ((mem_subFieldHalf_ten_iff_dvd hprim 15).mp hm) (by omega),
      hc_ev ▸ hnot_cube_of_ndvd 359 (by omega), ?_⟩
    have hn_ev : (z ^ 15) ^ 32 + (z ^ 15) ^ 4 = z ^ 82 := by
      let m := p10PowTree.get 480 ^^^ p10PowTree.get 60
      have hm2 : p10LogTree.get m = 82 := by decide
      have hlt : m < 1024 := by decide
      have hne : m ≠ 0 := by decide
      obtain ⟨_, hlog⟩ := hlog_ok m hlt hne
      rw [hm2, evalMask_xor, hpow_ok 480 (by omega), hpow_ok 60 (by omega)] at hlog
      rw [← pow_mul, ← pow_mul, show 15 * 32 = 480 by rfl, show 15 * 4 = 60 by rfl, ← hlog]
    rw [vitalAOne_apply, show (2 ^ 5 : ℕ) = 32 by rfl, hnum_id, hc_ev, hn_ev,
      show 2 * 32 = 64 by rfl]
    apply mul_right_cancel₀ (pow_ne_zero 64 (pow_ne_zero 359 hz0))
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero 64 (pow_ne_zero 359 hz0)),
      ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      pow_eq_pow_mod_1023 hprim (330 + 359 * 64), pow_eq_pow_mod_1023 hprim (359 * 2 + 82)]
  have h2 : z ^ 726 ∈ gammaSetTwo (GaloisField 2 10) 5 := by
    rw [mem_gammaSetTwo]
    have hc_ev : z ^ 19 + (z ^ 19) ^ 2 = z ^ 454 := by
      let m := p10PowTree.get 19 ^^^ p10PowTree.get 38
      have hm1 : p10LogTree.get m = 454 := by decide
      have hlt : m < 1024 := by decide
      have hne : m ≠ 0 := by decide
      obtain ⟨_, hlog⟩ := hlog_ok m hlt hne
      rw [hm1, evalMask_xor, hpow_ok 19 (by omega), hpow_ok 38 (by omega)] at hlog
      rw [← pow_mul, show 19 * 2 = 38 by rfl, ← hlog]
    refine ⟨(mem_subFieldHalf_ten_iff_dvd hprim 726).mpr ⟨22, rfl⟩, pow_ne_zero 726 hz0,
      z ^ 19, fun hm ↦ absurd ((mem_subFieldHalf_ten_iff_dvd hprim 19).mp hm) (by omega),
      hc_ev ▸ hnot_cube_of_ndvd 454 (by omega), ?_⟩
    have hn_ev : (z ^ 19) ^ 32 + (z ^ 19) ^ 4 = z ^ 932 := by
      let m := p10PowTree.get 608 ^^^ p10PowTree.get 76
      have hm2 : p10LogTree.get m = 932 := by decide
      have hlt : m < 1024 := by decide
      have hne : m ≠ 0 := by decide
      obtain ⟨_, hlog⟩ := hlog_ok m hlt hne
      rw [hm2, evalMask_xor, hpow_ok 608 (by omega), hpow_ok 76 (by omega)] at hlog
      rw [← pow_mul, ← pow_mul, show 19 * 32 = 608 by rfl, show 19 * 4 = 76 by rfl, ← hlog]
    rw [vitalATwo_apply, show (2 ^ 5 : ℕ) = 32 by rfl, hnum_id, hc_ev, hn_ev]
    apply mul_right_cancel₀ (pow_ne_zero 32 (pow_ne_zero 454 hz0))
    rw [div_mul_cancel₀ _ (pow_ne_zero 32 (pow_ne_zero 454 hz0)),
      ← pow_mul, ← pow_add,
      pow_eq_pow_mod_1023 hprim (726 + 454 * 32), pow_eq_pow_mod_1023 hprim 932]
  exact ⟨⟨z ^ 330, h1⟩, ⟨z ^ 726, h2⟩, ⟨z ^ 330, mem_gammaSet.mpr (Or.inl h1)⟩⟩

/-- Joint non-vacuity witness over `GaloisField 2 10`: both infinite families of APN
cubic-binomial relative trace pairs are simultaneously inhabited on `𝔽_{2^{10}}`. -/
theorem exists_binomialType_isAPN_galoisField_two_ten :
    ∃ a b : GaloisField 2 10, a ∉ subFieldHalf (GaloisField 2 10) 5 ∧ ¬ IsCube b ∧
      Function.IsAPN (cubicBinomialPairFn 5 a b 1 (1 / b ^ (2 * 2 ^ 5 - 2)) 2) ∧
      Function.IsAPN (cubicBinomialPairFn 5 a b b b 2) := by
  obtain ⟨z, _, hprim, _, _, _, _, _⟩ := exists_p10_root
  have hE : Nat.card (GaloisField 2 10) = 2 ^ (2 * 5) := GaloisField.card 2 10 (by omega)
  have hz_not_sub : z ∉ subFieldHalf (GaloisField 2 10) 5 := by
    rw [← pow_one z, mem_subFieldHalf_ten_iff_dvd hprim 1]; omega
  have hz_nc : ¬ IsCube z := not_isCube_of_isPrimitiveRoot hE hprim
  exact ⟨z, z, hz_not_sub, hz_nc,
    binomialType_isAPN_1 ⟨2, rfl⟩ hE hz_not_sub hz_nc,
    binomialType_isAPN_2 ⟨2, rfl⟩ hE hz_not_sub hz_nc⟩

/-- Joint non-vacuity witness over `GaloisField 2 10`: all six satisfiable Gold-type relative-trace
conditions `(i), (ii), (iii), (v), (vi), (vii)` are simultaneously inhabited on `𝔽_{2^{10}}`. -/
theorem exists_goldType_isAPN_all_satisfiable_cases_galoisField_two_ten :
    ∃ (a b : GaloisField 2 10) (c1 c2 c3 c5 c6 c7 : GaloisField 2 10),
      a ∉ subFieldHalf (GaloisField 2 10) 5 ∧
      Function.IsAPN (goldPairFn 5 a b c1 3) ∧
      Function.IsAPN (goldPairFn 5 a b c2 7) ∧
      Function.IsAPN (goldPairFn 5 a b c3 3) ∧
      Function.IsAPN (goldPairFn 5 a b c5 5) ∧
      Function.IsAPN (goldPairFn 5 a b c6 7) ∧
      Function.IsAPN (goldPairFn 5 a b c7 9) := by
  obtain ⟨z, _, hprim, _, _, _, _, _⟩ := exists_p10_root
  have hE : Nat.card (GaloisField 2 10) = 2 ^ (2 * 5) := GaloisField.card 2 10 (by omega)
  have hz_not_sub : z ∉ subFieldHalf (GaloisField 2 10) 5 := by
    rw [← pow_one z, mem_subFieldHalf_ten_iff_dvd hprim 1]
    omega
  have hb_prim : IsPrimitiveRoot (z ^ 127) 1023 := hprim.pow_of_coprime 127 (by decide)
  have hb_nc : ¬ IsCube (z ^ 127) := not_isCube_of_isPrimitiveRoot hE hb_prim
  have hb0 : z ^ 127 ≠ 0 := fun h0 ↦ by
    have hp := hb_prim.pow_eq_one; rw [h0, zero_pow (by omega)] at hp; exact zero_ne_one hp
  let b := z ^ 127
  refine ⟨z, b, b ^ 256, z ^ 16, b ^ 3, z, b⁻¹, 1, hz_not_sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine goldType_isAPN_i ⟨2, rfl⟩ hE hz_not_sub hb0 (pow_ne_zero 256 hb0) ⟨1, rfl⟩ rfl hb_nc ?_
    rw [← pow_mul, show 256 * 4 = 1024 by rfl, pow_succ', hb_prim.pow_eq_one, mul_one,
      div_self hb0]
    exact one_mem _
  · refine goldType_isAPN_ii ⟨2, rfl⟩ hE hz_not_sub hb0
      (pow_ne_zero 16 (fun h0 ↦ hz_not_sub (h0 ▸ zero_mem _))) ⟨3, rfl⟩
      (by decide) hb_nc ?_
    have hcomm : (z ^ 16) ^ (2 ^ 7 - 1) = b ^ (2 ^ (2 * 7)) := by
      dsimp only [b]
      rw [← pow_mul, ← pow_mul, pow_eq_pow_mod_1023 hprim (16 * (2 ^ 7 - 1)),
        pow_eq_pow_mod_1023 hprim (127 * 2 ^ (2 * 7))]
      rfl
    rw [hcomm, div_self (pow_ne_zero _ hb0)]
    exact one_mem _
  · exact goldType_f15_isAPN ⟨2, rfl⟩ hE hz_not_sub hb_nc
  · exact goldType_isAPN_v ⟨2, rfl⟩ hE hz_not_sub hb0 rfl hb_nc hz_not_sub
  · refine goldType_isAPN_vi ⟨2, rfl⟩ hE hz_not_sub hb0 (inv_ne_zero hb0) rfl hb_nc ?_
    rw [mul_inv_cancel₀ hb0]; exact one_mem _
  · refine goldType_isAPN_vii ⟨2, rfl⟩ hE hz_not_sub rfl ?_
    rw [one_pow, one_div]
    intro hinv_mem
    have hb_mem : b ∈ subFieldHalf (GaloisField 2 10) 5 := by
      rw [← inv_inv b]; exact inv_mem hinv_mem
    have h32 : b ^ 32 = b := by
      have := mem_subFieldHalf.mp hb_mem; rwa [show (2 ^ 5 : ℕ) = 32 by rfl] at this
    have h31 : b ^ 31 = 1 := by
      apply mul_right_cancel₀ hb0; rw [← pow_succ, h32, one_mul]
    exact absurd (Nat.le_of_dvd (by omega) (hb_prim.dvd_of_pow_eq_one 31 h31)) (by omega)

end ConcreteTen

end Papers.arxiv_2101_11535

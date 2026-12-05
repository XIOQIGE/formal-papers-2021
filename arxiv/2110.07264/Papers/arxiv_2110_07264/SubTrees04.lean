module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Pollicott, Benedict Sewell, "An upper
   bound on the dimension of the Rauzy gasket", arXiv:2110.07264,
   https://arxiv.org/abs/2110.07264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07264.TailCert

/-!
# Precomputed sparse incoming-weight trees (block 4) for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `subTree20Val`. -/
def subTree20Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 28520837544009602) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 228737987184082) (.empty)))))) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 96372621697130) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 46740585642638)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 15028182324568236)
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 58360508681127) (.empty)))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 29758330463132) (.empty)))) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 121103320178375) (.empty)))))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.node (.node (.leaf 1369190499420633) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 885118284010701)
  (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 544202469782434)
  (.empty))))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.leaf 1512864947290863) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 189655753859156) (.empty)))))) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 312587943765369) (.empty))))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 387481558319129)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.node (.leaf 39837953491811) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 178456578758662) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 696141190687936) (.empty))))) (.empty)))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 511061397621063) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  103129203015141) (.empty)))))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 898309861919582) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 246997615713582) (.empty))))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  25380457857514) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.leaf 283525425596770) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 203707439844840) (.empty))))) (.empty)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 253925522983449) (.empty)))))) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 127671407036885) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 138755166667989) (.empty)))) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 479753943061075) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  48892218705912) (.empty)))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 144740840320866) (.empty)))) (.empty)) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 26070436433900) (.empty))))
  (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 475720300742290) (.empty)))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 295478288609826) (.empty)))))) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 291659873732608) (.empty))))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 233331915159752)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.node (.leaf 40814267819412) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 258280156714161) (.empty))))) (.empty)))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 222266247655362)
  (.empty)))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 77420830110503) (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 219527105238581) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 231869956862641) (.empty))))) (.empty)))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  2547238084178279) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 327420127890320) (.empty)))))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.node (.node (.leaf 119932237451179) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 30060715673994) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 234809083308550) (.empty))))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  36525669099528) (.empty)))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 1018161638386065) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 80491706278863) (.empty))))))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 218246526896983) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 68237946541567) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 581864979465433) (.empty))))) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 450874885010533)
  (.empty)))))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 244505342341673) (.empty)))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 246323611340569) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 483959622856816) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 621552793191206) (.empty)))) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  1699857803329256) (.empty))))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.leaf 1300380594271677) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 36706204842555) (.empty)))))) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 756400739808013)
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 64446513014035) (.empty)))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 61538337410572) (.empty)))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 197576100417545)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 124863015757927)
  (.empty))))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.leaf 1287941139051400) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 275250577239740) (.empty)))))) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 800910481617496)
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  105667270423093) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.node (.node (.leaf 96916151288209) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 120872703224008) (.empty)))) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 29896114627800894)
  (.empty))))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  419624949184676) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 50200976024058) (.empty)))))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 157608462118261) (.empty))))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  305999187377080) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.leaf 993710879692398) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 150903596901584) (.empty))))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  1609815138973832) (.empty)))))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 614427492964721) (.empty)))) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.node (.node (.leaf 339905217437993) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 106498718003425) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 323980156634996)
  (.empty))))) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 1464655365659107) (.empty)))) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  72392157877019) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 19209038419950) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 370407068870287) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 57286735104318)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 152700608066036)
  (.empty))))) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 1147202539483948)
  (.empty)))))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf
  73905602915505) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.node (.leaf 84436951755859) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 105668711648476) (.empty)))) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  128889131411606) (.empty)))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 158416323248066) (.empty)))) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 376818702393901) (.empty))))) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 146805048243662) (.empty)))))) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 144620803935034) (.empty)))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 125617555408084) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 98552470795026)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 121756790800984)
  (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 1438096783810171) (.empty))))) (.empty)))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 328567964621349) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 56985215321252)
  (.empty)))))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 353407026216713) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 120539806308074) (.empty)))) (.empty)) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 41617602527310) (.empty))))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  131265052144736) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  86778683730051) (.empty))))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 429507420154448)
  (.empty)))))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf
  76186642023629) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  60302352809344) (.empty)))) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 225921591453681) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 87659363882604) (.empty))))))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 68615798380336) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 66443030642102) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 141176139051348) (.empty))))) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 397091272731618)
  (.empty)))))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 168823911978335) (.empty)))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 160907062871140) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 71026100668777) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 281350034320060) (.empty)))))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 241628227416548) (.empty)))) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 115205597137752) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  182858747085687) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  230614308112890) (.empty))))) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 133879240223920)
  (.empty)))))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf
  401794604201040) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  71843542896225) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 116900994462708) (.empty)))) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 284614259601438) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  118641050168617) (.empty)))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 100533303188652) (.empty)))) (.empty)) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 45363193841075) (.empty))))
  (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 1489095032416912) (.empty)))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 286910475623411) (.empty)))))) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 132646922488203) (.empty))))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 109864360111310)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.node (.leaf 104415977504172) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 482535058239906) (.empty))))) (.empty)))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 69750362552508)
  (.empty)))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 46612036362125) (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 97608536731846) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 89679621812031) (.empty))))) (.empty))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  618227684120421) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 128874572357717) (.empty)))))) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 196792215758172) (.empty)))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.leaf 196348836814694) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  65643662274035) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  80542766852295) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 2820860382463537) (.empty))))) (.empty)))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 244972180416942) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  131354584909644) (.empty)))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 79090874899194) (.empty)))) (.empty)) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 62398535877518) (.empty))))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  197242875469830) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  113163752448481) (.empty))))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 598941405257299) (.empty))))))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf 250991730820725)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  1152690686222506) (.empty))))) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 45076486776802) (.empty))))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  53726644944669) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.leaf 173869736420822) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 113646716179070) (.empty))))) (.empty))))))))))

/-- Certificate definition `subTree21Val`. -/
def subTree21Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 223341136115946) (.empty)))))) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 73580353889346) (.empty)))))) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 60888232929767) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  28857664033333) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 18607017748951) (.empty))))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 53238121601663) (.empty)))))) (.empty)) (.node (.node
  (.node (.node (.node (.node (.leaf 56393962492052) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 36446358659887) (.empty)))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 62204624489298) (.empty)))))) (.empty)) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 268255359633355) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  64135726036638) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  151461338954927) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.leaf 75028378007168) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 56254838454048) (.empty)))) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.node (.leaf
  396695202095048) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  271076347985696) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  85709884708764) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 49645130718180) (.empty))))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 100547455180353) (.empty)))) (.empty)) (.empty)) (.empty))))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 456539622526677) (.empty)))))) (.empty)) (.node (.node (.node
  (.node (.node (.node (.leaf 27489522932040) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  63560009752654) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 35388288991986) (.empty))))))
  (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 228516992226304) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.node (.leaf 66207325896003) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 256321172713325)
  (.empty)))) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.node (.node (.leaf 53296803932975) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 126244087952863) (.empty)))))) (.empty)) (.node (.node
  (.node (.node (.node (.node (.leaf 187459268791688) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 37833750200250) (.empty)))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 59976629900629) (.empty)))))) (.empty)) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 34390838055437) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  68050898845780) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  58806089397150) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 125177858219980) (.empty))))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.leaf 95464637487799) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  17623959866260) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 103079283466378) (.empty))))))
  (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 381407686799262) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 43609528281141) (.empty)))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 151157592687062)
  (.empty)))) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  96974430542984) (.empty)))))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 39705341651980) (.empty)))))) (.empty))
  (.node (.node (.node (.node (.node (.node (.leaf 1128903618251913) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.node (.leaf
  50991504601628) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 476730731028851) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  32313448374104) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  93949529344099) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  44154369877963) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 43803371465738) (.empty))))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 52397255051534) (.empty))))))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 42734746402876)
  (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 239911426760896) (.empty)))))) (.empty)) (.node
  (.node (.node (.node (.node (.node (.leaf 218574100522212) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 69134302433438) (.empty)))) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.node (.leaf 67284357219570)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 179829119277103)
  (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 124343584018868)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 56422963069902) (.empty)))) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 93093596023974) (.empty)))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 80962747709916) (.empty)))))) (.empty)) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 45580076796378) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  46397010113586) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  143879291925976) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.leaf 85587293765927) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 83351123178126) (.empty)))) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.node (.leaf 66049840747717)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 208583282735803)
  (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 103316608508554)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 145415014906180) (.empty)))) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 115805348102290) (.empty)))))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 20815154254084) (.empty))))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 136427956880469) (.empty)))))) (.empty)) (.node (.node
  (.node (.node (.node (.node (.leaf 68168714417092) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 28657255268980) (.empty)))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 33570757182030)
  (.empty)))))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 66271603126947) (.empty)))))) (.empty)) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 33678195549799) (.empty))))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 742401187299438) (.empty)))) (.empty)) (.empty)) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 123104966484032) (.empty)))))) (.empty)) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 116890647636878) (.empty)))))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.leaf 88987691173899) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  30721326442575) (.empty)))) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  104916720698113) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  37865775499760) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 39778945737952) (.empty))))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 43599796139550) (.empty)))))) (.empty)) (.node (.node
  (.node (.node (.node (.node (.leaf 36228974240605) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 127310047237837) (.empty)))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 108321727276255) (.empty)))))) (.empty)) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 140075049142799) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  265233105026189) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  73331335336831) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.leaf 147500386710105) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 29328751682601) (.empty)))) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.node (.leaf 86981070743124)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 87440174082225)
  (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 55182357277381)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 32538628574169) (.empty)))) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 42811583545591) (.empty)))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 298671296497220) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node
  (.leaf 60256381881007) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 40275831159665)
  (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 75409965981336) (.empty)))))) (.empty)) (.node
  (.node (.node (.node (.node (.node (.leaf 105567879688507) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.node (.leaf
  242736032100282) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 53650776777704) (.empty))))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.leaf 52261083197959) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 78441838086318) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node
  (.leaf 54661258025985) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 73139369595909)
  (.empty)))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 181139562893549)
  (.empty)))))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  61000660277888) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 70828439965138) (.empty))))))
  (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 40033708143880) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 50858576231523) (.empty)))) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 58324954909895) (.empty)))))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.node (.node (.leaf 50319317679055) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 23052398174293) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 53338679215928)
  (.empty)))))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  28479150855944) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 113786495940755) (.empty)))) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 148366010840784) (.empty)))))) (.empty))
  (.node (.node (.node (.node (.node (.node (.leaf 35864875166480) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 33695585931475) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  65688872829688) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  174922223976549) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.leaf 42952020345841) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 80817231950562) (.empty)))))) (.empty))
  (.node (.node (.node (.node (.node (.node (.leaf 94787743174231) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 172520180591820) (.empty)))))) (.empty)) (.node (.node
  (.node (.node (.node (.node (.leaf 78004395744514) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 25918994714806) (.empty)))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 92185183533451) (.empty)))))) (.empty)) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 33861949883639) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  82242163776628) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  113444969963630) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 36200896502767) (.empty))))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.leaf 60348526399074) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  38793035056826) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 259960261393266) (.empty))))))
  (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 80866511323206) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 159325253317218) (.empty)))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 68392416698548)
  (.empty)))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  105192901700808) (.empty)))))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 58300381199473) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 81377739442633)
  (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 65643798124951)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.node (.leaf 49032744762217) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 36385699824932) (.empty)))) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.leaf 215437179516256) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 1340310962051516) (.empty)))))) (.empty))
  (.node (.node (.node (.node (.node (.node (.leaf 44509388091674) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 97962169080932) (.empty)))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 48180228432382)
  (.empty)))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 72988086037500)
  (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 61617719395442)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 24491590237372) (.empty)))) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 48155642843945) (.empty)))))) (.empty)) (.node (.node (.node
  (.node (.node (.node (.leaf 198183899224687) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  23533393452843) (.empty)))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 43735573369446)
  (.empty)))))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 65332633805451) (.empty)))))) (.empty)) (.node
  (.node (.node (.node (.node (.node (.leaf 47897620086890) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 58943234815499) (.empty)))) (.empty)) (.empty)) (.empty))) (.empty)))))))

/-- Certificate definition `subTree22Val`. -/
def subTree22Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 19991696620870) (.empty)))))) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 47398432602172) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 82806514232577) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 148600150728862) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 119431482808293)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 980013795429400)
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  32769129199517) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.leaf
  218120008058779) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  209496296384780) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 29027371436094) (.empty)))))) (.empty))
  (.node (.node (.node (.node (.node (.node (.leaf 304558398076501) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 316534257637529) (.empty))))))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 27370009196401)
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 15360950999390) (.empty))) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 77900222446040) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 130922555684813) (.empty)))))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 36676548135572) (.empty))) (.empty)))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 22117469525272) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 102870322982778) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 19063983156556) (.empty))) (.empty))))) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 52965489787478) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 54467119380088)
  (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 61956428479135) (.empty)))))) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 69331218235560) (.empty)))))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 105268390243953) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 46366006523322)
  (.empty))) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 37967228959249) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 118444736786013) (.empty)))))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 13576357864628) (.empty))) (.empty))))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 29783606588009)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 75525970633816)
  (.empty)))))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 93856209978751) (.empty))) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 132194131507916) (.empty)))) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 53792662016526) (.empty)))))) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 20639214168331) (.empty))) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 133516395267951) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 53997924933132) (.empty)))))) (.empty)) (.node
  (.node (.node (.node (.node (.node (.leaf 192769500296217) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 67340890736316) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 233082562490386) (.empty)))))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 72759496309697) (.empty))) (.empty))))) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 19549267941642) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  26486646455781) (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 42661544800123) (.empty)))))) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 17307752233279) (.empty)))))) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 15382762189242) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 77391903799086) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 78937102810099) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 72885580262985)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 158698614074732)
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  6151496051541) (.empty))) (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 116919999426194) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 128710081748420) (.empty)))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  103420361364404) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  1702216242874535) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 11454009063656) (.empty)))))) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 48302512802528) (.empty))) (.empty)))))
  (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  32011764098288) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  47220986051902) (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  266910935264208) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 37258309736784)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 111750125910458)
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  9246098527446) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.leaf
  68590915232541) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 35981162923354) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  16165568640169) (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 176973184000944) (.empty)))))) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 25331949118494) (.empty)))))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 13304609756451) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  25923570262234) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 46591546038924) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 23126045230923) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 96846362933270) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 24894529805088) (.empty)))
  (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 70068518586319) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 262774604614024) (.empty)))))) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 22419958630029)
  (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  182516162893165) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 50014105819269) (.empty)))))) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 80717552833726) (.empty))) (.empty))))) (.empty)))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  1181360360207962) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 39019717129238) (.empty))))))
  (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 192302316017359) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 112423245409694) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 369399637469488) (.empty)))))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 10668087898710) (.empty))) (.empty))))) (.node
  (.node (.node (.node (.node (.node (.leaf 116092916472367) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 8836168268955) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 50696625329817) (.empty))) (.empty))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  34592155096252) (.empty)))))) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 22373722760415) (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 26634398405366) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 506510977098090) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 42136374667741)
  (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 37360136655674) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 148418183305928) (.empty)))))) (.empty)) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  97175115990957) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 48970992351416) (.empty)))))) (.empty))
  (.node (.node (.node (.node (.node (.node (.leaf 245768955085343) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 59818600225374) (.empty))))))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 15269078951510) (.empty))) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 40527838101813) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 91910739846195) (.empty)))))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 170270513753764) (.empty))) (.empty)))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 18676251004200) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 177106848201893) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 11942820068620) (.empty))) (.empty))))) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 46262777367992) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 16426830066185)
  (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 42303097322067) (.empty)))))) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 46563211421155) (.empty)))))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 24304002495130) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 62075361517357)
  (.empty))) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 19471367652589) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 48147339958690) (.empty)))))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 37020351424399) (.empty))) (.empty))))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 36053821347651)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 139576998518112)
  (.empty)))))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 32756961540906) (.empty))) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 62347969028040) (.empty)))) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 25705081892446) (.empty)))))) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 28464660698098) (.empty))) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 152731793880373)
  (.empty)))))) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 84402504880446)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 36486395481589) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 300907376197415) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 22671654332342) (.empty)))
  (.empty))))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 68731949859896) (.empty))) (.empty))))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 31648279553736)
  (.empty)))))) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 35641743781699)
  (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  32815854485998) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 25250531766183) (.empty))) (.empty))))) (.empty))) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 98602376919104) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 88684308049078) (.empty))))))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.leaf 41273384246809) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 82391215965486) (.empty)))))) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 56796895240764) (.empty))))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 31109439672224) (.empty)))))) (.empty)) (.empty))))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 24852317522347) (.empty))) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 46695693419440) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 28971342370918) (.empty)))))) (.empty)) (.node
  (.node (.node (.node (.node (.node (.leaf 92068368037579) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 90100532288233) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 322473943989508) (.empty)))))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 16859733199711) (.empty))) (.empty))))) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 53507727239275) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  13592160145961) (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 137125205810981) (.empty)))))) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 68461083015844) (.empty)))))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 17178640224284) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  12957146122864) (.empty))) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 23517465456789) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 49435706995361) (.empty)))))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 32233012701723) (.empty))) (.empty))))) (.empty)))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 22067562450698)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 235921158223257)
  (.empty)))))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.leaf 245437675836321) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 28389263071253) (.empty))) (.empty))))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  30508690130126) (.empty)))))) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 166638428109530)
  (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 24536829934594) (.empty)))))) (.empty)) (.node (.node
  (.node (.node (.node (.node (.leaf 144470481391828) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.leaf 735487652617964) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 2081513241513378) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 18403615981062) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.leaf 62541813674186) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 25936700552349) (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 61503623937056) (.empty))))))
  (.empty)) (.empty))))))))

/-- Certificate definition `subTree23Val`. -/
def subTree23Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 20944719669153) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 20943474162435) (.empty)))))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 14879745124431) (.empty))) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  20877261564403) (.empty)))))) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 21255762674285) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  16795748908819) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 14884792723711) (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 19767409596211) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 13857076888027) (.empty))) (.empty)))))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 11241882019300) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 404665356933501) (.empty)))))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 15932959388758) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 16495668019373) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 10515092042508) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 85437648706904)
  (.empty)))))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 51318883661584) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 11556690667836) (.empty)))
  (.empty)))))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 27102274766942) (.empty)))))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 14874925593797) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 32338313205256) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 43798630796567) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 12473033172031) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 32103344632030) (.empty)))))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 30547090793991)
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  15790601605504) (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 8276184437368) (.empty))) (.empty))))) (.empty))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 52055017720891) (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 13912238107836) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 22612917279358) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 55616985261039) (.empty))))))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 11839921071009)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 9843077539300) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 62284132890566) (.empty)))))) (.empty))) (.empty))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 31182241172611) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 41940319257168) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 22502265824239) (.empty))) (.empty)))))) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 23857082338830)
  (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  17619961162556) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  40564682930431) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 22712938365919) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 40208580502678) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 26960437775133) (.empty)))))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  6688272264370) (.empty))) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 49196663809538) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  25392279742286) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 179526001374271) (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 10573026415296) (.empty))) (.empty))))) (.empty)))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 14539250138268) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 75014072884911) (.empty)))))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 12711796237381) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 62036437086750) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  12438536513058) (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.leaf 12924147393388) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 21020572981040) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 57941857525369) (.empty)))))) (.empty))) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 46266851885757) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 39176237641040) (.empty)))))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 13120153651416) (.empty))) (.empty))))))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 71855100946394) (.empty)))))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 122590842090482) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 18781170286011) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 64881480347496) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 86533967193948) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 27111859424598)
  (.empty)))))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 162448431382820) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 43152185498377) (.empty)))
  (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 9042769912703) (.empty))) (.empty))))) (.empty))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 28828578341146)
  (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  29789280328836) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 257986988091937)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 15400643628156) (.empty)))))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 34576072730536) (.empty))) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 15111708736167) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 8982973018017) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 85782079598223)
  (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  20603966198083) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  16138474415288) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 75044056210538) (.empty)))))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 28244452402412) (.empty))) (.empty)))))) (.empty)) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 9598288640046) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 170478487805210) (.empty)))))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 56687449753258) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 134525412139604) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  33700309898687) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  33729891808099) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 16668116702713) (.empty)))))) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 30000899460879) (.empty)))
  (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 33573024576862) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 46893351594997) (.empty))))))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 35714994926715) (.empty)))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 72500807221094)
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 16499111763064) (.empty))) (.empty))))) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 17370886216323) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 330939250154117) (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 27717057064825) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.leaf 36120063085112) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 13356028223372) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 29941146644411) (.empty)))))) (.empty))) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 219481336788814) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 24929484328728) (.empty)))))) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 62752813463260) (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 27198623014484) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.leaf 56481438231420) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 53597147029286) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 27408701009394) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 18231260052208)
  (.empty)))))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 94418716465856) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 28361345342908) (.empty)))
  (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 13712319049485) (.empty))) (.empty))))) (.empty))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 79054787336277)
  (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  38970952948088) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 58710553274490)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 33784704868489) (.empty)))))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 25937354092598) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 14675925842950) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 44244875200593)
  (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  74039913994425) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  45888954826905) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 23261721453915) (.empty)))))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 21662565259308) (.empty))) (.empty)))))) (.empty)) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 29836728003775) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 51485201450842) (.empty)))))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 31664953991185) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 30941632138192) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 64563376342727)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 22432919940059) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 96663188941590) (.empty)))))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 20831684915075) (.empty))) (.empty)))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 25744487312379) (.empty)))))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 40810256893495) (.empty))) (.empty)))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 18116977544192)
  (.empty))) (.empty))))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 52253078602655) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 65264037247779)
  (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  20728899851286) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 40800315131159)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 38630297836000) (.empty)))))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 19546981582508) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 27625891407799) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 27544531839360)
  (.empty)))))) (.empty))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 38200726246817) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 19601117547336)
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  39310164265283) (.empty))) (.empty)))))) (.empty)) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 41088639896128) (.empty))))))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 38741154591974)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 306503164044859)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 19194326303432) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 51028274938752) (.empty)))))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 35887612917857)
  (.empty)))))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 25309856979071) (.empty))) (.empty))))) (.empty))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  42867566637306) (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.leaf 18927276067897) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  51073705572181) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 19681088584941) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 23542099720054) (.empty)))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 23492431588451)
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 51006888344580) (.empty))) (.empty))))) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 19559987958494) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 70487920211989) (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 24563701054394) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 23975559573252) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 36374682352010) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 93816967505490) (.empty)))
  (.empty)))))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  42910961864922) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 39224520112098) (.empty)))))) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 47490395340794) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty))))))))

/-- Certificate definition `subTree24Val`. -/
def subTree24Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 239241972302188) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 32139430274091)
  (.empty))) (.empty)))))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.leaf 44671940856712) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 173081983216228) (.empty)))
  (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 46676120426316) (.empty)))))) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  129749363684241) (.empty)))))) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 36077600132680) (.empty)))
  (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 56140577757230) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  51648261572153) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 16398074600716) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 24060781257835) (.empty)))))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 27923665298335)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 104577312408663) (.empty))) (.empty)))))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  35299407905545) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 232078109350669)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 23218761075740) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 237103526960574) (.empty)))))) (.empty)))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  165568021943060) (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 19967368314240) (.empty))) (.empty))))) (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 145291092519163) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 156159408011989) (.empty)))
  (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 19797489743570) (.empty)))))) (.empty)))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 42433929598556)
  (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 66663883135807) (.empty)))))) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 14526721359348) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 70505699089429) (.empty)))))) (.empty)))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 100364157538141) (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 19778555910307) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 268097876528898)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 42512249011344) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 10237833453213) (.empty)))
  (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 199715262544873) (.empty)))))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 27572425884857) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 29857813908917) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 22627092040204) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 140192067996471) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 214930751876551) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  173389734431437) (.empty)))))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 59693975383963) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 49208714893997) (.empty)))
  (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 43865577508784) (.empty)))))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 38248311533066) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 61822325502747) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 180192541846489) (.empty))))))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 40753386212148) (.empty)))))) (.empty)))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 133730046561046) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 29019639542138) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 57801037652537) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 10966583851207) (.empty))) (.empty)))))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  31341401942051) (.empty)))))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 32235653304620) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 22864246955142)
  (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 28022637786655) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 139338891670832) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 28301685636387) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 286895002337594) (.empty))))))
  (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 1051589801155558) (.empty))) (.empty)))))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 15903023066721) (.empty)))
  (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf 75127376531996) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 20022758455134)
  (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 18460665848981) (.empty)))))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 22205677054293) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 54159870064197) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 297760187206772) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 1486410062187818) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 15560870950850) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  135002424819103) (.empty)))))) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 97640460476906) (.empty)))
  (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 23071661179160) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 35549104721193) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 32443329702401) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 53473409844862) (.empty)))))) (.empty)))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  40361184762321) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 24409021269252) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 186399238294406) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 67610626111901)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 74734786463703)
  (.empty)))))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 27866266779102) (.empty))) (.empty))))) (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 85632265127809) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 21120903425658)
  (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 27656398383609) (.empty)))))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 23151253611660) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 38298718993042) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 50386633858067) (.empty))))))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 41380098400478) (.empty)))))) (.empty)))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 72269021654883) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 36761785120737) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 32976599938316) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 34573291055720) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 29852730881190) (.empty)))
  (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 36015291057984) (.empty)))))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 95346260145129) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 39756940278867) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 40844175006811) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 108116872900611) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 24678548316034) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 15303771721141) (.empty)))
  (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 1836691730568022) (.empty)))))) (.empty)))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 133872417170745)
  (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 12879625000993) (.empty))) (.empty))))) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 40493516617022) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 63605073243897) (.empty))) (.empty))))))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 29566081278053) (.empty)))))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 39787256948423) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  22856070453327) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 106287549621757) (.empty)))))) (.empty))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 18952111085776)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 174449301881666)
  (.empty)))))) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 42550370237458) (.empty))) (.empty)))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 13886259171659)
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 84248144819169) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  28073691508472) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 22985365116020) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 72800845722977) (.empty)))))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 52829910358112)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 110510524944262) (.empty))) (.empty)))))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  34911741997775) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 65181733878405)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 43764872953893) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 230905486038120) (.empty)))))) (.empty)))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 20589812022523) (.empty))) (.empty))))) (.node (.empty) (.node (.node (.node (.node
  (.node (.leaf 37351293135228) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 31610723609818) (.empty))) (.empty)))))) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  53970280999683) (.empty)))))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 28414009526233) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 26645761278192)
  (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 93149744865056) (.empty)))))) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 32607451379388) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 35212245280879) (.empty)))))) (.empty)))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 46277788780860) (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 37980604750033) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 54755351268869)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 158136678225678) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 13383423985064) (.empty)))
  (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 113906204049698) (.empty)))))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 19329501475540) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 19784423850340) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 50132247264126) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 60309438709236) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 89608338106426) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  81012307010813) (.empty)))))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 28538684829701) (.empty))) (.empty)))))
  (.node (.empty) (.node (.node (.node (.node (.node (.leaf 32067337377740) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 21809301240057) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  17457017241200) (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 41385214095156) (.empty)))))) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf 17940694562569) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 28966411556238) (.empty))) (.empty)))))) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 121028743120522)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 190501841310573) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 42346161731716) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 24306371161444)
  (.empty))) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 75161047413333) (.empty)))))) (.empty)))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  75780798148426) (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 68061580527247) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 47686997387010)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 56211368810181) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 64952121768500)
  (.empty)))))) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 23166940902278) (.empty))) (.empty)))))) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  66839590866501) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 103332097084650)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 29318921184070) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 40008340477484) (.empty)))))) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  16712619801332) (.empty))) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 53440570523344) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))))))

end Papers.arxiv_2110_07264

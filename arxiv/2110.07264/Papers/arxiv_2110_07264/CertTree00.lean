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
# Certificate tree quadrant 00 for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `vCertSub00_0`. -/
def vCertSub00_0 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 114442434) (.leaf 52602))
  (.node (.leaf 85763) (.leaf 0))) (.node (.node (.leaf 47041) (.leaf 0)) (.node (.leaf 36025)
  (.leaf 0)))) (.node (.node (.node (.leaf 167303) (.leaf 426920)) (.node (.leaf 148143) (.leaf
  0))) (.node (.node (.leaf 166922) (.leaf 0)) (.node (.leaf 3089267) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 891246) (.leaf 272866)) (.node (.leaf 396310) (.leaf 0))) (.node (.node
  (.leaf 956558) (.leaf 0)) (.node (.leaf 359250) (.leaf 0)))) (.node (.node (.node (.leaf 303831)
  (.leaf 3592280)) (.node (.leaf 65440) (.leaf 0))) (.node (.node (.leaf 274691) (.leaf 0)) (.node
  (.leaf 852116) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1364716) (.leaf 117590))
  (.node (.leaf 288138) (.leaf 0))) (.node (.node (.leaf 1039495) (.leaf 0)) (.node (.leaf 253068)
  (.leaf 0)))) (.node (.node (.node (.leaf 33119) (.leaf 1565108)) (.node (.leaf 135632) (.leaf
  0))) (.node (.node (.leaf 276341) (.leaf 0)) (.node (.leaf 985749) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 552237) (.leaf 230053)) (.node (.leaf 241828) (.leaf 0))) (.node (.node
  (.leaf 126605) (.leaf 0)) (.node (.leaf 2220476) (.leaf 0)))) (.node (.node (.node (.leaf
  102793) (.leaf 0)) (.node (.leaf 223974) (.leaf 0))) (.node (.node (.leaf 45972) (.leaf 0))
  (.node (.leaf 500477) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 233788)
  (.leaf 86724)) (.node (.leaf 146484) (.leaf 0))) (.node (.node (.leaf 426432) (.leaf 0)) (.node
  (.leaf 122991) (.leaf 0)))) (.node (.node (.node (.leaf 197368) (.leaf 234092)) (.node (.leaf
  36808) (.leaf 0))) (.node (.node (.leaf 1491432) (.leaf 0)) (.node (.leaf 1249209) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 78026) (.leaf 866495)) (.node (.leaf 169535) (.leaf 0)))
  (.node (.node (.leaf 72610) (.leaf 0)) (.node (.leaf 189686) (.leaf 0)))) (.node (.node (.node
  (.leaf 130281) (.leaf 0)) (.node (.leaf 131199) (.leaf 0))) (.node (.node (.leaf 294343) (.leaf
  0)) (.node (.leaf 74475) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 136147) (.leaf
  207361)) (.node (.leaf 63453) (.leaf 0))) (.node (.node (.leaf 844427) (.leaf 0)) (.node (.leaf
  290941) (.leaf 0)))) (.node (.node (.node (.leaf 136082) (.leaf 1764985)) (.node (.leaf 383766)
  (.leaf 0))) (.node (.node (.leaf 735739) (.leaf 0)) (.node (.leaf 281679) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 73634) (.leaf 593845)) (.node (.leaf 62313) (.leaf 0))) (.node
  (.node (.leaf 716970) (.leaf 0)) (.node (.leaf 303011) (.leaf 0)))) (.node (.node (.node (.leaf
  55363) (.leaf 0)) (.node (.leaf 119729) (.leaf 0))) (.node (.node (.leaf 795169) (.leaf 0))
  (.node (.leaf 132430) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  359016) (.leaf 149611)) (.node (.leaf 99833) (.leaf 0))) (.node (.node (.leaf 306252) (.leaf 0))
  (.node (.leaf 388746) (.leaf 0)))) (.node (.node (.node (.leaf 719364) (.leaf 80911)) (.node
  (.leaf 802728) (.leaf 0))) (.node (.node (.leaf 244134) (.leaf 0)) (.node (.leaf 124959) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 176573) (.leaf 1041710)) (.node (.leaf 46566) (.leaf
  0))) (.node (.node (.leaf 62612) (.leaf 0)) (.node (.leaf 347575) (.leaf 0)))) (.node (.node
  (.node (.leaf 29435) (.leaf 2137818)) (.node (.leaf 208948) (.leaf 0))) (.node (.node (.leaf
  507252) (.leaf 0)) (.node (.leaf 832011) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 156748) (.leaf 189154)) (.node (.leaf 106794) (.leaf 0))) (.node (.node (.leaf 113441)
  (.leaf 0)) (.node (.leaf 121863) (.leaf 0)))) (.node (.node (.node (.leaf 84068) (.leaf 335243))
  (.node (.leaf 1122394) (.leaf 0))) (.node (.node (.leaf 1585675) (.leaf 0)) (.node (.leaf
  249027) (.leaf 0))))) (.node (.node (.node (.node (.leaf 156102) (.leaf 357283)) (.node (.leaf
  62018) (.leaf 0))) (.node (.node (.leaf 138869) (.leaf 0)) (.node (.leaf 97622) (.leaf 0))))
  (.node (.node (.node (.leaf 100430) (.leaf 0)) (.node (.leaf 308479) (.leaf 0))) (.node (.node
  (.leaf 81365) (.leaf 0)) (.node (.leaf 761027) (.leaf 0))))))) (.node (.node (.node (.node
  (.node (.node (.leaf 174123) (.leaf 1468513)) (.node (.leaf 509134) (.leaf 0))) (.node (.node
  (.leaf 859274) (.leaf 0)) (.node (.leaf 553579) (.leaf 0)))) (.node (.node (.node (.leaf 305253)
  (.leaf 220592)) (.node (.leaf 31956) (.leaf 0))) (.node (.node (.leaf 963381) (.leaf 0)) (.node
  (.leaf 182573) (.leaf 0))))) (.node (.node (.node (.node (.leaf 417705) (.leaf 1202958)) (.node
  (.leaf 22165) (.leaf 0))) (.node (.node (.leaf 204507) (.leaf 0)) (.node (.leaf 395044) (.leaf
  0)))) (.node (.node (.node (.leaf 277773) (.leaf 0)) (.node (.leaf 270256) (.leaf 0))) (.node
  (.node (.leaf 104119) (.leaf 0)) (.node (.leaf 78021) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 189379) (.leaf 389808)) (.node (.leaf 289770) (.leaf 0))) (.node (.node (.leaf
  112895) (.leaf 0)) (.node (.leaf 1426850) (.leaf 0)))) (.node (.node (.node (.leaf 172076)
  (.leaf 435567)) (.node (.leaf 132914) (.leaf 0))) (.node (.node (.leaf 729796) (.leaf 0)) (.node
  (.leaf 1355763) (.leaf 0))))) (.node (.node (.node (.node (.leaf 68437) (.leaf 5090853)) (.node
  (.leaf 39200) (.leaf 0))) (.node (.node (.leaf 248061) (.leaf 0)) (.node (.leaf 99380) (.leaf
  0)))) (.node (.node (.node (.leaf 669543) (.leaf 0)) (.node (.leaf 99754) (.leaf 0))) (.node
  (.node (.leaf 231155) (.leaf 0)) (.node (.leaf 154497) (.leaf 0))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 527659) (.leaf 109841)) (.node (.leaf 609109) (.leaf
  0))) (.node (.node (.leaf 71103) (.leaf 0)) (.node (.leaf 84340) (.leaf 0)))) (.node (.node
  (.node (.leaf 620113) (.leaf 214342)) (.node (.leaf 105005) (.leaf 0))) (.node (.node (.leaf
  789229) (.leaf 0)) (.node (.leaf 188275) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  166416) (.leaf 385363)) (.node (.leaf 47478) (.leaf 0))) (.node (.node (.leaf 998872) (.leaf 0))
  (.node (.leaf 185611) (.leaf 0)))) (.node (.node (.node (.leaf 76942) (.leaf 41832580)) (.node
  (.leaf 49336) (.leaf 0))) (.node (.node (.leaf 537922) (.leaf 0)) (.node (.leaf 274109) (.leaf
  0)))))) (.node (.node (.node (.node (.node (.leaf 209668) (.leaf 164676)) (.node (.leaf 398477)
  (.leaf 0))) (.node (.node (.leaf 194617) (.leaf 0)) (.node (.leaf 136670) (.leaf 0)))) (.node
  (.node (.node (.leaf 49362) (.leaf 4981943)) (.node (.leaf 138426) (.leaf 0))) (.node (.node
  (.leaf 1275888) (.leaf 0)) (.node (.leaf 281106) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 203843) (.leaf 2448953)) (.node (.leaf 109207) (.leaf 0))) (.node (.node (.leaf 320351)
  (.leaf 0)) (.node (.leaf 107362) (.leaf 0)))) (.node (.node (.node (.leaf 204229) (.leaf 0))
  (.node (.leaf 55432) (.leaf 0))) (.node (.node (.leaf 63483) (.leaf 0)) (.node (.leaf 147877)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 410479) (.leaf 297938)) (.node
  (.leaf 714498) (.leaf 0))) (.node (.node (.leaf 397251) (.leaf 0)) (.node (.leaf 771288) (.leaf
  0)))) (.node (.node (.node (.leaf 184111) (.leaf 108045)) (.node (.leaf 24460) (.leaf 0)))
  (.node (.node (.leaf 290080) (.leaf 0)) (.node (.leaf 300179) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 298483) (.leaf 592367)) (.node (.leaf 83798) (.leaf 0))) (.node (.node (.leaf
  52167) (.leaf 0)) (.node (.leaf 526379) (.leaf 0)))) (.node (.node (.node (.leaf 284202) (.leaf
  0)) (.node (.leaf 328764) (.leaf 0))) (.node (.node (.leaf 113850) (.leaf 0)) (.node (.leaf
  77774) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 56388) (.leaf 122963)) (.node
  (.leaf 41653) (.leaf 0))) (.node (.node (.leaf 119594) (.leaf 0)) (.node (.leaf 60347171) (.leaf
  0)))) (.node (.node (.node (.leaf 189258) (.leaf 759254)) (.node (.leaf 108307) (.leaf 0)))
  (.node (.node (.leaf 145894) (.leaf 0)) (.node (.leaf 307565) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 98425) (.leaf 922454)) (.node (.leaf 253218) (.leaf 0))) (.node (.node (.leaf
  319180) (.leaf 0)) (.node (.leaf 177906) (.leaf 0)))) (.node (.node (.node (.leaf 449352) (.leaf
  0)) (.node (.leaf 644781) (.leaf 0))) (.node (.node (.leaf 748645) (.leaf 0)) (.node (.leaf
  153203) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 216410) (.leaf
  363052)) (.node (.leaf 91982) (.leaf 0))) (.node (.node (.leaf 116984) (.leaf 0)) (.node (.leaf
  96473) (.leaf 0)))) (.node (.node (.node (.leaf 1585961) (.leaf 492129)) (.node (.leaf 64259)
  (.leaf 0))) (.node (.node (.leaf 1984101) (.leaf 0)) (.node (.leaf 251131) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 444917) (.leaf 437046)) (.node (.leaf 84765) (.leaf 0))) (.node
  (.node (.leaf 97121) (.leaf 0)) (.node (.leaf 151387) (.leaf 0)))) (.node (.node (.node (.leaf
  74116) (.leaf 2689188)) (.node (.leaf 96734) (.leaf 0))) (.node (.node (.leaf 128878) (.leaf 0))
  (.node (.leaf 3650836) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 677490) (.leaf
  208545)) (.node (.leaf 279569) (.leaf 0))) (.node (.node (.leaf 124697) (.leaf 0)) (.node (.leaf
  217410) (.leaf 0)))) (.node (.node (.node (.leaf 1031142) (.leaf 1419940)) (.node (.leaf 474796)
  (.leaf 0))) (.node (.node (.leaf 229418) (.leaf 0)) (.node (.leaf 222983) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 328580) (.leaf 156492)) (.node (.leaf 24209) (.leaf 0))) (.node
  (.node (.leaf 529767) (.leaf 0)) (.node (.leaf 117345) (.leaf 0)))) (.node (.node (.node (.leaf
  54735) (.leaf 0)) (.node (.leaf 122075) (.leaf 0))) (.node (.node (.leaf 51186) (.leaf 0))
  (.node (.leaf 789661) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 812561)
  (.leaf 121026)) (.node (.leaf 628234) (.leaf 0))) (.node (.node (.leaf 747688) (.leaf 0)) (.node
  (.leaf 110859) (.leaf 0)))) (.node (.node (.node (.leaf 43773) (.leaf 677418)) (.node (.leaf
  219229) (.leaf 0))) (.node (.node (.leaf 928017) (.leaf 0)) (.node (.leaf 123482) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 439875) (.leaf 574961)) (.node (.leaf 225645) (.leaf 0)))
  (.node (.node (.leaf 119189) (.leaf 0)) (.node (.leaf 254988) (.leaf 0)))) (.node (.node (.node
  (.leaf 26717) (.leaf 0)) (.node (.leaf 316468) (.leaf 0))) (.node (.node (.leaf 184542) (.leaf
  0)) (.node (.leaf 173883) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 149945)
  (.leaf 173351)) (.node (.leaf 587273) (.leaf 0))) (.node (.node (.leaf 313549) (.leaf 0)) (.node
  (.leaf 489676) (.leaf 0)))) (.node (.node (.node (.leaf 48288) (.leaf 383853)) (.node (.leaf
  46843) (.leaf 0))) (.node (.node (.leaf 193027) (.leaf 0)) (.node (.leaf 1041612) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 205621) (.leaf 487099)) (.node (.leaf 138630) (.leaf 0)))
  (.node (.node (.leaf 882893) (.leaf 0)) (.node (.leaf 164082) (.leaf 0)))) (.node (.node (.node
  (.leaf 323619) (.leaf 0)) (.node (.leaf 123805) (.leaf 0))) (.node (.node (.leaf 85277) (.leaf
  0)) (.node (.leaf 58224) (.leaf 0)))))))))

/-- Certificate definition `vCertSub00_1`. -/
def vCertSub00_1 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 986778) (.leaf 246030))
  (.node (.leaf 330178) (.leaf 0))) (.node (.node (.leaf 347997) (.leaf 0)) (.node (.leaf 252135)
  (.leaf 0)))) (.node (.node (.node (.leaf 134407) (.leaf 1332689)) (.node (.leaf 62118) (.leaf
  0))) (.node (.node (.leaf 141517) (.leaf 0)) (.node (.leaf 96343) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 79184) (.leaf 1574245)) (.node (.leaf 85420) (.leaf 0))) (.node (.node
  (.leaf 117673) (.leaf 0)) (.node (.leaf 571883) (.leaf 0)))) (.node (.node (.node (.leaf 305800)
  (.leaf 1635879)) (.node (.leaf 34367) (.leaf 0))) (.node (.node (.leaf 477542) (.leaf 0)) (.node
  (.leaf 451146) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 242261) (.leaf 1608586))
  (.node (.leaf 756103) (.leaf 0))) (.node (.node (.leaf 275951) (.leaf 0)) (.node (.leaf 156164)
  (.leaf 0)))) (.node (.node (.node (.leaf 613250) (.leaf 926555)) (.node (.leaf 48875) (.leaf
  0))) (.node (.node (.leaf 259690) (.leaf 0)) (.node (.leaf 115068) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 173136) (.leaf 262987)) (.node (.leaf 140851) (.leaf 0))) (.node (.node
  (.leaf 177986) (.leaf 0)) (.node (.leaf 1176723) (.leaf 0)))) (.node (.node (.node (.leaf
  218665) (.leaf 0)) (.node (.leaf 341997) (.leaf 0))) (.node (.node (.leaf 137600) (.leaf 0))
  (.node (.leaf 144413) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 260630)
  (.leaf 109131)) (.node (.leaf 203644) (.leaf 0))) (.node (.node (.leaf 1092627) (.leaf 0))
  (.node (.leaf 138991) (.leaf 0)))) (.node (.node (.node (.leaf 68271) (.leaf 316450)) (.node
  (.leaf 451217) (.leaf 0))) (.node (.node (.leaf 281535) (.leaf 0)) (.node (.leaf 556159) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 458048) (.leaf 205642)) (.node (.leaf 181754) (.leaf
  0))) (.node (.node (.leaf 158285) (.leaf 0)) (.node (.leaf 459539) (.leaf 0)))) (.node (.node
  (.node (.leaf 165084) (.leaf 0)) (.node (.leaf 111330) (.leaf 0))) (.node (.node (.leaf 161371)
  (.leaf 0)) (.node (.leaf 62570) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 395941)
  (.leaf 129857)) (.node (.leaf 306418) (.leaf 0))) (.node (.node (.leaf 445460) (.leaf 0)) (.node
  (.leaf 555878) (.leaf 0)))) (.node (.node (.node (.leaf 79510) (.leaf 775455)) (.node (.leaf
  88713) (.leaf 0))) (.node (.node (.leaf 127629) (.leaf 0)) (.node (.leaf 497755) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 50903) (.leaf 1097135)) (.node (.leaf 246574) (.leaf 0)))
  (.node (.node (.leaf 599906) (.leaf 0)) (.node (.leaf 354110) (.leaf 0)))) (.node (.node (.node
  (.leaf 98884) (.leaf 0)) (.node (.leaf 55451) (.leaf 0))) (.node (.node (.leaf 93230) (.leaf 0))
  (.node (.leaf 98517) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  5100633) (.leaf 139821)) (.node (.leaf 111893) (.leaf 0))) (.node (.node (.leaf 216026) (.leaf
  0)) (.node (.leaf 273838) (.leaf 0)))) (.node (.node (.node (.leaf 526949) (.leaf 434701))
  (.node (.leaf 48062) (.leaf 0))) (.node (.node (.leaf 449812) (.leaf 0)) (.node (.leaf 249860)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 73640) (.leaf 1646102)) (.node (.leaf 65848)
  (.leaf 0))) (.node (.node (.leaf 79223) (.leaf 0)) (.node (.leaf 612165) (.leaf 0)))) (.node
  (.node (.node (.leaf 77594) (.leaf 2721527)) (.node (.leaf 151668) (.leaf 0))) (.node (.node
  (.leaf 146049) (.leaf 0)) (.node (.leaf 226827) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 479625) (.leaf 119533)) (.node (.leaf 197612) (.leaf 0))) (.node (.node (.leaf
  140769) (.leaf 0)) (.node (.leaf 3297323) (.leaf 0)))) (.node (.node (.node (.leaf 62693) (.leaf
  422842)) (.node (.leaf 361722) (.leaf 0))) (.node (.node (.leaf 432537) (.leaf 0)) (.node (.leaf
  181447) (.leaf 0))))) (.node (.node (.node (.node (.leaf 247527) (.leaf 656033)) (.node (.leaf
  64241) (.leaf 0))) (.node (.node (.leaf 154558) (.leaf 0)) (.node (.leaf 489104) (.leaf 0))))
  (.node (.node (.node (.leaf 77849) (.leaf 0)) (.node (.leaf 51622) (.leaf 0))) (.node (.node
  (.leaf 65983) (.leaf 0)) (.node (.leaf 1483598) (.leaf 0))))))) (.node (.node (.node (.node
  (.node (.node (.leaf 107504) (.leaf 93304)) (.node (.leaf 114014) (.leaf 0))) (.node (.node
  (.leaf 151283) (.leaf 0)) (.node (.leaf 69317) (.leaf 0)))) (.node (.node (.node (.leaf 98659)
  (.leaf 225436)) (.node (.leaf 71726) (.leaf 0))) (.node (.node (.leaf 268435456) (.leaf 0))
  (.node (.leaf 259240) (.leaf 0))))) (.node (.node (.node (.node (.leaf 982340) (.leaf 678833))
  (.node (.leaf 60139) (.leaf 0))) (.node (.node (.leaf 77610) (.leaf 0)) (.node (.leaf 161102)
  (.leaf 0)))) (.node (.node (.node (.leaf 73366) (.leaf 0)) (.node (.leaf 749968) (.leaf 0)))
  (.node (.node (.leaf 68051) (.leaf 0)) (.node (.leaf 483355) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 76617) (.leaf 217673)) (.node (.leaf 170019) (.leaf 0))) (.node (.node
  (.leaf 712694) (.leaf 0)) (.node (.leaf 303602) (.leaf 0)))) (.node (.node (.node (.leaf 126032)
  (.leaf 1117432)) (.node (.leaf 532162) (.leaf 0))) (.node (.node (.leaf 1653236) (.leaf 0))
  (.node (.leaf 959521) (.leaf 0))))) (.node (.node (.node (.node (.leaf 871814) (.leaf 129538))
  (.node (.leaf 101085) (.leaf 0))) (.node (.node (.leaf 2146694) (.leaf 0)) (.node (.leaf 119878)
  (.leaf 0)))) (.node (.node (.node (.leaf 190611) (.leaf 0)) (.node (.leaf 50291) (.leaf 0)))
  (.node (.node (.leaf 504091) (.leaf 0)) (.node (.leaf 274996) (.leaf 0))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 313788) (.leaf 81378)) (.node (.leaf 470590)
  (.leaf 0))) (.node (.node (.leaf 228940) (.leaf 0)) (.node (.leaf 698067) (.leaf 0)))) (.node
  (.node (.node (.leaf 156017) (.leaf 180933)) (.node (.leaf 34038) (.leaf 0))) (.node (.node
  (.leaf 133061) (.leaf 0)) (.node (.leaf 138335) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  273999) (.leaf 4102447)) (.node (.leaf 160806) (.leaf 0))) (.node (.node (.leaf 64244) (.leaf
  0)) (.node (.leaf 305992) (.leaf 0)))) (.node (.node (.node (.leaf 85894) (.leaf 1301981))
  (.node (.leaf 69674) (.leaf 0))) (.node (.node (.leaf 746700) (.leaf 0)) (.node (.leaf 198328)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 88326) (.leaf 392210)) (.node (.leaf
  1275232) (.leaf 0))) (.node (.node (.leaf 221567) (.leaf 0)) (.node (.leaf 641623) (.leaf 0))))
  (.node (.node (.node (.leaf 71395) (.leaf 1036816)) (.node (.leaf 152497) (.leaf 0))) (.node
  (.node (.leaf 458181) (.leaf 0)) (.node (.leaf 180731) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 196764) (.leaf 650967)) (.node (.leaf 52817) (.leaf 0))) (.node (.node (.leaf 90797)
  (.leaf 0)) (.node (.leaf 169871) (.leaf 0)))) (.node (.node (.node (.leaf 93771) (.leaf 0))
  (.node (.leaf 41880) (.leaf 0))) (.node (.node (.leaf 2428015) (.leaf 0)) (.node (.leaf 128928)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 210084) (.leaf 108885)) (.node
  (.leaf 122656) (.leaf 0))) (.node (.node (.leaf 704531) (.leaf 0)) (.node (.leaf 780435) (.leaf
  0)))) (.node (.node (.node (.leaf 163228) (.leaf 381128)) (.node (.leaf 66485) (.leaf 0)))
  (.node (.node (.leaf 1877345) (.leaf 0)) (.node (.leaf 1258348) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 1246971) (.leaf 395965)) (.node (.leaf 30303) (.leaf 0))) (.node (.node
  (.leaf 104473) (.leaf 0)) (.node (.leaf 429148) (.leaf 0)))) (.node (.node (.node (.leaf 52124)
  (.leaf 0)) (.node (.leaf 126974) (.leaf 0))) (.node (.node (.leaf 59475) (.leaf 0)) (.node
  (.leaf 1507496) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 326509) (.leaf 194061))
  (.node (.leaf 46959) (.leaf 0))) (.node (.node (.leaf 136551) (.leaf 0)) (.node (.leaf 655630)
  (.leaf 0)))) (.node (.node (.node (.leaf 809045) (.leaf 663427)) (.node (.leaf 393003) (.leaf
  0))) (.node (.node (.leaf 94551) (.leaf 0)) (.node (.leaf 942730) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 327230) (.leaf 474661)) (.node (.leaf 249714) (.leaf 0))) (.node (.node
  (.leaf 436750) (.leaf 0)) (.node (.leaf 186426) (.leaf 0)))) (.node (.node (.node (.leaf 220421)
  (.leaf 0)) (.node (.leaf 134400) (.leaf 0))) (.node (.node (.leaf 231012) (.leaf 0)) (.node
  (.leaf 129255) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1160397)
  (.leaf 73220)) (.node (.leaf 176169) (.leaf 0))) (.node (.node (.leaf 1375353) (.leaf 0)) (.node
  (.leaf 53913) (.leaf 0)))) (.node (.node (.node (.leaf 219662) (.leaf 774444)) (.node (.leaf
  53545) (.leaf 0))) (.node (.node (.leaf 516838) (.leaf 0)) (.node (.leaf 607271) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 59355) (.leaf 391313)) (.node (.leaf 78610) (.leaf 0)))
  (.node (.node (.leaf 2813960) (.leaf 0)) (.node (.leaf 197355) (.leaf 0)))) (.node (.node (.node
  (.leaf 63206) (.leaf 88203188)) (.node (.leaf 120927) (.leaf 0))) (.node (.node (.leaf 83726)
  (.leaf 0)) (.node (.leaf 108136) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  1138173) (.leaf 152781)) (.node (.leaf 206131) (.leaf 0))) (.node (.node (.leaf 580750) (.leaf
  0)) (.node (.leaf 180860) (.leaf 0)))) (.node (.node (.node (.leaf 44578) (.leaf 2173233))
  (.node (.leaf 101909) (.leaf 0))) (.node (.node (.leaf 121770) (.leaf 0)) (.node (.leaf 1285419)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 107491) (.leaf 7831612)) (.node (.leaf 70041)
  (.leaf 0))) (.node (.node (.leaf 999195) (.leaf 0)) (.node (.leaf 176160) (.leaf 0)))) (.node
  (.node (.node (.leaf 187315) (.leaf 0)) (.node (.leaf 200597) (.leaf 0))) (.node (.node (.leaf
  52100) (.leaf 0)) (.node (.leaf 138815) (.leaf 0))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 1134569) (.leaf 181613)) (.node (.leaf 475151) (.leaf 0))) (.node (.node (.leaf
  170066) (.leaf 0)) (.node (.leaf 135774) (.leaf 0)))) (.node (.node (.node (.leaf 90294) (.leaf
  540951)) (.node (.leaf 119765) (.leaf 0))) (.node (.node (.leaf 1720613) (.leaf 0)) (.node
  (.leaf 1016920) (.leaf 0))))) (.node (.node (.node (.node (.leaf 202741) (.leaf 109318)) (.node
  (.leaf 42449) (.leaf 0))) (.node (.node (.leaf 66895) (.leaf 0)) (.node (.leaf 226330) (.leaf
  0)))) (.node (.node (.node (.leaf 36394) (.leaf 0)) (.node (.leaf 901213) (.leaf 0))) (.node
  (.node (.leaf 93118) (.leaf 0)) (.node (.leaf 209140) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 192405) (.leaf 147156)) (.node (.leaf 195303) (.leaf 0))) (.node (.node (.leaf
  311626) (.leaf 0)) (.node (.leaf 709450) (.leaf 0)))) (.node (.node (.node (.leaf 300880) (.leaf
  616408)) (.node (.leaf 221657) (.leaf 0))) (.node (.node (.leaf 374137) (.leaf 0)) (.node (.leaf
  2027313) (.leaf 0))))) (.node (.node (.node (.node (.leaf 640540) (.leaf 233684)) (.node (.leaf
  648105) (.leaf 0))) (.node (.node (.leaf 110868) (.leaf 0)) (.node (.leaf 90690) (.leaf 0))))
  (.node (.node (.node (.leaf 53277) (.leaf 0)) (.node (.leaf 209171) (.leaf 0))) (.node (.node
  (.leaf 101052) (.leaf 0)) (.node (.leaf 153554) (.leaf 0)))))))))

/-- Certificate definition `vCertSub00_2`. -/
def vCertSub00_2 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 5635862) (.leaf 75075))
  (.node (.leaf 508194) (.leaf 0))) (.node (.node (.leaf 207095) (.leaf 0)) (.node (.leaf 83239)
  (.leaf 0)))) (.node (.node (.node (.leaf 130199) (.leaf 924059)) (.node (.leaf 114378) (.leaf
  0))) (.node (.node (.leaf 430066) (.leaf 0)) (.node (.leaf 96746) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 61452) (.leaf 308773)) (.node (.leaf 2689455) (.leaf 0))) (.node (.node
  (.leaf 126961) (.leaf 0)) (.node (.leaf 319413) (.leaf 0)))) (.node (.node (.node (.leaf 57367)
  (.leaf 1397297)) (.node (.leaf 44084) (.leaf 0))) (.node (.node (.leaf 235477) (.leaf 0)) (.node
  (.leaf 706523) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 142203) (.leaf 60868))
  (.node (.leaf 2105541) (.leaf 0))) (.node (.node (.leaf 666355) (.leaf 0)) (.node (.leaf 236001)
  (.leaf 0)))) (.node (.node (.node (.leaf 60436) (.leaf 3332652)) (.node (.leaf 96106) (.leaf
  0))) (.node (.node (.leaf 189138) (.leaf 0)) (.node (.leaf 97826) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 113176) (.leaf 348705)) (.node (.leaf 100626) (.leaf 0))) (.node (.node
  (.leaf 110154) (.leaf 0)) (.node (.leaf 543032) (.leaf 0)))) (.node (.node (.node (.leaf 108601)
  (.leaf 0)) (.node (.leaf 71215) (.leaf 0))) (.node (.node (.leaf 146620) (.leaf 0)) (.node
  (.leaf 268678) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 201991) (.leaf
  63900)) (.node (.leaf 95539) (.leaf 0))) (.node (.node (.leaf 2056313) (.leaf 0)) (.node (.leaf
  242026) (.leaf 0)))) (.node (.node (.node (.leaf 443166) (.leaf 566980)) (.node (.leaf 85130)
  (.leaf 0))) (.node (.node (.leaf 910045) (.leaf 0)) (.node (.leaf 537643) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 1887758) (.leaf 316097)) (.node (.leaf 71451) (.leaf 0))) (.node
  (.node (.leaf 94085) (.leaf 0)) (.node (.leaf 155733) (.leaf 0)))) (.node (.node (.node (.leaf
  84535) (.leaf 0)) (.node (.leaf 108356) (.leaf 0))) (.node (.node (.leaf 86340) (.leaf 0))
  (.node (.leaf 1179182) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 272404) (.leaf
  312614)) (.node (.leaf 70910) (.leaf 0))) (.node (.node (.leaf 386506) (.leaf 0)) (.node (.leaf
  1164481) (.leaf 0)))) (.node (.node (.node (.leaf 187914) (.leaf 1428411)) (.node (.leaf 148108)
  (.leaf 0))) (.node (.node (.leaf 340863) (.leaf 0)) (.node (.leaf 2439202) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 254235) (.leaf 552958)) (.node (.leaf 25138) (.leaf 0))) (.node
  (.node (.leaf 1099546) (.leaf 0)) (.node (.leaf 631802) (.leaf 0)))) (.node (.node (.node (.leaf
  53572) (.leaf 0)) (.node (.leaf 61088) (.leaf 0))) (.node (.node (.leaf 111837) (.leaf 0))
  (.node (.leaf 329571) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  1443482) (.leaf 358735)) (.node (.leaf 139105) (.leaf 0))) (.node (.node (.leaf 129109) (.leaf
  0)) (.node (.leaf 97800) (.leaf 0)))) (.node (.node (.node (.leaf 1863864) (.leaf 945645))
  (.node (.leaf 111529) (.leaf 0))) (.node (.node (.leaf 192911) (.leaf 0)) (.node (.leaf 195192)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 101962) (.leaf 1111345)) (.node (.leaf 49771)
  (.leaf 0))) (.node (.node (.leaf 1465076) (.leaf 0)) (.node (.leaf 194270) (.leaf 0)))) (.node
  (.node (.node (.leaf 33915) (.leaf 10169536)) (.node (.leaf 63534) (.leaf 0))) (.node (.node
  (.leaf 138583) (.leaf 0)) (.node (.leaf 231731) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 730441) (.leaf 87376)) (.node (.leaf 102601) (.leaf 0))) (.node (.node (.leaf
  417489) (.leaf 0)) (.node (.leaf 176130) (.leaf 0)))) (.node (.node (.node (.leaf 72154) (.leaf
  1833004)) (.node (.leaf 89063) (.leaf 0))) (.node (.node (.leaf 2193935) (.leaf 0)) (.node
  (.leaf 299941) (.leaf 0))))) (.node (.node (.node (.node (.leaf 309473) (.leaf 1048364)) (.node
  (.leaf 130217) (.leaf 0))) (.node (.node (.leaf 618327) (.leaf 0)) (.node (.leaf 222101) (.leaf
  0)))) (.node (.node (.node (.leaf 94363) (.leaf 0)) (.node (.leaf 57225) (.leaf 0))) (.node
  (.node (.leaf 134122) (.leaf 0)) (.node (.leaf 475806) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 148408) (.leaf 779435)) (.node (.leaf 244307) (.leaf 0))) (.node
  (.node (.leaf 213561) (.leaf 0)) (.node (.leaf 999330) (.leaf 0)))) (.node (.node (.node (.leaf
  184751) (.leaf 324839)) (.node (.leaf 63124) (.leaf 0))) (.node (.node (.leaf 2428402) (.leaf
  0)) (.node (.leaf 488924) (.leaf 0))))) (.node (.node (.node (.node (.leaf 166646) (.leaf
  205127)) (.node (.leaf 35904) (.leaf 0))) (.node (.node (.leaf 91801) (.leaf 0)) (.node (.leaf
  183907) (.leaf 0)))) (.node (.node (.node (.leaf 64855) (.leaf 0)) (.node (.leaf 7377454) (.leaf
  0))) (.node (.node (.leaf 72848) (.leaf 0)) (.node (.leaf 89634) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 115540) (.leaf 221782)) (.node (.leaf 55970) (.leaf 0))) (.node
  (.node (.leaf 168996) (.leaf 0)) (.node (.leaf 1365926) (.leaf 0)))) (.node (.node (.node (.leaf
  229683) (.leaf 282225)) (.node (.leaf 263277) (.leaf 0))) (.node (.node (.leaf 402955) (.leaf
  0)) (.node (.leaf 1255551) (.leaf 0))))) (.node (.node (.node (.node (.leaf 202859) (.leaf
  200807)) (.node (.leaf 64287) (.leaf 0))) (.node (.node (.leaf 158447) (.leaf 0)) (.node (.leaf
  62112) (.leaf 0)))) (.node (.node (.node (.leaf 42168) (.leaf 0)) (.node (.leaf 365611) (.leaf
  0))) (.node (.node (.leaf 500951) (.leaf 0)) (.node (.leaf 323436) (.leaf 0))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 6740431) (.leaf 81838)) (.node (.leaf
  158608) (.leaf 0))) (.node (.node (.leaf 107890) (.leaf 0)) (.node (.leaf 268442) (.leaf 0))))
  (.node (.node (.node (.leaf 260049) (.leaf 282622)) (.node (.leaf 54983) (.leaf 0))) (.node
  (.node (.leaf 80440) (.leaf 0)) (.node (.leaf 1240928) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 104024) (.leaf 1608853)) (.node (.leaf 143088) (.leaf 0))) (.node (.node (.leaf 214408)
  (.leaf 0)) (.node (.leaf 680227) (.leaf 0)))) (.node (.node (.node (.leaf 173712) (.leaf
  1137629)) (.node (.leaf 112482) (.leaf 0))) (.node (.node (.leaf 478281) (.leaf 0)) (.node
  (.leaf 238925) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 482255) (.leaf 110903))
  (.node (.leaf 922859) (.leaf 0))) (.node (.node (.leaf 299310) (.leaf 0)) (.node (.leaf 907945)
  (.leaf 0)))) (.node (.node (.node (.leaf 64870) (.leaf 978435)) (.node (.leaf 65404) (.leaf 0)))
  (.node (.node (.leaf 397798) (.leaf 0)) (.node (.leaf 144720) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 247359) (.leaf 1663708)) (.node (.leaf 90174) (.leaf 0))) (.node (.node (.leaf
  74486) (.leaf 0)) (.node (.leaf 1155827) (.leaf 0)))) (.node (.node (.node (.leaf 201768) (.leaf
  0)) (.node (.leaf 39172) (.leaf 0))) (.node (.node (.leaf 139945) (.leaf 0)) (.node (.leaf
  163209) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 564238) (.leaf 166831))
  (.node (.leaf 349536) (.leaf 0))) (.node (.node (.leaf 478153) (.leaf 0)) (.node (.leaf 201033)
  (.leaf 0)))) (.node (.node (.node (.leaf 173977) (.leaf 149413)) (.node (.leaf 37039) (.leaf
  0))) (.node (.node (.leaf 12392055) (.leaf 0)) (.node (.leaf 148741) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 70961) (.leaf 985172)) (.node (.leaf 115041) (.leaf 0))) (.node (.node
  (.leaf 110337) (.leaf 0)) (.node (.leaf 266146) (.leaf 0)))) (.node (.node (.node (.leaf 164625)
  (.leaf 0)) (.node (.leaf 323466) (.leaf 0))) (.node (.node (.leaf 211746) (.leaf 0)) (.node
  (.leaf 318281) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 65363) (.leaf 167978))
  (.node (.leaf 34391) (.leaf 0))) (.node (.node (.leaf 163065) (.leaf 0)) (.node (.leaf 1550877)
  (.leaf 0)))) (.node (.node (.node (.leaf 445166) (.leaf 859152)) (.node (.leaf 233679) (.leaf
  0))) (.node (.node (.leaf 879233) (.leaf 0)) (.node (.leaf 149441) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 88560) (.leaf 505373)) (.node (.leaf 66078) (.leaf 0))) (.node (.node
  (.leaf 251705) (.leaf 0)) (.node (.leaf 77278) (.leaf 0)))) (.node (.node (.node (.leaf 79416)
  (.leaf 0)) (.node (.leaf 389581) (.leaf 0))) (.node (.node (.leaf 1583561) (.leaf 0)) (.node
  (.leaf 215978) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 199965)
  (.leaf 51517)) (.node (.leaf 68919) (.leaf 0))) (.node (.node (.leaf 99371) (.leaf 0)) (.node
  (.leaf 45484) (.leaf 0)))) (.node (.node (.node (.leaf 213123) (.leaf 135471)) (.node (.leaf
  2231017) (.leaf 0))) (.node (.node (.leaf 792980) (.leaf 0)) (.node (.leaf 288129) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 290201) (.leaf 545220)) (.node (.leaf 87209) (.leaf 0)))
  (.node (.node (.leaf 350839) (.leaf 0)) (.node (.leaf 212949) (.leaf 0)))) (.node (.node (.node
  (.leaf 127885) (.leaf 39893195)) (.node (.leaf 109095) (.leaf 0))) (.node (.node (.leaf 120516)
  (.leaf 0)) (.node (.leaf 487725) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  1598680) (.leaf 69204)) (.node (.leaf 244548) (.leaf 0))) (.node (.node (.leaf 110488) (.leaf
  0)) (.node (.leaf 664803) (.leaf 0)))) (.node (.node (.node (.leaf 75294) (.leaf 1204501))
  (.node (.leaf 1763037) (.leaf 0))) (.node (.node (.leaf 164898) (.leaf 0)) (.node (.leaf 478829)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 149675) (.leaf 228901)) (.node (.leaf 211059)
  (.leaf 0))) (.node (.node (.leaf 2333326) (.leaf 0)) (.node (.leaf 160359) (.leaf 0)))) (.node
  (.node (.node (.leaf 39623) (.leaf 0)) (.node (.leaf 136631) (.leaf 0))) (.node (.node (.leaf
  106234) (.leaf 0)) (.node (.leaf 138958) (.leaf 0))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 279503) (.leaf 768981)) (.node (.leaf 279667) (.leaf 0))) (.node (.node (.leaf
  441663) (.leaf 0)) (.node (.leaf 209566) (.leaf 0)))) (.node (.node (.node (.leaf 114095) (.leaf
  447342)) (.node (.leaf 210266) (.leaf 0))) (.node (.node (.leaf 991957) (.leaf 0)) (.node (.leaf
  378201) (.leaf 0))))) (.node (.node (.node (.node (.leaf 209502) (.leaf 1206329)) (.node (.leaf
  38048) (.leaf 0))) (.node (.node (.leaf 125534) (.leaf 0)) (.node (.leaf 566169) (.leaf 0))))
  (.node (.node (.node (.leaf 148550) (.leaf 0)) (.node (.leaf 67991) (.leaf 0))) (.node (.node
  (.leaf 126605) (.leaf 0)) (.node (.leaf 131501) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 864559) (.leaf 615956)) (.node (.leaf 41444) (.leaf 0))) (.node (.node (.leaf
  181768) (.leaf 0)) (.node (.leaf 565024) (.leaf 0)))) (.node (.node (.node (.leaf 725764) (.leaf
  330820)) (.node (.leaf 51874) (.leaf 0))) (.node (.node (.leaf 503864) (.leaf 0)) (.node (.leaf
  2593329) (.leaf 0))))) (.node (.node (.node (.node (.leaf 376363) (.leaf 713060)) (.node (.leaf
  512343) (.leaf 0))) (.node (.node (.leaf 336675) (.leaf 0)) (.node (.leaf 66988) (.leaf 0))))
  (.node (.node (.node (.leaf 1569851) (.leaf 0)) (.node (.leaf 77677) (.leaf 0))) (.node (.node
  (.leaf 115745) (.leaf 0)) (.node (.leaf 95470) (.leaf 0)))))))))

/-- Certificate definition `vCertSub00_3`. -/
def vCertSub00_3 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1903853) (.leaf 87824))
  (.node (.leaf 269274) (.leaf 0))) (.node (.node (.leaf 79721) (.leaf 0)) (.node (.leaf 172257)
  (.leaf 0)))) (.node (.node (.node (.leaf 221967) (.leaf 577920)) (.node (.leaf 146100) (.leaf
  0))) (.node (.node (.leaf 369478) (.leaf 0)) (.node (.leaf 76479) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 86497) (.leaf 370547)) (.node (.leaf 46199) (.leaf 0))) (.node (.node
  (.leaf 140220) (.leaf 0)) (.node (.leaf 438290) (.leaf 0)))) (.node (.node (.node (.leaf 30909)
  (.leaf 1573257)) (.node (.leaf 169512) (.leaf 0))) (.node (.node (.leaf 828561) (.leaf 0))
  (.node (.leaf 384187) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 428064) (.leaf
  88964)) (.node (.leaf 1954480) (.leaf 0))) (.node (.node (.leaf 128092) (.leaf 0)) (.node (.leaf
  120459) (.leaf 0)))) (.node (.node (.node (.leaf 114284) (.leaf 710926)) (.node (.leaf 313844)
  (.leaf 0))) (.node (.node (.leaf 809151) (.leaf 0)) (.node (.leaf 242609) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 169624) (.leaf 662190)) (.node (.leaf 71089) (.leaf 0))) (.node
  (.node (.leaf 93818) (.leaf 0)) (.node (.leaf 383332) (.leaf 0)))) (.node (.node (.node (.leaf
  86605) (.leaf 0)) (.node (.leaf 1399173) (.leaf 0))) (.node (.node (.leaf 83057) (.leaf 0))
  (.node (.leaf 216025) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 387130)
  (.leaf 294187)) (.node (.leaf 483424) (.leaf 0))) (.node (.node (.leaf 3123553) (.leaf 0))
  (.node (.leaf 83824) (.leaf 0)))) (.node (.node (.node (.leaf 132425) (.leaf 1204300)) (.node
  (.leaf 44748) (.leaf 0))) (.node (.node (.leaf 203148) (.leaf 0)) (.node (.leaf 511407) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 96837) (.leaf 2600842)) (.node (.leaf 89758) (.leaf
  0))) (.node (.node (.leaf 168502) (.leaf 0)) (.node (.leaf 1114912) (.leaf 0)))) (.node (.node
  (.node (.leaf 118907) (.leaf 0)) (.node (.leaf 70246) (.leaf 0))) (.node (.node (.leaf 99721)
  (.leaf 0)) (.node (.leaf 191178) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  131080) (.leaf 110074)) (.node (.leaf 182105) (.leaf 0))) (.node (.node (.leaf 675834) (.leaf
  0)) (.node (.leaf 3346466) (.leaf 0)))) (.node (.node (.node (.leaf 147642) (.leaf 766354))
  (.node (.leaf 86463) (.leaf 0))) (.node (.node (.leaf 391826) (.leaf 0)) (.node (.leaf 595202)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 65977) (.leaf 72036259)) (.node (.leaf 46340)
  (.leaf 0))) (.node (.node (.leaf 289089) (.leaf 0)) (.node (.leaf 191690) (.leaf 0)))) (.node
  (.node (.node (.leaf 3080503) (.leaf 0)) (.node (.leaf 43053) (.leaf 0))) (.node (.node (.leaf
  98849) (.leaf 0)) (.node (.leaf 66430) (.leaf 0)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 311799) (.leaf 219645)) (.node (.leaf 329308) (.leaf 0))) (.node (.node
  (.leaf 112825) (.leaf 0)) (.node (.leaf 416726) (.leaf 0)))) (.node (.node (.node (.leaf 129411)
  (.leaf 146107)) (.node (.leaf 54770) (.leaf 0))) (.node (.node (.leaf 2751790) (.leaf 0)) (.node
  (.leaf 110659) (.leaf 0))))) (.node (.node (.node (.node (.leaf 82394) (.leaf 889986)) (.node
  (.leaf 79642) (.leaf 0))) (.node (.node (.leaf 161938) (.leaf 0)) (.node (.leaf 132580) (.leaf
  0)))) (.node (.node (.node (.leaf 155391) (.leaf 2976512)) (.node (.leaf 185628) (.leaf 0)))
  (.node (.node (.leaf 579072) (.leaf 0)) (.node (.leaf 383222) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 163105) (.leaf 191654)) (.node (.leaf 117594) (.leaf 0))) (.node
  (.node (.leaf 175840) (.leaf 0)) (.node (.leaf 920138) (.leaf 0)))) (.node (.node (.node (.leaf
  145691) (.leaf 1804989)) (.node (.leaf 1276693) (.leaf 0))) (.node (.node (.leaf 181384) (.leaf
  0)) (.node (.leaf 221620) (.leaf 0))))) (.node (.node (.node (.node (.leaf 101327) (.leaf
  225009)) (.node (.leaf 27958) (.leaf 0))) (.node (.node (.leaf 146506) (.leaf 0)) (.node (.leaf
  64608) (.leaf 0)))) (.node (.node (.node (.leaf 58603) (.leaf 0)) (.node (.leaf 71019) (.leaf
  0))) (.node (.node (.leaf 1210781) (.leaf 0)) (.node (.leaf 303835) (.leaf 0))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 1477805) (.leaf 98043)) (.node (.leaf 163306) (.leaf
  0))) (.node (.node (.leaf 318288) (.leaf 0)) (.node (.leaf 94550) (.leaf 0)))) (.node (.node
  (.node (.leaf 86528) (.leaf 431687)) (.node (.leaf 133311) (.leaf 0))) (.node (.node (.leaf
  2239349) (.leaf 0)) (.node (.leaf 1601133) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  9461641) (.leaf 206265)) (.node (.leaf 53102) (.leaf 0))) (.node (.node (.leaf 82488) (.leaf 0))
  (.node (.leaf 151941) (.leaf 0)))) (.node (.node (.node (.leaf 43614) (.leaf 0)) (.node (.leaf
  123925) (.leaf 0))) (.node (.node (.leaf 80783) (.leaf 0)) (.node (.leaf 883280) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 552179) (.leaf 340954)) (.node (.leaf 37185) (.leaf
  0))) (.node (.node (.leaf 707154) (.leaf 0)) (.node (.leaf 535603) (.leaf 0)))) (.node (.node
  (.node (.leaf 79756) (.leaf 965893)) (.node (.leaf 140117) (.leaf 0))) (.node (.node (.leaf
  128344) (.leaf 0)) (.node (.leaf 1822380) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  431482) (.leaf 181194)) (.node (.leaf 186690) (.leaf 0))) (.node (.node (.leaf 498002) (.leaf
  0)) (.node (.leaf 922171) (.leaf 0)))) (.node (.node (.node (.leaf 63034) (.leaf 0)) (.node
  (.leaf 75626) (.leaf 0))) (.node (.node (.leaf 130976) (.leaf 0)) (.node (.leaf 123360) (.leaf
  0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1056215) (.leaf
  408344)) (.node (.leaf 90820) (.leaf 0))) (.node (.node (.leaf 270654) (.leaf 0)) (.node (.leaf
  923405) (.leaf 0)))) (.node (.node (.node (.leaf 2809789) (.leaf 130605)) (.node (.leaf 57119)
  (.leaf 0))) (.node (.node (.leaf 177678) (.leaf 0)) (.node (.leaf 74931) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 197312) (.leaf 1660520)) (.node (.leaf 33790) (.leaf 0))) (.node
  (.node (.leaf 130386) (.leaf 0)) (.node (.leaf 202505) (.leaf 0)))) (.node (.node (.node (.leaf
  256867) (.leaf 848085)) (.node (.leaf 96240) (.leaf 0))) (.node (.node (.leaf 1743991) (.leaf
  0)) (.node (.leaf 1009839) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 74789)
  (.leaf 4037019)) (.node (.leaf 91236) (.leaf 0))) (.node (.node (.leaf 86580) (.leaf 0)) (.node
  (.leaf 115661) (.leaf 0)))) (.node (.node (.node (.leaf 2940677) (.leaf 590645)) (.node (.leaf
  150864) (.leaf 0))) (.node (.node (.leaf 675442) (.leaf 0)) (.node (.leaf 137201) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 179540) (.leaf 430844)) (.node (.leaf 108292) (.leaf 0)))
  (.node (.node (.leaf 131052) (.leaf 0)) (.node (.leaf 251230) (.leaf 0)))) (.node (.node (.node
  (.leaf 103517) (.leaf 0)) (.node (.leaf 202906) (.leaf 0))) (.node (.node (.leaf 294080) (.leaf
  0)) (.node (.leaf 1120535) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf
  319295) (.leaf 174598)) (.node (.leaf 300844) (.leaf 0))) (.node (.node (.leaf 392745) (.leaf
  0)) (.node (.leaf 184943) (.leaf 0)))) (.node (.node (.node (.leaf 287982) (.leaf 410559))
  (.node (.leaf 83750) (.leaf 0))) (.node (.node (.leaf 1094204) (.leaf 0)) (.node (.leaf 499457)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 92972) (.leaf 138773)) (.node (.leaf 123008)
  (.leaf 0))) (.node (.node (.leaf 141462) (.leaf 0)) (.node (.leaf 703106) (.leaf 0)))) (.node
  (.node (.node (.leaf 46286) (.leaf 0)) (.node (.leaf 127463) (.leaf 0))) (.node (.node (.leaf
  110549) (.leaf 0)) (.node (.leaf 100964) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 119928) (.leaf 111622)) (.node (.leaf 1414825) (.leaf 0))) (.node (.node (.leaf 152848)
  (.leaf 0)) (.node (.leaf 650468) (.leaf 0)))) (.node (.node (.node (.leaf 629747) (.leaf
  467969)) (.node (.leaf 230191) (.leaf 0))) (.node (.node (.leaf 282158) (.leaf 0)) (.node (.leaf
  197944) (.leaf 0))))) (.node (.node (.node (.node (.leaf 75560) (.leaf 904617)) (.node (.leaf
  599719) (.leaf 0))) (.node (.node (.leaf 662256) (.leaf 0)) (.node (.leaf 152623) (.leaf 0))))
  (.node (.node (.node (.leaf 47264) (.leaf 0)) (.node (.leaf 616789) (.leaf 0))) (.node (.node
  (.leaf 137024) (.leaf 0)) (.node (.leaf 64858) (.leaf 0)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.leaf 1631599) (.leaf 70204)) (.node (.leaf 227532) (.leaf 0))) (.node
  (.node (.leaf 986163) (.leaf 0)) (.node (.leaf 288371) (.leaf 0)))) (.node (.node (.node (.leaf
  93552) (.leaf 85133)) (.node (.leaf 48658) (.leaf 0))) (.node (.node (.leaf 469756) (.leaf 0))
  (.node (.leaf 1165593) (.leaf 0))))) (.node (.node (.node (.node (.leaf 55414) (.leaf 689991))
  (.node (.leaf 169629) (.leaf 0))) (.node (.node (.leaf 159661) (.leaf 0)) (.node (.leaf 701564)
  (.leaf 0)))) (.node (.node (.node (.leaf 107993) (.leaf 0)) (.node (.leaf 161615) (.leaf 0)))
  (.node (.node (.leaf 69041) (.leaf 0)) (.node (.leaf 230806) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 431180) (.leaf 146290)) (.node (.leaf 96490) (.leaf 0))) (.node (.node
  (.leaf 191671) (.leaf 0)) (.node (.leaf 3699426) (.leaf 0)))) (.node (.node (.node (.leaf 71824)
  (.leaf 884052)) (.node (.leaf 164233) (.leaf 0))) (.node (.node (.leaf 73352) (.leaf 0)) (.node
  (.leaf 392784) (.leaf 0))))) (.node (.node (.node (.node (.leaf 172804) (.leaf 1112447)) (.node
  (.leaf 140258) (.leaf 0))) (.node (.node (.leaf 578383) (.leaf 0)) (.node (.leaf 154539) (.leaf
  0)))) (.node (.node (.node (.leaf 166154) (.leaf 0)) (.node (.leaf 74385) (.leaf 0))) (.node
  (.node (.leaf 173162) (.leaf 0)) (.node (.leaf 187031) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 350741) (.leaf 57545)) (.node (.leaf 329730) (.leaf 0))) (.node
  (.node (.leaf 511109) (.leaf 0)) (.node (.leaf 374569) (.leaf 0)))) (.node (.node (.node (.leaf
  50329) (.leaf 646144)) (.node (.leaf 125878) (.leaf 0))) (.node (.node (.leaf 10383488) (.leaf
  0)) (.node (.leaf 373076) (.leaf 0))))) (.node (.node (.node (.node (.leaf 544656) (.leaf
  173629)) (.node (.leaf 133489) (.leaf 0))) (.node (.node (.leaf 236989) (.leaf 0)) (.node (.leaf
  139310) (.leaf 0)))) (.node (.node (.node (.leaf 140257) (.leaf 0)) (.node (.leaf 51682) (.leaf
  0))) (.node (.node (.leaf 98588) (.leaf 0)) (.node (.leaf 451910) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 541252) (.leaf 185927)) (.node (.leaf 69722) (.leaf 0))) (.node
  (.node (.leaf 2079738) (.leaf 0)) (.node (.leaf 424659) (.leaf 0)))) (.node (.node (.node (.leaf
  80336) (.leaf 30962214)) (.node (.leaf 59537) (.leaf 0))) (.node (.node (.leaf 211663) (.leaf
  0)) (.node (.leaf 758870) (.leaf 0))))) (.node (.node (.node (.node (.leaf 366375) (.leaf
  312146)) (.node (.leaf 354564) (.leaf 0))) (.node (.node (.leaf 1016923) (.leaf 0)) (.node
  (.leaf 88611) (.leaf 0)))) (.node (.node (.node (.leaf 39021) (.leaf 0)) (.node (.leaf 42025)
  (.leaf 0))) (.node (.node (.leaf 117630) (.leaf 0)) (.node (.leaf 131436) (.leaf 0)))))))))

/-- Certificate definition `vCertSub00_4`. -/
def vCertSub00_4 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 6717789) (.leaf 48526))
  (.node (.leaf 209827) (.leaf 0))) (.node (.node (.leaf 337868) (.leaf 0)) (.node (.leaf 53792)
  (.leaf 0)))) (.node (.node (.node (.leaf 163357) (.leaf 1649648)) (.node (.leaf 74972) (.leaf
  0))) (.node (.node (.leaf 424920) (.leaf 0)) (.node (.leaf 411456) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 120470) (.leaf 602153)) (.node (.leaf 275337) (.leaf 0))) (.node (.node
  (.leaf 1328919) (.leaf 0)) (.node (.leaf 443315) (.leaf 0)))) (.node (.node (.node (.leaf
  167729) (.leaf 3325826)) (.node (.leaf 33461) (.leaf 0))) (.node (.node (.leaf 347529) (.leaf
  0)) (.node (.leaf 945947) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 313565)
  (.leaf 101478)) (.node (.leaf 563535) (.leaf 0))) (.node (.node (.leaf 7052251) (.leaf 0))
  (.node (.leaf 100280) (.leaf 0)))) (.node (.node (.node (.leaf 36117) (.leaf 16347165)) (.node
  (.leaf 59542) (.leaf 0))) (.node (.node (.leaf 206562) (.leaf 0)) (.node (.leaf 120767) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 228590) (.leaf 1285069)) (.node (.leaf 341920) (.leaf
  0))) (.node (.node (.leaf 92765) (.leaf 0)) (.node (.leaf 1491121) (.leaf 0)))) (.node (.node
  (.node (.leaf 92397) (.leaf 0)) (.node (.leaf 179301) (.leaf 0))) (.node (.node (.leaf 84103)
  (.leaf 0)) (.node (.leaf 382359) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 298525) (.leaf 144698)) (.node (.leaf 83060) (.leaf 0))) (.node (.node (.leaf 1122923)
  (.leaf 0)) (.node (.leaf 250836) (.leaf 0)))) (.node (.node (.node (.leaf 124269) (.leaf
  176769)) (.node (.leaf 68505) (.leaf 0))) (.node (.node (.leaf 637490) (.leaf 0)) (.node (.leaf
  816036) (.leaf 0))))) (.node (.node (.node (.node (.leaf 163163) (.leaf 345696)) (.node (.leaf
  163960) (.leaf 0))) (.node (.node (.leaf 99656) (.leaf 0)) (.node (.leaf 135447) (.leaf 0))))
  (.node (.node (.node (.leaf 39805) (.leaf 0)) (.node (.leaf 274593) (.leaf 0))) (.node (.node
  (.leaf 152672) (.leaf 0)) (.node (.leaf 258279) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 141558) (.leaf 119310)) (.node (.leaf 101472) (.leaf 0))) (.node (.node (.leaf
  472837) (.leaf 0)) (.node (.leaf 739659) (.leaf 0)))) (.node (.node (.node (.leaf 108258) (.leaf
  762287)) (.node (.leaf 725383) (.leaf 0))) (.node (.node (.leaf 181106) (.leaf 0)) (.node (.leaf
  290259) (.leaf 0))))) (.node (.node (.node (.node (.leaf 136280) (.leaf 469147)) (.node (.leaf
  40330) (.leaf 0))) (.node (.node (.leaf 286166) (.leaf 0)) (.node (.leaf 503633) (.leaf 0))))
  (.node (.node (.node (.leaf 55609) (.leaf 0)) (.node (.leaf 581740) (.leaf 0))) (.node (.node
  (.leaf 232752) (.leaf 0)) (.node (.leaf 162973) (.leaf 0)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.leaf 475614) (.leaf 463908)) (.node (.leaf 71693) (.leaf 0))) (.node
  (.node (.leaf 118171) (.leaf 0)) (.node (.leaf 114776) (.leaf 0)))) (.node (.node (.node (.leaf
  4294137) (.leaf 132129)) (.node (.leaf 176536) (.leaf 0))) (.node (.node (.leaf 487693) (.leaf
  0)) (.node (.leaf 395429) (.leaf 0))))) (.node (.node (.node (.node (.leaf 392156) (.leaf
  1133916)) (.node (.leaf 25035) (.leaf 0))) (.node (.node (.leaf 217932) (.leaf 0)) (.node (.leaf
  513222) (.leaf 0)))) (.node (.node (.node (.leaf 29648) (.leaf 2287042)) (.node (.leaf 112727)
  (.leaf 0))) (.node (.node (.leaf 261771) (.leaf 0)) (.node (.leaf 1700743) (.leaf 0)))))) (.node
  (.node (.node (.node (.node (.leaf 2957630) (.leaf 100777)) (.node (.leaf 70277) (.leaf 0)))
  (.node (.node (.leaf 117361) (.leaf 0)) (.node (.leaf 151972) (.leaf 0)))) (.node (.node (.node
  (.leaf 174337) (.leaf 667659)) (.node (.leaf 233255) (.leaf 0))) (.node (.node (.leaf 654376)
  (.leaf 0)) (.node (.leaf 1406207) (.leaf 0))))) (.node (.node (.node (.node (.leaf 360560)
  (.leaf 1004135)) (.node (.leaf 218130) (.leaf 0))) (.node (.node (.leaf 255465) (.leaf 0))
  (.node (.leaf 98020) (.leaf 0)))) (.node (.node (.node (.leaf 160534) (.leaf 0)) (.node (.leaf
  172727) (.leaf 0))) (.node (.node (.leaf 117160) (.leaf 0)) (.node (.leaf 332736) (.leaf
  0))))))) (.node (.node (.node (.node (.node (.node (.leaf 102407) (.leaf 308908)) (.node (.leaf
  2453450) (.leaf 0))) (.node (.node (.leaf 246420) (.leaf 0)) (.node (.leaf 236780) (.leaf 0))))
  (.node (.node (.node (.leaf 98580) (.leaf 155128)) (.node (.leaf 45160) (.leaf 0))) (.node
  (.node (.leaf 4721638) (.leaf 0)) (.node (.leaf 346481) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 373048) (.leaf 501252)) (.node (.leaf 40615) (.leaf 0))) (.node (.node (.leaf
  141535) (.leaf 0)) (.node (.leaf 112818) (.leaf 0)))) (.node (.node (.node (.leaf 129009) (.leaf
  0)) (.node (.leaf 654920) (.leaf 0))) (.node (.node (.leaf 203967) (.leaf 0)) (.node (.leaf
  73752) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 80864) (.leaf 158313)) (.node
  (.leaf 83727) (.leaf 0))) (.node (.node (.leaf 105226) (.leaf 0)) (.node (.leaf 651337) (.leaf
  0)))) (.node (.node (.node (.leaf 587014) (.leaf 367240)) (.node (.leaf 110168) (.leaf 0)))
  (.node (.node (.leaf 1621647) (.leaf 0)) (.node (.leaf 838034) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 116517) (.leaf 317924)) (.node (.leaf 58210) (.leaf 0))) (.node (.node
  (.leaf 198353) (.leaf 0)) (.node (.leaf 95395) (.leaf 0)))) (.node (.node (.node (.leaf 133833)
  (.leaf 0)) (.node (.leaf 210326) (.leaf 0))) (.node (.node (.leaf 1211346) (.leaf 0)) (.node
  (.leaf 76006) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  1898945) (.leaf 58012)) (.node (.leaf 472023) (.leaf 0))) (.node (.node (.leaf 45314) (.leaf 0))
  (.node (.leaf 102614) (.leaf 0)))) (.node (.node (.node (.leaf 246965) (.leaf 612195)) (.node
  (.leaf 199741) (.leaf 0))) (.node (.node (.leaf 134584) (.leaf 0)) (.node (.leaf 264550) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 362047) (.leaf 732679)) (.node (.leaf 311907) (.leaf
  0))) (.node (.node (.leaf 182130) (.leaf 0)) (.node (.leaf 317346) (.leaf 0)))) (.node (.node
  (.node (.leaf 54881) (.leaf 4448491)) (.node (.leaf 127893) (.leaf 0))) (.node (.node (.leaf
  528561) (.leaf 0)) (.node (.leaf 131832) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 276297) (.leaf 146590)) (.node (.leaf 280320) (.leaf 0))) (.node (.node (.leaf 261798)
  (.leaf 0)) (.node (.leaf 401099) (.leaf 0)))) (.node (.node (.node (.leaf 53425) (.leaf
  2242860)) (.node (.leaf 66944) (.leaf 0))) (.node (.node (.leaf 1127006) (.leaf 0)) (.node
  (.leaf 373434) (.leaf 0))))) (.node (.node (.node (.node (.leaf 106434) (.leaf 686218)) (.node
  (.leaf 458716) (.leaf 0))) (.node (.node (.leaf 132475) (.leaf 0)) (.node (.leaf 269122) (.leaf
  0)))) (.node (.node (.node (.leaf 90644) (.leaf 0)) (.node (.leaf 46466) (.leaf 0))) (.node
  (.node (.leaf 74518) (.leaf 0)) (.node (.leaf 98745) (.leaf 0))))))) (.node (.node (.node (.node
  (.node (.node (.leaf 851293) (.leaf 742359)) (.node (.leaf 158203) (.leaf 0))) (.node (.node
  (.leaf 580105) (.leaf 0)) (.node (.leaf 465166) (.leaf 0)))) (.node (.node (.node (.leaf 494880)
  (.leaf 123507)) (.node (.leaf 34824) (.leaf 0))) (.node (.node (.leaf 464772) (.leaf 0)) (.node
  (.leaf 254984) (.leaf 0))))) (.node (.node (.node (.node (.leaf 124843) (.leaf 2316007)) (.node
  (.leaf 73903) (.leaf 0))) (.node (.node (.leaf 68028) (.leaf 0)) (.node (.leaf 214828) (.leaf
  0)))) (.node (.node (.node (.leaf 2946647) (.leaf 0)) (.node (.leaf 147138) (.leaf 0))) (.node
  (.node (.leaf 82084) (.leaf 0)) (.node (.leaf 119595) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 51362) (.leaf 359955)) (.node (.leaf 34897) (.leaf 0))) (.node (.node (.leaf
  190082) (.leaf 0)) (.node (.leaf 3839422) (.leaf 0)))) (.node (.node (.node (.leaf 676171)
  (.leaf 1156612)) (.node (.leaf 65432) (.leaf 0))) (.node (.node (.leaf 365555) (.leaf 0)) (.node
  (.leaf 274577) (.leaf 0))))) (.node (.node (.node (.node (.leaf 167952) (.leaf 1632002)) (.node
  (.leaf 178351) (.leaf 0))) (.node (.node (.leaf 175914) (.leaf 0)) (.node (.leaf 109544) (.leaf
  0)))) (.node (.node (.node (.leaf 134664) (.leaf 0)) (.node (.leaf 158079) (.leaf 0))) (.node
  (.node (.leaf 356387) (.leaf 0)) (.node (.leaf 1025246) (.leaf 0)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.leaf 181482) (.leaf 112580)) (.node (.leaf 62637) (.leaf 0)))
  (.node (.node (.leaf 132586) (.leaf 0)) (.node (.leaf 64523) (.leaf 0)))) (.node (.node (.node
  (.leaf 604452) (.leaf 357300)) (.node (.leaf 288583) (.leaf 0))) (.node (.node (.leaf 3603106)
  (.leaf 0)) (.node (.leaf 157957) (.leaf 0))))) (.node (.node (.node (.node (.leaf 141439) (.leaf
  695903)) (.node (.leaf 103771) (.leaf 0))) (.node (.node (.leaf 199559) (.leaf 0)) (.node (.leaf
  113766) (.leaf 0)))) (.node (.node (.node (.leaf 50581) (.leaf 32828944)) (.node (.leaf 129698)
  (.leaf 0))) (.node (.node (.leaf 240277) (.leaf 0)) (.node (.leaf 441242) (.leaf 0)))))) (.node
  (.node (.node (.node (.node (.leaf 317851) (.leaf 126763)) (.node (.leaf 391055) (.leaf 0)))
  (.node (.node (.leaf 187739) (.leaf 0)) (.node (.leaf 516904) (.leaf 0)))) (.node (.node (.node
  (.leaf 104493) (.leaf 1116707)) (.node (.leaf 1284338) (.leaf 0))) (.node (.node (.leaf 798966)
  (.leaf 0)) (.node (.leaf 529988) (.leaf 0))))) (.node (.node (.node (.node (.leaf 115865) (.leaf
  168442)) (.node (.leaf 28445) (.leaf 0))) (.node (.node (.leaf 21989364) (.leaf 0)) (.node
  (.leaf 75128) (.leaf 0)))) (.node (.node (.node (.leaf 50178) (.leaf 0)) (.node (.leaf 50576)
  (.leaf 0))) (.node (.node (.leaf 89572) (.leaf 0)) (.node (.leaf 252385) (.leaf 0))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 246642) (.leaf 286508)) (.node (.leaf 331075) (.leaf
  0))) (.node (.node (.leaf 427337) (.leaf 0)) (.node (.leaf 954871) (.leaf 0)))) (.node (.node
  (.node (.leaf 89365) (.leaf 189501)) (.node (.leaf 356850) (.leaf 0))) (.node (.node (.leaf
  770570) (.leaf 0)) (.node (.leaf 188212) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  273751) (.leaf 292072)) (.node (.leaf 38212) (.leaf 0))) (.node (.node (.leaf 62578) (.leaf 0))
  (.node (.leaf 1259875) (.leaf 0)))) (.node (.node (.node (.leaf 52752) (.leaf 0)) (.node (.leaf
  154233) (.leaf 0))) (.node (.node (.leaf 72397) (.leaf 0)) (.node (.leaf 248343) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 470807) (.leaf 308595)) (.node (.leaf 135153) (.leaf
  0))) (.node (.node (.leaf 118108) (.leaf 0)) (.node (.leaf 1167750) (.leaf 0)))) (.node (.node
  (.node (.leaf 72776) (.leaf 380885)) (.node (.leaf 40054) (.leaf 0))) (.node (.node (.leaf
  208266) (.leaf 0)) (.node (.leaf 2721248) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  230721) (.leaf 337227)) (.node (.leaf 183556) (.leaf 0))) (.node (.node (.leaf 260693) (.leaf
  0)) (.node (.leaf 127331) (.leaf 0)))) (.node (.node (.node (.leaf 199430) (.leaf 0)) (.node
  (.leaf 153274) (.leaf 0))) (.node (.node (.leaf 181230) (.leaf 0)) (.node (.leaf 51029) (.leaf
  0)))))))))

/-- Certificate definition `vCertSub00_5`. -/
def vCertSub00_5 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1787223) (.leaf 116421))
  (.node (.leaf 188808) (.leaf 0))) (.node (.node (.leaf 260213) (.leaf 0)) (.node (.leaf 180796)
  (.leaf 0)))) (.node (.node (.node (.leaf 251694) (.leaf 948930)) (.node (.leaf 137957) (.leaf
  0))) (.node (.node (.leaf 139306) (.leaf 0)) (.node (.leaf 81506) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 54117) (.leaf 327132)) (.node (.leaf 57858) (.leaf 0))) (.node (.node
  (.leaf 135418) (.leaf 0)) (.node (.leaf 229476) (.leaf 0)))) (.node (.node (.node (.leaf 72676)
  (.leaf 3552266)) (.node (.leaf 63525) (.leaf 0))) (.node (.node (.leaf 3433178) (.leaf 0))
  (.node (.leaf 182138) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 159498) (.leaf
  347970)) (.node (.leaf 3087381) (.leaf 0))) (.node (.node (.leaf 158034) (.leaf 0)) (.node
  (.leaf 68783) (.leaf 0)))) (.node (.node (.node (.leaf 143911) (.leaf 721445)) (.node (.leaf
  79237) (.leaf 0))) (.node (.node (.leaf 1393743) (.leaf 0)) (.node (.leaf 129905) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 88980) (.leaf 308697)) (.node (.leaf 161592) (.leaf 0)))
  (.node (.node (.leaf 227468) (.leaf 0)) (.node (.leaf 292702) (.leaf 0)))) (.node (.node (.node
  (.leaf 177158) (.leaf 0)) (.node (.leaf 199613) (.leaf 0))) (.node (.node (.leaf 320111) (.leaf
  0)) (.node (.leaf 379688) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf
  911973) (.leaf 160355)) (.node (.leaf 119102) (.leaf 0))) (.node (.node (.leaf 2240874) (.leaf
  0)) (.node (.leaf 125339) (.leaf 0)))) (.node (.node (.node (.leaf 120123) (.leaf 718049))
  (.node (.leaf 65247) (.leaf 0))) (.node (.node (.leaf 234868) (.leaf 0)) (.node (.leaf 1559371)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 136015) (.leaf 231912)) (.node (.leaf 72658)
  (.leaf 0))) (.node (.node (.leaf 94953) (.leaf 0)) (.node (.leaf 8277703) (.leaf 0)))) (.node
  (.node (.node (.leaf 68701) (.leaf 0)) (.node (.leaf 86943) (.leaf 0))) (.node (.node (.leaf
  100332) (.leaf 0)) (.node (.leaf 113797) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 1532462) (.leaf 112537)) (.node (.leaf 106226) (.leaf 0))) (.node (.node (.leaf 258537)
  (.leaf 0)) (.node (.leaf 1275090) (.leaf 0)))) (.node (.node (.node (.leaf 118174) (.leaf
  959717)) (.node (.leaf 57257) (.leaf 0))) (.node (.node (.leaf 263977) (.leaf 0)) (.node (.leaf
  1421609) (.leaf 0))))) (.node (.node (.node (.node (.leaf 92154) (.leaf 5787375)) (.node (.leaf
  116000) (.leaf 0))) (.node (.node (.leaf 178470) (.leaf 0)) (.node (.leaf 552419) (.leaf 0))))
  (.node (.node (.node (.leaf 222695) (.leaf 0)) (.node (.leaf 58825) (.leaf 0))) (.node (.node
  (.leaf 79525) (.leaf 0)) (.node (.leaf 62817) (.leaf 0)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.leaf 783273) (.leaf 108527)) (.node (.leaf 156027) (.leaf 0))) (.node
  (.node (.leaf 1113340) (.leaf 0)) (.node (.leaf 233841) (.leaf 0)))) (.node (.node (.node (.leaf
  212928) (.leaf 146079)) (.node (.leaf 46767) (.leaf 0))) (.node (.node (.leaf 732064) (.leaf 0))
  (.node (.leaf 219445) (.leaf 0))))) (.node (.node (.node (.node (.leaf 110953) (.leaf 6398153))
  (.node (.leaf 32855) (.leaf 0))) (.node (.node (.leaf 173510) (.leaf 0)) (.node (.leaf 236760)
  (.leaf 0)))) (.node (.node (.node (.leaf 1193611) (.leaf 3504168)) (.node (.leaf 75892) (.leaf
  0))) (.node (.node (.leaf 132866) (.leaf 0)) (.node (.leaf 281357) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 196269) (.leaf 439125)) (.node (.leaf 405376) (.leaf 0))) (.node
  (.node (.leaf 239567) (.leaf 0)) (.node (.leaf 539202) (.leaf 0)))) (.node (.node (.node (.leaf
  139552) (.leaf 1003036)) (.node (.leaf 269454) (.leaf 0))) (.node (.node (.leaf 219369) (.leaf
  0)) (.node (.leaf 256802) (.leaf 0))))) (.node (.node (.node (.node (.leaf 220769) (.leaf
  1125768)) (.node (.leaf 33816) (.leaf 0))) (.node (.node (.leaf 119728) (.leaf 0)) (.node (.leaf
  106648) (.leaf 0)))) (.node (.node (.node (.leaf 163786) (.leaf 0)) (.node (.leaf 30832) (.leaf
  0))) (.node (.node (.leaf 247699) (.leaf 0)) (.node (.leaf 1071828) (.leaf 0))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 198547) (.leaf 78027)) (.node (.leaf 109315) (.leaf
  0))) (.node (.node (.leaf 238331) (.leaf 0)) (.node (.leaf 97120) (.leaf 0)))) (.node (.node
  (.node (.leaf 52517) (.leaf 132917)) (.node (.leaf 218979) (.leaf 0))) (.node (.node (.leaf
  12377256) (.leaf 0)) (.node (.leaf 733339) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  798096) (.leaf 454083)) (.node (.leaf 120144) (.leaf 0))) (.node (.node (.leaf 112499) (.leaf
  0)) (.node (.leaf 101233) (.leaf 0)))) (.node (.node (.node (.leaf 33990) (.leaf 0)) (.node
  (.leaf 235301) (.leaf 0))) (.node (.node (.leaf 73156) (.leaf 0)) (.node (.leaf 262655) (.leaf
  0)))))) (.node (.node (.node (.node (.node (.leaf 156903) (.leaf 205718)) (.node (.leaf 69912)
  (.leaf 0))) (.node (.node (.leaf 236430) (.leaf 0)) (.node (.leaf 372268) (.leaf 0)))) (.node
  (.node (.node (.leaf 59541) (.leaf 519562)) (.node (.leaf 3574516) (.leaf 0))) (.node (.node
  (.leaf 147404) (.leaf 0)) (.node (.leaf 839600) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  555566) (.leaf 157772)) (.node (.leaf 712740) (.leaf 0))) (.node (.node (.leaf 1309465) (.leaf
  0)) (.node (.leaf 165533) (.leaf 0)))) (.node (.node (.node (.leaf 157075) (.leaf 0)) (.node
  (.leaf 80303) (.leaf 0))) (.node (.node (.leaf 188883) (.leaf 0)) (.node (.leaf 67510) (.leaf
  0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 504441) (.leaf
  144258)) (.node (.leaf 164740) (.leaf 0))) (.node (.node (.leaf 88954) (.leaf 0)) (.node (.leaf
  9124904) (.leaf 0)))) (.node (.node (.node (.leaf 189369) (.leaf 91173)) (.node (.leaf 36029)
  (.leaf 0))) (.node (.node (.leaf 89263) (.leaf 0)) (.node (.leaf 79561) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 399705) (.leaf 3060804)) (.node (.leaf 73663) (.leaf 0))) (.node
  (.node (.leaf 105961) (.leaf 0)) (.node (.leaf 203028) (.leaf 0)))) (.node (.node (.node (.leaf
  154984) (.leaf 1053707)) (.node (.leaf 68348) (.leaf 0))) (.node (.node (.leaf 1345975) (.leaf
  0)) (.node (.leaf 470296) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 70120) (.leaf
  542548)) (.node (.leaf 203963) (.leaf 0))) (.node (.node (.leaf 150735) (.leaf 0)) (.node (.leaf
  1151636) (.leaf 0)))) (.node (.node (.node (.leaf 298875) (.leaf 474126)) (.node (.leaf 407859)
  (.leaf 0))) (.node (.node (.leaf 299408) (.leaf 0)) (.node (.leaf 220051) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 237868) (.leaf 288695)) (.node (.leaf 132445) (.leaf 0))) (.node
  (.node (.leaf 71430) (.leaf 0)) (.node (.leaf 443123) (.leaf 0)))) (.node (.node (.node (.leaf
  116389) (.leaf 0)) (.node (.leaf 349642) (.leaf 0))) (.node (.node (.leaf 347231) (.leaf 0))
  (.node (.leaf 302795) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 698341)
  (.leaf 233279)) (.node (.leaf 126541) (.leaf 0))) (.node (.node (.leaf 669141) (.leaf 0)) (.node
  (.leaf 492462) (.leaf 0)))) (.node (.node (.node (.leaf 212778) (.leaf 2467229)) (.node (.leaf
  48319) (.leaf 0))) (.node (.node (.leaf 2617095) (.leaf 0)) (.node (.leaf 297639) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 312986) (.leaf 240623)) (.node (.leaf 60161) (.leaf 0)))
  (.node (.node (.leaf 259866) (.leaf 0)) (.node (.leaf 175486) (.leaf 0)))) (.node (.node (.node
  (.leaf 42605) (.leaf 0)) (.node (.leaf 136632) (.leaf 0))) (.node (.node (.leaf 115384) (.leaf
  0)) (.node (.leaf 193921) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 172380)
  (.leaf 212494)) (.node (.leaf 85770) (.leaf 0))) (.node (.node (.leaf 567845) (.leaf 0)) (.node
  (.leaf 734731) (.leaf 0)))) (.node (.node (.node (.leaf 1109098) (.leaf 1318060)) (.node (.leaf
  96837) (.leaf 0))) (.node (.node (.leaf 161117) (.leaf 0)) (.node (.leaf 422980) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 74827) (.leaf 971602)) (.node (.leaf 117073) (.leaf 0)))
  (.node (.node (.leaf 2313516) (.leaf 0)) (.node (.leaf 115793) (.leaf 0)))) (.node (.node (.node
  (.leaf 98554) (.leaf 0)) (.node (.leaf 373886) (.leaf 0))) (.node (.node (.leaf 328026) (.leaf
  0)) (.node (.leaf 61070) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.leaf 458031) (.leaf 43235)) (.node (.leaf 975282) (.leaf 0))) (.node (.node (.leaf 384840)
  (.leaf 0)) (.node (.leaf 63445) (.leaf 0)))) (.node (.node (.node (.leaf 149058) (.leaf 200250))
  (.node (.leaf 94948) (.leaf 0))) (.node (.node (.leaf 703765) (.leaf 0)) (.node (.leaf 336996)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 51828) (.leaf 995738)) (.node (.leaf 186127)
  (.leaf 0))) (.node (.node (.leaf 273278) (.leaf 0)) (.node (.leaf 311606) (.leaf 0)))) (.node
  (.node (.node (.leaf 34230) (.leaf 0)) (.node (.leaf 201488) (.leaf 0))) (.node (.node (.leaf
  133544) (.leaf 0)) (.node (.leaf 200394) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 249557) (.leaf 83224)) (.node (.leaf 428959) (.leaf 0))) (.node (.node (.leaf 348444)
  (.leaf 0)) (.node (.leaf 569609) (.leaf 0)))) (.node (.node (.node (.leaf 63879) (.leaf
  2162524)) (.node (.leaf 134631) (.leaf 0))) (.node (.node (.leaf 114928) (.leaf 0)) (.node
  (.leaf 513583) (.leaf 0))))) (.node (.node (.node (.node (.leaf 115311) (.leaf 2075508)) (.node
  (.leaf 205455) (.leaf 0))) (.node (.node (.leaf 409743) (.leaf 0)) (.node (.leaf 318745) (.leaf
  0)))) (.node (.node (.node (.leaf 78273) (.leaf 0)) (.node (.leaf 73681) (.leaf 0))) (.node
  (.node (.leaf 82104) (.leaf 0)) (.node (.leaf 94759) (.leaf 0))))))) (.node (.node (.node (.node
  (.node (.node (.leaf 1300237) (.leaf 87238)) (.node (.leaf 216187) (.leaf 0))) (.node (.node
  (.leaf 195807) (.leaf 0)) (.node (.leaf 140942) (.leaf 0)))) (.node (.node (.node (.leaf 183341)
  (.leaf 304389)) (.node (.leaf 214801) (.leaf 0))) (.node (.node (.leaf 2986761) (.leaf 0))
  (.node (.leaf 1263980) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1301158) (.leaf 166441))
  (.node (.leaf 64280) (.leaf 0))) (.node (.node (.leaf 143558) (.leaf 0)) (.node (.leaf 182432)
  (.leaf 0)))) (.node (.node (.node (.leaf 90216) (.leaf 0)) (.node (.leaf 162045) (.leaf 0)))
  (.node (.node (.leaf 52825) (.leaf 0)) (.node (.leaf 998743) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 158371) (.leaf 291884)) (.node (.leaf 168426) (.leaf 0))) (.node (.node
  (.leaf 1478769) (.leaf 0)) (.node (.leaf 717778) (.leaf 0)))) (.node (.node (.node (.leaf 85654)
  (.leaf 1201468)) (.node (.leaf 99969) (.leaf 0))) (.node (.node (.leaf 515206) (.leaf 0)) (.node
  (.leaf 1772197) (.leaf 0))))) (.node (.node (.node (.node (.leaf 3102299) (.leaf 338700)) (.node
  (.leaf 176474) (.leaf 0))) (.node (.node (.leaf 264618) (.leaf 0)) (.node (.leaf 163833) (.leaf
  0)))) (.node (.node (.node (.leaf 44071) (.leaf 0)) (.node (.leaf 47047) (.leaf 0))) (.node
  (.node (.leaf 65587) (.leaf 0)) (.node (.leaf 689683) (.leaf 0)))))))))

/-- Certificate definition `vCertSub00_6`. -/
def vCertSub00_6 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2378714) (.leaf 77541))
  (.node (.leaf 189318) (.leaf 0))) (.node (.node (.leaf 119981) (.leaf 0)) (.node (.leaf 983916)
  (.leaf 0)))) (.node (.node (.node (.leaf 87184) (.leaf 411002)) (.node (.leaf 92678) (.leaf 0)))
  (.node (.node (.leaf 288488) (.leaf 0)) (.node (.leaf 193989) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 84240) (.leaf 622169)) (.node (.leaf 193698) (.leaf 0))) (.node (.node (.leaf
  101396) (.leaf 0)) (.node (.leaf 753848) (.leaf 0)))) (.node (.node (.node (.leaf 144055) (.leaf
  1424722)) (.node (.leaf 62456) (.leaf 0))) (.node (.node (.leaf 143089) (.leaf 0)) (.node (.leaf
  1100743) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 210607) (.leaf 211601)) (.node
  (.leaf 1500866) (.leaf 0))) (.node (.node (.leaf 163874) (.leaf 0)) (.node (.leaf 550102) (.leaf
  0)))) (.node (.node (.node (.leaf 87860) (.leaf 1348550)) (.node (.leaf 86575) (.leaf 0)))
  (.node (.node (.leaf 219740) (.leaf 0)) (.node (.leaf 102252) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 139419) (.leaf 727956)) (.node (.leaf 58123) (.leaf 0))) (.node (.node (.leaf
  110975) (.leaf 0)) (.node (.leaf 2744226) (.leaf 0)))) (.node (.node (.node (.leaf 87970) (.leaf
  0)) (.node (.leaf 99484) (.leaf 0))) (.node (.node (.leaf 83284) (.leaf 0)) (.node (.leaf
  133725) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 114668) (.leaf 62794))
  (.node (.leaf 117446) (.leaf 0))) (.node (.node (.leaf 4610577) (.leaf 0)) (.node (.leaf 92220)
  (.leaf 0)))) (.node (.node (.node (.leaf 111637) (.leaf 1125138)) (.node (.leaf 106234) (.leaf
  0))) (.node (.node (.leaf 1532256) (.leaf 0)) (.node (.leaf 1100490) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 271745) (.leaf 252382)) (.node (.leaf 144769) (.leaf 0))) (.node (.node
  (.leaf 368231) (.leaf 0)) (.node (.leaf 283532) (.leaf 0)))) (.node (.node (.node (.leaf 189595)
  (.leaf 0)) (.node (.leaf 57308) (.leaf 0))) (.node (.node (.leaf 208750) (.leaf 0)) (.node
  (.leaf 207190) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 288844) (.leaf 195431))
  (.node (.leaf 231273) (.leaf 0))) (.node (.node (.leaf 265143) (.leaf 0)) (.node (.leaf 1086518)
  (.leaf 0)))) (.node (.node (.node (.leaf 175359) (.leaf 2043175)) (.node (.leaf 168387) (.leaf
  0))) (.node (.node (.leaf 126508) (.leaf 0)) (.node (.leaf 1189282) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 94525) (.leaf 2246304)) (.node (.leaf 58968) (.leaf 0))) (.node (.node
  (.leaf 4502140) (.leaf 0)) (.node (.leaf 201374) (.leaf 0)))) (.node (.node (.node (.leaf 66939)
  (.leaf 0)) (.node (.leaf 38139) (.leaf 0))) (.node (.node (.leaf 108054) (.leaf 0)) (.node
  (.leaf 106201) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 869230)
  (.leaf 213217)) (.node (.leaf 187763) (.leaf 0))) (.node (.node (.leaf 442226) (.leaf 0)) (.node
  (.leaf 115103) (.leaf 0)))) (.node (.node (.node (.leaf 397299) (.leaf 218618)) (.node (.leaf
  108137) (.leaf 0))) (.node (.node (.leaf 231250) (.leaf 0)) (.node (.leaf 156346) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 44108) (.leaf 439141)) (.node (.leaf 138826) (.leaf 0)))
  (.node (.node (.leaf 296597) (.leaf 0)) (.node (.leaf 343215) (.leaf 0)))) (.node (.node (.node
  (.leaf 40964) (.leaf 6541442)) (.node (.leaf 136858) (.leaf 0))) (.node (.node (.leaf 112971)
  (.leaf 0)) (.node (.leaf 223431) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  395205) (.leaf 124797)) (.node (.leaf 1026903) (.leaf 0))) (.node (.node (.leaf 198452) (.leaf
  0)) (.node (.leaf 428658) (.leaf 0)))) (.node (.node (.node (.leaf 61483) (.leaf 850162)) (.node
  (.leaf 145089) (.leaf 0))) (.node (.node (.leaf 707946) (.leaf 0)) (.node (.leaf 86255) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 123597) (.leaf 478103)) (.node (.leaf 1003104) (.leaf
  0))) (.node (.node (.leaf 141302) (.leaf 0)) (.node (.leaf 131940) (.leaf 0)))) (.node (.node
  (.node (.leaf 38844) (.leaf 0)) (.node (.leaf 76888) (.leaf 0))) (.node (.node (.leaf 145789)
  (.leaf 0)) (.node (.leaf 826080) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 152045) (.leaf 1153874)) (.node (.leaf 183934) (.leaf 0))) (.node (.node (.leaf 145480)
  (.leaf 0)) (.node (.leaf 128116) (.leaf 0)))) (.node (.node (.node (.leaf 302372) (.leaf
  408589)) (.node (.leaf 38213) (.leaf 0))) (.node (.node (.leaf 13865378) (.leaf 0)) (.node
  (.leaf 816197) (.leaf 0))))) (.node (.node (.node (.node (.leaf 316742) (.leaf 518752)) (.node
  (.leaf 27940) (.leaf 0))) (.node (.node (.leaf 83895) (.leaf 0)) (.node (.leaf 202968) (.leaf
  0)))) (.node (.node (.node (.leaf 147754) (.leaf 0)) (.node (.leaf 600066) (.leaf 0))) (.node
  (.node (.leaf 99485) (.leaf 0)) (.node (.leaf 743998) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 122860) (.leaf 169729)) (.node (.leaf 140256) (.leaf 0))) (.node (.node (.leaf
  242802) (.leaf 0)) (.node (.leaf 571411) (.leaf 0)))) (.node (.node (.node (.leaf 865634) (.leaf
  597236)) (.node (.leaf 354467) (.leaf 0))) (.node (.node (.leaf 1009343) (.leaf 0)) (.node
  (.leaf 1030361) (.leaf 0))))) (.node (.node (.node (.node (.leaf 5829092) (.leaf 141809)) (.node
  (.leaf 48051) (.leaf 0))) (.node (.node (.leaf 181144) (.leaf 0)) (.node (.leaf 67156) (.leaf
  0)))) (.node (.node (.node (.leaf 79090) (.leaf 0)) (.node (.leaf 103148) (.leaf 0))) (.node
  (.node (.leaf 170390) (.leaf 0)) (.node (.leaf 2361696) (.leaf 0))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 996070) (.leaf 136347)) (.node (.leaf 285470) (.leaf
  0))) (.node (.node (.leaf 478228) (.leaf 0)) (.node (.leaf 152776) (.leaf 0)))) (.node (.node
  (.node (.leaf 210810) (.leaf 1035933)) (.node (.leaf 48709) (.leaf 0))) (.node (.node (.leaf
  126194) (.leaf 0)) (.node (.leaf 184813) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  102716) (.leaf 45495693)) (.node (.leaf 67009) (.leaf 0))) (.node (.node (.leaf 101923) (.leaf
  0)) (.node (.leaf 229662) (.leaf 0)))) (.node (.node (.node (.leaf 252291) (.leaf 1928166))
  (.node (.leaf 74758) (.leaf 0))) (.node (.node (.leaf 320040) (.leaf 0)) (.node (.leaf 253510)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 104728) (.leaf 256601)) (.node (.leaf
  357154) (.leaf 0))) (.node (.node (.leaf 1265505) (.leaf 0)) (.node (.leaf 262805) (.leaf 0))))
  (.node (.node (.node (.leaf 127494) (.leaf 2452341)) (.node (.leaf 103819) (.leaf 0))) (.node
  (.node (.leaf 586441) (.leaf 0)) (.node (.leaf 92450) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 330338) (.leaf 2885047)) (.node (.leaf 28634) (.leaf 0))) (.node (.node (.leaf 143567)
  (.leaf 0)) (.node (.leaf 455491) (.leaf 0)))) (.node (.node (.node (.leaf 222995) (.leaf 0))
  (.node (.leaf 36669) (.leaf 0))) (.node (.node (.leaf 237056) (.leaf 0)) (.node (.leaf 187069)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 219070) (.leaf 66081)) (.node
  (.leaf 141881) (.leaf 0))) (.node (.node (.leaf 309940) (.leaf 0)) (.node (.leaf 732063) (.leaf
  0)))) (.node (.node (.node (.leaf 297560) (.leaf 169106)) (.node (.leaf 135280) (.leaf 0)))
  (.node (.node (.leaf 3562619) (.leaf 0)) (.node (.leaf 217415) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 223378) (.leaf 307814)) (.node (.leaf 75300) (.leaf 0))) (.node (.node
  (.leaf 59066) (.leaf 0)) (.node (.leaf 296550) (.leaf 0)))) (.node (.node (.node (.leaf 78621)
  (.leaf 0)) (.node (.leaf 773707) (.leaf 0))) (.node (.node (.leaf 128534) (.leaf 0)) (.node
  (.leaf 232027) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 72988) (.leaf 95049))
  (.node (.leaf 38781) (.leaf 0))) (.node (.node (.leaf 89547) (.leaf 0)) (.node (.leaf 860887)
  (.leaf 0)))) (.node (.node (.node (.leaf 222825) (.leaf 338906)) (.node (.leaf 1921065) (.leaf
  0))) (.node (.node (.leaf 225875) (.leaf 0)) (.node (.leaf 314089) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 148480) (.leaf 416569)) (.node (.leaf 70264) (.leaf 0))) (.node (.node
  (.leaf 592747) (.leaf 0)) (.node (.leaf 148105) (.leaf 0)))) (.node (.node (.node (.leaf 190305)
  (.leaf 0)) (.node (.leaf 111230) (.leaf 0))) (.node (.node (.leaf 1063503) (.leaf 0)) (.node
  (.leaf 151374) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2083353)
  (.leaf 80178)) (.node (.leaf 121282) (.leaf 0))) (.node (.node (.leaf 221357) (.leaf 0)) (.node
  (.leaf 42536) (.leaf 0)))) (.node (.node (.node (.leaf 567380) (.leaf 334194)) (.node (.leaf
  223798) (.leaf 0))) (.node (.node (.leaf 344061) (.leaf 0)) (.node (.leaf 898925) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 497388) (.leaf 280511)) (.node (.leaf 97741) (.leaf 0)))
  (.node (.node (.leaf 407051) (.leaf 0)) (.node (.leaf 345960) (.leaf 0)))) (.node (.node (.node
  (.leaf 156281) (.leaf 11791232)) (.node (.leaf 142118) (.leaf 0))) (.node (.node (.leaf 65991)
  (.leaf 0)) (.node (.leaf 201158) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  15465800) (.leaf 91632)) (.node (.leaf 80065) (.leaf 0))) (.node (.node (.leaf 202035) (.leaf
  0)) (.node (.leaf 295337) (.leaf 0)))) (.node (.node (.node (.leaf 47261) (.leaf 957278)) (.node
  (.leaf 124389) (.leaf 0))) (.node (.node (.leaf 82259) (.leaf 0)) (.node (.leaf 3763250) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 106471) (.leaf 354390)) (.node (.leaf 126918) (.leaf
  0))) (.node (.node (.leaf 1662881) (.leaf 0)) (.node (.leaf 538863) (.leaf 0)))) (.node (.node
  (.node (.leaf 86413) (.leaf 0)) (.node (.leaf 293048) (.leaf 0))) (.node (.node (.leaf 86129)
  (.leaf 0)) (.node (.leaf 219603) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 718123) (.leaf 149750)) (.node (.leaf 466300) (.leaf 0))) (.node (.node (.leaf 180368)
  (.leaf 0)) (.node (.leaf 466324) (.leaf 0)))) (.node (.node (.node (.leaf 65914) (.leaf 600895))
  (.node (.leaf 158162) (.leaf 0))) (.node (.node (.leaf 2209378) (.leaf 0)) (.node (.leaf 258657)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 217833) (.leaf 183920)) (.node (.leaf 34780)
  (.leaf 0))) (.node (.node (.leaf 130398) (.leaf 0)) (.node (.leaf 225178) (.leaf 0)))) (.node
  (.node (.node (.leaf 72398) (.leaf 0)) (.node (.leaf 227995) (.leaf 0))) (.node (.node (.leaf
  231286) (.leaf 0)) (.node (.leaf 84293) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  522257) (.leaf 261724)) (.node (.leaf 86229) (.leaf 0))) (.node (.node (.leaf 448342) (.leaf 0))
  (.node (.leaf 308958) (.leaf 0)))) (.node (.node (.node (.leaf 142312) (.leaf 396266)) (.node
  (.leaf 51120) (.leaf 0))) (.node (.node (.leaf 2048142) (.leaf 0)) (.node (.leaf 962169) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 156006) (.leaf 596049)) (.node (.leaf 898871) (.leaf
  0))) (.node (.node (.leaf 190538) (.leaf 0)) (.node (.leaf 75254) (.leaf 0)))) (.node (.node
  (.node (.leaf 97762) (.leaf 0)) (.node (.leaf 110739) (.leaf 0))) (.node (.node (.leaf 431889)
  (.leaf 0)) (.node (.leaf 125699) (.leaf 0)))))))))

/-- Certificate definition `vCertSub00_7`. -/
def vCertSub00_7 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1371739) (.leaf 140404))
  (.node (.leaf 344851) (.leaf 0))) (.node (.node (.leaf 113849) (.leaf 0)) (.node (.leaf 88175)
  (.leaf 0)))) (.node (.node (.node (.leaf 1067715) (.leaf 259424)) (.node (.leaf 83965) (.leaf
  0))) (.node (.node (.leaf 197264) (.leaf 0)) (.node (.leaf 159646) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 800680) (.leaf 302566)) (.node (.leaf 47756) (.leaf 0))) (.node (.node
  (.leaf 286486) (.leaf 0)) (.node (.leaf 389071) (.leaf 0)))) (.node (.node (.node (.leaf 49465)
  (.leaf 6850376)) (.node (.leaf 90878) (.leaf 0))) (.node (.node (.leaf 219475) (.leaf 0)) (.node
  (.leaf 828007) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 433017) (.leaf 210826))
  (.node (.leaf 1060984) (.leaf 0))) (.node (.node (.leaf 111582) (.leaf 0)) (.node (.leaf 175757)
  (.leaf 0)))) (.node (.node (.node (.leaf 92543) (.leaf 697214)) (.node (.leaf 87735) (.leaf 0)))
  (.node (.node (.leaf 556272) (.leaf 0)) (.node (.leaf 1827323) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 431880) (.leaf 1066000)) (.node (.leaf 33414) (.leaf 0))) (.node (.node
  (.leaf 166336) (.leaf 0)) (.node (.leaf 180009) (.leaf 0)))) (.node (.node (.node (.leaf 198649)
  (.leaf 0)) (.node (.leaf 116163) (.leaf 0))) (.node (.node (.leaf 88009) (.leaf 0)) (.node
  (.leaf 930675) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 164282) (.leaf
  109755)) (.node (.leaf 4921759) (.leaf 0))) (.node (.node (.leaf 795448) (.leaf 0)) (.node
  (.leaf 182546) (.leaf 0)))) (.node (.node (.node (.leaf 82025) (.leaf 123878)) (.node (.leaf
  26711) (.leaf 0))) (.node (.node (.leaf 220509) (.leaf 0)) (.node (.leaf 204375) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 239264) (.leaf 1530911)) (.node (.leaf 75779) (.leaf 0)))
  (.node (.node (.leaf 95809) (.leaf 0)) (.node (.leaf 732381) (.leaf 0)))) (.node (.node (.node
  (.leaf 399547) (.leaf 0)) (.node (.leaf 140115) (.leaf 0))) (.node (.node (.leaf 83451) (.leaf
  0)) (.node (.leaf 156240) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 84226) (.leaf
  166647)) (.node (.leaf 296895) (.leaf 0))) (.node (.node (.leaf 300235) (.leaf 0)) (.node (.leaf
  3597054) (.leaf 0)))) (.node (.node (.node (.leaf 96249) (.leaf 804696)) (.node (.leaf 108157)
  (.leaf 0))) (.node (.node (.leaf 376514) (.leaf 0)) (.node (.leaf 244943) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 49981) (.leaf 4529331)) (.node (.leaf 135019) (.leaf 0))) (.node
  (.node (.leaf 405600) (.leaf 0)) (.node (.leaf 107153) (.leaf 0)))) (.node (.node (.node (.leaf
  314973) (.leaf 0)) (.node (.leaf 83828) (.leaf 0))) (.node (.node (.leaf 1052338) (.leaf 0))
  (.node (.leaf 115948) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  272640) (.leaf 121261)) (.node (.leaf 94922) (.leaf 0))) (.node (.node (.leaf 76967) (.leaf 0))
  (.node (.leaf 1692228) (.leaf 0)))) (.node (.node (.node (.leaf 337104) (.leaf 333899)) (.node
  (.leaf 134374) (.leaf 0))) (.node (.node (.leaf 793610) (.leaf 0)) (.node (.leaf 161296) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 250865) (.leaf 270221)) (.node (.leaf 135854) (.leaf
  0))) (.node (.node (.leaf 141050) (.leaf 0)) (.node (.leaf 240476) (.leaf 0)))) (.node (.node
  (.node (.leaf 258192) (.leaf 1938030)) (.node (.leaf 227218) (.leaf 0))) (.node (.node (.leaf
  237923) (.leaf 0)) (.node (.leaf 868301) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 190570) (.leaf 121317)) (.node (.leaf 107324) (.leaf 0))) (.node (.node (.leaf 89729)
  (.leaf 0)) (.node (.leaf 288416) (.leaf 0)))) (.node (.node (.node (.leaf 227289) (.leaf
  1095144)) (.node (.leaf 2740076) (.leaf 0))) (.node (.node (.leaf 463991) (.leaf 0)) (.node
  (.leaf 121326) (.leaf 0))))) (.node (.node (.node (.node (.leaf 177397) (.leaf 188817)) (.node
  (.leaf 24407) (.leaf 0))) (.node (.node (.leaf 274523) (.leaf 0)) (.node (.leaf 108467) (.leaf
  0)))) (.node (.node (.node (.leaf 29473) (.leaf 0)) (.node (.leaf 271051) (.leaf 0))) (.node
  (.node (.leaf 178020) (.leaf 0)) (.node (.leaf 543103) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 355634) (.leaf 119161)) (.node (.leaf 185876) (.leaf 0))) (.node
  (.node (.leaf 3589710) (.leaf 0)) (.node (.leaf 65655) (.leaf 0)))) (.node (.node (.node (.leaf
  61972) (.leaf 2752892)) (.node (.leaf 71158) (.leaf 0))) (.node (.node (.leaf 4084765) (.leaf
  0)) (.node (.leaf 313168) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1107720) (.leaf
  201314)) (.node (.leaf 104807) (.leaf 0))) (.node (.node (.leaf 229279) (.leaf 0)) (.node (.leaf
  306854) (.leaf 0)))) (.node (.node (.node (.leaf 49003) (.leaf 0)) (.node (.leaf 283208) (.leaf
  0))) (.node (.node (.leaf 124202) (.leaf 0)) (.node (.leaf 645928) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 315720) (.leaf 405876)) (.node (.leaf 117942) (.leaf 0))) (.node
  (.node (.leaf 1699876) (.leaf 0)) (.node (.leaf 268746) (.leaf 0)))) (.node (.node (.node (.leaf
  72017) (.leaf 2075303)) (.node (.leaf 80453) (.leaf 0))) (.node (.node (.leaf 156286) (.leaf 0))
  (.node (.leaf 2540320) (.leaf 0))))) (.node (.node (.node (.node (.leaf 175738) (.leaf 882870))
  (.node (.leaf 480477) (.leaf 0))) (.node (.node (.leaf 2084375) (.leaf 0)) (.node (.leaf 205096)
  (.leaf 0)))) (.node (.node (.node (.leaf 94205) (.leaf 0)) (.node (.leaf 52752) (.leaf 0)))
  (.node (.node (.leaf 80156) (.leaf 0)) (.node (.leaf 70396) (.leaf 0))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 817803) (.leaf 260639)) (.node (.leaf 154247)
  (.leaf 0))) (.node (.node (.leaf 429224) (.leaf 0)) (.node (.leaf 185972) (.leaf 0)))) (.node
  (.node (.node (.leaf 2041953) (.leaf 123107)) (.node (.leaf 79151) (.leaf 0))) (.node (.node
  (.leaf 850173) (.leaf 0)) (.node (.leaf 116106) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  72827) (.leaf 686297)) (.node (.leaf 42727) (.leaf 0))) (.node (.node (.leaf 110309) (.leaf 0))
  (.node (.leaf 233379) (.leaf 0)))) (.node (.node (.node (.leaf 34651) (.leaf 1440996)) (.node
  (.leaf 74002) (.leaf 0))) (.node (.node (.leaf 16497760) (.leaf 0)) (.node (.leaf 384001) (.leaf
  0)))))) (.node (.node (.node (.node (.node (.leaf 104897) (.leaf 305168)) (.node (.leaf 121325)
  (.leaf 0))) (.node (.node (.leaf 78441) (.leaf 0)) (.node (.leaf 104659) (.leaf 0)))) (.node
  (.node (.node (.leaf 376203) (.leaf 632954)) (.node (.leaf 431644) (.leaf 0))) (.node (.node
  (.leaf 2904557) (.leaf 0)) (.node (.leaf 74635) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  208433) (.leaf 538486)) (.node (.leaf 42454) (.leaf 0))) (.node (.node (.leaf 259673) (.leaf 0))
  (.node (.leaf 169844) (.leaf 0)))) (.node (.node (.node (.leaf 122375) (.leaf 0)) (.node (.leaf
  98671) (.leaf 0))) (.node (.node (.leaf 169235) (.leaf 0)) (.node (.leaf 370437) (.leaf 0)))))))
  (.node (.node (.node (.node (.node (.node (.leaf 1420855) (.leaf 709536)) (.node (.leaf 303750)
  (.leaf 0))) (.node (.node (.leaf 461720) (.leaf 0)) (.node (.leaf 162459) (.leaf 0)))) (.node
  (.node (.node (.leaf 485320) (.leaf 613640)) (.node (.leaf 65158) (.leaf 0))) (.node (.node
  (.leaf 809844) (.leaf 0)) (.node (.leaf 201194) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  210322) (.leaf 324825)) (.node (.leaf 43693) (.leaf 0))) (.node (.node (.leaf 80554) (.leaf 0))
  (.node (.leaf 3189588) (.leaf 0)))) (.node (.node (.node (.leaf 46480) (.leaf 0)) (.node (.leaf
  164824) (.leaf 0))) (.node (.node (.leaf 55124) (.leaf 0)) (.node (.leaf 88875) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 237399) (.leaf 262608)) (.node (.leaf 177997) (.leaf
  0))) (.node (.node (.leaf 235755) (.leaf 0)) (.node (.leaf 3620743) (.leaf 0)))) (.node (.node
  (.node (.leaf 229217) (.leaf 240056)) (.node (.leaf 149720) (.leaf 0))) (.node (.node (.leaf
  216343) (.leaf 0)) (.node (.leaf 478067) (.leaf 0))))) (.node (.node (.node (.node (.leaf 58607)
  (.leaf 1373450)) (.node (.leaf 59242) (.leaf 0))) (.node (.node (.leaf 263641) (.leaf 0)) (.node
  (.leaf 319269) (.leaf 0)))) (.node (.node (.node (.leaf 154368) (.leaf 0)) (.node (.leaf 316023)
  (.leaf 0))) (.node (.node (.leaf 88001) (.leaf 0)) (.node (.leaf 76390) (.leaf 0)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 690340) (.leaf 324713)) (.node (.leaf 197207)
  (.leaf 0))) (.node (.node (.leaf 301967) (.leaf 0)) (.node (.leaf 163194) (.leaf 0)))) (.node
  (.node (.node (.leaf 95094) (.leaf 143722)) (.node (.leaf 40001) (.leaf 0))) (.node (.node
  (.leaf 1388817) (.leaf 0)) (.node (.leaf 2315323) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 65640) (.leaf 3745278)) (.node (.leaf 75567) (.leaf 0))) (.node (.node (.leaf 85476)
  (.leaf 0)) (.node (.leaf 184626) (.leaf 0)))) (.node (.node (.node (.leaf 549710) (.leaf 0))
  (.node (.leaf 69099) (.leaf 0))) (.node (.node (.leaf 122423) (.leaf 0)) (.node (.leaf 158927)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 166251) (.leaf 368958)) (.node (.leaf
  40519) (.leaf 0))) (.node (.node (.leaf 566137) (.leaf 0)) (.node (.leaf 1029187) (.leaf 0))))
  (.node (.node (.node (.leaf 260147) (.leaf 1923425)) (.node (.leaf 157751) (.leaf 0))) (.node
  (.node (.leaf 121603) (.leaf 0)) (.node (.leaf 307439) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 191451) (.leaf 1432574)) (.node (.leaf 44543) (.leaf 0))) (.node (.node (.leaf 635408)
  (.leaf 0)) (.node (.leaf 194622) (.leaf 0)))) (.node (.node (.node (.leaf 361515) (.leaf 0))
  (.node (.leaf 264170) (.leaf 0))) (.node (.node (.leaf 146048) (.leaf 0)) (.node (.leaf 209222)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 826294) (.leaf 93923)) (.node
  (.leaf 427814) (.leaf 0))) (.node (.node (.leaf 226980) (.leaf 0)) (.node (.leaf 563106) (.leaf
  0)))) (.node (.node (.node (.leaf 47235) (.leaf 1479370)) (.node (.leaf 353171) (.leaf 0)))
  (.node (.node (.leaf 446144) (.leaf 0)) (.node (.leaf 657105) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 240334) (.leaf 118882)) (.node (.leaf 2545285) (.leaf 0))) (.node (.node (.leaf
  91570) (.leaf 0)) (.node (.leaf 164895) (.leaf 0)))) (.node (.node (.node (.leaf 89850) (.leaf
  0)) (.node (.leaf 90845) (.leaf 0))) (.node (.node (.leaf 60059) (.leaf 0)) (.node (.leaf
  165546) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 222378) (.leaf 149590)) (.node
  (.leaf 117722) (.leaf 0))) (.node (.node (.leaf 468578) (.leaf 0)) (.node (.leaf 481424) (.leaf
  0)))) (.node (.node (.node (.leaf 214269) (.leaf 5904974)) (.node (.leaf 112262) (.leaf 0)))
  (.node (.node (.leaf 147281) (.leaf 0)) (.node (.leaf 863783) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 102202) (.leaf 199199)) (.node (.leaf 535816) (.leaf 0))) (.node (.node (.leaf
  417588) (.leaf 0)) (.node (.leaf 363730) (.leaf 0)))) (.node (.node (.node (.leaf 39441) (.leaf
  0)) (.node (.leaf 32891) (.leaf 0))) (.node (.node (.leaf 135588) (.leaf 0)) (.node (.leaf
  95224) (.leaf 0)))))))))

/-- Certificate definition `vCertTree00`. -/
def vCertTree00 : NatTree :=
  .node
    (.node (.node vCertSub00_0 vCertSub00_1) (.node vCertSub00_2 vCertSub00_3))
    (.node (.node vCertSub00_4 vCertSub00_5) (.node vCertSub00_6 vCertSub00_7))

end Papers.arxiv_2110_07264

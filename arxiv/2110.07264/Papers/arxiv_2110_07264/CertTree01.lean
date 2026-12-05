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
# Certificate tree quadrant 01 for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `vCertSub01_0`. -/
def vCertSub01_0 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 9489202) (.leaf 261500))
  (.node (.leaf 106648) (.leaf 0))) (.node (.node (.leaf 62291) (.leaf 0)) (.node (.leaf 101202)
  (.leaf 0)))) (.node (.node (.node (.leaf 543404) (.leaf 221765)) (.node (.leaf 91316) (.leaf
  0))) (.node (.node (.leaf 297088) (.leaf 0)) (.node (.leaf 154005) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 151116) (.leaf 434707)) (.node (.leaf 290136) (.leaf 0))) (.node (.node
  (.leaf 353293) (.leaf 0)) (.node (.leaf 238547) (.leaf 0)))) (.node (.node (.node (.leaf
  1290300) (.leaf 2776350)) (.node (.leaf 57028) (.leaf 0))) (.node (.node (.leaf 278659) (.leaf
  0)) (.node (.leaf 1219736) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 171941)
  (.leaf 389108)) (.node (.leaf 356886) (.leaf 0))) (.node (.node (.leaf 341573) (.leaf 0)) (.node
  (.leaf 173621) (.leaf 0)))) (.node (.node (.node (.leaf 188905) (.leaf 2060419)) (.node (.leaf
  72569) (.leaf 0))) (.node (.node (.leaf 579636) (.leaf 0)) (.node (.leaf 158016) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 376273) (.leaf 283349)) (.node (.leaf 254570) (.leaf 0)))
  (.node (.node (.leaf 63886) (.leaf 0)) (.node (.leaf 489812) (.leaf 0)))) (.node (.node (.node
  (.leaf 129760) (.leaf 0)) (.node (.leaf 146211) (.leaf 0))) (.node (.node (.leaf 78887) (.leaf
  0)) (.node (.leaf 1645416) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf
  673486) (.leaf 81437)) (.node (.leaf 115744) (.leaf 0))) (.node (.node (.leaf 1381630) (.leaf
  0)) (.node (.leaf 151096) (.leaf 0)))) (.node (.node (.node (.leaf 110780) (.leaf 561360))
  (.node (.leaf 52092) (.leaf 0))) (.node (.node (.leaf 878718) (.leaf 0)) (.node (.leaf 1550964)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 84613) (.leaf 401893)) (.node (.leaf 4783647)
  (.leaf 0))) (.node (.node (.leaf 145161) (.leaf 0)) (.node (.leaf 278376) (.leaf 0)))) (.node
  (.node (.node (.leaf 35251) (.leaf 0)) (.node (.leaf 49574) (.leaf 0))) (.node (.node (.leaf
  57169) (.leaf 0)) (.node (.leaf 64477) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  248700) (.leaf 133405)) (.node (.leaf 454423) (.leaf 0))) (.node (.node (.leaf 931009) (.leaf
  0)) (.node (.leaf 576661) (.leaf 0)))) (.node (.node (.node (.leaf 60588) (.leaf 4062312))
  (.node (.leaf 535796) (.leaf 0))) (.node (.node (.leaf 232426) (.leaf 0)) (.node (.leaf 247827)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 79702) (.leaf 895346)) (.node (.leaf 265150)
  (.leaf 0))) (.node (.node (.leaf 575637) (.leaf 0)) (.node (.leaf 463096) (.leaf 0)))) (.node
  (.node (.node (.leaf 47506) (.leaf 0)) (.node (.leaf 183317) (.leaf 0))) (.node (.node (.leaf
  327639) (.leaf 0)) (.node (.leaf 74934) (.leaf 0)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 446783) (.leaf 266730)) (.node (.leaf 185195) (.leaf 0))) (.node (.node
  (.leaf 473024) (.leaf 0)) (.node (.leaf 343038) (.leaf 0)))) (.node (.node (.node (.leaf
  2346270) (.leaf 87739)) (.node (.leaf 131306) (.leaf 0))) (.node (.node (.leaf 254744) (.leaf
  0)) (.node (.leaf 186074) (.leaf 0))))) (.node (.node (.node (.node (.leaf 57306) (.leaf
  1039025)) (.node (.leaf 32968) (.leaf 0))) (.node (.node (.leaf 56810) (.leaf 0)) (.node (.leaf
  1672327) (.leaf 0)))) (.node (.node (.node (.leaf 61711) (.leaf 1433043)) (.node (.leaf 125991)
  (.leaf 0))) (.node (.node (.leaf 256426) (.leaf 0)) (.node (.leaf 361258) (.leaf 0)))))) (.node
  (.node (.node (.node (.node (.leaf 235627) (.leaf 307618)) (.node (.leaf 228645) (.leaf 0)))
  (.node (.node (.leaf 93832) (.leaf 0)) (.node (.leaf 1097505) (.leaf 0)))) (.node (.node (.node
  (.leaf 152474) (.leaf 379262)) (.node (.leaf 114943) (.leaf 0))) (.node (.node (.leaf 592848)
  (.leaf 0)) (.node (.leaf 105665) (.leaf 0))))) (.node (.node (.node (.node (.leaf 124122) (.leaf
  541793)) (.node (.leaf 53347) (.leaf 0))) (.node (.node (.leaf 89945) (.leaf 0)) (.node (.leaf
  117714) (.leaf 0)))) (.node (.node (.node (.leaf 231145) (.leaf 0)) (.node (.leaf 288308) (.leaf
  0))) (.node (.node (.leaf 228220) (.leaf 0)) (.node (.leaf 236274) (.leaf 0))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 111985) (.leaf 833946)) (.node (.leaf 373258) (.leaf 0)))
  (.node (.node (.leaf 363599) (.leaf 0)) (.node (.leaf 294064) (.leaf 0)))) (.node (.node (.node
  (.leaf 180845) (.leaf 196834)) (.node (.leaf 86666) (.leaf 0))) (.node (.node (.leaf 2960852)
  (.leaf 0)) (.node (.leaf 535736) (.leaf 0))))) (.node (.node (.node (.node (.leaf 297981) (.leaf
  170609)) (.node (.leaf 28792) (.leaf 0))) (.node (.node (.leaf 739194) (.leaf 0)) (.node (.leaf
  104610) (.leaf 0)))) (.node (.node (.node (.leaf 60369) (.leaf 0)) (.node (.leaf 290515) (.leaf
  0))) (.node (.node (.leaf 118416) (.leaf 0)) (.node (.leaf 163413) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 127961) (.leaf 133463)) (.node (.leaf 72288) (.leaf 0))) (.node
  (.node (.leaf 129538) (.leaf 0)) (.node (.leaf 440671) (.leaf 0)))) (.node (.node (.node (.leaf
  129114) (.leaf 1335921)) (.node (.leaf 264884) (.leaf 0))) (.node (.node (.leaf 1297591) (.leaf
  0)) (.node (.leaf 2242286) (.leaf 0))))) (.node (.node (.node (.node (.leaf 213329) (.leaf
  483541)) (.node (.leaf 128708) (.leaf 0))) (.node (.node (.leaf 1930075) (.leaf 0)) (.node
  (.leaf 78396) (.leaf 0)))) (.node (.node (.node (.leaf 56037) (.leaf 0)) (.node (.leaf 97076)
  (.leaf 0))) (.node (.node (.leaf 119260) (.leaf 0)) (.node (.leaf 133980) (.leaf 0)))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 430219) (.leaf 92450)) (.node
  (.leaf 4747792) (.leaf 0))) (.node (.node (.leaf 55680) (.leaf 0)) (.node (.leaf 126217) (.leaf
  0)))) (.node (.node (.node (.leaf 293072) (.leaf 160762)) (.node (.leaf 58802) (.leaf 0)))
  (.node (.node (.leaf 161557) (.leaf 0)) (.node (.leaf 134082) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 204731) (.leaf 1404823)) (.node (.leaf 62351) (.leaf 0))) (.node (.node (.leaf
  213451) (.leaf 0)) (.node (.leaf 211698) (.leaf 0)))) (.node (.node (.node (.leaf 188753) (.leaf
  2020445)) (.node (.leaf 79793) (.leaf 0))) (.node (.node (.leaf 1424220) (.leaf 0)) (.node
  (.leaf 147914) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 115656) (.leaf 164667))
  (.node (.leaf 431958) (.leaf 0))) (.node (.node (.leaf 155061) (.leaf 0)) (.node (.leaf 240979)
  (.leaf 0)))) (.node (.node (.node (.leaf 97783) (.leaf 983948)) (.node (.leaf 50395) (.leaf 0)))
  (.node (.node (.leaf 1703764) (.leaf 0)) (.node (.leaf 254944) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 116578) (.leaf 1526722)) (.node (.leaf 40433) (.leaf 0))) (.node (.node
  (.leaf 58521) (.leaf 0)) (.node (.leaf 112712) (.leaf 0)))) (.node (.node (.node (.leaf 546536)
  (.leaf 0)) (.node (.leaf 149789) (.leaf 0))) (.node (.node (.leaf 369045) (.leaf 0)) (.node
  (.leaf 104904) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 4205494) (.leaf
  94982)) (.node (.leaf 124605) (.leaf 0))) (.node (.node (.leaf 437995) (.leaf 0)) (.node (.leaf
  126794) (.leaf 0)))) (.node (.node (.node (.leaf 222427) (.leaf 241985)) (.node (.leaf 53445)
  (.leaf 0))) (.node (.node (.leaf 284030) (.leaf 0)) (.node (.leaf 3901211) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 976303) (.leaf 1430398)) (.node (.leaf 106677) (.leaf 0))) (.node
  (.node (.leaf 119194) (.leaf 0)) (.node (.leaf 314606) (.leaf 0)))) (.node (.node (.node (.leaf
  483775) (.leaf 0)) (.node (.leaf 231526) (.leaf 0))) (.node (.node (.leaf 60128) (.leaf 0))
  (.node (.leaf 100436) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 319358) (.leaf
  112794)) (.node (.leaf 32029) (.leaf 0))) (.node (.node (.leaf 604835) (.leaf 0)) (.node (.leaf
  7072656) (.leaf 0)))) (.node (.node (.node (.leaf 100917) (.leaf 1503017)) (.node (.leaf 93833)
  (.leaf 0))) (.node (.node (.leaf 137121) (.leaf 0)) (.node (.leaf 1049094) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 151391) (.leaf 1507581)) (.node (.leaf 155645) (.leaf 0))) (.node
  (.node (.leaf 550825) (.leaf 0)) (.node (.leaf 475812) (.leaf 0)))) (.node (.node (.node (.leaf
  119289) (.leaf 0)) (.node (.leaf 230307) (.leaf 0))) (.node (.node (.leaf 207030) (.leaf 0))
  (.node (.leaf 245469) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  406482) (.leaf 137188)) (.node (.leaf 135614) (.leaf 0))) (.node (.node (.leaf 1503088) (.leaf
  0)) (.node (.leaf 61023) (.leaf 0)))) (.node (.node (.node (.leaf 191883) (.leaf 2291440))
  (.node (.leaf 51351) (.leaf 0))) (.node (.node (.leaf 545674) (.leaf 0)) (.node (.leaf 180126)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 271520) (.leaf 2379631)) (.node (.leaf 119678)
  (.leaf 0))) (.node (.node (.leaf 135735) (.leaf 0)) (.node (.leaf 269927) (.leaf 0)))) (.node
  (.node (.node (.leaf 63604) (.leaf 3220081)) (.node (.leaf 67088) (.leaf 0))) (.node (.node
  (.leaf 168937) (.leaf 0)) (.node (.leaf 591199) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 606943) (.leaf 191562)) (.node (.leaf 247314) (.leaf 0))) (.node (.node (.leaf
  520909) (.leaf 0)) (.node (.leaf 874733) (.leaf 0)))) (.node (.node (.node (.leaf 162889) (.leaf
  1765286)) (.node (.leaf 289770) (.leaf 0))) (.node (.node (.leaf 278559) (.leaf 0)) (.node
  (.leaf 193900) (.leaf 0))))) (.node (.node (.node (.node (.leaf 102113) (.leaf 1020108)) (.node
  (.leaf 22158) (.leaf 0))) (.node (.node (.leaf 939371) (.leaf 0)) (.node (.leaf 332217) (.leaf
  0)))) (.node (.node (.node (.leaf 173511) (.leaf 0)) (.node (.leaf 47832) (.leaf 0))) (.node
  (.node (.leaf 76137) (.leaf 0)) (.node (.leaf 131656) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 189959) (.leaf 139588)) (.node (.leaf 189755) (.leaf 0))) (.node
  (.node (.leaf 316225) (.leaf 0)) (.node (.leaf 136069) (.leaf 0)))) (.node (.node (.node (.leaf
  69639) (.leaf 158792)) (.node (.leaf 2446204) (.leaf 0))) (.node (.node (.leaf 1289835) (.leaf
  0)) (.node (.leaf 151221) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1041351) (.leaf
  319167)) (.node (.leaf 50975) (.leaf 0))) (.node (.node (.leaf 73822) (.leaf 0)) (.node (.leaf
  288237) (.leaf 0)))) (.node (.node (.node (.leaf 30638) (.leaf 0)) (.node (.leaf 858134) (.leaf
  0))) (.node (.node (.leaf 113470) (.leaf 0)) (.node (.leaf 671270) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 290094) (.leaf 197410)) (.node (.leaf 51064) (.leaf 0))) (.node
  (.node (.leaf 124209) (.leaf 0)) (.node (.leaf 209785) (.leaf 0)))) (.node (.node (.node (.leaf
  50778) (.leaf 322360)) (.node (.leaf 245458) (.leaf 0))) (.node (.node (.leaf 667526) (.leaf 0))
  (.node (.leaf 7587649) (.leaf 0))))) (.node (.node (.node (.node (.leaf 248418) (.leaf 192523))
  (.node (.leaf 201392) (.leaf 0))) (.node (.node (.leaf 458490) (.leaf 0)) (.node (.leaf 103003)
  (.leaf 0)))) (.node (.node (.node (.leaf 221902) (.leaf 0)) (.node (.leaf 184266) (.leaf 0)))
  (.node (.node (.leaf 64907) (.leaf 0)) (.node (.leaf 106903) (.leaf 0)))))))))

/-- Certificate definition `vCertSub01_1`. -/
def vCertSub01_1 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 3792948) (.leaf 67113))
  (.node (.leaf 129907) (.leaf 0))) (.node (.node (.leaf 417068) (.leaf 0)) (.node (.leaf 123635)
  (.leaf 0)))) (.node (.node (.node (.leaf 108863) (.leaf 5889283)) (.node (.leaf 94450) (.leaf
  0))) (.node (.node (.leaf 167837) (.leaf 0)) (.node (.leaf 110500) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 183272) (.leaf 445174)) (.node (.leaf 204230) (.leaf 0))) (.node (.node
  (.leaf 1061914) (.leaf 0)) (.node (.leaf 294036) (.leaf 0)))) (.node (.node (.node (.leaf 36761)
  (.leaf 4684734)) (.node (.leaf 40963) (.leaf 0))) (.node (.node (.leaf 227373) (.leaf 0)) (.node
  (.leaf 299855) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 562877) (.leaf 112952))
  (.node (.leaf 1696448) (.leaf 0))) (.node (.node (.leaf 510521) (.leaf 0)) (.node (.leaf 74654)
  (.leaf 0)))) (.node (.node (.node (.leaf 119870) (.leaf 5570703)) (.node (.leaf 53824) (.leaf
  0))) (.node (.node (.leaf 357525) (.leaf 0)) (.node (.leaf 340013) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 119317) (.leaf 354067)) (.node (.leaf 109138) (.leaf 0))) (.node (.node
  (.leaf 1038429) (.leaf 0)) (.node (.leaf 509855) (.leaf 0)))) (.node (.node (.node (.leaf
  195816) (.leaf 0)) (.node (.leaf 225904) (.leaf 0))) (.node (.node (.leaf 74029) (.leaf 0))
  (.node (.leaf 112947) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 120654)
  (.leaf 135349)) (.node (.leaf 180979) (.leaf 0))) (.node (.node (.leaf 1019745) (.leaf 0))
  (.node (.leaf 697504) (.leaf 0)))) (.node (.node (.node (.leaf 267326) (.leaf 195846)) (.node
  (.leaf 104508) (.leaf 0))) (.node (.node (.leaf 212065) (.leaf 0)) (.node (.leaf 586367) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 115396) (.leaf 190068)) (.node (.leaf 58336) (.leaf
  0))) (.node (.node (.leaf 59807) (.leaf 0)) (.node (.leaf 775699) (.leaf 0)))) (.node (.node
  (.node (.leaf 316195) (.leaf 0)) (.node (.leaf 288622) (.leaf 0))) (.node (.node (.leaf 202339)
  (.leaf 0)) (.node (.leaf 94594) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 299358)
  (.leaf 191567)) (.node (.leaf 179705) (.leaf 0))) (.node (.node (.leaf 221270) (.leaf 0)) (.node
  (.leaf 771653) (.leaf 0)))) (.node (.node (.node (.leaf 242929) (.leaf 525383)) (.node (.leaf
  75911) (.leaf 0))) (.node (.node (.leaf 388933) (.leaf 0)) (.node (.leaf 951245) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 64234) (.leaf 838853)) (.node (.leaf 35568) (.leaf 0)))
  (.node (.node (.leaf 168379) (.leaf 0)) (.node (.leaf 112683) (.leaf 0)))) (.node (.node (.node
  (.leaf 105936) (.leaf 0)) (.node (.leaf 668787) (.leaf 0))) (.node (.node (.leaf 191842) (.leaf
  0)) (.node (.leaf 142803) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.leaf 1172944) (.leaf 161639)) (.node (.leaf 66075) (.leaf 0))) (.node (.node (.leaf 328528)
  (.leaf 0)) (.node (.leaf 219155) (.leaf 0)))) (.node (.node (.node (.leaf 2036055) (.leaf
  114061)) (.node (.leaf 89334) (.leaf 0))) (.node (.node (.leaf 568831) (.leaf 0)) (.node (.leaf
  312577) (.leaf 0))))) (.node (.node (.node (.node (.leaf 435561) (.leaf 509302)) (.node (.leaf
  34759) (.leaf 0))) (.node (.node (.leaf 142869) (.leaf 0)) (.node (.leaf 109822) (.leaf 0))))
  (.node (.node (.node (.leaf 114113) (.leaf 11308949)) (.node (.leaf 450858) (.leaf 0))) (.node
  (.node (.leaf 116855) (.leaf 0)) (.node (.leaf 1775961) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 300598) (.leaf 171212)) (.node (.leaf 237476) (.leaf 0))) (.node (.node
  (.leaf 157774) (.leaf 0)) (.node (.leaf 813032) (.leaf 0)))) (.node (.node (.node (.leaf 92553)
  (.leaf 664082)) (.node (.leaf 1065998) (.leaf 0))) (.node (.node (.leaf 586318) (.leaf 0))
  (.node (.leaf 740877) (.leaf 0))))) (.node (.node (.node (.node (.leaf 5509007) (.leaf 331971))
  (.node (.leaf 35491) (.leaf 0))) (.node (.node (.leaf 229739) (.leaf 0)) (.node (.leaf 125878)
  (.leaf 0)))) (.node (.node (.node (.leaf 28360) (.leaf 0)) (.node (.leaf 39388) (.leaf 0)))
  (.node (.node (.leaf 55110) (.leaf 0)) (.node (.leaf 12333567) (.leaf 0))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 120377) (.leaf 73943)) (.node (.leaf 610688) (.leaf 0)))
  (.node (.node (.leaf 394625) (.leaf 0)) (.node (.leaf 254207) (.leaf 0)))) (.node (.node (.node
  (.leaf 64009) (.leaf 189260)) (.node (.leaf 35853) (.leaf 0))) (.node (.node (.leaf 4941053)
  (.leaf 0)) (.node (.leaf 222170) (.leaf 0))))) (.node (.node (.node (.node (.leaf 761934) (.leaf
  481825)) (.node (.leaf 96565) (.leaf 0))) (.node (.node (.leaf 54809) (.leaf 0)) (.node (.leaf
  280866) (.leaf 0)))) (.node (.node (.node (.leaf 59615) (.leaf 0)) (.node (.leaf 213177) (.leaf
  0))) (.node (.node (.leaf 90653) (.leaf 0)) (.node (.leaf 151819) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 89991) (.leaf 281219)) (.node (.leaf 526844) (.leaf 0))) (.node
  (.node (.leaf 503820) (.leaf 0)) (.node (.leaf 647748) (.leaf 0)))) (.node (.node (.node (.leaf
  69277) (.leaf 750911)) (.node (.leaf 475099) (.leaf 0))) (.node (.node (.leaf 184636) (.leaf 0))
  (.node (.leaf 504896) (.leaf 0))))) (.node (.node (.node (.node (.leaf 428188) (.leaf 283246))
  (.node (.leaf 128351) (.leaf 0))) (.node (.node (.leaf 461783) (.leaf 0)) (.node (.leaf 106281)
  (.leaf 0)))) (.node (.node (.node (.leaf 125646) (.leaf 0)) (.node (.leaf 59794) (.leaf 0)))
  (.node (.node (.leaf 836324) (.leaf 0)) (.node (.leaf 57561) (.leaf 0))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 425670) (.leaf 101969)) (.node (.leaf 80605)
  (.leaf 0))) (.node (.node (.leaf 79863) (.leaf 0)) (.node (.leaf 298204) (.leaf 0)))) (.node
  (.node (.node (.leaf 149945) (.leaf 104803)) (.node (.leaf 194912) (.leaf 0))) (.node (.node
  (.leaf 361468) (.leaf 0)) (.node (.leaf 212975) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  246733) (.leaf 2493835)) (.node (.leaf 120437) (.leaf 0))) (.node (.node (.leaf 189192) (.leaf
  0)) (.node (.leaf 146384) (.leaf 0)))) (.node (.node (.node (.leaf 50420) (.leaf 1364242))
  (.node (.leaf 87581) (.leaf 0))) (.node (.node (.leaf 665970) (.leaf 0)) (.node (.leaf 349990)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 158270) (.leaf 302257)) (.node (.leaf
  260543) (.leaf 0))) (.node (.node (.leaf 137064) (.leaf 0)) (.node (.leaf 245205) (.leaf 0))))
  (.node (.node (.node (.leaf 60661) (.leaf 858295)) (.node (.leaf 704604) (.leaf 0))) (.node
  (.node (.leaf 355032) (.leaf 0)) (.node (.leaf 171150) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 267518) (.leaf 330860)) (.node (.leaf 416606) (.leaf 0))) (.node (.node (.leaf 157683)
  (.leaf 0)) (.node (.leaf 314675) (.leaf 0)))) (.node (.node (.node (.leaf 61707) (.leaf 0))
  (.node (.leaf 54163) (.leaf 0))) (.node (.node (.leaf 368494) (.leaf 0)) (.node (.leaf 156512)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 164488) (.leaf 908885)) (.node
  (.leaf 237692) (.leaf 0))) (.node (.node (.leaf 985470) (.leaf 0)) (.node (.leaf 479483) (.leaf
  0)))) (.node (.node (.node (.leaf 248269) (.leaf 559930)) (.node (.leaf 28179) (.leaf 0)))
  (.node (.node (.leaf 2030376) (.leaf 0)) (.node (.leaf 369337) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 109024) (.leaf 1424651)) (.node (.leaf 32009) (.leaf 0))) (.node (.node
  (.leaf 47383) (.leaf 0)) (.node (.leaf 350883) (.leaf 0)))) (.node (.node (.node (.leaf 301879)
  (.leaf 0)) (.node (.leaf 113107) (.leaf 0))) (.node (.node (.leaf 312566) (.leaf 0)) (.node
  (.leaf 279450) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 90027) (.leaf 4244761))
  (.node (.leaf 48640) (.leaf 0))) (.node (.node (.leaf 157725) (.leaf 0)) (.node (.leaf 1171460)
  (.leaf 0)))) (.node (.node (.node (.leaf 8705484) (.leaf 235706)) (.node (.leaf 77558) (.leaf
  0))) (.node (.node (.leaf 123777) (.leaf 0)) (.node (.leaf 152893) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 104321) (.leaf 699272)) (.node (.leaf 144429) (.leaf 0))) (.node (.node
  (.leaf 543246) (.leaf 0)) (.node (.leaf 122067) (.leaf 0)))) (.node (.node (.node (.leaf 631773)
  (.leaf 0)) (.node (.leaf 498184) (.leaf 0))) (.node (.node (.leaf 987059) (.leaf 0)) (.node
  (.leaf 88579) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 294943)
  (.leaf 164025)) (.node (.leaf 287723) (.leaf 0))) (.node (.node (.leaf 525006) (.leaf 0)) (.node
  (.leaf 47717) (.leaf 0)))) (.node (.node (.node (.leaf 197233) (.leaf 96190)) (.node (.leaf
  84398) (.leaf 0))) (.node (.node (.leaf 3467365) (.leaf 0)) (.node (.leaf 348314) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 47356) (.leaf 321593)) (.node (.leaf 61336) (.leaf 0)))
  (.node (.node (.leaf 472137) (.leaf 0)) (.node (.leaf 121752) (.leaf 0)))) (.node (.node (.node
  (.leaf 51643) (.leaf 0)) (.node (.leaf 285618) (.leaf 0))) (.node (.node (.leaf 290062) (.leaf
  0)) (.node (.leaf 385271) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 209213)
  (.leaf 104030)) (.node (.leaf 60816) (.leaf 0))) (.node (.node (.leaf 113892) (.leaf 0)) (.node
  (.leaf 174806) (.leaf 0)))) (.node (.node (.node (.leaf 101197) (.leaf 2426989)) (.node (.leaf
  262986) (.leaf 0))) (.node (.node (.leaf 1547142) (.leaf 0)) (.node (.leaf 579588) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 171054) (.leaf 1293866)) (.node (.leaf 122514) (.leaf 0)))
  (.node (.node (.leaf 592078) (.leaf 0)) (.node (.leaf 164459) (.leaf 0)))) (.node (.node (.node
  (.leaf 127431) (.leaf 0)) (.node (.leaf 297292) (.leaf 0))) (.node (.node (.leaf 68716) (.leaf
  0)) (.node (.leaf 265342) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf
  6341250) (.leaf 71363)) (.node (.leaf 322847) (.leaf 0))) (.node (.node (.leaf 240685) (.leaf
  0)) (.node (.leaf 163181) (.leaf 0)))) (.node (.node (.node (.leaf 50138) (.leaf 1088804))
  (.node (.leaf 83811) (.leaf 0))) (.node (.node (.leaf 1190811) (.leaf 0)) (.node (.leaf 1666098)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 265481) (.leaf 395680)) (.node (.leaf 143005)
  (.leaf 0))) (.node (.node (.leaf 81763) (.leaf 0)) (.node (.leaf 1878534) (.leaf 0)))) (.node
  (.node (.node (.leaf 58729) (.leaf 0)) (.node (.leaf 72466) (.leaf 0))) (.node (.node (.leaf
  64140) (.leaf 0)) (.node (.leaf 108107) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  215326) (.leaf 195178)) (.node (.leaf 132041) (.leaf 0))) (.node (.node (.leaf 498631) (.leaf
  0)) (.node (.leaf 4848146) (.leaf 0)))) (.node (.node (.node (.leaf 68884) (.leaf 625685))
  (.node (.leaf 52052) (.leaf 0))) (.node (.node (.leaf 335037) (.leaf 0)) (.node (.leaf 2167616)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 202539) (.leaf 749759)) (.node (.leaf 371990)
  (.leaf 0))) (.node (.node (.leaf 118149) (.leaf 0)) (.node (.leaf 281088) (.leaf 0)))) (.node
  (.node (.node (.leaf 130952) (.leaf 0)) (.node (.leaf 66242) (.leaf 0))) (.node (.node (.leaf
  71033) (.leaf 0)) (.node (.leaf 133190) (.leaf 0)))))))))

/-- Certificate definition `vCertSub01_2`. -/
def vCertSub01_2 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2219357) (.leaf 61421))
  (.node (.leaf 184641) (.leaf 0))) (.node (.node (.leaf 69324) (.leaf 0)) (.node (.leaf 128697)
  (.leaf 0)))) (.node (.node (.node (.leaf 228524) (.leaf 387292)) (.node (.leaf 455227) (.leaf
  0))) (.node (.node (.leaf 322843) (.leaf 0)) (.node (.leaf 168668) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 231104) (.leaf 205277)) (.node (.leaf 317803) (.leaf 0))) (.node (.node
  (.leaf 96778) (.leaf 0)) (.node (.leaf 261755) (.leaf 0)))) (.node (.node (.node (.leaf 52423)
  (.leaf 2780642)) (.node (.leaf 163845) (.leaf 0))) (.node (.node (.leaf 200465) (.leaf 0))
  (.node (.leaf 1679640) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 163364) (.leaf
  56168)) (.node (.leaf 401181) (.leaf 0))) (.node (.node (.leaf 143296) (.leaf 0)) (.node (.leaf
  81009) (.leaf 0)))) (.node (.node (.node (.leaf 55126) (.leaf 1492546)) (.node (.leaf 1425641)
  (.leaf 0))) (.node (.node (.leaf 415365) (.leaf 0)) (.node (.leaf 217335) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 252405) (.leaf 383195)) (.node (.leaf 75507) (.leaf 0))) (.node
  (.node (.leaf 155532) (.leaf 0)) (.node (.leaf 1578210) (.leaf 0)))) (.node (.node (.node (.leaf
  58478) (.leaf 0)) (.node (.leaf 88815) (.leaf 0))) (.node (.node (.leaf 101074) (.leaf 0))
  (.node (.leaf 412074) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 151504)
  (.leaf 75948)) (.node (.leaf 129095) (.leaf 0))) (.node (.node (.leaf 18410963) (.leaf 0))
  (.node (.leaf 139611) (.leaf 0)))) (.node (.node (.node (.leaf 130301) (.leaf 976714)) (.node
  (.leaf 58246) (.leaf 0))) (.node (.node (.leaf 447119) (.leaf 0)) (.node (.leaf 372730) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 434121) (.leaf 2394336)) (.node (.leaf 87229) (.leaf
  0))) (.node (.node (.leaf 132946) (.leaf 0)) (.node (.leaf 473444) (.leaf 0)))) (.node (.node
  (.node (.leaf 535492) (.leaf 0)) (.node (.leaf 66146) (.leaf 0))) (.node (.node (.leaf 131018)
  (.leaf 0)) (.node (.leaf 89007) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 214093)
  (.leaf 965026)) (.node (.leaf 112966) (.leaf 0))) (.node (.node (.leaf 443675) (.leaf 0)) (.node
  (.leaf 910854) (.leaf 0)))) (.node (.node (.node (.leaf 250777) (.leaf 1574493)) (.node (.leaf
  111098) (.leaf 0))) (.node (.node (.leaf 97546) (.leaf 0)) (.node (.leaf 491329) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 43721) (.leaf 1666957)) (.node (.leaf 27589) (.leaf 0)))
  (.node (.node (.leaf 341612) (.leaf 0)) (.node (.leaf 363322) (.leaf 0)))) (.node (.node (.node
  (.leaf 396501) (.leaf 0)) (.node (.leaf 40854) (.leaf 0))) (.node (.node (.leaf 336087) (.leaf
  0)) (.node (.leaf 158842) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.leaf 917627) (.leaf 335057)) (.node (.leaf 204380) (.leaf 0))) (.node (.node (.leaf 104085)
  (.leaf 0)) (.node (.leaf 187125) (.leaf 0)))) (.node (.node (.node (.leaf 686291) (.leaf
  298807)) (.node (.leaf 88129) (.leaf 0))) (.node (.node (.leaf 266194) (.leaf 0)) (.node (.leaf
  88819) (.leaf 0))))) (.node (.node (.node (.node (.leaf 48147) (.leaf 883681)) (.node (.leaf
  22317) (.leaf 0))) (.node (.node (.leaf 104357) (.leaf 0)) (.node (.leaf 214659) (.leaf 0))))
  (.node (.node (.node (.leaf 102731) (.leaf 8486912)) (.node (.leaf 307075) (.leaf 0))) (.node
  (.node (.leaf 693994) (.leaf 0)) (.node (.leaf 195195) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 285665) (.leaf 178805)) (.node (.leaf 123406) (.leaf 0))) (.node (.node
  (.leaf 110602) (.leaf 0)) (.node (.leaf 201006) (.leaf 0)))) (.node (.node (.node (.leaf 86917)
  (.leaf 314680)) (.node (.leaf 115807) (.leaf 0))) (.node (.node (.leaf 4357603) (.leaf 0))
  (.node (.leaf 74920) (.leaf 0))))) (.node (.node (.node (.node (.leaf 159390) (.leaf 623027))
  (.node (.leaf 217456) (.leaf 0))) (.node (.node (.leaf 195612) (.leaf 0)) (.node (.leaf 124339)
  (.leaf 0)))) (.node (.node (.node (.leaf 61966) (.leaf 0)) (.node (.leaf 179941) (.leaf 0)))
  (.node (.node (.leaf 380400) (.leaf 0)) (.node (.leaf 1044694) (.leaf 0))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 1802891) (.leaf 266339)) (.node (.leaf 163436) (.leaf 0)))
  (.node (.node (.leaf 338590) (.leaf 0)) (.node (.leaf 159200) (.leaf 0)))) (.node (.node (.node
  (.leaf 58340) (.leaf 303015)) (.node (.leaf 45262) (.leaf 0))) (.node (.node (.leaf 1841301)
  (.leaf 0)) (.node (.leaf 2065702) (.leaf 0))))) (.node (.node (.node (.node (.leaf 221386)
  (.leaf 360448)) (.node (.leaf 68387) (.leaf 0))) (.node (.node (.leaf 132769) (.leaf 0)) (.node
  (.leaf 678459) (.leaf 0)))) (.node (.node (.node (.leaf 99865) (.leaf 0)) (.node (.leaf 1007892)
  (.leaf 0))) (.node (.node (.leaf 54142) (.leaf 0)) (.node (.leaf 116756) (.leaf 0)))))) (.node
  (.node (.node (.node (.node (.leaf 514264) (.leaf 114554)) (.node (.leaf 252004) (.leaf 0)))
  (.node (.node (.leaf 216709) (.leaf 0)) (.node (.leaf 928425) (.leaf 0)))) (.node (.node (.node
  (.leaf 323950) (.leaf 487887)) (.node (.leaf 226936) (.leaf 0))) (.node (.node (.leaf 253190)
  (.leaf 0)) (.node (.leaf 1606181) (.leaf 0))))) (.node (.node (.node (.node (.leaf 337232)
  (.leaf 398712)) (.node (.leaf 187000) (.leaf 0))) (.node (.node (.leaf 147579) (.leaf 0)) (.node
  (.leaf 336569) (.leaf 0)))) (.node (.node (.node (.leaf 64486) (.leaf 0)) (.node (.leaf 52802)
  (.leaf 0))) (.node (.node (.leaf 146065) (.leaf 0)) (.node (.leaf 119373) (.leaf 0)))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 488319) (.leaf 352072)) (.node
  (.leaf 169518) (.leaf 0))) (.node (.node (.leaf 55556) (.leaf 0)) (.node (.leaf 244180) (.leaf
  0)))) (.node (.node (.node (.leaf 2266040) (.leaf 365390)) (.node (.leaf 41693) (.leaf 0)))
  (.node (.node (.leaf 296028) (.leaf 0)) (.node (.leaf 296102) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 120088) (.leaf 2962467)) (.node (.leaf 43680) (.leaf 0))) (.node (.node (.leaf
  84366) (.leaf 0)) (.node (.leaf 210370) (.leaf 0)))) (.node (.node (.node (.leaf 281336) (.leaf
  1699411)) (.node (.leaf 133454) (.leaf 0))) (.node (.node (.leaf 974373) (.leaf 0)) (.node
  (.leaf 893740) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 147698) (.leaf 159669))
  (.node (.leaf 448858) (.leaf 0))) (.node (.node (.leaf 262292) (.leaf 0)) (.node (.leaf 572811)
  (.leaf 0)))) (.node (.node (.node (.leaf 203928) (.leaf 1689375)) (.node (.leaf 155513) (.leaf
  0))) (.node (.node (.leaf 1387992) (.leaf 0)) (.node (.leaf 120062) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 2176523) (.leaf 453084)) (.node (.leaf 26662) (.leaf 0))) (.node (.node
  (.leaf 96838) (.leaf 0)) (.node (.leaf 148582) (.leaf 0)))) (.node (.node (.node (.leaf 224208)
  (.leaf 0)) (.node (.leaf 78308) (.leaf 0))) (.node (.node (.leaf 131538) (.leaf 0)) (.node
  (.leaf 2384737) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 814252) (.leaf
  69562)) (.node (.leaf 412517) (.leaf 0))) (.node (.node (.leaf 1014898) (.leaf 0)) (.node (.leaf
  445143) (.leaf 0)))) (.node (.node (.node (.leaf 152198) (.leaf 498981)) (.node (.leaf 53608)
  (.leaf 0))) (.node (.node (.leaf 2123522) (.leaf 0)) (.node (.leaf 157206) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 66988) (.leaf 543260)) (.node (.leaf 619346) (.leaf 0))) (.node
  (.node (.leaf 74941) (.leaf 0)) (.node (.leaf 308245) (.leaf 0)))) (.node (.node (.node (.leaf
  82118) (.leaf 0)) (.node (.leaf 149861) (.leaf 0))) (.node (.node (.leaf 147851) (.leaf 0))
  (.node (.leaf 215851) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 56700) (.leaf
  109445)) (.node (.leaf 262262) (.leaf 0))) (.node (.node (.leaf 340332) (.leaf 0)) (.node (.leaf
  3309249) (.leaf 0)))) (.node (.node (.node (.leaf 216675) (.leaf 552278)) (.node (.leaf 109951)
  (.leaf 0))) (.node (.node (.leaf 107437) (.leaf 0)) (.node (.leaf 165922) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 55088) (.leaf 654696)) (.node (.leaf 77936) (.leaf 0))) (.node
  (.node (.leaf 206048) (.leaf 0)) (.node (.leaf 122614) (.leaf 0)))) (.node (.node (.node (.leaf
  361039) (.leaf 0)) (.node (.leaf 85176) (.leaf 0))) (.node (.node (.leaf 1876549) (.leaf 0))
  (.node (.leaf 108375) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  251066) (.leaf 231114)) (.node (.leaf 194347) (.leaf 0))) (.node (.node (.leaf 117434) (.leaf
  0)) (.node (.leaf 266668) (.leaf 0)))) (.node (.node (.node (.leaf 407919) (.leaf 127525))
  (.node (.leaf 95783) (.leaf 0))) (.node (.node (.leaf 389421) (.leaf 0)) (.node (.leaf 149267)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 119254) (.leaf 933029)) (.node (.leaf 58360)
  (.leaf 0))) (.node (.node (.leaf 261038) (.leaf 0)) (.node (.leaf 322040) (.leaf 0)))) (.node
  (.node (.node (.leaf 101900) (.leaf 6590692)) (.node (.leaf 173853) (.leaf 0))) (.node (.node
  (.leaf 116729) (.leaf 0)) (.node (.leaf 175912) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 543713) (.leaf 161209)) (.node (.leaf 163564) (.leaf 0))) (.node (.node (.leaf
  135455) (.leaf 0)) (.node (.leaf 2315465) (.leaf 0)))) (.node (.node (.node (.leaf 126470)
  (.leaf 626983)) (.node (.leaf 153320) (.leaf 0))) (.node (.node (.leaf 95227) (.leaf 0)) (.node
  (.leaf 629640) (.leaf 0))))) (.node (.node (.node (.node (.leaf 75861) (.leaf 220519)) (.node
  (.leaf 54892) (.leaf 0))) (.node (.node (.leaf 1331962) (.leaf 0)) (.node (.leaf 194986) (.leaf
  0)))) (.node (.node (.node (.leaf 70464) (.leaf 0)) (.node (.leaf 1335388) (.leaf 0))) (.node
  (.node (.leaf 92414) (.leaf 0)) (.node (.leaf 157523) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 994321) (.leaf 172996)) (.node (.leaf 288916) (.leaf 0))) (.node
  (.node (.leaf 272252) (.leaf 0)) (.node (.leaf 257546) (.leaf 0)))) (.node (.node (.node (.leaf
  73898) (.leaf 1622478)) (.node (.leaf 279743) (.leaf 0))) (.node (.node (.leaf 1505592) (.leaf
  0)) (.node (.leaf 1065154) (.leaf 0))))) (.node (.node (.node (.node (.leaf 376748) (.leaf
  222469)) (.node (.leaf 67061) (.leaf 0))) (.node (.node (.leaf 2655497) (.leaf 0)) (.node (.leaf
  265628) (.leaf 0)))) (.node (.node (.node (.leaf 26047) (.leaf 0)) (.node (.leaf 58812) (.leaf
  0))) (.node (.node (.leaf 45873) (.leaf 0)) (.node (.leaf 104393) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 519078) (.leaf 113012)) (.node (.leaf 69083) (.leaf 0))) (.node
  (.node (.leaf 2025747) (.leaf 0)) (.node (.leaf 348025) (.leaf 0)))) (.node (.node (.node (.leaf
  218999) (.leaf 2245183)) (.node (.leaf 42816) (.leaf 0))) (.node (.node (.leaf 733852) (.leaf
  0)) (.node (.leaf 6332464) (.leaf 0))))) (.node (.node (.node (.node (.leaf 310844) (.leaf
  894204)) (.node (.leaf 525375) (.leaf 0))) (.node (.node (.leaf 1219549) (.leaf 0)) (.node
  (.leaf 138713) (.leaf 0)))) (.node (.node (.node (.leaf 143218) (.leaf 0)) (.node (.leaf 44730)
  (.leaf 0))) (.node (.node (.leaf 129899) (.leaf 0)) (.node (.leaf 77157) (.leaf 0)))))))))

/-- Certificate definition `vCertSub01_3`. -/
def vCertSub01_3 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 4844296) (.leaf 92354))
  (.node (.leaf 445656) (.leaf 0))) (.node (.node (.leaf 287130) (.leaf 0)) (.node (.leaf 127615)
  (.leaf 0)))) (.node (.node (.node (.leaf 239325) (.leaf 777479)) (.node (.leaf 91139) (.leaf
  0))) (.node (.node (.leaf 205468) (.leaf 0)) (.node (.leaf 110612) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 105432) (.leaf 557344)) (.node (.leaf 86741) (.leaf 0))) (.node (.node
  (.leaf 154048) (.leaf 0)) (.node (.leaf 8845000) (.leaf 0)))) (.node (.node (.node (.leaf 38414)
  (.leaf 1243132)) (.node (.leaf 32228) (.leaf 0))) (.node (.node (.leaf 178977) (.leaf 0)) (.node
  (.leaf 136742) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 623997) (.leaf 172392))
  (.node (.leaf 1179695) (.leaf 0))) (.node (.node (.leaf 230233) (.leaf 0)) (.node (.leaf 633947)
  (.leaf 0)))) (.node (.node (.node (.leaf 74127) (.leaf 607875)) (.node (.leaf 96487) (.leaf 0)))
  (.node (.node (.leaf 313500) (.leaf 0)) (.node (.leaf 347625) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 73652) (.leaf 770443)) (.node (.leaf 56693) (.leaf 0))) (.node (.node (.leaf
  105939) (.leaf 0)) (.node (.leaf 1438350) (.leaf 0)))) (.node (.node (.node (.leaf 492640)
  (.leaf 0)) (.node (.leaf 172358) (.leaf 0))) (.node (.node (.leaf 70716) (.leaf 0)) (.node
  (.leaf 276599) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 160243) (.leaf
  208209)) (.node (.leaf 216061) (.leaf 0))) (.node (.node (.leaf 444664) (.leaf 0)) (.node (.leaf
  97711) (.leaf 0)))) (.node (.node (.node (.leaf 386573) (.leaf 157533)) (.node (.leaf 74534)
  (.leaf 0))) (.node (.node (.leaf 1372852) (.leaf 0)) (.node (.leaf 253813) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 416693) (.leaf 554305)) (.node (.leaf 51810) (.leaf 0))) (.node
  (.node (.leaf 146674) (.leaf 0)) (.node (.leaf 571776) (.leaf 0)))) (.node (.node (.node (.leaf
  105930) (.leaf 0)) (.node (.leaf 127744) (.leaf 0))) (.node (.node (.leaf 122012) (.leaf 0))
  (.node (.leaf 145943) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 80117) (.leaf
  79008)) (.node (.leaf 80064) (.leaf 0))) (.node (.node (.leaf 366482) (.leaf 0)) (.node (.leaf
  2817813) (.leaf 0)))) (.node (.node (.node (.leaf 109544) (.leaf 1020425)) (.node (.leaf 99890)
  (.leaf 0))) (.node (.node (.leaf 1861591) (.leaf 0)) (.node (.leaf 440698) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 120728) (.leaf 1905143)) (.node (.leaf 90728) (.leaf 0))) (.node
  (.node (.leaf 1381043) (.leaf 0)) (.node (.leaf 133873) (.leaf 0)))) (.node (.node (.node (.leaf
  528768) (.leaf 0)) (.node (.leaf 48877) (.leaf 0))) (.node (.node (.leaf 125584) (.leaf 0))
  (.node (.leaf 176839) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  975326) (.leaf 112520)) (.node (.leaf 138311) (.leaf 0))) (.node (.node (.leaf 80321) (.leaf 0))
  (.node (.leaf 274996) (.leaf 0)))) (.node (.node (.node (.leaf 134336) (.leaf 493014)) (.node
  (.leaf 162278) (.leaf 0))) (.node (.node (.leaf 1750726) (.leaf 0)) (.node (.leaf 308738) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 138799) (.leaf 257198)) (.node (.leaf 790231) (.leaf
  0))) (.node (.node (.leaf 152898) (.leaf 0)) (.node (.leaf 165309) (.leaf 0)))) (.node (.node
  (.node (.leaf 175427) (.leaf 6110223)) (.node (.leaf 212785) (.leaf 0))) (.node (.node (.leaf
  122711) (.leaf 0)) (.node (.leaf 416302) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 252818) (.leaf 75196)) (.node (.leaf 127672) (.leaf 0))) (.node (.node (.leaf 145189)
  (.leaf 0)) (.node (.leaf 240082) (.leaf 0)))) (.node (.node (.node (.leaf 104825) (.leaf
  2726260)) (.node (.leaf 2433502) (.leaf 0))) (.node (.node (.leaf 134411) (.leaf 0)) (.node
  (.leaf 423121) (.leaf 0))))) (.node (.node (.node (.node (.leaf 117045) (.leaf 169135)) (.node
  (.leaf 189501) (.leaf 0))) (.node (.node (.leaf 495169) (.leaf 0)) (.node (.leaf 246721) (.leaf
  0)))) (.node (.node (.node (.leaf 33556) (.leaf 0)) (.node (.leaf 34445) (.leaf 0))) (.node
  (.node (.leaf 79152) (.leaf 0)) (.node (.leaf 313957) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 506175) (.leaf 968643)) (.node (.leaf 139242) (.leaf 0))) (.node
  (.node (.leaf 491319) (.leaf 0)) (.node (.leaf 229249) (.leaf 0)))) (.node (.node (.node (.leaf
  268753) (.leaf 199460)) (.node (.leaf 73756) (.leaf 0))) (.node (.node (.leaf 3855206) (.leaf
  0)) (.node (.leaf 165589) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1931788) (.leaf
  242643)) (.node (.leaf 33979) (.leaf 0))) (.node (.node (.leaf 73762) (.leaf 0)) (.node (.leaf
  123522) (.leaf 0)))) (.node (.node (.node (.leaf 154389) (.leaf 0)) (.node (.leaf 562464) (.leaf
  0))) (.node (.node (.leaf 144925) (.leaf 0)) (.node (.leaf 1068768) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 96139) (.leaf 2194877)) (.node (.leaf 34352) (.leaf 0))) (.node
  (.node (.leaf 203013) (.leaf 0)) (.node (.leaf 360878) (.leaf 0)))) (.node (.node (.node (.leaf
  896069) (.leaf 467509)) (.node (.leaf 77523) (.leaf 0))) (.node (.node (.leaf 299885) (.leaf 0))
  (.node (.leaf 2733801) (.leaf 0))))) (.node (.node (.node (.node (.leaf 259082) (.leaf 252195))
  (.node (.leaf 239880) (.leaf 0))) (.node (.node (.leaf 1264008) (.leaf 0)) (.node (.leaf 175652)
  (.leaf 0)))) (.node (.node (.node (.leaf 79644) (.leaf 0)) (.node (.leaf 158717) (.leaf 0)))
  (.node (.node (.leaf 199240) (.leaf 0)) (.node (.leaf 219390) (.leaf 0))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 736029) (.leaf 83701)) (.node (.leaf 108470)
  (.leaf 0))) (.node (.node (.leaf 1780434) (.leaf 0)) (.node (.leaf 144276) (.leaf 0)))) (.node
  (.node (.node (.leaf 633335) (.leaf 1581786)) (.node (.leaf 51689) (.leaf 0))) (.node (.node
  (.leaf 217981) (.leaf 0)) (.node (.leaf 169482) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  134041) (.leaf 982907)) (.node (.leaf 81446) (.leaf 0))) (.node (.node (.leaf 418054) (.leaf 0))
  (.node (.leaf 347610) (.leaf 0)))) (.node (.node (.node (.leaf 45620) (.leaf 1163916)) (.node
  (.leaf 53180) (.leaf 0))) (.node (.node (.leaf 1934430) (.leaf 0)) (.node (.leaf 669916) (.leaf
  0)))))) (.node (.node (.node (.node (.node (.leaf 202457) (.leaf 522049)) (.node (.leaf 369601)
  (.leaf 0))) (.node (.node (.leaf 442263) (.leaf 0)) (.node (.leaf 95355) (.leaf 0)))) (.node
  (.node (.node (.leaf 134873) (.leaf 1983049)) (.node (.leaf 133265) (.leaf 0))) (.node (.node
  (.leaf 358334) (.leaf 0)) (.node (.leaf 114022) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  118377) (.leaf 2692290)) (.node (.leaf 192535) (.leaf 0))) (.node (.node (.leaf 204998) (.leaf
  0)) (.node (.leaf 211877) (.leaf 0)))) (.node (.node (.node (.leaf 153646) (.leaf 0)) (.node
  (.leaf 60222) (.leaf 0))) (.node (.node (.leaf 146000) (.leaf 0)) (.node (.leaf 415445) (.leaf
  0))))))) (.node (.node (.node (.node (.node (.node (.leaf 463216) (.leaf 298208)) (.node (.leaf
  247779) (.leaf 0))) (.node (.node (.leaf 214110) (.leaf 0)) (.node (.leaf 210192) (.leaf 0))))
  (.node (.node (.node (.leaf 495423) (.leaf 401966)) (.node (.leaf 95514) (.leaf 0))) (.node
  (.node (.leaf 1532976) (.leaf 0)) (.node (.leaf 156983) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 166528) (.leaf 148781)) (.node (.leaf 19865) (.leaf 0))) (.node (.node (.leaf
  90286) (.leaf 0)) (.node (.leaf 220806) (.leaf 0)))) (.node (.node (.node (.leaf 39432) (.leaf
  0)) (.node (.leaf 917061) (.leaf 0))) (.node (.node (.leaf 266077) (.leaf 0)) (.node (.leaf
  267682) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 149301) (.leaf 140172)) (.node
  (.leaf 296159) (.leaf 0))) (.node (.node (.leaf 135030) (.leaf 0)) (.node (.leaf 864951) (.leaf
  0)))) (.node (.node (.node (.leaf 796433) (.leaf 278156)) (.node (.leaf 416698) (.leaf 0)))
  (.node (.node (.leaf 688759) (.leaf 0)) (.node (.leaf 321629) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 118424) (.leaf 620346)) (.node (.leaf 71757) (.leaf 0))) (.node (.node (.leaf
  307696) (.leaf 0)) (.node (.leaf 87773) (.leaf 0)))) (.node (.node (.node (.leaf 42096) (.leaf
  0)) (.node (.leaf 3917478) (.leaf 0))) (.node (.node (.leaf 110620) (.leaf 0)) (.node (.leaf
  87760) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1209982) (.leaf
  82640)) (.node (.leaf 133144) (.leaf 0))) (.node (.node (.leaf 223171) (.leaf 0)) (.node (.leaf
  85254) (.leaf 0)))) (.node (.node (.node (.leaf 113973) (.leaf 110151)) (.node (.leaf 55349)
  (.leaf 0))) (.node (.node (.leaf 717611) (.leaf 0)) (.node (.leaf 21275503) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 456687) (.leaf 900969)) (.node (.leaf 95185) (.leaf 0))) (.node
  (.node (.leaf 269213) (.leaf 0)) (.node (.leaf 263234) (.leaf 0)))) (.node (.node (.node (.leaf
  45955) (.leaf 0)) (.node (.leaf 105214) (.leaf 0))) (.node (.node (.leaf 82682) (.leaf 0))
  (.node (.leaf 659277) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 530002) (.leaf
  67366)) (.node (.leaf 44512) (.leaf 0))) (.node (.node (.leaf 336441) (.leaf 0)) (.node (.leaf
  321412) (.leaf 0)))) (.node (.node (.node (.leaf 104847) (.leaf 5607630)) (.node (.leaf 557661)
  (.leaf 0))) (.node (.node (.leaf 80245) (.leaf 0)) (.node (.leaf 2563788) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 842775) (.leaf 1131927)) (.node (.leaf 72391) (.leaf 0))) (.node
  (.node (.leaf 609378) (.leaf 0)) (.node (.leaf 225812) (.leaf 0)))) (.node (.node (.node (.leaf
  75287) (.leaf 0)) (.node (.leaf 59244) (.leaf 0))) (.node (.node (.leaf 116237) (.leaf 0))
  (.node (.leaf 265160) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 314000)
  (.leaf 164694)) (.node (.leaf 1711940) (.leaf 0))) (.node (.node (.leaf 441752) (.leaf 0))
  (.node (.leaf 346801) (.leaf 0)))) (.node (.node (.node (.leaf 39591) (.leaf 579960)) (.node
  (.leaf 124845) (.leaf 0))) (.node (.node (.leaf 666634) (.leaf 0)) (.node (.leaf 211738) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 161603) (.leaf 464498)) (.node (.leaf 217948) (.leaf
  0))) (.node (.node (.leaf 79073) (.leaf 0)) (.node (.leaf 132157) (.leaf 0)))) (.node (.node
  (.node (.leaf 192454) (.leaf 0)) (.node (.leaf 74919) (.leaf 0))) (.node (.node (.leaf 219545)
  (.leaf 0)) (.node (.leaf 145482) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  279872) (.leaf 319644)) (.node (.leaf 90198) (.leaf 0))) (.node (.node (.leaf 1108753) (.leaf
  0)) (.node (.leaf 572897) (.leaf 0)))) (.node (.node (.node (.leaf 326754) (.leaf 4524931))
  (.node (.leaf 76072) (.leaf 0))) (.node (.node (.leaf 189067) (.leaf 0)) (.node (.leaf 465151)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 93825) (.leaf 236758)) (.node (.leaf 99817)
  (.leaf 0))) (.node (.node (.leaf 140832) (.leaf 0)) (.node (.leaf 75071) (.leaf 0)))) (.node
  (.node (.node (.leaf 82471) (.leaf 0)) (.node (.leaf 71794) (.leaf 0))) (.node (.node (.leaf
  1965567) (.leaf 0)) (.node (.leaf 84191) (.leaf 0)))))))))

/-- Certificate definition `vCertSub01_4`. -/
def vCertSub01_4 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 4797955) (.leaf 106831))
  (.node (.leaf 256205) (.leaf 0))) (.node (.node (.leaf 90762) (.leaf 0)) (.node (.leaf 51062)
  (.leaf 0)))) (.node (.node (.node (.leaf 151929) (.leaf 271636)) (.node (.leaf 85120) (.leaf
  0))) (.node (.node (.leaf 2062270) (.leaf 0)) (.node (.leaf 79508) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 69966) (.leaf 429720)) (.node (.leaf 464484) (.leaf 0))) (.node (.node
  (.leaf 161815) (.leaf 0)) (.node (.leaf 227578) (.leaf 0)))) (.node (.node (.node (.leaf 112734)
  (.leaf 2077898)) (.node (.leaf 80326) (.leaf 0))) (.node (.node (.leaf 1175603) (.leaf 0))
  (.node (.leaf 1025389) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 165195) (.leaf
  87148)) (.node (.leaf 310273) (.leaf 0))) (.node (.node (.leaf 303160) (.leaf 0)) (.node (.leaf
  97591) (.leaf 0)))) (.node (.node (.node (.leaf 100573) (.leaf 5522140)) (.node (.leaf 283617)
  (.leaf 0))) (.node (.node (.leaf 1272494) (.leaf 0)) (.node (.leaf 91638) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 206902) (.leaf 445022)) (.node (.leaf 89764) (.leaf 0))) (.node
  (.node (.leaf 134970) (.leaf 0)) (.node (.leaf 340082) (.leaf 0)))) (.node (.node (.node (.leaf
  63021) (.leaf 0)) (.node (.leaf 311864) (.leaf 0))) (.node (.node (.leaf 128450) (.leaf 0))
  (.node (.leaf 291138) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 1061796)
  (.leaf 48582)) (.node (.leaf 172433) (.leaf 0))) (.node (.node (.leaf 1254014) (.leaf 0)) (.node
  (.leaf 353575) (.leaf 0)))) (.node (.node (.node (.leaf 136870) (.leaf 302899)) (.node (.leaf
  54815) (.leaf 0))) (.node (.node (.leaf 355172) (.leaf 0)) (.node (.leaf 909500) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 241703) (.leaf 1119272)) (.node (.leaf 403331) (.leaf 0)))
  (.node (.node (.leaf 80214) (.leaf 0)) (.node (.leaf 784630) (.leaf 0)))) (.node (.node (.node
  (.leaf 67474) (.leaf 0)) (.node (.leaf 47169) (.leaf 0))) (.node (.node (.leaf 97733) (.leaf 0))
  (.node (.leaf 94369) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 204129) (.leaf
  190077)) (.node (.leaf 256033) (.leaf 0))) (.node (.node (.leaf 607135) (.leaf 0)) (.node (.leaf
  2983625) (.leaf 0)))) (.node (.node (.node (.leaf 117565) (.leaf 905981)) (.node (.leaf 161205)
  (.leaf 0))) (.node (.node (.leaf 190094) (.leaf 0)) (.node (.leaf 370958) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 48185) (.leaf 756778)) (.node (.leaf 31276) (.leaf 0))) (.node
  (.node (.leaf 230321) (.leaf 0)) (.node (.leaf 3240330) (.leaf 0)))) (.node (.node (.node (.leaf
  100851) (.leaf 0)) (.node (.leaf 74591) (.leaf 0))) (.node (.node (.leaf 123683) (.leaf 0))
  (.node (.leaf 95115) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  393642) (.leaf 2394050)) (.node (.leaf 115759) (.leaf 0))) (.node (.node (.leaf 140546) (.leaf
  0)) (.node (.leaf 150489) (.leaf 0)))) (.node (.node (.node (.leaf 3597313) (.leaf 159648))
  (.node (.leaf 80482) (.leaf 0))) (.node (.node (.leaf 143014) (.leaf 0)) (.node (.leaf 113199)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 49564) (.leaf 2977297)) (.node (.leaf 28492)
  (.leaf 0))) (.node (.node (.leaf 96179) (.leaf 0)) (.node (.leaf 313318) (.leaf 0)))) (.node
  (.node (.node (.leaf 230061) (.leaf 2126999)) (.node (.leaf 73679) (.leaf 0))) (.node (.node
  (.leaf 470147) (.leaf 0)) (.node (.leaf 301610) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 471713) (.leaf 498948)) (.node (.leaf 73223) (.leaf 0))) (.node (.node (.leaf
  170195) (.leaf 0)) (.node (.leaf 535042) (.leaf 0)))) (.node (.node (.node (.leaf 214519) (.leaf
  295341)) (.node (.leaf 92561) (.leaf 0))) (.node (.node (.leaf 1393419) (.leaf 0)) (.node (.leaf
  110996) (.leaf 0))))) (.node (.node (.node (.node (.leaf 354729) (.leaf 1486029)) (.node (.leaf
  148043) (.leaf 0))) (.node (.node (.leaf 131638) (.leaf 0)) (.node (.leaf 74321) (.leaf 0))))
  (.node (.node (.node (.leaf 927688) (.leaf 0)) (.node (.leaf 96573) (.leaf 0))) (.node (.node
  (.leaf 127281) (.leaf 0)) (.node (.leaf 532320) (.leaf 0))))))) (.node (.node (.node (.node
  (.node (.node (.leaf 361041) (.leaf 189414)) (.node (.leaf 380304) (.leaf 0))) (.node (.node
  (.leaf 183465) (.leaf 0)) (.node (.leaf 343367) (.leaf 0)))) (.node (.node (.node (.leaf 102012)
  (.leaf 563429)) (.node (.leaf 195096) (.leaf 0))) (.node (.node (.leaf 4440820) (.leaf 0))
  (.node (.leaf 387975) (.leaf 0))))) (.node (.node (.node (.node (.leaf 739295) (.leaf 196162))
  (.node (.leaf 127450) (.leaf 0))) (.node (.node (.leaf 166186) (.leaf 0)) (.node (.leaf 159023)
  (.leaf 0)))) (.node (.node (.node (.leaf 41572) (.leaf 0)) (.node (.leaf 1144550) (.leaf 0)))
  (.node (.node (.leaf 65447) (.leaf 0)) (.node (.leaf 68772) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 241819) (.leaf 114977)) (.node (.leaf 70695) (.leaf 0))) (.node (.node
  (.leaf 257902) (.leaf 0)) (.node (.leaf 980875) (.leaf 0)))) (.node (.node (.node (.leaf 292511)
  (.leaf 696609)) (.node (.leaf 161062) (.leaf 0))) (.node (.node (.leaf 977881) (.leaf 0)) (.node
  (.leaf 1183234) (.leaf 0))))) (.node (.node (.node (.node (.leaf 112438) (.leaf 193724)) (.node
  (.leaf 721611) (.leaf 0))) (.node (.node (.leaf 375698) (.leaf 0)) (.node (.leaf 137209) (.leaf
  0)))) (.node (.node (.node (.leaf 38970) (.leaf 0)) (.node (.leaf 63671) (.leaf 0))) (.node
  (.node (.leaf 146317) (.leaf 0)) (.node (.leaf 62184) (.leaf 0))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 579948) (.leaf 150271)) (.node (.leaf 278675) (.leaf
  0))) (.node (.node (.leaf 49754) (.leaf 0)) (.node (.leaf 325037) (.leaf 0)))) (.node (.node
  (.node (.leaf 898481) (.leaf 318174)) (.node (.leaf 80259) (.leaf 0))) (.node (.node (.leaf
  88322) (.leaf 0)) (.node (.leaf 214352) (.leaf 0))))) (.node (.node (.node (.node (.leaf 82723)
  (.leaf 744398)) (.node (.leaf 64699) (.leaf 0))) (.node (.node (.leaf 144376) (.leaf 0)) (.node
  (.leaf 356523) (.leaf 0)))) (.node (.node (.node (.leaf 89010) (.leaf 1006915)) (.node (.leaf
  554337) (.leaf 0))) (.node (.node (.leaf 489540) (.leaf 0)) (.node (.leaf 172843) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 143881) (.leaf 292517)) (.node (.leaf 207144) (.leaf
  0))) (.node (.node (.leaf 175905) (.leaf 0)) (.node (.leaf 696204) (.leaf 0)))) (.node (.node
  (.node (.leaf 73951) (.leaf 649777)) (.node (.leaf 79833) (.leaf 0))) (.node (.node (.leaf
  615494) (.leaf 0)) (.node (.leaf 122338) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  161889) (.leaf 610990)) (.node (.leaf 38431) (.leaf 0))) (.node (.node (.leaf 89123) (.leaf 0))
  (.node (.leaf 129365) (.leaf 0)))) (.node (.node (.node (.leaf 113880) (.leaf 0)) (.node (.leaf
  322365) (.leaf 0))) (.node (.node (.leaf 233665) (.leaf 0)) (.node (.leaf 346705) (.leaf
  0))))))) (.node (.node (.node (.node (.node (.node (.leaf 535993) (.leaf 81530)) (.node (.leaf
  302093) (.leaf 0))) (.node (.node (.leaf 2537933) (.leaf 0)) (.node (.leaf 182293) (.leaf 0))))
  (.node (.node (.node (.leaf 174111) (.leaf 1093168)) (.node (.leaf 29176) (.leaf 0))) (.node
  (.node (.leaf 689433) (.leaf 0)) (.node (.leaf 525407) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 103055) (.leaf 1751928)) (.node (.leaf 156882) (.leaf 0))) (.node (.node (.leaf 247757)
  (.leaf 0)) (.node (.leaf 536167) (.leaf 0)))) (.node (.node (.node (.leaf 268701) (.leaf 0))
  (.node (.leaf 98330) (.leaf 0))) (.node (.node (.leaf 70855) (.leaf 0)) (.node (.leaf 101000)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 111776) (.leaf 189953)) (.node (.leaf
  72814) (.leaf 0))) (.node (.node (.leaf 2777288) (.leaf 0)) (.node (.leaf 1651950) (.leaf 0))))
  (.node (.node (.node (.leaf 126311) (.leaf 5923891)) (.node (.leaf 59922) (.leaf 0))) (.node
  (.node (.leaf 121993) (.leaf 0)) (.node (.leaf 198635) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 113525) (.leaf 1599777)) (.node (.leaf 271627) (.leaf 0))) (.node (.node (.leaf 226185)
  (.leaf 0)) (.node (.leaf 202875) (.leaf 0)))) (.node (.node (.node (.leaf 102874) (.leaf 0))
  (.node (.leaf 201762) (.leaf 0))) (.node (.node (.leaf 854703) (.leaf 0)) (.node (.leaf 174334)
  (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 165661) (.leaf 61719))
  (.node (.leaf 349914) (.leaf 0))) (.node (.node (.leaf 402731) (.leaf 0)) (.node (.leaf 123551)
  (.leaf 0)))) (.node (.node (.node (.leaf 189840) (.leaf 246115)) (.node (.leaf 102491) (.leaf
  0))) (.node (.node (.leaf 428251) (.leaf 0)) (.node (.leaf 198240) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 86152) (.leaf 542223)) (.node (.leaf 130145) (.leaf 0))) (.node (.node
  (.leaf 171825) (.leaf 0)) (.node (.leaf 191868) (.leaf 0)))) (.node (.node (.node (.leaf 227579)
  (.leaf 8608979)) (.node (.leaf 72417) (.leaf 0))) (.node (.node (.leaf 188613) (.leaf 0)) (.node
  (.leaf 360781) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 243956) (.leaf 117205))
  (.node (.leaf 1615384) (.leaf 0))) (.node (.node (.leaf 132388) (.leaf 0)) (.node (.leaf 450286)
  (.leaf 0)))) (.node (.node (.node (.leaf 68117) (.leaf 734077)) (.node (.leaf 407178) (.leaf
  0))) (.node (.node (.leaf 202777) (.leaf 0)) (.node (.leaf 388364) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 82976) (.leaf 462345)) (.node (.leaf 37436) (.leaf 0))) (.node (.node
  (.leaf 2454618) (.leaf 0)) (.node (.leaf 89307) (.leaf 0)))) (.node (.node (.node (.leaf 95734)
  (.leaf 0)) (.node (.leaf 92740) (.leaf 0))) (.node (.node (.leaf 342127) (.leaf 0)) (.node
  (.leaf 175144) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 318838) (.leaf
  406816)) (.node (.leaf 153618) (.leaf 0))) (.node (.node (.leaf 364244) (.leaf 0)) (.node (.leaf
  310508) (.leaf 0)))) (.node (.node (.node (.leaf 130822) (.leaf 356628)) (.node (.leaf 369051)
  (.leaf 0))) (.node (.node (.leaf 1438520) (.leaf 0)) (.node (.leaf 1766849) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 1542672) (.leaf 387470)) (.node (.leaf 32384) (.leaf 0))) (.node
  (.node (.leaf 304148) (.leaf 0)) (.node (.leaf 803391) (.leaf 0)))) (.node (.node (.node (.leaf
  23956) (.leaf 0)) (.node (.leaf 121890) (.leaf 0))) (.node (.node (.leaf 81278) (.leaf 0))
  (.node (.leaf 1109244) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 5537309) (.leaf
  117929)) (.node (.leaf 36962) (.leaf 0))) (.node (.node (.leaf 147615) (.leaf 0)) (.node (.leaf
  217535) (.leaf 0)))) (.node (.node (.node (.leaf 88046) (.leaf 651251)) (.node (.leaf 80790)
  (.leaf 0))) (.node (.node (.leaf 239586) (.leaf 0)) (.node (.leaf 120351776) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 638729) (.leaf 438571)) (.node (.leaf 649795) (.leaf 0)))
  (.node (.node (.leaf 818629) (.leaf 0)) (.node (.leaf 94820) (.leaf 0)))) (.node (.node (.node
  (.leaf 329847) (.leaf 0)) (.node (.leaf 96190) (.leaf 0))) (.node (.node (.leaf 103507) (.leaf
  0)) (.node (.leaf 71897) (.leaf 0)))))))))

/-- Certificate definition `vCertSub01_5`. -/
def vCertSub01_5 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1563225) (.leaf 51283))
  (.node (.leaf 309453) (.leaf 0))) (.node (.node (.leaf 127266) (.leaf 0)) (.node (.leaf 135718)
  (.leaf 0)))) (.node (.node (.node (.leaf 165535) (.leaf 664707)) (.node (.leaf 196939) (.leaf
  0))) (.node (.node (.leaf 107072) (.leaf 0)) (.node (.leaf 153728) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 57969) (.leaf 295088)) (.node (.leaf 342776) (.leaf 0))) (.node (.node
  (.leaf 416317) (.leaf 0)) (.node (.leaf 1334884) (.leaf 0)))) (.node (.node (.node (.leaf 33909)
  (.leaf 3026956)) (.node (.leaf 29307) (.leaf 0))) (.node (.node (.leaf 263382) (.leaf 0)) (.node
  (.leaf 187014) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 239982) (.leaf 72187))
  (.node (.leaf 17964374) (.leaf 0))) (.node (.node (.leaf 174019) (.leaf 0)) (.node (.leaf 90449)
  (.leaf 0)))) (.node (.node (.node (.leaf 78389) (.leaf 1319703)) (.node (.leaf 92310) (.leaf
  0))) (.node (.node (.leaf 398792) (.leaf 0)) (.node (.leaf 136955) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 102226) (.leaf 906369)) (.node (.leaf 455655) (.leaf 0))) (.node (.node
  (.leaf 142802) (.leaf 0)) (.node (.leaf 1025786) (.leaf 0)))) (.node (.node (.node (.leaf
  106098) (.leaf 0)) (.node (.leaf 322974) (.leaf 0))) (.node (.node (.leaf 117734) (.leaf 0))
  (.node (.leaf 219103) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 133833)
  (.leaf 739664)) (.node (.leaf 103656) (.leaf 0))) (.node (.node (.leaf 583924) (.leaf 0)) (.node
  (.leaf 96647) (.leaf 0)))) (.node (.node (.node (.leaf 1961586) (.leaf 276451)) (.node (.leaf
  40852) (.leaf 0))) (.node (.node (.leaf 449670) (.leaf 0)) (.node (.leaf 638856) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 121058) (.leaf 289472)) (.node (.leaf 48415) (.leaf 0)))
  (.node (.node (.leaf 116234) (.leaf 0)) (.node (.leaf 1023202) (.leaf 0)))) (.node (.node (.node
  (.leaf 89305) (.leaf 0)) (.node (.leaf 156674) (.leaf 0))) (.node (.node (.leaf 140265) (.leaf
  0)) (.node (.leaf 605168) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 202861)
  (.leaf 140284)) (.node (.leaf 61271) (.leaf 0))) (.node (.node (.leaf 246897) (.leaf 0)) (.node
  (.leaf 1186707) (.leaf 0)))) (.node (.node (.node (.leaf 576016) (.leaf 533451)) (.node (.leaf
  152180) (.leaf 0))) (.node (.node (.leaf 291233) (.leaf 0)) (.node (.leaf 1007791) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 245970) (.leaf 2033898)) (.node (.leaf 42455) (.leaf 0)))
  (.node (.node (.leaf 247465) (.leaf 0)) (.node (.leaf 95832) (.leaf 0)))) (.node (.node (.node
  (.leaf 365048) (.leaf 0)) (.node (.leaf 160755) (.leaf 0))) (.node (.node (.leaf 75776) (.leaf
  0)) (.node (.leaf 337287) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.leaf 360250) (.leaf 77429)) (.node (.leaf 87552) (.leaf 0))) (.node (.node (.leaf 135711)
  (.leaf 0)) (.node (.leaf 168006) (.leaf 0)))) (.node (.node (.node (.leaf 169274) (.leaf
  172278)) (.node (.leaf 66258) (.leaf 0))) (.node (.node (.leaf 4426891) (.leaf 0)) (.node (.leaf
  171347) (.leaf 0))))) (.node (.node (.node (.node (.leaf 261026) (.leaf 432581)) (.node (.leaf
  52332) (.leaf 0))) (.node (.node (.leaf 461502) (.leaf 0)) (.node (.leaf 161120) (.leaf 0))))
  (.node (.node (.node (.leaf 258015) (.leaf 38300692)) (.node (.leaf 97046) (.leaf 0))) (.node
  (.node (.leaf 183960) (.leaf 0)) (.node (.leaf 978912) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 313455) (.leaf 104722)) (.node (.leaf 94914) (.leaf 0))) (.node (.node
  (.leaf 259261) (.leaf 0)) (.node (.leaf 587138) (.leaf 0)))) (.node (.node (.node (.leaf 113610)
  (.leaf 11288081)) (.node (.leaf 460157) (.leaf 0))) (.node (.node (.leaf 251725) (.leaf 0))
  (.node (.leaf 209202) (.leaf 0))))) (.node (.node (.node (.node (.leaf 488241) (.leaf 313405))
  (.node (.leaf 84869) (.leaf 0))) (.node (.node (.leaf 737041) (.leaf 0)) (.node (.leaf 71181)
  (.leaf 0)))) (.node (.node (.node (.leaf 26312) (.leaf 0)) (.node (.leaf 33687) (.leaf 0)))
  (.node (.node (.leaf 86384) (.leaf 0)) (.node (.leaf 595358) (.leaf 0))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 246055) (.leaf 191817)) (.node (.leaf 253541) (.leaf 0)))
  (.node (.node (.leaf 213099) (.leaf 0)) (.node (.leaf 1139936) (.leaf 0)))) (.node (.node (.node
  (.leaf 62105) (.leaf 125262)) (.node (.leaf 42226) (.leaf 0))) (.node (.node (.leaf 1752087)
  (.leaf 0)) (.node (.leaf 207334) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1311183)
  (.leaf 662300)) (.node (.leaf 81156) (.leaf 0))) (.node (.node (.leaf 61119) (.leaf 0)) (.node
  (.leaf 132774) (.leaf 0)))) (.node (.node (.node (.leaf 83146) (.leaf 0)) (.node (.leaf 164359)
  (.leaf 0))) (.node (.node (.leaf 117064) (.leaf 0)) (.node (.leaf 502924) (.leaf 0)))))) (.node
  (.node (.node (.node (.node (.leaf 80002) (.leaf 449601)) (.node (.leaf 56959) (.leaf 0)))
  (.node (.node (.leaf 200218) (.leaf 0)) (.node (.leaf 1215390) (.leaf 0)))) (.node (.node (.node
  (.leaf 232886) (.leaf 327800)) (.node (.leaf 233859) (.leaf 0))) (.node (.node (.leaf 119342)
  (.leaf 0)) (.node (.leaf 598038) (.leaf 0))))) (.node (.node (.node (.node (.leaf 372328) (.leaf
  139152)) (.node (.leaf 266071) (.leaf 0))) (.node (.node (.leaf 316461) (.leaf 0)) (.node (.leaf
  269393) (.leaf 0)))) (.node (.node (.node (.leaf 281903) (.leaf 0)) (.node (.leaf 339050) (.leaf
  0))) (.node (.node (.leaf 166554) (.leaf 0)) (.node (.leaf 108241) (.leaf 0))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 3701862) (.leaf 71614)) (.node (.leaf
  111858) (.leaf 0))) (.node (.node (.leaf 181180) (.leaf 0)) (.node (.leaf 321482) (.leaf 0))))
  (.node (.node (.node (.leaf 232052) (.leaf 357492)) (.node (.leaf 96199) (.leaf 0))) (.node
  (.node (.leaf 103159) (.leaf 0)) (.node (.leaf 404975) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 1814860) (.leaf 1503937)) (.node (.leaf 60185) (.leaf 0))) (.node (.node (.leaf 113585)
  (.leaf 0)) (.node (.leaf 253873) (.leaf 0)))) (.node (.node (.node (.leaf 67065) (.leaf
  1887031)) (.node (.leaf 48608) (.leaf 0))) (.node (.node (.leaf 1067876) (.leaf 0)) (.node
  (.leaf 777034) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 441534) (.leaf 529535))
  (.node (.leaf 107905) (.leaf 0))) (.node (.node (.leaf 245145) (.leaf 0)) (.node (.leaf 146085)
  (.leaf 0)))) (.node (.node (.node (.leaf 126851) (.leaf 1121083)) (.node (.leaf 292868) (.leaf
  0))) (.node (.node (.leaf 340453) (.leaf 0)) (.node (.leaf 690313) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 290690) (.leaf 335947)) (.node (.leaf 85815) (.leaf 0))) (.node (.node
  (.leaf 126118) (.leaf 0)) (.node (.leaf 1177476) (.leaf 0)))) (.node (.node (.node (.leaf 69391)
  (.leaf 0)) (.node (.leaf 83521) (.leaf 0))) (.node (.node (.leaf 219861) (.leaf 0)) (.node
  (.leaf 378179) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 384885) (.leaf
  634939)) (.node (.leaf 189319) (.leaf 0))) (.node (.node (.leaf 410192) (.leaf 0)) (.node (.leaf
  679926) (.leaf 0)))) (.node (.node (.node (.leaf 384935) (.leaf 572918)) (.node (.leaf 54310)
  (.leaf 0))) (.node (.node (.leaf 1694312) (.leaf 0)) (.node (.leaf 290203) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 80360) (.leaf 182901)) (.node (.leaf 21619) (.leaf 0))) (.node
  (.node (.leaf 51332) (.leaf 0)) (.node (.leaf 139928) (.leaf 0)))) (.node (.node (.node (.leaf
  81940) (.leaf 0)) (.node (.leaf 231594) (.leaf 0))) (.node (.node (.leaf 2334125) (.leaf 0))
  (.node (.leaf 107395) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 69263) (.leaf
  619890)) (.node (.leaf 125657) (.leaf 0))) (.node (.node (.leaf 170007) (.leaf 0)) (.node (.leaf
  593309) (.leaf 0)))) (.node (.node (.node (.leaf 655744) (.leaf 214884)) (.node (.leaf 190071)
  (.leaf 0))) (.node (.node (.leaf 1041692) (.leaf 0)) (.node (.leaf 203356) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 62529) (.leaf 758480)) (.node (.leaf 181329) (.leaf 0))) (.node
  (.node (.leaf 963407) (.leaf 0)) (.node (.leaf 67339) (.leaf 0)))) (.node (.node (.node (.leaf
  78958) (.leaf 0)) (.node (.leaf 363740) (.leaf 0))) (.node (.node (.leaf 1448428) (.leaf 0))
  (.node (.leaf 122816) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  1033474) (.leaf 47388)) (.node (.leaf 199544) (.leaf 0))) (.node (.node (.leaf 481111) (.leaf
  0)) (.node (.leaf 89589) (.leaf 0)))) (.node (.node (.node (.leaf 222569) (.leaf 91873)) (.node
  (.leaf 153459) (.leaf 0))) (.node (.node (.leaf 1715799) (.leaf 0)) (.node (.leaf 653932) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 110974) (.leaf 641887)) (.node (.leaf 188695) (.leaf
  0))) (.node (.node (.leaf 150763) (.leaf 0)) (.node (.leaf 168792) (.leaf 0)))) (.node (.node
  (.node (.leaf 31838) (.leaf 0)) (.node (.leaf 1305878) (.leaf 0))) (.node (.node (.leaf 89878)
  (.leaf 0)) (.node (.leaf 186318) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  393357) (.leaf 101773)) (.node (.leaf 49801) (.leaf 0))) (.node (.node (.leaf 203975) (.leaf 0))
  (.node (.leaf 274584) (.leaf 0)))) (.node (.node (.node (.leaf 54582) (.leaf 1142844)) (.node
  (.leaf 1415891) (.leaf 0))) (.node (.node (.leaf 267840) (.leaf 0)) (.node (.leaf 1436198)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 204873) (.leaf 794186)) (.node (.leaf 227371)
  (.leaf 0))) (.node (.node (.leaf 1186542) (.leaf 0)) (.node (.leaf 110981) (.leaf 0)))) (.node
  (.node (.node (.leaf 50927) (.leaf 0)) (.node (.leaf 85949) (.leaf 0))) (.node (.node (.leaf
  67863) (.leaf 0)) (.node (.leaf 146021) (.leaf 0))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 791917) (.leaf 75448)) (.node (.leaf 683846) (.leaf 0))) (.node (.node (.leaf
  565364) (.leaf 0)) (.node (.leaf 541714) (.leaf 0)))) (.node (.node (.node (.leaf 72896) (.leaf
  420010)) (.node (.leaf 109490) (.leaf 0))) (.node (.node (.leaf 1870207) (.leaf 0)) (.node
  (.leaf 704212) (.leaf 0))))) (.node (.node (.node (.node (.leaf 248262) (.leaf 2151166)) (.node
  (.leaf 66910) (.leaf 0))) (.node (.node (.leaf 164910) (.leaf 0)) (.node (.leaf 349249) (.leaf
  0)))) (.node (.node (.node (.leaf 759809) (.leaf 0)) (.node (.leaf 48887) (.leaf 0))) (.node
  (.node (.leaf 66893) (.leaf 0)) (.node (.leaf 132431) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 120861) (.leaf 622060)) (.node (.leaf 319104) (.leaf 0))) (.node (.node (.leaf
  2592385) (.leaf 0)) (.node (.leaf 994685) (.leaf 0)))) (.node (.node (.node (.leaf 94886) (.leaf
  1962480)) (.node (.leaf 37103) (.leaf 0))) (.node (.node (.leaf 174150) (.leaf 0)) (.node (.leaf
  562160) (.leaf 0))))) (.node (.node (.node (.node (.leaf 174540) (.leaf 1560206)) (.node (.leaf
  170558) (.leaf 0))) (.node (.node (.leaf 124849) (.leaf 0)) (.node (.leaf 143690) (.leaf 0))))
  (.node (.node (.node (.leaf 298526) (.leaf 0)) (.node (.leaf 36470) (.leaf 0))) (.node (.node
  (.leaf 248720) (.leaf 0)) (.node (.leaf 215192) (.leaf 0)))))))))

/-- Certificate definition `vCertSub01_6`. -/
def vCertSub01_6 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1391478) (.leaf 114880))
  (.node (.leaf 164785) (.leaf 0))) (.node (.node (.leaf 204226) (.leaf 0)) (.node (.leaf 189464)
  (.leaf 0)))) (.node (.node (.node (.leaf 115591) (.leaf 832345)) (.node (.leaf 191541) (.leaf
  0))) (.node (.node (.leaf 423624) (.leaf 0)) (.node (.leaf 289271) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 961077) (.leaf 309906)) (.node (.leaf 91732) (.leaf 0))) (.node (.node
  (.leaf 244181) (.leaf 0)) (.node (.leaf 663497) (.leaf 0)))) (.node (.node (.node (.leaf 44031)
  (.leaf 1919291)) (.node (.leaf 43416) (.leaf 0))) (.node (.node (.leaf 134627) (.leaf 0)) (.node
  (.leaf 5997029) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1233338) (.leaf 98989))
  (.node (.leaf 722699) (.leaf 0))) (.node (.node (.leaf 246137) (.leaf 0)) (.node (.leaf 72701)
  (.leaf 0)))) (.node (.node (.node (.leaf 140604) (.leaf 3425889)) (.node (.leaf 191019) (.leaf
  0))) (.node (.node (.leaf 197148) (.leaf 0)) (.node (.leaf 824620) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 458761) (.leaf 197714)) (.node (.leaf 270108) (.leaf 0))) (.node (.node
  (.leaf 222865) (.leaf 0)) (.node (.leaf 2193833) (.leaf 0)))) (.node (.node (.node (.leaf 70354)
  (.leaf 0)) (.node (.leaf 84471) (.leaf 0))) (.node (.node (.leaf 52346) (.leaf 0)) (.node (.leaf
  161767) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 124106) (.leaf 162874))
  (.node (.leaf 376945) (.leaf 0))) (.node (.node (.leaf 2540174) (.leaf 0)) (.node (.leaf 318032)
  (.leaf 0)))) (.node (.node (.node (.leaf 75378) (.leaf 682901)) (.node (.leaf 88805) (.leaf 0)))
  (.node (.node (.leaf 387517) (.leaf 0)) (.node (.leaf 535395) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 303023) (.leaf 476786)) (.node (.leaf 159990) (.leaf 0))) (.node (.node (.leaf
  84784) (.leaf 0)) (.node (.leaf 264196) (.leaf 0)))) (.node (.node (.node (.leaf 128734) (.leaf
  0)) (.node (.leaf 76528) (.leaf 0))) (.node (.node (.leaf 948617) (.leaf 0)) (.node (.leaf
  57372) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 196522) (.leaf 220780)) (.node
  (.leaf 369821) (.leaf 0))) (.node (.node (.leaf 180723) (.leaf 0)) (.node (.leaf 2288921) (.leaf
  0)))) (.node (.node (.node (.leaf 121292) (.leaf 641179)) (.node (.leaf 72070) (.leaf 0)))
  (.node (.node (.leaf 151435) (.leaf 0)) (.node (.leaf 326959) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 60571) (.leaf 2053006)) (.node (.leaf 29756) (.leaf 0))) (.node (.node (.leaf
  290537) (.leaf 0)) (.node (.leaf 214752) (.leaf 0)))) (.node (.node (.node (.leaf 235439) (.leaf
  0)) (.node (.leaf 128806) (.leaf 0))) (.node (.node (.leaf 848877) (.leaf 0)) (.node (.leaf
  81721) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1266246) (.leaf
  284127)) (.node (.leaf 123748) (.leaf 0))) (.node (.node (.leaf 258638) (.leaf 0)) (.node (.leaf
  174913) (.leaf 0)))) (.node (.node (.node (.leaf 1534337) (.leaf 243883)) (.node (.leaf 71163)
  (.leaf 0))) (.node (.node (.leaf 612824) (.leaf 0)) (.node (.leaf 160628) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 56296) (.leaf 355032)) (.node (.leaf 24027) (.leaf 0))) (.node
  (.node (.leaf 66424) (.leaf 0)) (.node (.leaf 121213) (.leaf 0)))) (.node (.node (.node (.leaf
  42959) (.leaf 3285216)) (.node (.leaf 3360746) (.leaf 0))) (.node (.node (.leaf 216114) (.leaf
  0)) (.node (.leaf 431409) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 384381)
  (.leaf 100424)) (.node (.leaf 302116) (.leaf 0))) (.node (.node (.leaf 83279) (.leaf 0)) (.node
  (.leaf 642628) (.leaf 0)))) (.node (.node (.node (.leaf 117166) (.leaf 449291)) (.node (.leaf
  1429015) (.leaf 0))) (.node (.node (.leaf 544353) (.leaf 0)) (.node (.leaf 147734) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 748552) (.leaf 265138)) (.node (.leaf 94557) (.leaf 0)))
  (.node (.node (.leaf 123935) (.leaf 0)) (.node (.leaf 152869) (.leaf 0)))) (.node (.node (.node
  (.leaf 41070) (.leaf 0)) (.node (.leaf 300697) (.leaf 0))) (.node (.node (.leaf 119898) (.leaf
  0)) (.node (.leaf 1259418) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf
  396739) (.leaf 116243)) (.node (.leaf 298448) (.leaf 0))) (.node (.node (.leaf 822482) (.leaf
  0)) (.node (.leaf 77543) (.leaf 0)))) (.node (.node (.node (.leaf 49436) (.leaf 1361571)) (.node
  (.leaf 46556) (.leaf 0))) (.node (.node (.leaf 5091380) (.leaf 0)) (.node (.leaf 559166) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 286170) (.leaf 3270379)) (.node (.leaf 48924) (.leaf
  0))) (.node (.node (.leaf 103923) (.leaf 0)) (.node (.leaf 181050) (.leaf 0)))) (.node (.node
  (.node (.leaf 118050) (.leaf 0)) (.node (.leaf 583579) (.leaf 0))) (.node (.node (.leaf 48171)
  (.leaf 0)) (.node (.leaf 199204) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 91337)
  (.leaf 264093)) (.node (.leaf 111682) (.leaf 0))) (.node (.node (.leaf 1066096) (.leaf 0))
  (.node (.leaf 557350) (.leaf 0)))) (.node (.node (.node (.leaf 160018) (.leaf 944647)) (.node
  (.leaf 271593) (.leaf 0))) (.node (.node (.leaf 364443) (.leaf 0)) (.node (.leaf 666627) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 756403) (.leaf 835842)) (.node (.leaf 55776) (.leaf
  0))) (.node (.node (.leaf 225321) (.leaf 0)) (.node (.leaf 184479) (.leaf 0)))) (.node (.node
  (.node (.leaf 591697) (.leaf 0)) (.node (.leaf 59114) (.leaf 0))) (.node (.node (.leaf 356013)
  (.leaf 0)) (.node (.leaf 114335) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.leaf 303941) (.leaf 95509)) (.node (.leaf 93153) (.leaf 0))) (.node (.node
  (.leaf 67718) (.leaf 0)) (.node (.leaf 127256) (.leaf 0)))) (.node (.node (.node (.leaf 406878)
  (.leaf 224359)) (.node (.leaf 77436) (.leaf 0))) (.node (.node (.leaf 1703224) (.leaf 0)) (.node
  (.leaf 121758) (.leaf 0))))) (.node (.node (.node (.node (.leaf 406630) (.leaf 4673614)) (.node
  (.leaf 109545) (.leaf 0))) (.node (.node (.leaf 84866) (.leaf 0)) (.node (.leaf 170434) (.leaf
  0)))) (.node (.node (.node (.leaf 150111) (.leaf 4216726)) (.node (.leaf 110483) (.leaf 0)))
  (.node (.node (.leaf 456077) (.leaf 0)) (.node (.leaf 508234) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 78469) (.leaf 223494)) (.node (.leaf 488585) (.leaf 0))) (.node
  (.node (.leaf 360914) (.leaf 0)) (.node (.leaf 167787) (.leaf 0)))) (.node (.node (.node (.leaf
  113214) (.leaf 1720929)) (.node (.leaf 137267) (.leaf 0))) (.node (.node (.leaf 2803455) (.leaf
  0)) (.node (.leaf 325242) (.leaf 0))))) (.node (.node (.node (.node (.leaf 477611) (.leaf
  353889)) (.node (.leaf 43141) (.leaf 0))) (.node (.node (.leaf 315675) (.leaf 0)) (.node (.leaf
  155266) (.leaf 0)))) (.node (.node (.node (.leaf 73280) (.leaf 0)) (.node (.leaf 33465) (.leaf
  0))) (.node (.node (.leaf 409771) (.leaf 0)) (.node (.leaf 579141) (.leaf 0))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 253949) (.leaf 85753)) (.node (.leaf 171739) (.leaf 0)))
  (.node (.node (.leaf 458859) (.leaf 0)) (.node (.leaf 4400911) (.leaf 0)))) (.node (.node (.node
  (.leaf 114754) (.leaf 189052)) (.node (.leaf 36874) (.leaf 0))) (.node (.node (.leaf 1321041)
  (.leaf 0)) (.node (.leaf 254281) (.leaf 0))))) (.node (.node (.node (.node (.leaf 99715) (.leaf
  934042)) (.node (.leaf 48945) (.leaf 0))) (.node (.node (.leaf 71549) (.leaf 0)) (.node (.leaf
  809281) (.leaf 0)))) (.node (.node (.node (.leaf 176277) (.leaf 0)) (.node (.leaf 167511) (.leaf
  0))) (.node (.node (.leaf 72841) (.leaf 0)) (.node (.leaf 319564) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 102616) (.leaf 441218)) (.node (.leaf 114935) (.leaf 0))) (.node
  (.node (.leaf 96752) (.leaf 0)) (.node (.leaf 4512974) (.leaf 0)))) (.node (.node (.node (.leaf
  465062) (.leaf 358571)) (.node (.leaf 126253) (.leaf 0))) (.node (.node (.leaf 101039) (.leaf
  0)) (.node (.leaf 141337) (.leaf 0))))) (.node (.node (.node (.node (.leaf 77143) (.leaf
  768549)) (.node (.leaf 56545) (.leaf 0))) (.node (.node (.leaf 383833) (.leaf 0)) (.node (.leaf
  214110) (.leaf 0)))) (.node (.node (.node (.leaf 149890) (.leaf 0)) (.node (.leaf 150358) (.leaf
  0))) (.node (.node (.leaf 373798) (.leaf 0)) (.node (.leaf 105852) (.leaf 0)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 435477) (.leaf 1112928)) (.node (.leaf 109636)
  (.leaf 0))) (.node (.node (.leaf 282427) (.leaf 0)) (.node (.leaf 95729) (.leaf 0)))) (.node
  (.node (.node (.leaf 1022894) (.leaf 110115)) (.node (.leaf 45634) (.leaf 0))) (.node (.node
  (.leaf 404763) (.leaf 0)) (.node (.leaf 181529) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  76756) (.leaf 356769)) (.node (.leaf 51730) (.leaf 0))) (.node (.node (.leaf 434876) (.leaf 0))
  (.node (.leaf 234919) (.leaf 0)))) (.node (.node (.node (.leaf 490820) (.leaf 49697739)) (.node
  (.leaf 165236) (.leaf 0))) (.node (.node (.leaf 144946) (.leaf 0)) (.node (.leaf 145360) (.leaf
  0)))))) (.node (.node (.node (.node (.node (.leaf 496385) (.leaf 344021)) (.node (.leaf 71787)
  (.leaf 0))) (.node (.node (.leaf 98693) (.leaf 0)) (.node (.leaf 247774) (.leaf 0)))) (.node
  (.node (.node (.leaf 254961) (.leaf 733065)) (.node (.leaf 97894) (.leaf 0))) (.node (.node
  (.leaf 333060) (.leaf 0)) (.node (.leaf 2034927) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 135424) (.leaf 529250)) (.node (.leaf 41192) (.leaf 0))) (.node (.node (.leaf 892762)
  (.leaf 0)) (.node (.leaf 188943) (.leaf 0)))) (.node (.node (.node (.leaf 141100) (.leaf 0))
  (.node (.leaf 178188) (.leaf 0))) (.node (.node (.leaf 153372) (.leaf 0)) (.node (.leaf 652845)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 716382) (.leaf 119717)) (.node
  (.leaf 666493) (.leaf 0))) (.node (.node (.leaf 331163) (.leaf 0)) (.node (.leaf 106757) (.leaf
  0)))) (.node (.node (.node (.leaf 38376) (.leaf 498799)) (.node (.leaf 184257) (.leaf 0)))
  (.node (.node (.leaf 1705903) (.leaf 0)) (.node (.leaf 406017) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 181221) (.leaf 119847)) (.node (.leaf 245184) (.leaf 0))) (.node (.node
  (.leaf 350925) (.leaf 0)) (.node (.leaf 789281) (.leaf 0)))) (.node (.node (.node (.leaf 38424)
  (.leaf 0)) (.node (.leaf 79320) (.leaf 0))) (.node (.node (.leaf 42297) (.leaf 0)) (.node (.leaf
  90931) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 694392) (.leaf 174645)) (.node
  (.leaf 560868) (.leaf 0))) (.node (.node (.leaf 1378611) (.leaf 0)) (.node (.leaf 458099) (.leaf
  0)))) (.node (.node (.node (.leaf 174229) (.leaf 1295500)) (.node (.leaf 71338) (.leaf 0)))
  (.node (.node (.leaf 476358) (.leaf 0)) (.node (.leaf 1206921) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 123862) (.leaf 365961)) (.node (.leaf 6960650) (.leaf 0))) (.node (.node
  (.leaf 146028) (.leaf 0)) (.node (.leaf 100939) (.leaf 0)))) (.node (.node (.node (.leaf 55290)
  (.leaf 0)) (.node (.leaf 57974) (.leaf 0))) (.node (.node (.leaf 117170) (.leaf 0)) (.node
  (.leaf 86714) (.leaf 0)))))))))

/-- Certificate definition `vCertSub01_7`. -/
def vCertSub01_7 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1069696) (.leaf 159042))
  (.node (.leaf 649731) (.leaf 0))) (.node (.node (.leaf 508012) (.leaf 0)) (.node (.leaf 154727)
  (.leaf 0)))) (.node (.node (.node (.leaf 865060) (.leaf 294706)) (.node (.leaf 46861) (.leaf
  0))) (.node (.node (.leaf 250512) (.leaf 0)) (.node (.leaf 130375) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 251870) (.leaf 1951653)) (.node (.leaf 40798) (.leaf 0))) (.node (.node
  (.leaf 402489) (.leaf 0)) (.node (.leaf 854325) (.leaf 0)))) (.node (.node (.node (.leaf 328692)
  (.leaf 2266511)) (.node (.leaf 53591) (.leaf 0))) (.node (.node (.leaf 431738) (.leaf 0)) (.node
  (.leaf 125061) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 258893) (.leaf 454430))
  (.node (.leaf 1299366) (.leaf 0))) (.node (.node (.leaf 155171) (.leaf 0)) (.node (.leaf 396894)
  (.leaf 0)))) (.node (.node (.node (.leaf 69990) (.leaf 903308)) (.node (.leaf 77905) (.leaf 0)))
  (.node (.node (.leaf 763313) (.leaf 0)) (.node (.leaf 380392) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 77233) (.leaf 6232890)) (.node (.leaf 29594) (.leaf 0))) (.node (.node (.leaf
  62124) (.leaf 0)) (.node (.leaf 140862) (.leaf 0)))) (.node (.node (.node (.leaf 5805234) (.leaf
  0)) (.node (.leaf 60121) (.leaf 0))) (.node (.node (.leaf 127344) (.leaf 0)) (.node (.leaf
  174585) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 282566) (.leaf 99019))
  (.node (.leaf 239932) (.leaf 0))) (.node (.node (.leaf 488068) (.leaf 0)) (.node (.leaf 99157)
  (.leaf 0)))) (.node (.node (.node (.leaf 99448) (.leaf 99616)) (.node (.leaf 139639) (.leaf 0)))
  (.node (.node (.leaf 613252) (.leaf 0)) (.node (.leaf 969100) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 197437) (.leaf 378525)) (.node (.leaf 105827) (.leaf 0))) (.node (.node (.leaf
  89694) (.leaf 0)) (.node (.leaf 459646) (.leaf 0)))) (.node (.node (.node (.leaf 296997) (.leaf
  0)) (.node (.leaf 228889) (.leaf 0))) (.node (.node (.leaf 57399) (.leaf 0)) (.node (.leaf
  279561) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 158949) (.leaf 92060)) (.node
  (.leaf 55223) (.leaf 0))) (.node (.node (.leaf 150130) (.leaf 0)) (.node (.leaf 5456267) (.leaf
  0)))) (.node (.node (.node (.leaf 117330) (.leaf 1115347)) (.node (.leaf 358171) (.leaf 0)))
  (.node (.node (.leaf 262360) (.leaf 0)) (.node (.leaf 619425) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 85042) (.leaf 752104)) (.node (.leaf 1078791) (.leaf 0))) (.node (.node (.leaf
  331014) (.leaf 0)) (.node (.leaf 125372) (.leaf 0)))) (.node (.node (.node (.leaf 329555) (.leaf
  0)) (.node (.leaf 105219) (.leaf 0))) (.node (.node (.leaf 274357) (.leaf 0)) (.node (.leaf
  101585) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1989804) (.leaf
  128517)) (.node (.leaf 75813) (.leaf 0))) (.node (.node (.leaf 251301) (.leaf 0)) (.node (.leaf
  145626) (.leaf 0)))) (.node (.node (.node (.leaf 164549) (.leaf 340392)) (.node (.leaf 117436)
  (.leaf 0))) (.node (.node (.leaf 702965) (.leaf 0)) (.node (.leaf 751149) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 418810) (.leaf 372232)) (.node (.leaf 196328) (.leaf 0))) (.node
  (.node (.leaf 273771) (.leaf 0)) (.node (.leaf 573380) (.leaf 0)))) (.node (.node (.node (.leaf
  63740) (.leaf 1983088)) (.node (.leaf 77795) (.leaf 0))) (.node (.node (.leaf 83658) (.leaf 0))
  (.node (.leaf 1376121) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 565517) (.leaf
  142580)) (.node (.leaf 432592) (.leaf 0))) (.node (.node (.leaf 232479) (.leaf 0)) (.node (.leaf
  269682) (.leaf 0)))) (.node (.node (.node (.leaf 170316) (.leaf 1514498)) (.node (.leaf 1484854)
  (.leaf 0))) (.node (.node (.leaf 241451) (.leaf 0)) (.node (.leaf 162934) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 197720) (.leaf 349684)) (.node (.leaf 50720) (.leaf 0))) (.node
  (.node (.leaf 268955) (.leaf 0)) (.node (.leaf 1632845) (.leaf 0)))) (.node (.node (.node (.leaf
  38769) (.leaf 0)) (.node (.leaf 39742) (.leaf 0))) (.node (.node (.leaf 46571) (.leaf 0)) (.node
  (.leaf 161032) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 432480) (.leaf
  401877)) (.node (.leaf 275507) (.leaf 0))) (.node (.node (.leaf 533928) (.leaf 0)) (.node (.leaf
  71560) (.leaf 0)))) (.node (.node (.node (.leaf 119106) (.leaf 224768)) (.node (.leaf 130071)
  (.leaf 0))) (.node (.node (.leaf 2912324) (.leaf 0)) (.node (.leaf 132888) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 480184) (.leaf 155760)) (.node (.leaf 49238) (.leaf 0))) (.node
  (.node (.leaf 135565) (.leaf 0)) (.node (.leaf 200908) (.leaf 0)))) (.node (.node (.node (.leaf
  34749) (.leaf 0)) (.node (.leaf 222832) (.leaf 0))) (.node (.node (.leaf 644802) (.leaf 0))
  (.node (.leaf 278409) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 146383) (.leaf
  257828)) (.node (.leaf 49266) (.leaf 0))) (.node (.node (.leaf 163659) (.leaf 0)) (.node (.leaf
  314112) (.leaf 0)))) (.node (.node (.node (.leaf 158660) (.leaf 519200)) (.node (.leaf 146338)
  (.leaf 0))) (.node (.node (.leaf 1481835) (.leaf 0)) (.node (.leaf 1371245) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 411540) (.leaf 247676)) (.node (.leaf 104286) (.leaf 0))) (.node
  (.node (.leaf 1590567) (.leaf 0)) (.node (.leaf 113690) (.leaf 0)))) (.node (.node (.node (.leaf
  81247) (.leaf 0)) (.node (.leaf 83213) (.leaf 0))) (.node (.node (.leaf 98341) (.leaf 0)) (.node
  (.leaf 77633) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  1379874) (.leaf 160935)) (.node (.leaf 418769) (.leaf 0))) (.node (.node (.leaf 272296) (.leaf
  0)) (.node (.leaf 348346) (.leaf 0)))) (.node (.node (.node (.leaf 444489) (.leaf 286146))
  (.node (.leaf 123129) (.leaf 0))) (.node (.node (.leaf 294837) (.leaf 0)) (.node (.leaf 96450)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 68674) (.leaf 2148411)) (.node (.leaf 147299)
  (.leaf 0))) (.node (.node (.leaf 93646) (.leaf 0)) (.node (.leaf 392394) (.leaf 0)))) (.node
  (.node (.node (.leaf 26958) (.leaf 1156652)) (.node (.leaf 65260) (.leaf 0))) (.node (.node
  (.leaf 903737) (.leaf 0)) (.node (.leaf 246881) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 99375) (.leaf 174976)) (.node (.leaf 1369103) (.leaf 0))) (.node (.node (.leaf
  169234) (.leaf 0)) (.node (.leaf 231364) (.leaf 0)))) (.node (.node (.node (.leaf 67449) (.leaf
  446553)) (.node (.leaf 135161) (.leaf 0))) (.node (.node (.leaf 448667) (.leaf 0)) (.node (.leaf
  67991) (.leaf 0))))) (.node (.node (.node (.node (.leaf 107421) (.leaf 1280144)) (.node (.leaf
  53324) (.leaf 0))) (.node (.node (.leaf 182154) (.leaf 0)) (.node (.leaf 251920) (.leaf 0))))
  (.node (.node (.node (.leaf 142126) (.leaf 0)) (.node (.leaf 188860) (.leaf 0))) (.node (.node
  (.leaf 114074) (.leaf 0)) (.node (.leaf 375197) (.leaf 0))))))) (.node (.node (.node (.node
  (.node (.node (.leaf 213410) (.leaf 1294954)) (.node (.leaf 223310) (.leaf 0))) (.node (.node
  (.leaf 262732) (.leaf 0)) (.node (.leaf 125462) (.leaf 0)))) (.node (.node (.node (.leaf
  3264168) (.leaf 183923)) (.node (.leaf 50932) (.leaf 0))) (.node (.node (.leaf 1371908) (.leaf
  0)) (.node (.leaf 222829) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1135837) (.leaf
  152183)) (.node (.leaf 25450) (.leaf 0))) (.node (.node (.leaf 126142) (.leaf 0)) (.node (.leaf
  189420) (.leaf 0)))) (.node (.node (.node (.leaf 61884) (.leaf 0)) (.node (.leaf 616573) (.leaf
  0))) (.node (.node (.leaf 64823) (.leaf 0)) (.node (.leaf 635082) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 282578) (.leaf 304427)) (.node (.leaf 198958) (.leaf 0))) (.node
  (.node (.leaf 85893) (.leaf 0)) (.node (.leaf 680336) (.leaf 0)))) (.node (.node (.node (.leaf
  251375) (.leaf 308416)) (.node (.leaf 158321) (.leaf 0))) (.node (.node (.leaf 376557) (.leaf
  0)) (.node (.leaf 8051636) (.leaf 0))))) (.node (.node (.node (.node (.leaf 360391) (.leaf
  957753)) (.node (.leaf 41243) (.leaf 0))) (.node (.node (.leaf 874970) (.leaf 0)) (.node (.leaf
  146997) (.leaf 0)))) (.node (.node (.node (.leaf 58185) (.leaf 0)) (.node (.leaf 194268) (.leaf
  0))) (.node (.node (.leaf 92628) (.leaf 0)) (.node (.leaf 227948) (.leaf 0)))))))) (.node (.node
  (.node (.node (.node (.node (.node (.leaf 415349) (.leaf 100606)) (.node (.leaf 117071) (.leaf
  0))) (.node (.node (.leaf 463430) (.leaf 0)) (.node (.leaf 68203) (.leaf 0)))) (.node (.node
  (.node (.leaf 71511) (.leaf 890006)) (.node (.leaf 73060) (.leaf 0))) (.node (.node (.leaf
  2088728) (.leaf 0)) (.node (.leaf 2159754) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  211178) (.leaf 1274148)) (.node (.leaf 457179) (.leaf 0))) (.node (.node (.leaf 424560) (.leaf
  0)) (.node (.leaf 154087) (.leaf 0)))) (.node (.node (.node (.leaf 48297) (.leaf 0)) (.node
  (.leaf 75955) (.leaf 0))) (.node (.node (.leaf 53952) (.leaf 0)) (.node (.leaf 128866) (.leaf
  0)))))) (.node (.node (.node (.node (.node (.leaf 203983) (.leaf 73893)) (.node (.leaf 49717)
  (.leaf 0))) (.node (.node (.leaf 6768467) (.leaf 0)) (.node (.leaf 240424) (.leaf 0)))) (.node
  (.node (.node (.leaf 76220) (.leaf 51406504)) (.node (.leaf 184953) (.leaf 0))) (.node (.node
  (.leaf 145973) (.leaf 0)) (.node (.leaf 567411) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  119569) (.leaf 912898)) (.node (.leaf 152305) (.leaf 0))) (.node (.node (.leaf 1699780) (.leaf
  0)) (.node (.leaf 407722) (.leaf 0)))) (.node (.node (.node (.leaf 72789) (.leaf 0)) (.node
  (.leaf 149213) (.leaf 0))) (.node (.node (.leaf 171284) (.leaf 0)) (.node (.leaf 134321) (.leaf
  0))))))) (.node (.node (.node (.node (.node (.node (.leaf 221919) (.leaf 103203)) (.node (.leaf
  319235) (.leaf 0))) (.node (.node (.leaf 176853) (.leaf 0)) (.node (.leaf 2765660) (.leaf 0))))
  (.node (.node (.node (.leaf 72491) (.leaf 1163491)) (.node (.leaf 163980) (.leaf 0))) (.node
  (.node (.leaf 270622) (.leaf 0)) (.node (.leaf 272955) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 389677) (.leaf 135785)) (.node (.leaf 415395) (.leaf 0))) (.node (.node (.leaf 66990)
  (.leaf 0)) (.node (.leaf 203253) (.leaf 0)))) (.node (.node (.node (.leaf 129444) (.leaf 0))
  (.node (.leaf 734351) (.leaf 0))) (.node (.node (.leaf 105077) (.leaf 0)) (.node (.leaf 342527)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 319006) (.leaf 270494)) (.node (.leaf
  104255) (.leaf 0))) (.node (.node (.leaf 269392) (.leaf 0)) (.node (.leaf 582346) (.leaf 0))))
  (.node (.node (.node (.leaf 188403) (.leaf 2676126)) (.node (.leaf 100659) (.leaf 0))) (.node
  (.node (.leaf 475719) (.leaf 0)) (.node (.leaf 568855) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 145446) (.leaf 230415)) (.node (.leaf 79389) (.leaf 0))) (.node (.node (.leaf 157656)
  (.leaf 0)) (.node (.leaf 149064) (.leaf 0)))) (.node (.node (.node (.leaf 36208) (.leaf 0))
  (.node (.leaf 204044) (.leaf 0))) (.node (.node (.leaf 424155) (.leaf 0)) (.node (.leaf 144981)
  (.leaf 0)))))))))

/-- Certificate definition `vCertTree01`. -/
def vCertTree01 : NatTree :=
  .node
    (.node (.node vCertSub01_0 vCertSub01_1) (.node vCertSub01_2 vCertSub01_3))
    (.node (.node vCertSub01_4 vCertSub01_5) (.node vCertSub01_6 vCertSub01_7))

end Papers.arxiv_2110_07264

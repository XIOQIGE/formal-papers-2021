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
# Certificate tree quadrant 10 for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `vCertSub10_0`. -/
def vCertSub10_0 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 10778388) (.leaf 88539))
  (.node (.leaf 107501) (.leaf 0))) (.node (.node (.leaf 73893) (.leaf 0)) (.node (.leaf 54859)
  (.leaf 0)))) (.node (.node (.node (.leaf 482172) (.leaf 265487)) (.node (.leaf 306117) (.leaf
  0))) (.node (.node (.leaf 454805) (.leaf 0)) (.node (.leaf 500591) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 501147) (.leaf 184336)) (.node (.leaf 134574) (.leaf 0))) (.node (.node
  (.leaf 463338) (.leaf 0)) (.node (.leaf 192583) (.leaf 0)))) (.node (.node (.node (.leaf 216859)
  (.leaf 5043351)) (.node (.leaf 94648) (.leaf 0))) (.node (.node (.leaf 134221) (.leaf 0)) (.node
  (.leaf 4273663) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 292082) (.leaf 90945))
  (.node (.leaf 594616) (.leaf 0))) (.node (.node (.leaf 763756) (.leaf 0)) (.node (.leaf 237603)
  (.leaf 0)))) (.node (.node (.node (.leaf 53215) (.leaf 1224112)) (.node (.leaf 244951) (.leaf
  0))) (.node (.node (.leaf 717934) (.leaf 0)) (.node (.leaf 578686) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 2336325) (.leaf 215244)) (.node (.leaf 106556) (.leaf 0))) (.node (.node
  (.leaf 99637) (.leaf 0)) (.node (.leaf 830995) (.leaf 0)))) (.node (.node (.node (.leaf 56064)
  (.leaf 0)) (.node (.leaf 96810) (.leaf 0))) (.node (.node (.leaf 35454) (.leaf 0)) (.node (.leaf
  2282700) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 226255) (.leaf 41696))
  (.node (.leaf 485323) (.leaf 0))) (.node (.node (.leaf 882815) (.leaf 0)) (.node (.leaf 207175)
  (.leaf 0)))) (.node (.node (.node (.leaf 66432) (.leaf 283881)) (.node (.leaf 27966) (.leaf 0)))
  (.node (.node (.leaf 556683) (.leaf 0)) (.node (.leaf 674775) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 125544) (.leaf 1271473)) (.node (.leaf 627560) (.leaf 0))) (.node (.node (.leaf
  84624) (.leaf 0)) (.node (.leaf 649682) (.leaf 0)))) (.node (.node (.node (.leaf 74587) (.leaf
  0)) (.node (.leaf 71405) (.leaf 0))) (.node (.node (.leaf 96471) (.leaf 0)) (.node (.leaf 83349)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 93670) (.leaf 398204)) (.node (.leaf
  222716) (.leaf 0))) (.node (.node (.leaf 692726) (.leaf 0)) (.node (.leaf 976147) (.leaf 0))))
  (.node (.node (.node (.leaf 50821) (.leaf 3238219)) (.node (.leaf 372520) (.leaf 0))) (.node
  (.node (.leaf 164235) (.leaf 0)) (.node (.leaf 421158) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 154546) (.leaf 881277)) (.node (.leaf 92331) (.leaf 0))) (.node (.node (.leaf 450207)
  (.leaf 0)) (.node (.leaf 173232) (.leaf 0)))) (.node (.node (.node (.leaf 95542) (.leaf 0))
  (.node (.leaf 78682) (.leaf 0))) (.node (.node (.leaf 1371775) (.leaf 0)) (.node (.leaf 58030)
  (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 275320) (.leaf 347411))
  (.node (.leaf 104177) (.leaf 0))) (.node (.node (.leaf 150441) (.leaf 0)) (.node (.leaf 1050243)
  (.leaf 0)))) (.node (.node (.node (.leaf 2866324) (.leaf 104082)) (.node (.leaf 174887) (.leaf
  0))) (.node (.node (.leaf 124213) (.leaf 0)) (.node (.leaf 276673) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 99221) (.leaf 537428)) (.node (.leaf 60981) (.leaf 0))) (.node (.node
  (.leaf 70603) (.leaf 0)) (.node (.leaf 373874) (.leaf 0)))) (.node (.node (.node (.leaf 82334)
  (.leaf 870145)) (.node (.leaf 345360) (.leaf 0))) (.node (.node (.leaf 642044) (.leaf 0)) (.node
  (.leaf 458602) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 266175) (.leaf 540060))
  (.node (.leaf 158684) (.leaf 0))) (.node (.node (.leaf 209265) (.leaf 0)) (.node (.leaf 224682)
  (.leaf 0)))) (.node (.node (.node (.leaf 294398) (.leaf 649856)) (.node (.leaf 228877) (.leaf
  0))) (.node (.node (.leaf 1333925) (.leaf 0)) (.node (.leaf 172909) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 86210) (.leaf 287386)) (.node (.leaf 37400) (.leaf 0))) (.node (.node
  (.leaf 68473) (.leaf 0)) (.node (.leaf 63740) (.leaf 0)))) (.node (.node (.node (.leaf 75600)
  (.leaf 0)) (.node (.leaf 1886901) (.leaf 0))) (.node (.node (.leaf 131943) (.leaf 0)) (.node
  (.leaf 384296) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 314553) (.leaf
  383058)) (.node (.leaf 348883) (.leaf 0))) (.node (.node (.leaf 1752646) (.leaf 0)) (.node
  (.leaf 156971) (.leaf 0)))) (.node (.node (.node (.leaf 332772) (.leaf 682188)) (.node (.leaf
  28337) (.leaf 0))) (.node (.node (.leaf 910865) (.leaf 0)) (.node (.leaf 333777) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 183856) (.leaf 360629)) (.node (.leaf 45952) (.leaf 0)))
  (.node (.node (.leaf 1232649) (.leaf 0)) (.node (.leaf 231381) (.leaf 0)))) (.node (.node (.node
  (.leaf 88192) (.leaf 0)) (.node (.leaf 512099) (.leaf 0))) (.node (.node (.leaf 86421) (.leaf
  0)) (.node (.leaf 103029) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 277611)
  (.leaf 112534)) (.node (.leaf 139769) (.leaf 0))) (.node (.node (.leaf 416851) (.leaf 0)) (.node
  (.leaf 414771) (.leaf 0)))) (.node (.node (.node (.leaf 114927) (.leaf 1879496)) (.node (.leaf
  87883) (.leaf 0))) (.node (.node (.leaf 409229) (.leaf 0)) (.node (.leaf 1440052) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 110037) (.leaf 2451546)) (.node (.leaf 89897) (.leaf 0)))
  (.node (.node (.leaf 609714) (.leaf 0)) (.node (.leaf 152534) (.leaf 0)))) (.node (.node (.node
  (.leaf 136177) (.leaf 0)) (.node (.leaf 177549) (.leaf 0))) (.node (.node (.leaf 154416) (.leaf
  0)) (.node (.leaf 103290) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.leaf 567614) (.leaf 166181)) (.node (.leaf 784291) (.leaf 0))) (.node (.node (.leaf
  85066) (.leaf 0)) (.node (.leaf 55167) (.leaf 0)))) (.node (.node (.node (.leaf 957870) (.leaf
  136832)) (.node (.leaf 55573) (.leaf 0))) (.node (.node (.leaf 497278) (.leaf 0)) (.node (.leaf
  83976) (.leaf 0))))) (.node (.node (.node (.node (.leaf 86246) (.leaf 683303)) (.node (.leaf
  84387) (.leaf 0))) (.node (.node (.leaf 193083) (.leaf 0)) (.node (.leaf 216625) (.leaf 0))))
  (.node (.node (.node (.leaf 98960) (.leaf 5822278)) (.node (.leaf 111657) (.leaf 0))) (.node
  (.node (.leaf 1754544) (.leaf 0)) (.node (.leaf 435452) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 94422) (.leaf 94538)) (.node (.leaf 234544) (.leaf 0))) (.node (.node
  (.leaf 93391) (.leaf 0)) (.node (.leaf 116184) (.leaf 0)))) (.node (.node (.node (.leaf 78333)
  (.leaf 1568786)) (.node (.leaf 85115) (.leaf 0))) (.node (.node (.leaf 8483626) (.leaf 0))
  (.node (.leaf 123094) (.leaf 0))))) (.node (.node (.node (.node (.leaf 335028) (.leaf 1839043))
  (.node (.leaf 71859) (.leaf 0))) (.node (.node (.leaf 93585) (.leaf 0)) (.node (.leaf 162739)
  (.leaf 0)))) (.node (.node (.node (.leaf 429431) (.leaf 0)) (.node (.leaf 125654) (.leaf 0)))
  (.node (.node (.leaf 97721) (.leaf 0)) (.node (.leaf 280892) (.leaf 0))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 1853864) (.leaf 173078)) (.node (.leaf 231327) (.leaf 0)))
  (.node (.node (.leaf 757450) (.leaf 0)) (.node (.leaf 275696) (.leaf 0)))) (.node (.node (.node
  (.leaf 148739) (.leaf 298282)) (.node (.leaf 30548) (.leaf 0))) (.node (.node (.leaf 497429)
  (.leaf 0)) (.node (.leaf 911814) (.leaf 0))))) (.node (.node (.node (.node (.leaf 195718) (.leaf
  1926225)) (.node (.leaf 144817) (.leaf 0))) (.node (.node (.leaf 43425) (.leaf 0)) (.node (.leaf
  1475109) (.leaf 0)))) (.node (.node (.node (.leaf 219334) (.leaf 0)) (.node (.leaf 110097)
  (.leaf 0))) (.node (.node (.leaf 40893) (.leaf 0)) (.node (.leaf 62094) (.leaf 0)))))) (.node
  (.node (.node (.node (.node (.leaf 103520) (.leaf 72590)) (.node (.leaf 70463) (.leaf 0)))
  (.node (.node (.leaf 225613) (.leaf 0)) (.node (.leaf 66026124) (.leaf 0)))) (.node (.node
  (.node (.leaf 115106) (.leaf 531441)) (.node (.leaf 91640) (.leaf 0))) (.node (.node (.leaf
  215996) (.leaf 0)) (.node (.leaf 364781) (.leaf 0))))) (.node (.node (.node (.node (.leaf 60041)
  (.leaf 3147439)) (.node (.leaf 111010) (.leaf 0))) (.node (.node (.leaf 180876) (.leaf 0))
  (.node (.leaf 781361) (.leaf 0)))) (.node (.node (.node (.leaf 236829) (.leaf 0)) (.node (.leaf
  142674) (.leaf 0))) (.node (.node (.leaf 224809) (.leaf 0)) (.node (.leaf 332777) (.leaf
  0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 266892) (.leaf 430033)) (.node
  (.leaf 308644) (.leaf 0))) (.node (.node (.leaf 273253) (.leaf 0)) (.node (.leaf 142314) (.leaf
  0)))) (.node (.node (.node (.leaf 457072) (.leaf 390981)) (.node (.leaf 60138) (.leaf 0)))
  (.node (.node (.leaf 1060318) (.leaf 0)) (.node (.leaf 393413) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 139178) (.leaf 1307745)) (.node (.leaf 56118) (.leaf 0))) (.node (.node
  (.leaf 81156) (.leaf 0)) (.node (.leaf 148655) (.leaf 0)))) (.node (.node (.node (.leaf 217126)
  (.leaf 3068744)) (.node (.leaf 43798) (.leaf 0))) (.node (.node (.leaf 258448) (.leaf 0)) (.node
  (.leaf 552901) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 399778) (.leaf 955051))
  (.node (.leaf 118181) (.leaf 0))) (.node (.node (.leaf 161072) (.leaf 0)) (.node (.leaf 393647)
  (.leaf 0)))) (.node (.node (.node (.leaf 880941) (.leaf 711119)) (.node (.leaf 262471) (.leaf
  0))) (.node (.node (.leaf 139405) (.leaf 0)) (.node (.leaf 119434) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 89199) (.leaf 272925)) (.node (.leaf 36915) (.leaf 0))) (.node (.node
  (.leaf 991880) (.leaf 0)) (.node (.leaf 227187) (.leaf 0)))) (.node (.node (.node (.leaf 235807)
  (.leaf 0)) (.node (.leaf 111763) (.leaf 0))) (.node (.node (.leaf 144232) (.leaf 0)) (.node
  (.leaf 200261) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 331505) (.leaf
  181305)) (.node (.leaf 206572) (.leaf 0))) (.node (.node (.leaf 236343) (.leaf 0)) (.node (.leaf
  114446) (.leaf 0)))) (.node (.node (.node (.leaf 33726) (.leaf 316561)) (.node (.leaf 1472363)
  (.leaf 0))) (.node (.node (.leaf 709581) (.leaf 0)) (.node (.leaf 273826) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 1013725) (.leaf 176367)) (.node (.leaf 196385) (.leaf 0))) (.node
  (.node (.leaf 233496) (.leaf 0)) (.node (.leaf 172062) (.leaf 0)))) (.node (.node (.node (.leaf
  52592) (.leaf 0)) (.node (.leaf 195103) (.leaf 0))) (.node (.node (.leaf 242458) (.leaf 0))
  (.node (.leaf 187705) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 395707) (.leaf
  389089)) (.node (.leaf 129999) (.leaf 0))) (.node (.node (.leaf 327634) (.leaf 0)) (.node (.leaf
  274107) (.leaf 0)))) (.node (.node (.node (.leaf 62756) (.leaf 643545)) (.node (.leaf 86345)
  (.leaf 0))) (.node (.node (.leaf 378020) (.leaf 0)) (.node (.leaf 1857738) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 120195) (.leaf 172202)) (.node (.leaf 534962) (.leaf 0))) (.node
  (.node (.leaf 1124223) (.leaf 0)) (.node (.leaf 182636) (.leaf 0)))) (.node (.node (.node (.leaf
  105627) (.leaf 0)) (.node (.leaf 64232) (.leaf 0))) (.node (.node (.leaf 49419) (.leaf 0))
  (.node (.leaf 38412) (.leaf 0)))))))))

/-- Certificate definition `vCertSub10_1`. -/
def vCertSub10_1 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1615740) (.leaf 77813))
  (.node (.leaf 204701) (.leaf 0))) (.node (.node (.leaf 2418833) (.leaf 0)) (.node (.leaf 88071)
  (.leaf 0)))) (.node (.node (.node (.leaf 71099) (.leaf 7710330)) (.node (.leaf 47906) (.leaf
  0))) (.node (.node (.leaf 94032) (.leaf 0)) (.node (.leaf 63198) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 125070) (.leaf 1806417)) (.node (.leaf 198726) (.leaf 0))) (.node (.node
  (.leaf 229486) (.leaf 0)) (.node (.leaf 1079057) (.leaf 0)))) (.node (.node (.node (.leaf 67103)
  (.leaf 1358883)) (.node (.leaf 73943) (.leaf 0))) (.node (.node (.leaf 342869) (.leaf 0)) (.node
  (.leaf 480150) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 318604) (.leaf 347376))
  (.node (.leaf 2093260) (.leaf 0))) (.node (.node (.leaf 762522) (.leaf 0)) (.node (.leaf 207567)
  (.leaf 0)))) (.node (.node (.node (.leaf 137789) (.leaf 2012022)) (.node (.leaf 59962) (.leaf
  0))) (.node (.node (.leaf 447775) (.leaf 0)) (.node (.leaf 195274) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 233122) (.leaf 1007105)) (.node (.leaf 58859) (.leaf 0))) (.node (.node
  (.leaf 222601) (.leaf 0)) (.node (.leaf 1453055) (.leaf 0)))) (.node (.node (.node (.leaf
  524594) (.leaf 0)) (.node (.leaf 109298) (.leaf 0))) (.node (.node (.leaf 78249) (.leaf 0))
  (.node (.leaf 87096) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 160426)
  (.leaf 57452)) (.node (.leaf 156102) (.leaf 0))) (.node (.node (.leaf 2005746) (.leaf 0)) (.node
  (.leaf 220501) (.leaf 0)))) (.node (.node (.node (.leaf 147190) (.leaf 166724)) (.node (.leaf
  608152) (.leaf 0))) (.node (.node (.leaf 458683) (.leaf 0)) (.node (.leaf 318768) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 219541) (.leaf 290877)) (.node (.leaf 52316) (.leaf 0)))
  (.node (.node (.leaf 52192) (.leaf 0)) (.node (.leaf 922691) (.leaf 0)))) (.node (.node (.node
  (.leaf 87773) (.leaf 0)) (.node (.leaf 515520) (.leaf 0))) (.node (.node (.leaf 137273) (.leaf
  0)) (.node (.leaf 174692) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 256076)
  (.leaf 80176)) (.node (.leaf 103151) (.leaf 0))) (.node (.node (.leaf 146111) (.leaf 0)) (.node
  (.leaf 509456) (.leaf 0)))) (.node (.node (.node (.leaf 73593) (.leaf 339905)) (.node (.leaf
  285514) (.leaf 0))) (.node (.node (.leaf 239587) (.leaf 0)) (.node (.leaf 1375866) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 101318) (.leaf 931027)) (.node (.leaf 78689) (.leaf 0)))
  (.node (.node (.leaf 381121) (.leaf 0)) (.node (.leaf 178216) (.leaf 0)))) (.node (.node (.node
  (.leaf 176949) (.leaf 0)) (.node (.leaf 133049) (.leaf 0))) (.node (.node (.leaf 124354) (.leaf
  0)) (.node (.leaf 327065) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.leaf 5686710) (.leaf 79367)) (.node (.leaf 50998) (.leaf 0))) (.node (.node (.leaf 143994)
  (.leaf 0)) (.node (.leaf 110283) (.leaf 0)))) (.node (.node (.node (.leaf 787239) (.leaf
  200423)) (.node (.leaf 73745) (.leaf 0))) (.node (.node (.leaf 229083) (.leaf 0)) (.node (.leaf
  1343046) (.leaf 0))))) (.node (.node (.node (.node (.leaf 270087) (.leaf 1079160)) (.node (.leaf
  94672) (.leaf 0))) (.node (.node (.leaf 257443) (.leaf 0)) (.node (.leaf 172922) (.leaf 0))))
  (.node (.node (.node (.leaf 102223) (.leaf 5372507)) (.node (.leaf 336154) (.leaf 0))) (.node
  (.node (.leaf 256601) (.leaf 0)) (.node (.leaf 390846) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 1563851) (.leaf 266351)) (.node (.leaf 100297) (.leaf 0))) (.node (.node
  (.leaf 230650) (.leaf 0)) (.node (.leaf 590147) (.leaf 0)))) (.node (.node (.node (.leaf 49426)
  (.leaf 979397)) (.node (.leaf 510828) (.leaf 0))) (.node (.node (.leaf 223381) (.leaf 0)) (.node
  (.leaf 579545) (.leaf 0))))) (.node (.node (.node (.node (.leaf 908122) (.leaf 337382)) (.node
  (.leaf 95720) (.leaf 0))) (.node (.node (.leaf 541596) (.leaf 0)) (.node (.leaf 376465) (.leaf
  0)))) (.node (.node (.node (.leaf 42654) (.leaf 0)) (.node (.leaf 61464) (.leaf 0))) (.node
  (.node (.leaf 69477) (.leaf 0)) (.node (.leaf 1689359) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 141062) (.leaf 168506)) (.node (.leaf 194331) (.leaf 0))) (.node
  (.node (.leaf 213959) (.leaf 0)) (.node (.leaf 148189) (.leaf 0)))) (.node (.node (.node (.leaf
  215164) (.leaf 200897)) (.node (.leaf 42296) (.leaf 0))) (.node (.node (.leaf 21423590) (.leaf
  0)) (.node (.leaf 339440) (.leaf 0))))) (.node (.node (.node (.node (.leaf 352548) (.leaf
  345642)) (.node (.leaf 37652) (.leaf 0))) (.node (.node (.leaf 42161) (.leaf 0)) (.node (.leaf
  95413) (.leaf 0)))) (.node (.node (.node (.leaf 102500) (.leaf 0)) (.node (.leaf 433899) (.leaf
  0))) (.node (.node (.leaf 293906) (.leaf 0)) (.node (.leaf 154153) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 146485) (.leaf 391190)) (.node (.leaf 108307) (.leaf 0))) (.node
  (.node (.leaf 486061) (.leaf 0)) (.node (.leaf 249410) (.leaf 0)))) (.node (.node (.node (.leaf
  216674) (.leaf 394411)) (.node (.leaf 389344) (.leaf 0))) (.node (.node (.leaf 626798) (.leaf
  0)) (.node (.leaf 371564) (.leaf 0))))) (.node (.node (.node (.node (.leaf 285746) (.leaf
  167351)) (.node (.leaf 93311) (.leaf 0))) (.node (.node (.leaf 772711) (.leaf 0)) (.node (.leaf
  244295) (.leaf 0)))) (.node (.node (.node (.leaf 81938) (.leaf 0)) (.node (.leaf 100916) (.leaf
  0))) (.node (.node (.leaf 2133092) (.leaf 0)) (.node (.leaf 115655) (.leaf 0))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 808237) (.leaf 187422)) (.node (.leaf
  125480) (.leaf 0))) (.node (.node (.leaf 175571) (.leaf 0)) (.node (.leaf 558684) (.leaf 0))))
  (.node (.node (.node (.leaf 212735) (.leaf 319824)) (.node (.leaf 55932) (.leaf 0))) (.node
  (.node (.leaf 244291) (.leaf 0)) (.node (.leaf 421424) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 115641) (.leaf 1425068)) (.node (.leaf 740929) (.leaf 0))) (.node (.node (.leaf 109209)
  (.leaf 0)) (.node (.leaf 236668) (.leaf 0)))) (.node (.node (.node (.leaf 42554) (.leaf 816167))
  (.node (.leaf 41153) (.leaf 0))) (.node (.node (.leaf 358810) (.leaf 0)) (.node (.leaf 162422)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 261108) (.leaf 171526)) (.node (.leaf
  894666) (.leaf 0))) (.node (.node (.leaf 305947) (.leaf 0)) (.node (.leaf 340877) (.leaf 0))))
  (.node (.node (.node (.leaf 70573) (.leaf 1422164)) (.node (.leaf 141335) (.leaf 0))) (.node
  (.node (.leaf 587329) (.leaf 0)) (.node (.leaf 85506) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 128352) (.leaf 997401)) (.node (.leaf 168421) (.leaf 0))) (.node (.node (.leaf 84781)
  (.leaf 0)) (.node (.leaf 487557) (.leaf 0)))) (.node (.node (.node (.leaf 41276) (.leaf 0))
  (.node (.leaf 64712) (.leaf 0))) (.node (.node (.leaf 410865) (.leaf 0)) (.node (.leaf 166388)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 134964) (.leaf 377514)) (.node
  (.leaf 85581) (.leaf 0))) (.node (.node (.leaf 332910) (.leaf 0)) (.node (.leaf 362006) (.leaf
  0)))) (.node (.node (.node (.leaf 722130) (.leaf 430112)) (.node (.leaf 23903) (.leaf 0)))
  (.node (.node (.leaf 3409843) (.leaf 0)) (.node (.leaf 276011) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 290211) (.leaf 519442)) (.node (.leaf 58269) (.leaf 0))) (.node (.node
  (.leaf 58913) (.leaf 0)) (.node (.leaf 265673) (.leaf 0)))) (.node (.node (.node (.leaf 105944)
  (.leaf 0)) (.node (.leaf 219626) (.leaf 0))) (.node (.node (.leaf 114248) (.leaf 0)) (.node
  (.leaf 1232845) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 108576) (.leaf 581291))
  (.node (.leaf 76650) (.leaf 0))) (.node (.node (.leaf 136155) (.leaf 0)) (.node (.leaf 721707)
  (.leaf 0)))) (.node (.node (.node (.leaf 6025401) (.leaf 358088)) (.node (.leaf 147075) (.leaf
  0))) (.node (.node (.leaf 212963) (.leaf 0)) (.node (.leaf 291364) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 440818) (.leaf 353997)) (.node (.leaf 73474) (.leaf 0))) (.node (.node
  (.leaf 297034) (.leaf 0)) (.node (.leaf 76897) (.leaf 0)))) (.node (.node (.node (.leaf 137481)
  (.leaf 0)) (.node (.leaf 269224) (.leaf 0))) (.node (.node (.leaf 264728) (.leaf 0)) (.node
  (.leaf 406599) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 317324)
  (.leaf 117516)) (.node (.leaf 366299) (.leaf 0))) (.node (.node (.leaf 324194) (.leaf 0)) (.node
  (.leaf 91938) (.leaf 0)))) (.node (.node (.node (.leaf 134659) (.leaf 178550)) (.node (.leaf
  167756) (.leaf 0))) (.node (.node (.leaf 1838670) (.leaf 0)) (.node (.leaf 938410) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 103255) (.leaf 224231)) (.node (.leaf 43821) (.leaf 0)))
  (.node (.node (.leaf 3451401) (.leaf 0)) (.node (.leaf 93250) (.leaf 0)))) (.node (.node (.node
  (.leaf 54694) (.leaf 0)) (.node (.leaf 90747) (.leaf 0))) (.node (.node (.leaf 93572) (.leaf 0))
  (.node (.leaf 182432) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 411645) (.leaf
  232765)) (.node (.leaf 114335) (.leaf 0))) (.node (.node (.leaf 204181) (.leaf 0)) (.node (.leaf
  224164) (.leaf 0)))) (.node (.node (.node (.leaf 57424) (.leaf 6597697)) (.node (.leaf 265441)
  (.leaf 0))) (.node (.node (.leaf 331356) (.leaf 0)) (.node (.leaf 1766251) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 187483) (.leaf 1892450)) (.node (.leaf 163690) (.leaf 0))) (.node
  (.node (.leaf 2704867) (.leaf 0)) (.node (.leaf 87294) (.leaf 0)))) (.node (.node (.node (.leaf
  62304) (.leaf 0)) (.node (.leaf 95932) (.leaf 0))) (.node (.node (.leaf 40548) (.leaf 0)) (.node
  (.leaf 153717) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 915561) (.leaf
  129628)) (.node (.leaf 732628) (.leaf 0))) (.node (.node (.leaf 109951) (.leaf 0)) (.node (.leaf
  474267) (.leaf 0)))) (.node (.node (.node (.leaf 49008) (.leaf 320374)) (.node (.leaf 70109)
  (.leaf 0))) (.node (.node (.leaf 819837) (.leaf 0)) (.node (.leaf 451441) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 377146) (.leaf 238399)) (.node (.leaf 74588) (.leaf 0))) (.node
  (.node (.leaf 79017) (.leaf 0)) (.node (.leaf 572289) (.leaf 0)))) (.node (.node (.node (.leaf
  85126) (.leaf 0)) (.node (.leaf 171424) (.leaf 0))) (.node (.node (.leaf 215529) (.leaf 0))
  (.node (.leaf 136949) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 122848) (.leaf
  295676)) (.node (.leaf 83777) (.leaf 0))) (.node (.node (.leaf 277295) (.leaf 0)) (.node (.leaf
  3785898) (.leaf 0)))) (.node (.node (.node (.leaf 124638) (.leaf 1141691)) (.node (.leaf 69051)
  (.leaf 0))) (.node (.node (.leaf 165984) (.leaf 0)) (.node (.leaf 1403760) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 440606) (.leaf 225130)) (.node (.leaf 593656) (.leaf 0))) (.node
  (.node (.leaf 176400) (.leaf 0)) (.node (.leaf 76831) (.leaf 0)))) (.node (.node (.node (.leaf
  127419) (.leaf 0)) (.node (.leaf 284357) (.leaf 0))) (.node (.node (.leaf 195303) (.leaf 0))
  (.node (.leaf 102701) (.leaf 0)))))))))

/-- Certificate definition `vCertSub10_2`. -/
def vCertSub10_2 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 4637688) (.leaf 143341))
  (.node (.leaf 139571) (.leaf 0))) (.node (.node (.leaf 67736) (.leaf 0)) (.node (.leaf 145249)
  (.leaf 0)))) (.node (.node (.node (.leaf 78624) (.leaf 913874)) (.node (.leaf 450292) (.leaf
  0))) (.node (.node (.leaf 228857) (.leaf 0)) (.node (.leaf 324375) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 128796) (.leaf 155828)) (.node (.leaf 1978160) (.leaf 0))) (.node (.node
  (.leaf 223189) (.leaf 0)) (.node (.leaf 177345) (.leaf 0)))) (.node (.node (.node (.leaf 84250)
  (.leaf 2145322)) (.node (.leaf 52751) (.leaf 0))) (.node (.node (.leaf 209611) (.leaf 0)) (.node
  (.leaf 546892) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 287864) (.leaf 69116))
  (.node (.leaf 802735) (.leaf 0))) (.node (.node (.leaf 295486) (.leaf 0)) (.node (.leaf 133578)
  (.leaf 0)))) (.node (.node (.node (.leaf 118225) (.leaf 4405864)) (.node (.leaf 292984) (.leaf
  0))) (.node (.node (.leaf 247783) (.leaf 0)) (.node (.leaf 265107) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 95523) (.leaf 179803)) (.node (.leaf 276857) (.leaf 0))) (.node (.node
  (.leaf 196455) (.leaf 0)) (.node (.leaf 2004606) (.leaf 0)))) (.node (.node (.node (.leaf 40783)
  (.leaf 0)) (.node (.leaf 56775) (.leaf 0))) (.node (.node (.leaf 55876) (.leaf 0)) (.node (.leaf
  142967) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 237077) (.leaf 236723))
  (.node (.leaf 57967) (.leaf 0))) (.node (.node (.leaf 1918949) (.leaf 0)) (.node (.leaf 358168)
  (.leaf 0)))) (.node (.node (.node (.leaf 382883) (.leaf 312575)) (.node (.leaf 36637) (.leaf
  0))) (.node (.node (.leaf 465704) (.leaf 0)) (.node (.leaf 329129) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 314657) (.leaf 767390)) (.node (.leaf 80926) (.leaf 0))) (.node (.node
  (.leaf 205823) (.leaf 0)) (.node (.leaf 241923) (.leaf 0)))) (.node (.node (.node (.leaf 280047)
  (.leaf 0)) (.node (.leaf 204498) (.leaf 0))) (.node (.node (.leaf 185833) (.leaf 0)) (.node
  (.leaf 222842) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 120939) (.leaf 1964142))
  (.node (.leaf 59478) (.leaf 0))) (.node (.node (.leaf 199177) (.leaf 0)) (.node (.leaf 538755)
  (.leaf 0)))) (.node (.node (.node (.leaf 1086645) (.leaf 1130085)) (.node (.leaf 61703) (.leaf
  0))) (.node (.node (.leaf 169233) (.leaf 0)) (.node (.leaf 796122) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 70528) (.leaf 508393)) (.node (.leaf 40992) (.leaf 0))) (.node (.node
  (.leaf 729081) (.leaf 0)) (.node (.leaf 743197) (.leaf 0)))) (.node (.node (.node (.leaf 89550)
  (.leaf 0)) (.node (.leaf 111211) (.leaf 0))) (.node (.node (.leaf 246811) (.leaf 0)) (.node
  (.leaf 785135) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 467962)
  (.leaf 246478)) (.node (.leaf 78472) (.leaf 0))) (.node (.node (.leaf 81621) (.leaf 0)) (.node
  (.leaf 70253) (.leaf 0)))) (.node (.node (.node (.leaf 2236027) (.leaf 204365)) (.node (.leaf
  156395) (.leaf 0))) (.node (.node (.leaf 760758) (.leaf 0)) (.node (.leaf 72974) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 134558) (.leaf 703248)) (.node (.leaf 29031) (.leaf 0)))
  (.node (.node (.leaf 303894) (.leaf 0)) (.node (.leaf 433702) (.leaf 0)))) (.node (.node (.node
  (.leaf 57777) (.leaf 29934424)) (.node (.leaf 128985) (.leaf 0))) (.node (.node (.leaf 258002)
  (.leaf 0)) (.node (.leaf 403530) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  226081) (.leaf 103087)) (.node (.leaf 113759) (.leaf 0))) (.node (.node (.leaf 132548) (.leaf
  0)) (.node (.leaf 278573) (.leaf 0)))) (.node (.node (.node (.leaf 48914) (.leaf 574059)) (.node
  (.leaf 207347) (.leaf 0))) (.node (.node (.leaf 12145528) (.leaf 0)) (.node (.leaf 154794)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 592115) (.leaf 401385)) (.node (.leaf 94959)
  (.leaf 0))) (.node (.node (.leaf 820111) (.leaf 0)) (.node (.leaf 72993) (.leaf 0)))) (.node
  (.node (.node (.leaf 107140) (.leaf 0)) (.node (.leaf 56882) (.leaf 0))) (.node (.node (.leaf
  99352) (.leaf 0)) (.node (.leaf 945121) (.leaf 0))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 367137) (.leaf 388339)) (.node (.leaf 354172) (.leaf 0))) (.node (.node (.leaf
  670945) (.leaf 0)) (.node (.leaf 521821) (.leaf 0)))) (.node (.node (.node (.leaf 94487) (.leaf
  149865)) (.node (.leaf 93753) (.leaf 0))) (.node (.node (.leaf 1984651) (.leaf 0)) (.node (.leaf
  402944) (.leaf 0))))) (.node (.node (.node (.node (.leaf 146596) (.leaf 549520)) (.node (.leaf
  36157) (.leaf 0))) (.node (.node (.leaf 57143) (.leaf 0)) (.node (.leaf 534864) (.leaf 0))))
  (.node (.node (.node (.leaf 146949) (.leaf 0)) (.node (.leaf 863782) (.leaf 0))) (.node (.node
  (.leaf 33026) (.leaf 0)) (.node (.leaf 134168) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 163684) (.leaf 176154)) (.node (.leaf 99946) (.leaf 0))) (.node (.node (.leaf 91838)
  (.leaf 0)) (.node (.leaf 5569162) (.leaf 0)))) (.node (.node (.node (.leaf 141220) (.leaf
  224791)) (.node (.leaf 118303) (.leaf 0))) (.node (.node (.leaf 217894) (.leaf 0)) (.node (.leaf
  620521) (.leaf 0))))) (.node (.node (.node (.node (.leaf 368294) (.leaf 532168)) (.node (.leaf
  121204) (.leaf 0))) (.node (.node (.leaf 222647) (.leaf 0)) (.node (.leaf 97560) (.leaf 0))))
  (.node (.node (.node (.leaf 116602) (.leaf 0)) (.node (.leaf 87358) (.leaf 0))) (.node (.node
  (.leaf 303986) (.leaf 0)) (.node (.leaf 238897) (.leaf 0))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 1138868) (.leaf 106919)) (.node (.leaf 347183) (.leaf 0)))
  (.node (.node (.leaf 69497) (.leaf 0)) (.node (.leaf 189118) (.leaf 0)))) (.node (.node (.node
  (.leaf 670622) (.leaf 173798)) (.node (.leaf 85016) (.leaf 0))) (.node (.node (.leaf 175057)
  (.leaf 0)) (.node (.leaf 1721316) (.leaf 0))))) (.node (.node (.node (.node (.leaf 355193)
  (.leaf 2834139)) (.node (.leaf 42213) (.leaf 0))) (.node (.node (.leaf 154845) (.leaf 0)) (.node
  (.leaf 180607) (.leaf 0)))) (.node (.node (.node (.leaf 87193) (.leaf 3368531)) (.node (.leaf
  87585) (.leaf 0))) (.node (.node (.leaf 298612) (.leaf 0)) (.node (.leaf 988071) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 634422) (.leaf 94542)) (.node (.leaf 250338) (.leaf
  0))) (.node (.node (.leaf 196726) (.leaf 0)) (.node (.leaf 263479) (.leaf 0)))) (.node (.node
  (.node (.leaf 56051) (.leaf 2509669)) (.node (.leaf 118744) (.leaf 0))) (.node (.node (.leaf
  398574) (.leaf 0)) (.node (.leaf 434458) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  1272729) (.leaf 877505)) (.node (.leaf 59677) (.leaf 0))) (.node (.node (.leaf 147998) (.leaf
  0)) (.node (.leaf 338146) (.leaf 0)))) (.node (.node (.node (.leaf 142976) (.leaf 0)) (.node
  (.leaf 49756) (.leaf 0))) (.node (.node (.leaf 291583) (.leaf 0)) (.node (.leaf 399372) (.leaf
  0))))))) (.node (.node (.node (.node (.node (.node (.leaf 273181) (.leaf 184373)) (.node (.leaf
  999491) (.leaf 0))) (.node (.node (.leaf 594784) (.leaf 0)) (.node (.leaf 593515) (.leaf 0))))
  (.node (.node (.node (.leaf 84773) (.leaf 280547)) (.node (.leaf 77620) (.leaf 0))) (.node
  (.node (.leaf 3117625) (.leaf 0)) (.node (.leaf 185159) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 87009) (.leaf 1267977)) (.node (.leaf 145208) (.leaf 0))) (.node (.node (.leaf
  165431) (.leaf 0)) (.node (.leaf 151551) (.leaf 0)))) (.node (.node (.node (.leaf 222566) (.leaf
  0)) (.node (.leaf 187088) (.leaf 0))) (.node (.node (.leaf 420338) (.leaf 0)) (.node (.leaf
  111540) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 112106) (.leaf 332859)) (.node
  (.leaf 62694) (.leaf 0))) (.node (.node (.leaf 250486) (.leaf 0)) (.node (.leaf 3707285) (.leaf
  0)))) (.node (.node (.node (.leaf 536796) (.leaf 979600)) (.node (.leaf 172322) (.leaf 0)))
  (.node (.node (.leaf 202202) (.leaf 0)) (.node (.leaf 272951) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 42652) (.leaf 368452)) (.node (.leaf 47410) (.leaf 0))) (.node (.node (.leaf
  141330) (.leaf 0)) (.node (.leaf 58760) (.leaf 0)))) (.node (.node (.node (.leaf 138962) (.leaf
  0)) (.node (.leaf 148107) (.leaf 0))) (.node (.node (.leaf 14863186) (.leaf 0)) (.node (.leaf
  74583) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 298365) (.leaf
  101851)) (.node (.leaf 101644) (.leaf 0))) (.node (.node (.leaf 132064) (.leaf 0)) (.node (.leaf
  83445) (.leaf 0)))) (.node (.node (.node (.leaf 637906) (.leaf 203304)) (.node (.leaf 299481)
  (.leaf 0))) (.node (.node (.leaf 1155603) (.leaf 0)) (.node (.leaf 169830) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 150978) (.leaf 302571)) (.node (.leaf 44952) (.leaf 0))) (.node
  (.node (.leaf 145237) (.leaf 0)) (.node (.leaf 129444) (.leaf 0)))) (.node (.node (.node (.leaf
  53197) (.leaf 9666501)) (.node (.leaf 546528) (.leaf 0))) (.node (.node (.leaf 173211) (.leaf
  0)) (.node (.leaf 342395) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1246741)
  (.leaf 57848)) (.node (.leaf 188466) (.leaf 0))) (.node (.node (.leaf 243791) (.leaf 0)) (.node
  (.leaf 453580) (.leaf 0)))) (.node (.node (.node (.leaf 219609) (.leaf 450535)) (.node (.leaf
  505621) (.leaf 0))) (.node (.node (.leaf 294106) (.leaf 0)) (.node (.leaf 355441) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 121265) (.leaf 398690)) (.node (.leaf 74521) (.leaf 0)))
  (.node (.node (.leaf 794295) (.leaf 0)) (.node (.leaf 136089) (.leaf 0)))) (.node (.node (.node
  (.leaf 32011) (.leaf 0)) (.node (.leaf 634308) (.leaf 0))) (.node (.node (.leaf 57523) (.leaf
  0)) (.node (.leaf 258570) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf
  549482) (.leaf 153984)) (.node (.leaf 407592) (.leaf 0))) (.node (.node (.leaf 1365031) (.leaf
  0)) (.node (.leaf 109259) (.leaf 0)))) (.node (.node (.node (.leaf 45932) (.leaf 1482265))
  (.node (.leaf 120820) (.leaf 0))) (.node (.node (.leaf 738074) (.leaf 0)) (.node (.leaf 554212)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 235931) (.leaf 693157)) (.node (.leaf 119645)
  (.leaf 0))) (.node (.node (.leaf 389138) (.leaf 0)) (.node (.leaf 859594) (.leaf 0)))) (.node
  (.node (.node (.leaf 47669) (.leaf 0)) (.node (.leaf 78070) (.leaf 0))) (.node (.node (.leaf
  66395) (.leaf 0)) (.node (.leaf 152157) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  402767) (.leaf 182249)) (.node (.leaf 121776) (.leaf 0))) (.node (.node (.leaf 597962) (.leaf
  0)) (.node (.leaf 1045677) (.leaf 0)))) (.node (.node (.node (.leaf 143084) (.leaf 543545))
  (.node (.leaf 90528) (.leaf 0))) (.node (.node (.leaf 527049) (.leaf 0)) (.node (.leaf 5357328)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 231619) (.leaf 4364269)) (.node (.leaf 219537)
  (.leaf 0))) (.node (.node (.leaf 449816) (.leaf 0)) (.node (.leaf 106617) (.leaf 0)))) (.node
  (.node (.node (.leaf 658115) (.leaf 0)) (.node (.leaf 35777) (.leaf 0))) (.node (.node (.leaf
  72331) (.leaf 0)) (.node (.leaf 45003) (.leaf 0)))))))))

/-- Certificate definition `vCertSub10_3`. -/
def vCertSub10_3 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1224012) (.leaf 135250))
  (.node (.leaf 515068) (.leaf 0))) (.node (.node (.leaf 82865) (.leaf 0)) (.node (.leaf 584694)
  (.leaf 0)))) (.node (.node (.node (.leaf 149050) (.leaf 287578)) (.node (.leaf 60177) (.leaf
  0))) (.node (.node (.leaf 115655) (.leaf 0)) (.node (.leaf 60156) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 91935) (.leaf 1312861)) (.node (.leaf 54172) (.leaf 0))) (.node (.node
  (.leaf 212763) (.leaf 0)) (.node (.leaf 1554840) (.leaf 0)))) (.node (.node (.node (.leaf 67148)
  (.leaf 1488319)) (.node (.leaf 56728) (.leaf 0))) (.node (.node (.leaf 346702) (.leaf 0)) (.node
  (.leaf 212287) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 198208) (.leaf 306851))
  (.node (.leaf 970368) (.leaf 0))) (.node (.node (.leaf 83851) (.leaf 0)) (.node (.leaf 457590)
  (.leaf 0)))) (.node (.node (.node (.leaf 130095) (.leaf 1093725)) (.node (.leaf 75272) (.leaf
  0))) (.node (.node (.leaf 285545) (.leaf 0)) (.node (.leaf 308509) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 96667) (.leaf 320640)) (.node (.leaf 55168) (.leaf 0))) (.node (.node
  (.leaf 210669) (.leaf 0)) (.node (.leaf 543695) (.leaf 0)))) (.node (.node (.node (.leaf 165841)
  (.leaf 0)) (.node (.leaf 817632) (.leaf 0))) (.node (.node (.leaf 133699) (.leaf 0)) (.node
  (.leaf 138974) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 389179) (.leaf
  233266)) (.node (.leaf 371049) (.leaf 0))) (.node (.node (.leaf 702032) (.leaf 0)) (.node (.leaf
  150405) (.leaf 0)))) (.node (.node (.node (.leaf 266527) (.leaf 549135)) (.node (.leaf 129025)
  (.leaf 0))) (.node (.node (.leaf 358647) (.leaf 0)) (.node (.leaf 886120) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 174294) (.leaf 922534)) (.node (.leaf 79963) (.leaf 0))) (.node
  (.node (.leaf 752928) (.leaf 0)) (.node (.leaf 370039) (.leaf 0)))) (.node (.node (.node (.leaf
  68680) (.leaf 0)) (.node (.leaf 56071) (.leaf 0))) (.node (.node (.leaf 54275) (.leaf 0)) (.node
  (.leaf 92870) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 188557) (.leaf 59905))
  (.node (.leaf 92582) (.leaf 0))) (.node (.node (.leaf 1145582) (.leaf 0)) (.node (.leaf 1316544)
  (.leaf 0)))) (.node (.node (.node (.leaf 216795) (.leaf 3466259)) (.node (.leaf 46620) (.leaf
  0))) (.node (.node (.leaf 327270) (.leaf 0)) (.node (.leaf 801321) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 65694) (.leaf 7109499)) (.node (.leaf 132936) (.leaf 0))) (.node (.node
  (.leaf 857264) (.leaf 0)) (.node (.leaf 470357) (.leaf 0)))) (.node (.node (.node (.leaf 417722)
  (.leaf 0)) (.node (.leaf 57011) (.leaf 0))) (.node (.node (.leaf 138249) (.leaf 0)) (.node
  (.leaf 93627) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 658055)
  (.leaf 70349)) (.node (.leaf 643990) (.leaf 0))) (.node (.node (.leaf 210219) (.leaf 0)) (.node
  (.leaf 275213) (.leaf 0)))) (.node (.node (.node (.leaf 189314) (.leaf 276498)) (.node (.leaf
  47063) (.leaf 0))) (.node (.node (.leaf 2048274) (.leaf 0)) (.node (.leaf 98083) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 69575) (.leaf 588534)) (.node (.leaf 403009) (.leaf 0)))
  (.node (.node (.leaf 89974) (.leaf 0)) (.node (.leaf 257923) (.leaf 0)))) (.node (.node (.node
  (.leaf 72981) (.leaf 4264682)) (.node (.leaf 129056) (.leaf 0))) (.node (.node (.leaf 173172)
  (.leaf 0)) (.node (.leaf 659775) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  111464) (.leaf 64644)) (.node (.leaf 391066) (.leaf 0))) (.node (.node (.leaf 262384) (.leaf 0))
  (.node (.leaf 449046) (.leaf 0)))) (.node (.node (.node (.leaf 67154) (.leaf 1811904)) (.node
  (.leaf 628056) (.leaf 0))) (.node (.node (.leaf 113217) (.leaf 0)) (.node (.leaf 128605) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 116864) (.leaf 362349)) (.node (.leaf 58850) (.leaf
  0))) (.node (.node (.leaf 245815) (.leaf 0)) (.node (.leaf 139744) (.leaf 0)))) (.node (.node
  (.node (.leaf 100949) (.leaf 0)) (.node (.leaf 44491) (.leaf 0))) (.node (.node (.leaf 205554)
  (.leaf 0)) (.node (.leaf 664959) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 324030) (.leaf 191856)) (.node (.leaf 304377) (.leaf 0))) (.node (.node (.leaf 633507)
  (.leaf 0)) (.node (.leaf 155038) (.leaf 0)))) (.node (.node (.node (.leaf 365356) (.leaf
  303786)) (.node (.leaf 197933) (.leaf 0))) (.node (.node (.leaf 8245603) (.leaf 0)) (.node
  (.leaf 315437) (.leaf 0))))) (.node (.node (.node (.node (.leaf 14690989) (.leaf 138216)) (.node
  (.leaf 26811) (.leaf 0))) (.node (.node (.leaf 48026) (.leaf 0)) (.node (.leaf 82081) (.leaf
  0)))) (.node (.node (.node (.leaf 51718) (.leaf 0)) (.node (.leaf 213135) (.leaf 0))) (.node
  (.node (.leaf 53118) (.leaf 0)) (.node (.leaf 6842210) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 191414) (.leaf 459025)) (.node (.leaf 45029) (.leaf 0))) (.node (.node
  (.leaf 410423) (.leaf 0)) (.node (.leaf 751726) (.leaf 0)))) (.node (.node (.node (.leaf 212995)
  (.leaf 537657)) (.node (.leaf 187907) (.leaf 0))) (.node (.node (.leaf 349841) (.leaf 0)) (.node
  (.leaf 6991643) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1233669) (.leaf 326826)) (.node
  (.leaf 101893) (.leaf 0))) (.node (.node (.leaf 1676876) (.leaf 0)) (.node (.leaf 201286) (.leaf
  0)))) (.node (.node (.node (.leaf 51585) (.leaf 0)) (.node (.leaf 88354) (.leaf 0))) (.node
  (.node (.leaf 74093) (.leaf 0)) (.node (.leaf 347149) (.leaf 0))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 489001) (.leaf 147677)) (.node (.leaf 173820) (.leaf
  0))) (.node (.node (.leaf 1306168) (.leaf 0)) (.node (.leaf 263152) (.leaf 0)))) (.node (.node
  (.node (.leaf 1083745) (.leaf 348173)) (.node (.leaf 108703) (.leaf 0))) (.node (.node (.leaf
  161685) (.leaf 0)) (.node (.leaf 94722) (.leaf 0))))) (.node (.node (.node (.node (.leaf 172343)
  (.leaf 4400150)) (.node (.leaf 29580) (.leaf 0))) (.node (.node (.leaf 98753) (.leaf 0)) (.node
  (.leaf 355753) (.leaf 0)))) (.node (.node (.node (.leaf 169298) (.leaf 640642)) (.node (.leaf
  35321) (.leaf 0))) (.node (.node (.leaf 1349496) (.leaf 0)) (.node (.leaf 325741) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 111961) (.leaf 3670677)) (.node (.leaf 183932) (.leaf
  0))) (.node (.node (.leaf 150109) (.leaf 0)) (.node (.leaf 206796) (.leaf 0)))) (.node (.node
  (.node (.leaf 464816) (.leaf 675630)) (.node (.leaf 197764) (.leaf 0))) (.node (.node (.leaf
  429652) (.leaf 0)) (.node (.leaf 114216) (.leaf 0))))) (.node (.node (.node (.node (.leaf 94596)
  (.leaf 1542132)) (.node (.leaf 55491) (.leaf 0))) (.node (.node (.leaf 85544) (.leaf 0)) (.node
  (.leaf 146681) (.leaf 0)))) (.node (.node (.node (.leaf 508943) (.leaf 0)) (.node (.leaf 61195)
  (.leaf 0))) (.node (.node (.leaf 277975) (.leaf 0)) (.node (.leaf 288490) (.leaf 0))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 205571) (.leaf 155161)) (.node (.leaf 126527) (.leaf
  0))) (.node (.node (.leaf 169805) (.leaf 0)) (.node (.leaf 121216) (.leaf 0)))) (.node (.node
  (.node (.leaf 176314) (.leaf 187184)) (.node (.leaf 437827) (.leaf 0))) (.node (.node (.leaf
  1611446) (.leaf 0)) (.node (.leaf 274396) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  288468) (.leaf 224952)) (.node (.leaf 33440) (.leaf 0))) (.node (.node (.leaf 270208) (.leaf 0))
  (.node (.leaf 477333) (.leaf 0)))) (.node (.node (.node (.leaf 74235) (.leaf 0)) (.node (.leaf
  205402) (.leaf 0))) (.node (.node (.leaf 201055) (.leaf 0)) (.node (.leaf 233773) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 210129) (.leaf 132373)) (.node (.leaf 217474) (.leaf
  0))) (.node (.node (.leaf 71605) (.leaf 0)) (.node (.leaf 1300996) (.leaf 0)))) (.node (.node
  (.node (.leaf 287194) (.leaf 860516)) (.node (.leaf 711432) (.leaf 0))) (.node (.node (.leaf
  342724) (.leaf 0)) (.node (.leaf 479395) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  250317) (.leaf 413925)) (.node (.leaf 225659) (.leaf 0))) (.node (.node (.leaf 981665) (.leaf
  0)) (.node (.leaf 83467) (.leaf 0)))) (.node (.node (.node (.leaf 55607) (.leaf 0)) (.node
  (.leaf 498714) (.leaf 0))) (.node (.node (.leaf 151341) (.leaf 0)) (.node (.leaf 40221) (.leaf
  0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 9085792) (.leaf 69192)) (.node
  (.leaf 85777) (.leaf 0))) (.node (.node (.leaf 377900) (.leaf 0)) (.node (.leaf 98311) (.leaf
  0)))) (.node (.node (.node (.leaf 60468) (.leaf 189279)) (.node (.leaf 32232) (.leaf 0))) (.node
  (.node (.leaf 381712) (.leaf 0)) (.node (.leaf 9388292) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 101323) (.leaf 472054)) (.node (.leaf 339197) (.leaf 0))) (.node (.node (.leaf
  443172) (.leaf 0)) (.node (.leaf 1168580) (.leaf 0)))) (.node (.node (.node (.leaf 73303) (.leaf
  0)) (.node (.leaf 200073) (.leaf 0))) (.node (.node (.leaf 156595) (.leaf 0)) (.node (.leaf
  157592) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1148957) (.leaf 82676)) (.node
  (.leaf 125179) (.leaf 0))) (.node (.node (.leaf 450197) (.leaf 0)) (.node (.leaf 912971) (.leaf
  0)))) (.node (.node (.node (.leaf 146549) (.leaf 1606730)) (.node (.leaf 327268) (.leaf 0)))
  (.node (.node (.leaf 93434) (.leaf 0)) (.node (.leaf 889332) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 192518) (.leaf 1935149)) (.node (.leaf 190919) (.leaf 0))) (.node (.node (.leaf
  308764) (.leaf 0)) (.node (.leaf 651864) (.leaf 0)))) (.node (.node (.node (.leaf 93408) (.leaf
  0)) (.node (.leaf 47981) (.leaf 0))) (.node (.node (.leaf 64486) (.leaf 0)) (.node (.leaf 97875)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 547282) (.leaf 98333)) (.node
  (.leaf 506942) (.leaf 0))) (.node (.node (.leaf 306986) (.leaf 0)) (.node (.leaf 159486) (.leaf
  0)))) (.node (.node (.node (.leaf 78654) (.leaf 332420)) (.node (.leaf 72698) (.leaf 0))) (.node
  (.node (.leaf 3245614) (.leaf 0)) (.node (.leaf 184049) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 155999) (.leaf 312375)) (.node (.leaf 197189) (.leaf 0))) (.node (.node (.leaf
  66967) (.leaf 0)) (.node (.leaf 192125) (.leaf 0)))) (.node (.node (.node (.leaf 125548) (.leaf
  0)) (.node (.leaf 137924) (.leaf 0))) (.node (.node (.leaf 470502) (.leaf 0)) (.node (.leaf
  311765) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 150851) (.leaf 169736)) (.node
  (.leaf 59469) (.leaf 0))) (.node (.node (.leaf 589214) (.leaf 0)) (.node (.leaf 272453) (.leaf
  0)))) (.node (.node (.node (.leaf 152603) (.leaf 6229300)) (.node (.leaf 113088) (.leaf 0)))
  (.node (.node (.leaf 669997) (.leaf 0)) (.node (.leaf 323276) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 205027) (.leaf 414392)) (.node (.leaf 177749) (.leaf 0))) (.node (.node (.leaf
  303186) (.leaf 0)) (.node (.leaf 88519) (.leaf 0)))) (.node (.node (.node (.leaf 51109) (.leaf
  0)) (.node (.leaf 128824) (.leaf 0))) (.node (.node (.leaf 303224) (.leaf 0)) (.node (.leaf
  181630) (.leaf 0)))))))))

/-- Certificate definition `vCertSub10_4`. -/
def vCertSub10_4 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2416202) (.leaf 59982))
  (.node (.leaf 161432) (.leaf 0))) (.node (.node (.leaf 119841) (.leaf 0)) (.node (.leaf 98329)
  (.leaf 0)))) (.node (.node (.node (.leaf 94063) (.leaf 567756)) (.node (.leaf 144435) (.leaf
  0))) (.node (.node (.leaf 1844672) (.leaf 0)) (.node (.leaf 153767) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 210410) (.leaf 212594)) (.node (.leaf 210180) (.leaf 0))) (.node (.node
  (.leaf 564343) (.leaf 0)) (.node (.leaf 159659) (.leaf 0)))) (.node (.node (.node (.leaf 135647)
  (.leaf 10075110)) (.node (.leaf 28594) (.leaf 0))) (.node (.node (.leaf 257569) (.leaf 0))
  (.node (.leaf 1600040) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 508728) (.leaf
  87034)) (.node (.leaf 344540) (.leaf 0))) (.node (.node (.leaf 909924) (.leaf 0)) (.node (.leaf
  159197) (.leaf 0)))) (.node (.node (.node (.leaf 53287) (.leaf 35585915)) (.node (.leaf 115588)
  (.leaf 0))) (.node (.node (.leaf 395904) (.leaf 0)) (.node (.leaf 206641) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 317257) (.leaf 301251)) (.node (.leaf 179517) (.leaf 0))) (.node
  (.node (.leaf 427263) (.leaf 0)) (.node (.leaf 393441) (.leaf 0)))) (.node (.node (.node (.leaf
  47806) (.leaf 0)) (.node (.leaf 91746) (.leaf 0))) (.node (.node (.leaf 52725) (.leaf 0)) (.node
  (.leaf 200590) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 380488) (.leaf
  82894)) (.node (.leaf 133808) (.leaf 0))) (.node (.node (.leaf 500973) (.leaf 0)) (.node (.leaf
  1609212) (.leaf 0)))) (.node (.node (.node (.leaf 76710) (.leaf 151455)) (.node (.leaf 31891)
  (.leaf 0))) (.node (.node (.leaf 294588) (.leaf 0)) (.node (.leaf 428383) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 199665) (.leaf 723477)) (.node (.leaf 320217) (.leaf 0))) (.node
  (.node (.leaf 179867) (.leaf 0)) (.node (.leaf 210893) (.leaf 0)))) (.node (.node (.node (.leaf
  118244) (.leaf 0)) (.node (.leaf 78602) (.leaf 0))) (.node (.node (.leaf 296586) (.leaf 0))
  (.node (.leaf 173462) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 105693) (.leaf
  261101)) (.node (.leaf 135251) (.leaf 0))) (.node (.node (.leaf 274576) (.leaf 0)) (.node (.leaf
  2556737) (.leaf 0)))) (.node (.node (.node (.leaf 166208) (.leaf 864410)) (.node (.leaf 149199)
  (.leaf 0))) (.node (.node (.leaf 90114) (.leaf 0)) (.node (.leaf 474234) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 72179) (.leaf 327947)) (.node (.leaf 48292) (.leaf 0))) (.node
  (.node (.leaf 294529) (.leaf 0)) (.node (.leaf 547647) (.leaf 0)))) (.node (.node (.node (.leaf
  173544) (.leaf 0)) (.node (.leaf 236948) (.leaf 0))) (.node (.node (.leaf 360043) (.leaf 0))
  (.node (.leaf 87866) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  283818) (.leaf 3444832)) (.node (.leaf 54895) (.leaf 0))) (.node (.node (.leaf 85249) (.leaf 0))
  (.node (.leaf 82906) (.leaf 0)))) (.node (.node (.node (.leaf 38972777) (.leaf 135976)) (.node
  (.leaf 58342) (.leaf 0))) (.node (.node (.leaf 240367) (.leaf 0)) (.node (.leaf 126935) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 90540) (.leaf 788550)) (.node (.leaf 48803) (.leaf
  0))) (.node (.node (.leaf 156031) (.leaf 0)) (.node (.leaf 652055) (.leaf 0)))) (.node (.node
  (.node (.leaf 54005) (.leaf 1515830)) (.node (.leaf 226356) (.leaf 0))) (.node (.node (.leaf
  694070) (.leaf 0)) (.node (.leaf 1112638) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 689099) (.leaf 177378)) (.node (.leaf 90920) (.leaf 0))) (.node (.node (.leaf 253092)
  (.leaf 0)) (.node (.leaf 296176) (.leaf 0)))) (.node (.node (.node (.leaf 490108) (.leaf
  388268)) (.node (.leaf 241065) (.leaf 0))) (.node (.node (.leaf 1934572) (.leaf 0)) (.node
  (.leaf 299737) (.leaf 0))))) (.node (.node (.node (.node (.leaf 995556) (.leaf 464625)) (.node
  (.leaf 70273) (.leaf 0))) (.node (.node (.leaf 147287) (.leaf 0)) (.node (.leaf 58099) (.leaf
  0)))) (.node (.node (.node (.leaf 216107) (.leaf 0)) (.node (.leaf 231249) (.leaf 0))) (.node
  (.node (.leaf 62921) (.leaf 0)) (.node (.leaf 1448106) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 224473) (.leaf 167656)) (.node (.leaf 2060531) (.leaf 0))) (.node
  (.node (.leaf 376754) (.leaf 0)) (.node (.leaf 150040) (.leaf 0)))) (.node (.node (.node (.leaf
  202692) (.leaf 274391)) (.node (.leaf 60425) (.leaf 0))) (.node (.node (.leaf 2775960) (.leaf
  0)) (.node (.leaf 172630) (.leaf 0))))) (.node (.node (.node (.node (.leaf 204467) (.leaf
  463763)) (.node (.leaf 174820) (.leaf 0))) (.node (.node (.leaf 111010) (.leaf 0)) (.node (.leaf
  308344) (.leaf 0)))) (.node (.node (.node (.leaf 39354) (.leaf 0)) (.node (.leaf 947176) (.leaf
  0))) (.node (.node (.leaf 55597) (.leaf 0)) (.node (.leaf 110143) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 75429) (.leaf 72657)) (.node (.leaf 243663) (.leaf 0))) (.node
  (.node (.leaf 189744) (.leaf 0)) (.node (.leaf 1517769) (.leaf 0)))) (.node (.node (.node (.leaf
  160096) (.leaf 371792)) (.node (.leaf 93056) (.leaf 0))) (.node (.node (.leaf 446826) (.leaf 0))
  (.node (.leaf 579155) (.leaf 0))))) (.node (.node (.node (.node (.leaf 228245) (.leaf 464194))
  (.node (.leaf 136738) (.leaf 0))) (.node (.node (.leaf 249742) (.leaf 0)) (.node (.leaf 321129)
  (.leaf 0)))) (.node (.node (.node (.leaf 86482) (.leaf 0)) (.node (.leaf 109912) (.leaf 0)))
  (.node (.node (.leaf 365304) (.leaf 0)) (.node (.leaf 73733) (.leaf 0))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 1216307) (.leaf 50067)) (.node (.leaf 556298)
  (.leaf 0))) (.node (.node (.leaf 72953) (.leaf 0)) (.node (.leaf 92316) (.leaf 0)))) (.node
  (.node (.node (.leaf 504428) (.leaf 180420)) (.node (.leaf 374818) (.leaf 0))) (.node (.node
  (.leaf 248885) (.leaf 0)) (.node (.leaf 179311) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  148220) (.leaf 1522502)) (.node (.leaf 98684) (.leaf 0))) (.node (.node (.leaf 76697) (.leaf 0))
  (.node (.leaf 277180) (.leaf 0)))) (.node (.node (.node (.leaf 46089) (.leaf 2110296)) (.node
  (.leaf 745180) (.leaf 0))) (.node (.node (.leaf 283168) (.leaf 0)) (.node (.leaf 280925) (.leaf
  0)))))) (.node (.node (.node (.node (.node (.leaf 142697) (.leaf 94651)) (.node (.leaf 187345)
  (.leaf 0))) (.node (.node (.leaf 109329) (.leaf 0)) (.node (.leaf 236538) (.leaf 0)))) (.node
  (.node (.node (.leaf 33162) (.leaf 641179)) (.node (.leaf 252836) (.leaf 0))) (.node (.node
  (.leaf 1622032) (.leaf 0)) (.node (.leaf 230218) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 237448) (.leaf 1040711)) (.node (.leaf 92370) (.leaf 0))) (.node (.node (.leaf 292568)
  (.leaf 0)) (.node (.leaf 173349) (.leaf 0)))) (.node (.node (.node (.leaf 102852) (.leaf 0))
  (.node (.leaf 102106) (.leaf 0))) (.node (.node (.leaf 117953) (.leaf 0)) (.node (.leaf 223214)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 393271) (.leaf 158365)) (.node
  (.leaf 573381) (.leaf 0))) (.node (.node (.leaf 2236692) (.leaf 0)) (.node (.leaf 411548) (.leaf
  0)))) (.node (.node (.node (.leaf 132336) (.leaf 230274)) (.node (.leaf 63452) (.leaf 0)))
  (.node (.node (.leaf 724693) (.leaf 0)) (.node (.leaf 379317) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 111427) (.leaf 13850488)) (.node (.leaf 53626) (.leaf 0))) (.node (.node (.leaf
  78933) (.leaf 0)) (.node (.leaf 336516) (.leaf 0)))) (.node (.node (.node (.leaf 1637136) (.leaf
  0)) (.node (.leaf 76211) (.leaf 0))) (.node (.node (.leaf 46752) (.leaf 0)) (.node (.leaf 67917)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 65468) (.leaf 530968)) (.node (.leaf
  97440) (.leaf 0))) (.node (.node (.leaf 604277) (.leaf 0)) (.node (.leaf 4669051) (.leaf 0))))
  (.node (.node (.node (.leaf 249304) (.leaf 1383961)) (.node (.leaf 72849) (.leaf 0))) (.node
  (.node (.leaf 209769) (.leaf 0)) (.node (.leaf 341681) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 62771) (.leaf 4258073)) (.node (.leaf 86145) (.leaf 0))) (.node (.node (.leaf 134020)
  (.leaf 0)) (.node (.leaf 115710) (.leaf 0)))) (.node (.node (.node (.leaf 375315) (.leaf 0))
  (.node (.leaf 85146) (.leaf 0))) (.node (.node (.leaf 1056462) (.leaf 0)) (.node (.leaf 217619)
  (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 259937) (.leaf 201929))
  (.node (.leaf 98822) (.leaf 0))) (.node (.node (.leaf 259340) (.leaf 0)) (.node (.leaf 175478)
  (.leaf 0)))) (.node (.node (.node (.leaf 411640) (.leaf 311372)) (.node (.leaf 215798) (.leaf
  0))) (.node (.node (.leaf 753454) (.leaf 0)) (.node (.leaf 352311) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 72537) (.leaf 351215)) (.node (.leaf 54185) (.leaf 0))) (.node (.node
  (.leaf 98291) (.leaf 0)) (.node (.leaf 87723) (.leaf 0)))) (.node (.node (.node (.leaf 90641)
  (.leaf 15302563)) (.node (.leaf 109731) (.leaf 0))) (.node (.node (.leaf 1029889) (.leaf 0))
  (.node (.leaf 179363) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 276610) (.leaf
  186229)) (.node (.leaf 278689) (.leaf 0))) (.node (.node (.leaf 284205) (.leaf 0)) (.node (.leaf
  224644) (.leaf 0)))) (.node (.node (.node (.leaf 150588) (.leaf 574544)) (.node (.leaf 624224)
  (.leaf 0))) (.node (.node (.leaf 648618) (.leaf 0)) (.node (.leaf 200160) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 51498) (.leaf 256880)) (.node (.leaf 44609) (.leaf 0))) (.node
  (.node (.leaf 3097242) (.leaf 0)) (.node (.leaf 94900) (.leaf 0)))) (.node (.node (.node (.leaf
  50091) (.leaf 0)) (.node (.leaf 137912) (.leaf 0))) (.node (.node (.leaf 266616) (.leaf 0))
  (.node (.leaf 625246) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 904263)
  (.leaf 292513)) (.node (.leaf 126523) (.leaf 0))) (.node (.node (.leaf 652149) (.leaf 0)) (.node
  (.leaf 199865) (.leaf 0)))) (.node (.node (.node (.leaf 48758) (.leaf 619891)) (.node (.leaf
  268311) (.leaf 0))) (.node (.node (.leaf 560624) (.leaf 0)) (.node (.leaf 631375) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 578565) (.leaf 185763)) (.node (.leaf 64949) (.leaf 0)))
  (.node (.node (.leaf 124934) (.leaf 0)) (.node (.leaf 3408323) (.leaf 0)))) (.node (.node (.node
  (.leaf 30815) (.leaf 0)) (.node (.leaf 113169) (.leaf 0))) (.node (.node (.leaf 164976) (.leaf
  0)) (.node (.leaf 395952) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 2823420)
  (.leaf 165158)) (.node (.leaf 78818) (.leaf 0))) (.node (.node (.leaf 269862) (.leaf 0)) (.node
  (.leaf 370422) (.leaf 0)))) (.node (.node (.node (.leaf 79693) (.leaf 1210023)) (.node (.leaf
  47613) (.leaf 0))) (.node (.node (.leaf 319768) (.leaf 0)) (.node (.leaf 11950218) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 179163) (.leaf 606702)) (.node (.leaf 375504) (.leaf 0)))
  (.node (.node (.leaf 264685) (.leaf 0)) (.node (.leaf 410770) (.leaf 0)))) (.node (.node (.node
  (.leaf 146147) (.leaf 0)) (.node (.leaf 59421) (.leaf 0))) (.node (.node (.leaf 61295) (.leaf
  0)) (.node (.leaf 39254) (.leaf 0)))))))))

/-- Certificate definition `vCertSub10_5`. -/
def vCertSub10_5 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 841624) (.leaf 42446))
  (.node (.leaf 874369) (.leaf 0))) (.node (.node (.leaf 356465) (.leaf 0)) (.node (.leaf 234133)
  (.leaf 0)))) (.node (.node (.node (.leaf 95534) (.leaf 503234)) (.node (.leaf 68498) (.leaf 0)))
  (.node (.node (.leaf 85450) (.leaf 0)) (.node (.leaf 55148) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 70603) (.leaf 551199)) (.node (.leaf 121625) (.leaf 0))) (.node (.node (.leaf
  243002) (.leaf 0)) (.node (.leaf 422161) (.leaf 0)))) (.node (.node (.node (.leaf 95253) (.leaf
  2186107)) (.node (.leaf 36489) (.leaf 0))) (.node (.node (.leaf 787421) (.leaf 0)) (.node (.leaf
  326557) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 126928) (.leaf 138735)) (.node
  (.leaf 27091058) (.leaf 0))) (.node (.node (.leaf 102880) (.leaf 0)) (.node (.leaf 152214)
  (.leaf 0)))) (.node (.node (.node (.leaf 52467) (.leaf 835351)) (.node (.leaf 76738) (.leaf 0)))
  (.node (.node (.leaf 481827) (.leaf 0)) (.node (.leaf 205245) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 182745) (.leaf 599999)) (.node (.leaf 99645) (.leaf 0))) (.node (.node (.leaf
  301080) (.leaf 0)) (.node (.leaf 313619) (.leaf 0)))) (.node (.node (.node (.leaf 358774) (.leaf
  0)) (.node (.leaf 142732) (.leaf 0))) (.node (.node (.leaf 517136) (.leaf 0)) (.node (.leaf
  121798) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 274941) (.leaf 143215))
  (.node (.leaf 121053) (.leaf 0))) (.node (.node (.leaf 1098418) (.leaf 0)) (.node (.leaf 167813)
  (.leaf 0)))) (.node (.node (.node (.leaf 317119) (.leaf 372131)) (.node (.leaf 91464) (.leaf
  0))) (.node (.node (.leaf 678399) (.leaf 0)) (.node (.leaf 2087228) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 408625) (.leaf 336101)) (.node (.leaf 31879) (.leaf 0))) (.node (.node
  (.leaf 175442) (.leaf 0)) (.node (.leaf 1357074) (.leaf 0)))) (.node (.node (.node (.leaf 59140)
  (.leaf 0)) (.node (.leaf 81997) (.leaf 0))) (.node (.node (.leaf 63097) (.leaf 0)) (.node (.leaf
  351738) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1071918) (.leaf 67328)) (.node
  (.leaf 51839) (.leaf 0))) (.node (.node (.leaf 146307) (.leaf 0)) (.node (.leaf 660233) (.leaf
  0)))) (.node (.node (.node (.leaf 174823) (.leaf 835475)) (.node (.leaf 96755) (.leaf 0)))
  (.node (.node (.leaf 127601) (.leaf 0)) (.node (.leaf 6857320) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 413279) (.leaf 4682126)) (.node (.leaf 95498) (.leaf 0))) (.node (.node
  (.leaf 475828) (.leaf 0)) (.node (.leaf 146835) (.leaf 0)))) (.node (.node (.node (.leaf 306949)
  (.leaf 0)) (.node (.leaf 105655) (.leaf 0))) (.node (.node (.leaf 113976) (.leaf 0)) (.node
  (.leaf 99623) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1130852)
  (.leaf 65088)) (.node (.leaf 85687) (.leaf 0))) (.node (.node (.leaf 423218) (.leaf 0)) (.node
  (.leaf 112223) (.leaf 0)))) (.node (.node (.node (.leaf 229651) (.leaf 515452)) (.node (.leaf
  30024) (.leaf 0))) (.node (.node (.leaf 696713) (.leaf 0)) (.node (.leaf 335748) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 134311) (.leaf 1045768)) (.node (.leaf 76578) (.leaf 0)))
  (.node (.node (.leaf 541181) (.leaf 0)) (.node (.leaf 541204) (.leaf 0)))) (.node (.node (.node
  (.leaf 187484) (.leaf 9768315)) (.node (.leaf 88700) (.leaf 0))) (.node (.node (.leaf 285482)
  (.leaf 0)) (.node (.leaf 519965) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  292815) (.leaf 134391)) (.node (.leaf 172225) (.leaf 0))) (.node (.node (.leaf 1207982) (.leaf
  0)) (.node (.leaf 255614) (.leaf 0)))) (.node (.node (.node (.leaf 60026) (.leaf 4974032))
  (.node (.leaf 244811) (.leaf 0))) (.node (.node (.leaf 133788) (.leaf 0)) (.node (.leaf 127762)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 380978) (.leaf 1312330)) (.node (.leaf 79734)
  (.leaf 0))) (.node (.node (.leaf 184469) (.leaf 0)) (.node (.leaf 201217) (.leaf 0)))) (.node
  (.node (.node (.leaf 44729) (.leaf 0)) (.node (.leaf 51083) (.leaf 0))) (.node (.node (.leaf
  169453) (.leaf 0)) (.node (.leaf 1167784) (.leaf 0))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 194688) (.leaf 207020)) (.node (.leaf 142106) (.leaf 0))) (.node (.node (.leaf
  454457) (.leaf 0)) (.node (.leaf 247520) (.leaf 0)))) (.node (.node (.node (.leaf 101378) (.leaf
  159281)) (.node (.leaf 77798) (.leaf 0))) (.node (.node (.leaf 3212507) (.leaf 0)) (.node (.leaf
  414674) (.leaf 0))))) (.node (.node (.node (.node (.leaf 631781) (.leaf 232290)) (.node (.leaf
  41314) (.leaf 0))) (.node (.node (.leaf 40583) (.leaf 0)) (.node (.leaf 76765) (.leaf 0))))
  (.node (.node (.node (.leaf 29803) (.leaf 0)) (.node (.leaf 632124) (.leaf 0))) (.node (.node
  (.leaf 129466) (.leaf 0)) (.node (.leaf 649875) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 95662) (.leaf 147546)) (.node (.leaf 59629) (.leaf 0))) (.node (.node (.leaf
  295780) (.leaf 0)) (.node (.leaf 401495) (.leaf 0)))) (.node (.node (.node (.leaf 122001) (.leaf
  257569)) (.node (.leaf 1525328) (.leaf 0))) (.node (.node (.leaf 265333) (.leaf 0)) (.node
  (.leaf 457075) (.leaf 0))))) (.node (.node (.node (.node (.leaf 703406) (.leaf 264698)) (.node
  (.leaf 162769) (.leaf 0))) (.node (.node (.leaf 352053) (.leaf 0)) (.node (.leaf 357594) (.leaf
  0)))) (.node (.node (.node (.leaf 81276) (.leaf 0)) (.node (.leaf 313758) (.leaf 0))) (.node
  (.node (.leaf 112691) (.leaf 0)) (.node (.leaf 211743) (.leaf 0))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 1539741) (.leaf 83400)) (.node (.leaf 384185) (.leaf
  0))) (.node (.node (.leaf 263866) (.leaf 0)) (.node (.leaf 1244355) (.leaf 0)))) (.node (.node
  (.node (.leaf 250750) (.leaf 188789)) (.node (.leaf 51910) (.leaf 0))) (.node (.node (.leaf
  114767) (.leaf 0)) (.node (.leaf 133626) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  292575) (.leaf 3017219)) (.node (.leaf 101898) (.leaf 0))) (.node (.node (.leaf 54588) (.leaf
  0)) (.node (.leaf 843648) (.leaf 0)))) (.node (.node (.node (.leaf 79454) (.leaf 675110)) (.node
  (.leaf 36555) (.leaf 0))) (.node (.node (.leaf 571273) (.leaf 0)) (.node (.leaf 292219) (.leaf
  0)))))) (.node (.node (.node (.node (.node (.leaf 120827) (.leaf 403442)) (.node (.leaf 347694)
  (.leaf 0))) (.node (.node (.leaf 438609) (.leaf 0)) (.node (.leaf 504052) (.leaf 0)))) (.node
  (.node (.node (.leaf 229476) (.leaf 413063)) (.node (.leaf 308361) (.leaf 0))) (.node (.node
  (.leaf 515866) (.leaf 0)) (.node (.leaf 154872) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  118764) (.leaf 593587)) (.node (.leaf 56364) (.leaf 0))) (.node (.node (.leaf 55573) (.leaf 0))
  (.node (.leaf 1860082) (.leaf 0)))) (.node (.node (.node (.leaf 105491) (.leaf 0)) (.node (.leaf
  122030) (.leaf 0))) (.node (.node (.leaf 128070) (.leaf 0)) (.node (.leaf 249347) (.leaf
  0))))))) (.node (.node (.node (.node (.node (.node (.leaf 203630) (.leaf 311098)) (.node (.leaf
  101572) (.leaf 0))) (.node (.node (.leaf 280908) (.leaf 0)) (.node (.leaf 232265) (.leaf 0))))
  (.node (.node (.node (.leaf 401844) (.leaf 449030)) (.node (.leaf 78494) (.leaf 0))) (.node
  (.node (.leaf 9116205) (.leaf 0)) (.node (.leaf 142744) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 165726) (.leaf 276760)) (.node (.leaf 32728) (.leaf 0))) (.node (.node (.leaf
  87298) (.leaf 0)) (.node (.leaf 175266) (.leaf 0)))) (.node (.node (.node (.leaf 50466) (.leaf
  0)) (.node (.leaf 450983) (.leaf 0))) (.node (.node (.leaf 379346) (.leaf 0)) (.node (.leaf
  294503) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 60990) (.leaf 453971)) (.node
  (.leaf 115830) (.leaf 0))) (.node (.node (.leaf 133853) (.leaf 0)) (.node (.leaf 1210668) (.leaf
  0)))) (.node (.node (.node (.leaf 527520) (.leaf 357961)) (.node (.leaf 341518) (.leaf 0)))
  (.node (.node (.leaf 584746) (.leaf 0)) (.node (.leaf 531745) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 121883) (.leaf 411967)) (.node (.leaf 77881) (.leaf 0))) (.node (.node (.leaf
  4335431) (.leaf 0)) (.node (.leaf 51869) (.leaf 0)))) (.node (.node (.node (.leaf 77477) (.leaf
  0)) (.node (.leaf 158513) (.leaf 0))) (.node (.node (.leaf 543486) (.leaf 0)) (.node (.leaf
  95359) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1423242) (.leaf
  53761)) (.node (.leaf 217460) (.leaf 0))) (.node (.node (.leaf 209994) (.leaf 0)) (.node (.leaf
  115670) (.leaf 0)))) (.node (.node (.node (.leaf 84472) (.leaf 252601)) (.node (.leaf 261959)
  (.leaf 0))) (.node (.node (.leaf 947822) (.leaf 0)) (.node (.leaf 828930) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 145179) (.leaf 343783)) (.node (.leaf 508613) (.leaf 0))) (.node
  (.node (.leaf 356932) (.leaf 0)) (.node (.leaf 175040) (.leaf 0)))) (.node (.node (.node (.leaf
  41683) (.leaf 0)) (.node (.leaf 284295) (.leaf 0))) (.node (.node (.leaf 196532) (.leaf 0))
  (.node (.leaf 95759) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 808580) (.leaf
  192006)) (.node (.leaf 91147) (.leaf 0))) (.node (.node (.leaf 569775) (.leaf 0)) (.node (.leaf
  399807) (.leaf 0)))) (.node (.node (.node (.leaf 116378) (.leaf 4255683)) (.node (.leaf 270427)
  (.leaf 0))) (.node (.node (.leaf 186583) (.leaf 0)) (.node (.leaf 1126549) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 76209) (.leaf 640718)) (.node (.leaf 1357539) (.leaf 0))) (.node
  (.node (.leaf 652135) (.leaf 0)) (.node (.leaf 181010) (.leaf 0)))) (.node (.node (.node (.leaf
  40297) (.leaf 0)) (.node (.leaf 51731) (.leaf 0))) (.node (.node (.leaf 44359) (.leaf 0)) (.node
  (.leaf 71772) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 984584) (.leaf
  277565)) (.node (.leaf 201394) (.leaf 0))) (.node (.node (.leaf 166856) (.leaf 0)) (.node (.leaf
  272466) (.leaf 0)))) (.node (.node (.node (.leaf 333907) (.leaf 267164)) (.node (.leaf 70575)
  (.leaf 0))) (.node (.node (.leaf 1891882) (.leaf 0)) (.node (.leaf 404562) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 395696) (.leaf 418017)) (.node (.leaf 116865) (.leaf 0))) (.node
  (.node (.leaf 110347) (.leaf 0)) (.node (.leaf 234574) (.leaf 0)))) (.node (.node (.node (.leaf
  467279) (.leaf 0)) (.node (.leaf 111472) (.leaf 0))) (.node (.node (.leaf 103072) (.leaf 0))
  (.node (.leaf 313849) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 104583) (.leaf
  1446300)) (.node (.leaf 89173) (.leaf 0))) (.node (.node (.leaf 641313) (.leaf 0)) (.node (.leaf
  685074) (.leaf 0)))) (.node (.node (.node (.leaf 286434) (.leaf 1886257)) (.node (.leaf 32887)
  (.leaf 0))) (.node (.node (.leaf 319715) (.leaf 0)) (.node (.leaf 525923) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 459153) (.leaf 502212)) (.node (.leaf 331734) (.leaf 0))) (.node
  (.node (.leaf 166587) (.leaf 0)) (.node (.leaf 118633) (.leaf 0)))) (.node (.node (.node (.leaf
  91591) (.leaf 0)) (.node (.leaf 75289) (.leaf 0))) (.node (.node (.leaf 144444) (.leaf 0))
  (.node (.leaf 1329107) (.leaf 0)))))))))

/-- Certificate definition `vCertSub10_6`. -/
def vCertSub10_6 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 6047736) (.leaf 175497))
  (.node (.leaf 93015) (.leaf 0))) (.node (.node (.leaf 270809) (.leaf 0)) (.node (.leaf 231357)
  (.leaf 0)))) (.node (.node (.node (.leaf 65992) (.leaf 1144527)) (.node (.leaf 110287) (.leaf
  0))) (.node (.node (.leaf 151078) (.leaf 0)) (.node (.leaf 552095) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 218714) (.leaf 363872)) (.node (.leaf 259631) (.leaf 0))) (.node (.node
  (.leaf 267228) (.leaf 0)) (.node (.leaf 1900456) (.leaf 0)))) (.node (.node (.node (.leaf 80247)
  (.leaf 891552)) (.node (.leaf 89987) (.leaf 0))) (.node (.node (.leaf 168267) (.leaf 0)) (.node
  (.leaf 1479281) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 760571) (.leaf 153956))
  (.node (.leaf 1767186) (.leaf 0))) (.node (.node (.leaf 492845) (.leaf 0)) (.node (.leaf 133044)
  (.leaf 0)))) (.node (.node (.node (.leaf 174509) (.leaf 3028461)) (.node (.leaf 139017) (.leaf
  0))) (.node (.node (.leaf 360544) (.leaf 0)) (.node (.leaf 192218) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 154027) (.leaf 336687)) (.node (.leaf 101532) (.leaf 0))) (.node (.node
  (.leaf 76782) (.leaf 0)) (.node (.leaf 20640033) (.leaf 0)))) (.node (.node (.node (.leaf 49757)
  (.leaf 0)) (.node (.leaf 60226) (.leaf 0))) (.node (.node (.leaf 39874) (.leaf 0)) (.node (.leaf
  92251) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 191768) (.leaf 115219))
  (.node (.leaf 100742) (.leaf 0))) (.node (.node (.leaf 3847051) (.leaf 0)) (.node (.leaf 90974)
  (.leaf 0)))) (.node (.node (.node (.leaf 213542) (.leaf 330474)) (.node (.leaf 70196) (.leaf
  0))) (.node (.node (.leaf 1588864) (.leaf 0)) (.node (.leaf 338819) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 128392) (.leaf 315363)) (.node (.leaf 108805) (.leaf 0))) (.node (.node
  (.leaf 112298) (.leaf 0)) (.node (.leaf 580193) (.leaf 0)))) (.node (.node (.node (.leaf 81282)
  (.leaf 0)) (.node (.leaf 118545) (.leaf 0))) (.node (.node (.leaf 1197712) (.leaf 0)) (.node
  (.leaf 125858) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 128127) (.leaf 146250))
  (.node (.leaf 111339) (.leaf 0))) (.node (.node (.leaf 154627) (.leaf 0)) (.node (.leaf 628919)
  (.leaf 0)))) (.node (.node (.node (.leaf 266096) (.leaf 573642)) (.node (.leaf 129806) (.leaf
  0))) (.node (.node (.leaf 457406) (.leaf 0)) (.node (.leaf 333269) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 196100) (.leaf 1325177)) (.node (.leaf 37592) (.leaf 0))) (.node (.node
  (.leaf 716892) (.leaf 0)) (.node (.leaf 450409) (.leaf 0)))) (.node (.node (.node (.leaf 122419)
  (.leaf 0)) (.node (.leaf 85628) (.leaf 0))) (.node (.node (.leaf 249317) (.leaf 0)) (.node
  (.leaf 161094) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 599426)
  (.leaf 118291)) (.node (.leaf 75654) (.leaf 0))) (.node (.node (.leaf 132387) (.leaf 0)) (.node
  (.leaf 89531) (.leaf 0)))) (.node (.node (.node (.leaf 446117) (.leaf 110609)) (.node (.leaf
  342550) (.leaf 0))) (.node (.node (.leaf 446877) (.leaf 0)) (.node (.leaf 231895) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 96625) (.leaf 458468)) (.node (.leaf 43954) (.leaf 0)))
  (.node (.node (.leaf 131896) (.leaf 0)) (.node (.leaf 179192) (.leaf 0)))) (.node (.node (.node
  (.leaf 66656) (.leaf 10918058)) (.node (.leaf 423606) (.leaf 0))) (.node (.node (.leaf 128216)
  (.leaf 0)) (.node (.leaf 674798) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  666794) (.leaf 229412)) (.node (.leaf 200171) (.leaf 0))) (.node (.node (.leaf 70543) (.leaf 0))
  (.node (.leaf 467780) (.leaf 0)))) (.node (.node (.node (.leaf 42600) (.leaf 1229670)) (.node
  (.leaf 491567) (.leaf 0))) (.node (.node (.leaf 405280) (.leaf 0)) (.node (.leaf 264033) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 225656) (.leaf 218158)) (.node (.leaf 437990) (.leaf
  0))) (.node (.node (.leaf 233260) (.leaf 0)) (.node (.leaf 82141) (.leaf 0)))) (.node (.node
  (.node (.leaf 73942) (.leaf 0)) (.node (.leaf 106040) (.leaf 0))) (.node (.node (.leaf 100287)
  (.leaf 0)) (.node (.leaf 454822) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 264593) (.leaf 390332)) (.node (.leaf 552829) (.leaf 0))) (.node (.node (.leaf 239964)
  (.leaf 0)) (.node (.leaf 227246) (.leaf 0)))) (.node (.node (.node (.leaf 77966) (.leaf 288509))
  (.node (.leaf 81437) (.leaf 0))) (.node (.node (.leaf 11875869) (.leaf 0)) (.node (.leaf 567724)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 176520) (.leaf 2284829)) (.node (.leaf 22412)
  (.leaf 0))) (.node (.node (.leaf 48530) (.leaf 0)) (.node (.leaf 113375) (.leaf 0)))) (.node
  (.node (.node (.leaf 694079) (.leaf 0)) (.node (.leaf 251723) (.leaf 0))) (.node (.node (.leaf
  76763) (.leaf 0)) (.node (.leaf 271205) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  168537) (.leaf 820442)) (.node (.leaf 58468) (.leaf 0))) (.node (.node (.leaf 218738) (.leaf 0))
  (.node (.leaf 802978) (.leaf 0)))) (.node (.node (.node (.leaf 542289) (.leaf 367489)) (.node
  (.leaf 159221) (.leaf 0))) (.node (.node (.leaf 521238) (.leaf 0)) (.node (.leaf 506279) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 1019035) (.leaf 265697)) (.node (.leaf 63920) (.leaf
  0))) (.node (.node (.leaf 258189) (.leaf 0)) (.node (.leaf 96711) (.leaf 0)))) (.node (.node
  (.node (.leaf 252804) (.leaf 0)) (.node (.leaf 186286) (.leaf 0))) (.node (.node (.leaf 543276)
  (.leaf 0)) (.node (.leaf 349782) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.leaf 712536) (.leaf 214985)) (.node (.leaf 145646) (.leaf 0))) (.node (.node
  (.leaf 154015) (.leaf 0)) (.node (.leaf 143618) (.leaf 0)))) (.node (.node (.node (.leaf 275270)
  (.leaf 727993)) (.node (.leaf 153405) (.leaf 0))) (.node (.node (.leaf 319952) (.leaf 0)) (.node
  (.leaf 260756) (.leaf 0))))) (.node (.node (.node (.node (.leaf 196807) (.leaf 5747861)) (.node
  (.leaf 161819) (.leaf 0))) (.node (.node (.leaf 316968) (.leaf 0)) (.node (.leaf 103064) (.leaf
  0)))) (.node (.node (.node (.leaf 83414) (.leaf 5433113)) (.node (.leaf 47058) (.leaf 0)))
  (.node (.node (.leaf 280405) (.leaf 0)) (.node (.leaf 263857) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 166671) (.leaf 119419)) (.node (.leaf 216241) (.leaf 0))) (.node
  (.node (.leaf 2215388) (.leaf 0)) (.node (.leaf 140905) (.leaf 0)))) (.node (.node (.node (.leaf
  93211) (.leaf 10976484)) (.node (.leaf 57051) (.leaf 0))) (.node (.node (.leaf 917483) (.leaf
  0)) (.node (.leaf 160229) (.leaf 0))))) (.node (.node (.node (.node (.leaf 324563) (.leaf
  611780)) (.node (.leaf 78247) (.leaf 0))) (.node (.node (.leaf 696448) (.leaf 0)) (.node (.leaf
  347023) (.leaf 0)))) (.node (.node (.node (.leaf 65655) (.leaf 0)) (.node (.leaf 54673) (.leaf
  0))) (.node (.node (.leaf 479126) (.leaf 0)) (.node (.leaf 382590) (.leaf 0))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 149138) (.leaf 151411)) (.node (.leaf 95730) (.leaf 0)))
  (.node (.node (.leaf 237843) (.leaf 0)) (.node (.leaf 4602572) (.leaf 0)))) (.node (.node (.node
  (.leaf 183646) (.leaf 265542)) (.node (.leaf 43567) (.leaf 0))) (.node (.node (.leaf 1090946)
  (.leaf 0)) (.node (.leaf 228661) (.leaf 0))))) (.node (.node (.node (.node (.leaf 153603) (.leaf
  306579)) (.node (.leaf 85410) (.leaf 0))) (.node (.node (.leaf 134744) (.leaf 0)) (.node (.leaf
  224823) (.leaf 0)))) (.node (.node (.node (.leaf 189080) (.leaf 0)) (.node (.leaf 637606) (.leaf
  0))) (.node (.node (.leaf 246853) (.leaf 0)) (.node (.leaf 164826) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 137614) (.leaf 194823)) (.node (.leaf 64814) (.leaf 0))) (.node
  (.node (.leaf 109224) (.leaf 0)) (.node (.leaf 1746864) (.leaf 0)))) (.node (.node (.node (.leaf
  596509) (.leaf 661426)) (.node (.leaf 402278) (.leaf 0))) (.node (.node (.leaf 274160) (.leaf
  0)) (.node (.leaf 186682) (.leaf 0))))) (.node (.node (.node (.node (.leaf 83134) (.leaf
  293818)) (.node (.leaf 44936) (.leaf 0))) (.node (.node (.leaf 209137) (.leaf 0)) (.node (.leaf
  81738) (.leaf 0)))) (.node (.node (.node (.leaf 80193) (.leaf 0)) (.node (.leaf 411684) (.leaf
  0))) (.node (.node (.leaf 1341854) (.leaf 0)) (.node (.leaf 189377) (.leaf 0)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 720889) (.leaf 234276)) (.node (.leaf 244712)
  (.leaf 0))) (.node (.node (.leaf 196782) (.leaf 0)) (.node (.leaf 55851) (.leaf 0)))) (.node
  (.node (.node (.leaf 2323512) (.leaf 189938)) (.node (.leaf 91518) (.leaf 0))) (.node (.node
  (.leaf 719030) (.leaf 0)) (.node (.leaf 333521) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  275821) (.leaf 214121)) (.node (.leaf 36661) (.leaf 0))) (.node (.node (.leaf 297423) (.leaf 0))
  (.node (.leaf 133456) (.leaf 0)))) (.node (.node (.node (.leaf 99845) (.leaf 43565564)) (.node
  (.leaf 252371) (.leaf 0))) (.node (.node (.leaf 54308) (.leaf 0)) (.node (.leaf 568971) (.leaf
  0)))))) (.node (.node (.node (.node (.node (.leaf 1695228) (.leaf 108456)) (.node (.leaf 114684)
  (.leaf 0))) (.node (.node (.leaf 117362) (.leaf 0)) (.node (.leaf 276076) (.leaf 0)))) (.node
  (.node (.node (.leaf 82010) (.leaf 527229)) (.node (.leaf 227063) (.leaf 0))) (.node (.node
  (.leaf 168977) (.leaf 0)) (.node (.leaf 11418276) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 452830) (.leaf 575921)) (.node (.leaf 40636) (.leaf 0))) (.node (.node (.leaf 1762308)
  (.leaf 0)) (.node (.leaf 139107) (.leaf 0)))) (.node (.node (.node (.leaf 55255) (.leaf 0))
  (.node (.leaf 129241) (.leaf 0))) (.node (.node (.leaf 50696) (.leaf 0)) (.node (.leaf 931888)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 314424) (.leaf 63835)) (.node
  (.leaf 2767746) (.leaf 0))) (.node (.node (.leaf 273371) (.leaf 0)) (.node (.leaf 189463) (.leaf
  0)))) (.node (.node (.node (.leaf 29924) (.leaf 296784)) (.node (.leaf 86634) (.leaf 0))) (.node
  (.node (.leaf 878663) (.leaf 0)) (.node (.leaf 222428) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 345764) (.leaf 337096)) (.node (.leaf 57643) (.leaf 0))) (.node (.node (.leaf 260681)
  (.leaf 0)) (.node (.leaf 463030) (.leaf 0)))) (.node (.node (.node (.leaf 104460) (.leaf 0))
  (.node (.leaf 148329) (.leaf 0))) (.node (.node (.leaf 66602) (.leaf 0)) (.node (.leaf 130057)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 242821) (.leaf 566340)) (.node (.leaf
  284337) (.leaf 0))) (.node (.node (.leaf 688880) (.leaf 0)) (.node (.leaf 666593) (.leaf 0))))
  (.node (.node (.node (.leaf 72979) (.leaf 675063)) (.node (.leaf 104895) (.leaf 0))) (.node
  (.node (.leaf 392842) (.leaf 0)) (.node (.leaf 1048111) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 153519) (.leaf 867162)) (.node (.leaf 774470) (.leaf 0))) (.node (.node (.leaf
  216526) (.leaf 0)) (.node (.leaf 45880) (.leaf 0)))) (.node (.node (.node (.leaf 146684) (.leaf
  0)) (.node (.leaf 58831) (.leaf 0))) (.node (.node (.leaf 341930) (.leaf 0)) (.node (.leaf
  53643) (.leaf 0)))))))))

/-- Certificate definition `vCertSub10_7`. -/
def vCertSub10_7 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 879184) (.leaf 709060))
  (.node (.leaf 219139) (.leaf 0))) (.node (.node (.leaf 175920) (.leaf 0)) (.node (.leaf 137225)
  (.leaf 0)))) (.node (.node (.node (.leaf 3540856) (.leaf 161222)) (.node (.leaf 37059) (.leaf
  0))) (.node (.node (.leaf 124537) (.leaf 0)) (.node (.leaf 71683) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 163037) (.leaf 464450)) (.node (.leaf 74979) (.leaf 0))) (.node (.node
  (.leaf 325548) (.leaf 0)) (.node (.leaf 657357) (.leaf 0)))) (.node (.node (.node (.leaf 176229)
  (.leaf 4928263)) (.node (.leaf 152685) (.leaf 0))) (.node (.node (.leaf 752705) (.leaf 0))
  (.node (.leaf 217278) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 169710) (.leaf
  663706)) (.node (.leaf 483547) (.leaf 0))) (.node (.node (.leaf 83787) (.leaf 0)) (.node (.leaf
  199889) (.leaf 0)))) (.node (.node (.node (.leaf 304097) (.leaf 1214878)) (.node (.leaf 41440)
  (.leaf 0))) (.node (.node (.leaf 1034176) (.leaf 0)) (.node (.leaf 318549) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 135796) (.leaf 958937)) (.node (.leaf 39217) (.leaf 0))) (.node
  (.node (.leaf 88365) (.leaf 0)) (.node (.leaf 198407) (.leaf 0)))) (.node (.node (.node (.leaf
  701111) (.leaf 0)) (.node (.leaf 170950) (.leaf 0))) (.node (.node (.leaf 307540) (.leaf 0))
  (.node (.leaf 526225) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 428510)
  (.leaf 150454)) (.node (.leaf 842798) (.leaf 0))) (.node (.node (.leaf 1669035) (.leaf 0))
  (.node (.leaf 115469) (.leaf 0)))) (.node (.node (.node (.leaf 102408) (.leaf 219364)) (.node
  (.leaf 46598) (.leaf 0))) (.node (.node (.leaf 342370) (.leaf 0)) (.node (.leaf 390898) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 101229) (.leaf 415390)) (.node (.leaf 355347) (.leaf
  0))) (.node (.node (.leaf 139516) (.leaf 0)) (.node (.leaf 880390) (.leaf 0)))) (.node (.node
  (.node (.leaf 136951) (.leaf 0)) (.node (.leaf 94125) (.leaf 0))) (.node (.node (.leaf 45266)
  (.leaf 0)) (.node (.leaf 86657) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 227846)
  (.leaf 60138)) (.node (.leaf 207838) (.leaf 0))) (.node (.node (.leaf 533365) (.leaf 0)) (.node
  (.leaf 3013954) (.leaf 0)))) (.node (.node (.node (.leaf 195327) (.leaf 1391465)) (.node (.leaf
  85904) (.leaf 0))) (.node (.node (.leaf 327634) (.leaf 0)) (.node (.leaf 221752) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 39046) (.leaf 1437751)) (.node (.leaf 643470) (.leaf 0)))
  (.node (.node (.leaf 211733) (.leaf 0)) (.node (.leaf 201552) (.leaf 0)))) (.node (.node (.node
  (.leaf 139361) (.leaf 0)) (.node (.leaf 80700) (.leaf 0))) (.node (.node (.leaf 398420) (.leaf
  0)) (.node (.leaf 233911) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.leaf 650994) (.leaf 71206)) (.node (.leaf 147997) (.leaf 0))) (.node (.node (.leaf 178281)
  (.leaf 0)) (.node (.leaf 723608) (.leaf 0)))) (.node (.node (.node (.leaf 221119) (.leaf
  153307)) (.node (.leaf 85554) (.leaf 0))) (.node (.node (.leaf 1174197) (.leaf 0)) (.node (.leaf
  224470) (.leaf 0))))) (.node (.node (.node (.node (.leaf 135923) (.leaf 712054)) (.node (.leaf
  129081) (.leaf 0))) (.node (.node (.leaf 88054) (.leaf 0)) (.node (.leaf 1113747) (.leaf 0))))
  (.node (.node (.node (.leaf 122762) (.leaf 2506348)) (.node (.leaf 67125) (.leaf 0))) (.node
  (.node (.leaf 74776) (.leaf 0)) (.node (.leaf 1120968) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 171125) (.leaf 214273)) (.node (.leaf 202602) (.leaf 0))) (.node (.node
  (.leaf 77978) (.leaf 0)) (.node (.leaf 900136) (.leaf 0)))) (.node (.node (.node (.leaf 153423)
  (.leaf 730328)) (.node (.leaf 656505) (.leaf 0))) (.node (.node (.leaf 140887) (.leaf 0)) (.node
  (.leaf 101797) (.leaf 0))))) (.node (.node (.node (.node (.leaf 150243) (.leaf 550802)) (.node
  (.leaf 31642) (.leaf 0))) (.node (.node (.leaf 568142) (.leaf 0)) (.node (.leaf 281672) (.leaf
  0)))) (.node (.node (.node (.leaf 61746) (.leaf 0)) (.node (.leaf 84459) (.leaf 0))) (.node
  (.node (.leaf 100970) (.leaf 0)) (.node (.leaf 267651) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 187455) (.leaf 232395)) (.node (.leaf 389064) (.leaf 0))) (.node
  (.node (.leaf 760907) (.leaf 0)) (.node (.leaf 85877) (.leaf 0)))) (.node (.node (.node (.leaf
  67230) (.leaf 635855)) (.node (.leaf 172860) (.leaf 0))) (.node (.node (.leaf 10296916) (.leaf
  0)) (.node (.leaf 362047) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1403610) (.leaf
  125490)) (.node (.leaf 58603) (.leaf 0))) (.node (.node (.leaf 380038) (.leaf 0)) (.node (.leaf
  113977) (.leaf 0)))) (.node (.node (.node (.leaf 65113) (.leaf 0)) (.node (.leaf 120936) (.leaf
  0))) (.node (.node (.leaf 141464) (.leaf 0)) (.node (.leaf 860190) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 361053) (.leaf 544530)) (.node (.leaf 79761) (.leaf 0))) (.node
  (.node (.leaf 324128) (.leaf 0)) (.node (.leaf 584804) (.leaf 0)))) (.node (.node (.node (.leaf
  109320) (.leaf 2060092)) (.node (.leaf 216025) (.leaf 0))) (.node (.node (.leaf 297025) (.leaf
  0)) (.node (.leaf 5282142) (.leaf 0))))) (.node (.node (.node (.node (.leaf 273463) (.leaf
  298935)) (.node (.leaf 179001) (.leaf 0))) (.node (.node (.leaf 13236477) (.leaf 0)) (.node
  (.leaf 74913) (.leaf 0)))) (.node (.node (.node (.leaf 56331) (.leaf 0)) (.node (.leaf 41602)
  (.leaf 0))) (.node (.node (.leaf 53066) (.leaf 0)) (.node (.leaf 45386) (.leaf 0))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 429175) (.leaf 456907)) (.node (.leaf
  682616) (.leaf 0))) (.node (.node (.leaf 191903) (.leaf 0)) (.node (.leaf 691807) (.leaf 0))))
  (.node (.node (.node (.leaf 530219) (.leaf 197592)) (.node (.leaf 154582) (.leaf 0))) (.node
  (.node (.leaf 204884) (.leaf 0)) (.node (.leaf 221181) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 111151) (.leaf 1101836)) (.node (.leaf 49813) (.leaf 0))) (.node (.node (.leaf 91393)
  (.leaf 0)) (.node (.leaf 149141) (.leaf 0)))) (.node (.node (.node (.leaf 59066) (.leaf 709795))
  (.node (.leaf 43334) (.leaf 0))) (.node (.node (.leaf 7342121) (.leaf 0)) (.node (.leaf 198703)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 185974) (.leaf 403699)) (.node (.leaf
  331995) (.leaf 0))) (.node (.node (.leaf 96576) (.leaf 0)) (.node (.leaf 293717) (.leaf 0))))
  (.node (.node (.node (.leaf 127233) (.leaf 819707)) (.node (.leaf 253768) (.leaf 0))) (.node
  (.node (.leaf 991942) (.leaf 0)) (.node (.leaf 86751) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 76217) (.leaf 715941)) (.node (.leaf 34557) (.leaf 0))) (.node (.node (.leaf 94887)
  (.leaf 0)) (.node (.leaf 93741) (.leaf 0)))) (.node (.node (.node (.leaf 212105) (.leaf 0))
  (.node (.leaf 256047) (.leaf 0))) (.node (.node (.leaf 487277) (.leaf 0)) (.node (.leaf 190427)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 681202) (.leaf 365234)) (.node
  (.leaf 142795) (.leaf 0))) (.node (.node (.leaf 241859) (.leaf 0)) (.node (.leaf 106094) (.leaf
  0)))) (.node (.node (.node (.leaf 572560) (.leaf 342725)) (.node (.leaf 97331) (.leaf 0)))
  (.node (.node (.leaf 581646) (.leaf 0)) (.node (.leaf 708902) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 708282) (.leaf 202744)) (.node (.leaf 77560) (.leaf 0))) (.node (.node (.leaf
  175539) (.leaf 0)) (.node (.leaf 486463) (.leaf 0)))) (.node (.node (.node (.leaf 84522) (.leaf
  0)) (.node (.leaf 308517) (.leaf 0))) (.node (.node (.leaf 64870) (.leaf 0)) (.node (.leaf
  191798) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1356844) (.leaf 191152)) (.node
  (.leaf 82980) (.leaf 0))) (.node (.node (.leaf 146298) (.leaf 0)) (.node (.leaf 1068420) (.leaf
  0)))) (.node (.node (.node (.leaf 140044) (.leaf 492491)) (.node (.leaf 89808) (.leaf 0)))
  (.node (.node (.leaf 187842) (.leaf 0)) (.node (.leaf 2292767) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 93305) (.leaf 880462)) (.node (.leaf 109252) (.leaf 0))) (.node (.node
  (.leaf 549164) (.leaf 0)) (.node (.leaf 706181) (.leaf 0)))) (.node (.node (.node (.leaf 102102)
  (.leaf 0)) (.node (.leaf 295258) (.leaf 0))) (.node (.node (.leaf 128460) (.leaf 0)) (.node
  (.leaf 64313) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 902134)
  (.leaf 76051)) (.node (.leaf 205787) (.leaf 0))) (.node (.node (.leaf 1211350) (.leaf 0)) (.node
  (.leaf 59771) (.leaf 0)))) (.node (.node (.node (.leaf 55213) (.leaf 524014)) (.node (.leaf
  26685) (.leaf 0))) (.node (.node (.leaf 640560) (.leaf 0)) (.node (.leaf 1688674) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 117962) (.leaf 5878026)) (.node (.leaf 140737) (.leaf 0)))
  (.node (.node (.leaf 153334) (.leaf 0)) (.node (.leaf 294735) (.leaf 0)))) (.node (.node (.node
  (.leaf 123926) (.leaf 0)) (.node (.leaf 141880) (.leaf 0))) (.node (.node (.leaf 68519) (.leaf
  0)) (.node (.leaf 117900) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 116833)
  (.leaf 125796)) (.node (.leaf 87827) (.leaf 0))) (.node (.node (.leaf 3798157) (.leaf 0)) (.node
  (.leaf 474091) (.leaf 0)))) (.node (.node (.node (.leaf 85623) (.leaf 7372891)) (.node (.leaf
  231061) (.leaf 0))) (.node (.node (.leaf 122329) (.leaf 0)) (.node (.leaf 364883) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 231053) (.leaf 4805439)) (.node (.leaf 45473) (.leaf 0)))
  (.node (.node (.leaf 455262) (.leaf 0)) (.node (.leaf 370844) (.leaf 0)))) (.node (.node (.node
  (.leaf 272798) (.leaf 0)) (.node (.leaf 76704) (.leaf 0))) (.node (.node (.leaf 100676) (.leaf
  0)) (.node (.leaf 88174) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf
  429362) (.leaf 48868)) (.node (.leaf 645152) (.leaf 0))) (.node (.node (.leaf 208495) (.leaf 0))
  (.node (.leaf 423888) (.leaf 0)))) (.node (.node (.node (.leaf 153699) (.leaf 585922)) (.node
  (.leaf 506864) (.leaf 0))) (.node (.node (.leaf 661651) (.leaf 0)) (.node (.leaf 325539) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 592304) (.leaf 153964)) (.node (.leaf 329243) (.leaf
  0))) (.node (.node (.leaf 41793) (.leaf 0)) (.node (.leaf 224906) (.leaf 0)))) (.node (.node
  (.node (.leaf 58944) (.leaf 0)) (.node (.leaf 286153) (.leaf 0))) (.node (.node (.leaf 57448)
  (.leaf 0)) (.node (.leaf 508293) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  139145) (.leaf 116971)) (.node (.leaf 68308) (.leaf 0))) (.node (.node (.leaf 241203) (.leaf 0))
  (.node (.leaf 242247) (.leaf 0)))) (.node (.node (.node (.leaf 89807) (.leaf 1921708)) (.node
  (.leaf 523366) (.leaf 0))) (.node (.node (.leaf 257242) (.leaf 0)) (.node (.leaf 859106) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 283437) (.leaf 362098)) (.node (.leaf 126053) (.leaf
  0))) (.node (.node (.leaf 366930) (.leaf 0)) (.node (.leaf 273683) (.leaf 0)))) (.node (.node
  (.node (.leaf 60572) (.leaf 0)) (.node (.leaf 55179) (.leaf 0))) (.node (.node (.leaf 288500)
  (.leaf 0)) (.node (.leaf 288732) (.leaf 0)))))))))

/-- Certificate definition `vCertTree10`. -/
def vCertTree10 : NatTree :=
  .node
    (.node (.node vCertSub10_0 vCertSub10_1) (.node vCertSub10_2 vCertSub10_3))
    (.node (.node vCertSub10_4 vCertSub10_5) (.node vCertSub10_6 vCertSub10_7))

end Papers.arxiv_2110_07264

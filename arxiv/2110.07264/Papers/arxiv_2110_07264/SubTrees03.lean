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
# Precomputed sparse incoming-weight trees (block 3) for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `subTree15Val`. -/
def subTree15Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 366338159221556) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 264609764731905) (.empty))))) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 33015026007967) (.empty)))) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  56282274644733) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 207040846113193) (.empty)))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 33146831904005) (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 65031356569276) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  37309890397330) (.empty)))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  272977363277846) (.empty))))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 38172309454014) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 26259749690461) (.empty))))) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  129454206503468) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 53964357539330) (.empty)))) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  12209388608626) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 101522449928318) (.empty))))) (.empty)) (.empty)))))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  22501250637440) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 429800615122524) (.empty))))) (.empty))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  20075767888878) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 77408864574504) (.empty))))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 94151226534250)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 100146775273752)
  (.empty))))) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 84171719668844) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 32417886231165) (.empty))))) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf 74167744142012) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 124866856539873) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 50522604128559)
  (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 42814885444135) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 33645206646823) (.empty))))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 18822560816890) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  13829431212766) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.node (.leaf 349029466093653) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 339296976594782) (.empty))))) (.empty)) (.empty)))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.leaf 56534274029580) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 24754942411514) (.empty)))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 22836435841630) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  196511608667424) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 11418102523380) (.empty)))) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 69432698305227)
  (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 49001799207180) (.empty)))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 84065196003876) (.empty))))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 43807037732655) (.empty)))) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 221806400878234) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 176390245379894) (.empty)))))
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 46154808375536) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 42416962025957) (.empty))))) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf 31046163855400) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 34035934382686) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 40592952997974)
  (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 187234686343258) (.empty)))) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  42485214549975) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 447239731405827)
  (.empty))))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 43852506314191) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 58340266247453) (.empty))))) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 37476363450789) (.empty)))) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 119492012342538) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 71583097331372) (.empty)))) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  285924912262732) (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 26229002728773) (.empty)))) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 44449948940970) (.empty))))) (.empty)) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 54346633491005) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 22885052814059) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.node (.leaf 84288647887157) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 56837869651958) (.empty))))) (.empty)) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf 44343928814999)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 24598776803223)
  (.empty))))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 38622703244699) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 48933772819477) (.empty))))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 33165463434234) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 474284746958767) (.empty))))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  64419483647309) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 25943348220964) (.empty)))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 55655624047291) (.empty))))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 118523136475977) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.node (.leaf
  212578426722988) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  189035386706570) (.empty))))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 331071555305498) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 25696886505098) (.empty)))) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  108989257663324) (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 26617118950895) (.empty)))) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 35671803308495) (.empty))))) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 18307938489330) (.empty))))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 59570748996562)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 73270672446425)
  (.empty))))) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 78404926959484) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 155339664928140) (.empty))))) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  25345979404734) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 74006406192600) (.empty)))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 73504491010970) (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 85524408874250) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  59190140215877) (.empty)))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  121182555272073) (.empty))))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 77272861530347) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 71163931458956) (.empty))))) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 159320287654386) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 22399557546864) (.empty)))) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  148770078230849) (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 40373991913855) (.empty)))) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 84674389471475) (.empty))))) (.empty)) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 30054190566351) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 26390088562478) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.node (.leaf 146909656595970) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 49405084011129) (.empty))))) (.empty)) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  136560541934556) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  55469606697868) (.empty))))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 38304829967250) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 110473983164432)
  (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 169483416904292) (.empty))))) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf 34071950916423)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 45046894170265) (.empty)))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  111313120414480) (.empty))))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 32434055741217) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.node (.leaf 264297191741542)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 108598590295049)
  (.empty))))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 204164137591278) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 24420630793822) (.empty))))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 44740349926809) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 1235493474968453) (.empty))))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 14992203941855) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 59707476659920) (.empty))))) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 30995913804378) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 97186250606896)
  (.empty))))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 16044446061377) (.empty)))) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.node (.leaf 115255963394341) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 87386027076249) (.empty))))) (.empty)) (.empty))))))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 53612388993428) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 48367512227136) (.empty))))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 27250287524108) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  64801661285773) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 58122284364179) (.empty))))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  42693354086358) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 122997196555725) (.empty)))) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  24810818056260) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 27096449090114) (.empty))))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 2183515420279407)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 2779160824315270)
  (.empty))))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 75146229333166) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 29747555016814) (.empty))))) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 19652152904154) (.empty)))) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 153399647654605) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 19588671813701) (.empty)))) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  76989741170323) (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 81218412344574) (.empty)))) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 55818342395593) (.empty))))) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 22710239564336) (.empty))))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 187360217820880)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 57340631693043)
  (.empty))))) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 67602458143025) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 39365390462078) (.empty))))) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf 44360471143884) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 86117789585948) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 18283491375357) (.empty)))) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  169919395132104) (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 45430870131317) (.empty)))) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 136448180260281) (.empty))))) (.empty)) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 36931256204048) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.node (.leaf
  282909060470170) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  241463650157224) (.empty))))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 104932661035122) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 48228773558340) (.empty)))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  363946618312486) (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 44952360817748) (.empty)))) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 50200279004501) (.empty))))) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 14892872947564) (.empty))))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 131486764324116)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 97243383606129)
  (.empty))))) (.empty)) (.empty)))))))))

/-- Certificate definition `subTree16Val`. -/
def subTree16Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 9670380886251) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf 42076701816962) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 66847545049357) (.empty)))))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf 50835821198071) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 75458580346244) (.empty))))) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 15136493344517) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  25896564370613) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 33233469053650) (.empty))) (.empty)))))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 30888324173406) (.empty))))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 23709596636814) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 48514533774984) (.empty))))) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 87646556362108) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  14471932811676) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 56148760755684) (.empty))) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  22344119202922) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 31014965283997) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 38847760771372) (.empty))))) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  20851003126414) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 65124761494685) (.empty))))) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.node (.leaf 35186279205474) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 20300519981362) (.empty))) (.empty))))))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  36829382651118) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 32192790470558) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 21706637578836) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 100242854904138)
  (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  13787218761074) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 17320077302641) (.empty)))) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  41143955651312) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 34870891951794) (.empty))))) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 59069237593113) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 46272882120000) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 3201205486204)
  (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 27447907996025)
  (.empty))))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 5276236415076) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 24816740970622) (.empty))))) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 29726273332362)
  (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 490518174586647) (.empty))))) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  14160253311766) (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 28157832039398) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 20034538784503) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 63726057401772) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 8828937841866) (.empty))) (.empty))))))))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 27166088683949) (.empty))))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.leaf 63250559322468) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 7997281191649) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node
  (.node (.leaf 34349088985176) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  68435978373151) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 85726770660039) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 16380672197300) (.empty)))) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 49463446493867) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 91271461241823)
  (.empty))))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 45942555669834) (.empty))))) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 24166238243944) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  12808876845147) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  138046571806356) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 39647280986269) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 32228638142261) (.empty))))) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 12006898198936) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 93314735392241) (.empty)))))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf 6061775853984) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 42605068124820) (.empty))) (.empty))))))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  30607455794845) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 40077559428087) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  19271927286086) (.empty))) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 3862610512146) (.empty)))) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 64912756164350) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 32839776891127)
  (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  30004488399976) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 25820553730802)
  (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 36763361735849) (.empty))))) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  91012964126445) (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 185304449849472) (.empty))))) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 18592453177220) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  24048835331815) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  221357200408225) (.empty))))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 21063636359554) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 87306220758159) (.empty))))) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  15562259191338) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 102110570119643) (.empty))))) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.node (.leaf 42667514339199) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 39091139009785) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 22337121980258) (.empty)))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  26675668850702) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  18251059883530) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 75853933372350) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  54772425618164) (.empty))) (.empty)))))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 14725906282962) (.empty))))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.leaf 71450767899731) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 46414855158567) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 74520524870047) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  33042660600113) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 27788405433392) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 38201859283781) (.empty)))) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 17242102166792) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 52418329458678)
  (.empty))))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 70090464847500) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 22952748094528) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 29145558028332) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 24679367728433)
  (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.leaf 43938378815793) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 170301197718019) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 116623728902056) (.empty))))) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 9603814315105)
  (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 82814727004491) (.empty))))) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 50615244463214) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 23717327086208) (.empty))) (.empty))))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 30659472299023)
  (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  56405882760660) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  20247685170175) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 61798601758873)
  (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  17573813657134) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 47104388974452) (.empty)))) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  15950540691455) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 55094963861656) (.empty))))) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 41573053831280) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 16371623375743) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 31049762820580)
  (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 51597871942378)
  (.empty))))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 43011069812295) (.empty))))) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 15792106191445) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 85509805129215) (.empty)))))
  (.empty))) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  194241915138032) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 11167269893181) (.empty))) (.empty)))))))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf 49921897610931)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 23286815682568)
  (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  364224796375408) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 14811793337830)
  (.empty))) (.empty))))))))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 310781897412660) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf 17126351324899)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 35608218719125) (.empty))))) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.node (.leaf 23125283728872) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 30875172224846) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 236304465794591) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 81586632443035) (.empty))))) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  29067107490572) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 24614037365992) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 6873245385908) (.empty))))) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 50827512414168) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 19863867326742) (.empty))))) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 10550400401244) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 406843449031400) (.empty)))))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 13237848635278) (.empty))) (.empty))))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 76374328982094) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 56438789260929) (.empty))))) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 24639621882516) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 11273223027239) (.empty))) (.empty)))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 32182893160774)
  (.empty)))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 36072752537095) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 21867431381101) (.empty))))) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 36305393121480)
  (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 99584730735263) (.empty))))) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  28923567482346) (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 113777460928365) (.empty))))) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 14867546489152) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  103624567049559) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  66091956288552) (.empty))))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 40286354873984) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 27178746969156) (.empty))))) (.empty))) (.empty)) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 43044192735082) (.empty))))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 18685050189339) (.empty))) (.empty)))))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 53688654777651)
  (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  23115034890586) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 44332828587631) (.empty)))) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  48786077557261) (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 62292142190066) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 39730670231718) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 26515518082390) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 17720991228992) (.empty))) (.empty))))))))))))

/-- Certificate definition `subTree17Val`. -/
def subTree17Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 26777476760825) (.empty)))
  (.empty))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 59856477001803) (.empty))))) (.empty))) (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 40250437992728) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 48706661953972) (.empty))))) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 20566529869864) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.leaf 13499703998278) (.empty)))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 172234316963796) (.empty)))) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.node (.node (.node (.node (.leaf 311491441843922) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 345051850717978)
  (.empty))))) (.empty))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 80514682272008) (.empty)))))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  98142886224344) (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 243724460029358) (.empty)))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 17545524366169) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 128534477563806) (.empty))))) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 59490544492814) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node
  (.node (.leaf 148224315674344) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.node (.leaf 437978927250741) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 105437048746428) (.empty))))) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 11280967571911) (.empty))) (.empty))))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 14439618527793) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 377475720133800)
  (.empty))))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 56458779314842) (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 107669159905579) (.empty)))) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 142267566468058) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 126381068734609) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 68934693247040) (.empty))))) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 42118321815536) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.leaf 21556050045820) (.empty)))
  (.empty))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 137863786339556) (.empty))))) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 12628977304085) (.empty)))
  (.empty))))))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 23153681003290) (.empty))))) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 32979755836124) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.leaf 27688469377829) (.empty)))
  (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  19592551197450) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 1010189484989831)
  (.empty))))) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 22609115096219) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  32568005879586) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 84750406597286) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  84831730327363) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  185311561715047) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 20366744446534) (.empty))))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 26058570403377) (.empty)))
  (.empty))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 52049366858608) (.empty))))) (.empty))) (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 77871463325658) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 198877534781204) (.empty))))) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 24156612730808) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.leaf 16050588026536) (.empty)))
  (.empty))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 155581790672473) (.empty))))) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 17781689053647) (.empty)))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 34546684256437) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  20110994883493) (.empty))))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 14173711534142) (.empty))) (.empty))))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 153762694843122)
  (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  15220063635535) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 169017524608984)
  (.empty))))) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 15444220159808) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  113580464606772) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 25807105493738) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.node (.leaf 324802000796834) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 9844221364778) (.empty)))) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 29795230808986) (.empty))))) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 17091442557374) (.empty)))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 186885635992283) (.empty)))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 104250437698732)
  (.empty))))) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 54455009776925) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  56157125255121) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 21475197035215) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.node (.leaf 277420979071298) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 385526252805983) (.empty))))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 9789826185144) (.empty))) (.empty))))))))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 39657027602810) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 24517900788755) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 15868229690624) (.empty))) (.empty))))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.leaf 27545562688507) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 546246392533318) (.empty))))) (.empty))) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 43737258592176) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 39294303569132) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 52148167085960) (.empty))) (.empty)))))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 47660245828894) (.empty))) (.empty))))))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  32060252612902) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 106221683554375) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 155570377963770) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node
  (.node (.leaf 39321640131763) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 27089177592694) (.empty))) (.empty))))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 91503312478712) (.empty))))
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf
  85180921082257) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 474124238168129) (.empty))))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 76331462879176) (.empty)))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 38989727983044) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  41552130029592) (.empty))))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 23449816200714) (.empty))) (.empty))))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 70726882543570) (.empty))))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf 30093212630272)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 95412883137532) (.empty))))) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 34522090393606) (.empty))))) (.empty))) (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 51382052658512) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.node (.node (.leaf
  2438948673410532) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 34580855026120) (.empty)))
  (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 26394810391822) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  80459835248788) (.empty))))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 29504082919795) (.empty))) (.empty))))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 63495116600024) (.empty))))
  (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 53729971184259) (.empty))))) (.empty))) (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 757905799534017) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 287740719656702) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 34295630622618)
  (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  25678907884861) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 84223634960903) (.empty))) (.empty))))))) (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.node (.leaf 382048437744480) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 302405550779060)
  (.empty))))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 20210074826973) (.empty))) (.empty))))))))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  70875687791522) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 45241277816658) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 50005651376375) (.empty))) (.empty))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 36940419037885) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 3065069880060744) (.empty))))) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.leaf 61161794805432)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 27325839230856) (.empty))))) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.node (.leaf 96919194471136) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 79257451147643) (.empty))) (.empty)))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 242164661239194) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 39179877136066) (.empty))))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 71726339652539) (.empty))))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 64021315932488) (.empty)))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 141495797527718) (.empty)))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 100739771812585)
  (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  118957272289741) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  47554614009711) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 76037211140189) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 29594622442630) (.empty))) (.empty))))))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 231679386401738)
  (.empty))))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 23838900618094) (.empty))) (.empty))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 182115741310895) (.empty))))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 25911417572145) (.empty))))) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 129255752976047) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.leaf 16905900144702) (.empty)))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 211785674297692) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 31399094504602) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  158131488563842) (.empty))))) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 41312849163870) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 54957612968493) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 44348867894631) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 512610226856902) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 110590216543056) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 54338258155817) (.empty)))))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  34122079302990) (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 1373568069048912) (.empty)))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 53811509202544) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 52311394685045) (.empty))))) (.empty))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.leaf 61197034629785) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 28687269201321) (.empty))))) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 35546493987132) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.node (.node (.leaf
  124936509652386) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 205059889355108) (.empty))))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 19381721652069) (.empty)))
  (.empty))))))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 36406850426277) (.empty))))) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.node (.leaf 41311361893168) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.leaf 25783648741061) (.empty)))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 47847002787981) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 117841234583558) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.leaf 165968208832927) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 406385527361751) (.empty))))) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 170820524038077)
  (.empty))))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  71867919384272) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  70956223094457) (.empty))) (.empty)))))) (.empty)))))))

/-- Certificate definition `subTree18Val`. -/
def subTree18Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.leaf 62756735426416) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 75612561212466) (.empty)))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  32712277765746) (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 36686816361308) (.empty)))) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  82561104030870) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  58091950601947) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  41919949109960) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node
  (.leaf 69962072103531) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 133614919756107) (.empty))))) (.empty))))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 63351016178189) (.empty)))) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.node (.leaf 43342137267267) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 654768190908479)
  (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 47279389937171) (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  40115238151615) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  53677541679285) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  25836424451295) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node
  (.leaf 103919151056267) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 159773270517426) (.empty))))) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 83697676474489) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 31047398778524) (.empty)))) (.empty)) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.leaf 80134458226989) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 77915804586413) (.empty)))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  40794549412156) (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 73706116628777)
  (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 48716062431097)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 18463626236963)
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.leaf
  244805817658584) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 381610192107306) (.empty))))) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.node (.leaf 210257981371411) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 309139846702222) (.empty)))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf 122951673965393) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 147666809190803)
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.leaf
  30780706182364) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 319245197143392) (.empty))))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 115066984544538)
  (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 70546166929129) (.empty)))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 84312376708791)
  (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  559245676434457) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  47179302549864) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 65751350017092) (.empty))))) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.node (.leaf 73186180007142) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 28093942329202) (.empty)))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 82527521341223) (.empty))))) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.leaf 180787446642284) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 66525348581646) (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 294609036036979) (.empty)))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 64687211355870) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 281613887698564) (.empty))))) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 109114089171455) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.leaf 32387595843149) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 255347742826998)
  (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  314859532007991) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  65821475212770) (.empty)))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 79172933264461) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 21745438723349) (.empty)))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.node (.leaf 40668959595986) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 131889865557211)
  (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 53956926074176) (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  44539199853801) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  67394907417590) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  170173827778308) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 118298726086684) (.empty))))) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.node (.leaf 261811945349239) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 25596526837204) (.empty)))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 688211378147463) (.empty))))) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.leaf 285023556326540) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 99578153132804) (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 143624164607304) (.empty)))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 53320551013652) (.empty))))) (.empty)))) (.node (.node (.node (.node
  (.node (.node (.node (.leaf 44469255617680) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 24279622142952) (.empty)))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.node (.leaf 35925303995794) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 270526726007177)
  (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 96703767269845)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 39214186629933) (.empty))))
  (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 19515293054905) (.empty)))) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  87767233571878) (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 172504106887297) (.empty)))) (.empty)) (.empty))) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  45039927798533) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 37939747088284) (.empty))))) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.node (.leaf 116897294312940) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 106540405563601) (.empty)))) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  166275628497539) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node
  (.leaf 534133872711855) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  62106087219539) (.empty)))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 111494392485235) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 152313155701847) (.empty)))))
  (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.node (.leaf 60734845646486) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  113053734799950) (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 60312567944680) (.empty)))) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  31187850678404) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 97920139246948) (.empty))))) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.node (.leaf 71643198851003) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.leaf 43063855243274) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 369330991708902)
  (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  1526514401219961) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 35857034383240) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 213707330738780) (.empty)))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  74778842419989) (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 73269543683685)
  (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 80091682139835)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  215102740173731) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node
  (.leaf 176645228892602) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  55511371743626) (.empty)))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 238728194149212) (.empty))))) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.node (.leaf 102136230593283) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 127300993248569) (.empty))))) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  79504069772898) (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 91719052941408)
  (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 69776053025835)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 40859605143635)
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.leaf
  73803877238612) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 1840747642809746) (.empty))))) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.node (.leaf 303560574187585) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 135305354607776) (.empty)))) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 35713689508131) (.empty)))) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 89461017742600)
  (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 125568685038365) (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 37823745013424) (.empty))))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 50112025009663) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.node (.leaf 193512019203509) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 53657206161710) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 59525932426138) (.empty))))) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.leaf 174749833646362) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 78844013189659) (.empty)))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 97947336689630) (.empty))))) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.leaf 90635738479918) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 138230664246300) (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 95898975647134) (.empty)))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 304393148233161) (.empty))))) (.empty)))) (.node (.node (.node (.node
  (.node (.node (.node (.leaf 136254513178431) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.leaf 59435926240166) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 117661142440069) (.empty))))) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 222930407190500) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 106684787381651) (.empty)))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf 66626654606106) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 44737665344484)
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.leaf
  68333176955344) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 177183541648860) (.empty))))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 166486814837952)
  (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 128997571794844) (.empty))))) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.leaf 229926399257876) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 60687320905078) (.empty)))) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  54400345781502) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  145088683949591) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  40573053442271) (.empty)))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 144384629862020) (.empty))))) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 354637176928384) (.empty))))) (.empty)))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 101208261635464)
  (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 86497235833098) (.empty))))) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.leaf 96537770699455) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.node (.leaf 58970511341472) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 101917540613962)
  (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  131400454235223) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  46793182349994) (.empty)))) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  25827671995210) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 71067771129661) (.empty))))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 840019257905731)
  (.empty)))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 53333152545036) (.empty))))) (.empty))))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 35549091653364) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 85210169238770) (.empty))))) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.leaf 107650203160506) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 40495339368908) (.empty)))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf 53527749128644) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 225512104288799) (.empty))))) (.empty))) (.empty))))))))

/-- Certificate definition `subTree19Val`. -/
def subTree19Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 2199569160454220) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 67932363065933) (.empty)))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 78098873972841) (.empty))))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 363934799018335) (.empty))))) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 141642277085784) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 110186985664725)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 1171137874631960) (.empty)))) (.empty)) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 279605473134449)
  (.empty))))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  264885953565009) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 149217297024465) (.empty))))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 257569279025525) (.empty))))) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 84231679954801) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 253062067224656) (.empty))))) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 48549006997972) (.empty)))) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.node (.leaf 10879379331148) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 337034174264923) (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.leaf 1809370514756040) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 6499010307682) (.empty)))) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 489191327822297) (.empty))))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 53135158759780) (.empty)))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  993057015689816) (.empty)))) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 1803292587889884) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  26918669891617) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 198550604747013) (.empty)))) (.empty)) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  224957914235857) (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.leaf 509744050570970) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 730479194066740) (.empty))))) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 342279138783659)
  (.empty)))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 225378161762985) (.empty))))) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 135409764316789) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 113542600500800) (.empty))))) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 152903154021540) (.empty)))) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 638531019363839) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 276585366111655) (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.leaf 267380311773762) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 79278850858281) (.empty)))) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 368223269687399) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 44098990407207)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 965576618958623) (.empty)))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 681911751999467)
  (.empty))))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 128329886279986) (.empty))))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 276270147656763)
  (.empty)))) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 46605786653247) (.empty))))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  154796088309060) (.empty)))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 601908955650025) (.empty)))))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 115485878687098)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 2036793990150518)
  (.empty))))) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 20039515620985) (.empty)))) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 207138997262097) (.empty))))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 135531782870804) (.empty))))) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 114264752267572) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 41041748254740) (.empty))))) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 46924060881684) (.empty)))) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 595753951440902) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 431155780727811) (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.leaf 131081931675792) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.node (.leaf 43014639005284) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 733848930145824) (.empty))))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 86336450934141) (.empty)))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  86278296421023) (.empty)))) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  26196651339849) (.empty)))) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 317621826947160)
  (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  155678528585688) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  2410569198745320) (.empty))))) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 318554079929680) (.empty))))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 160534442104074) (.empty))))) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  54587736855224) (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 73707968180346) (.empty)))) (.empty)) (.empty))) (.empty)))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 373522001972609)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.node (.leaf 33314266927024) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 178946077929468) (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.leaf 81588294213918) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  66511222011512) (.empty)))) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 287144231434716) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf 75850638290591) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 368090704674681) (.empty)))))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 2161344383797530) (.empty))))) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 64538266361642) (.empty))))
  (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 2893301315308087) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 63781059920718)
  (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 262032441041280) (.empty)))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 386560937465884)
  (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  152367704086420) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.node (.node (.leaf 497642604092197) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 498682737518609) (.empty))))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 433721755431216) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 55718208011067)
  (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 136755964612030) (.empty)))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 99740766564596)
  (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  216959217359660) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 78212300658797)
  (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 60173528455086) (.empty)))) (.empty)) (.empty))) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 1244919845070902) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.leaf
  63639698043610) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  166569769904507) (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.leaf 305712310543891) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 122833341287816) (.empty)))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.node (.leaf 104469260854752) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 1876804631570147) (.empty))))) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 128686392248905)
  (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 245073546037878) (.empty)))) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 648594119307017) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 42734017768120) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 686318828495888) (.empty)))) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  155465509837528) (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.leaf 326499902798009) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 3207861963457583) (.empty))))) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 177229812339411)
  (.empty)))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 122694896169836) (.empty))))) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 413320846768231) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 142739045257670) (.empty))))) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 107322113742121) (.empty)))) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 1623426736297254) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.node (.leaf 51477070478087) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 135903037368126) (.empty))))) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 191269853331129) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 74108430115356) (.empty)))) (.empty)) (.empty))) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 236004149466155) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node
  (.leaf 115027145785945) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 809051972968766) (.empty)))) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  1417914005314119) (.empty))))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 615459768910443) (.empty))))) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  127262703517102) (.empty)))) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1518641556996812) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 70441558625422) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 130842512112460) (.empty)))) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  184470296734402) (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.leaf 224517044492202) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 1701757660587932) (.empty))))) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 30963729694020) (.empty))))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  877222955179572) (.empty)))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 96400867927710) (.empty))))) (.empty)))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 127082767014599) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 63295847347334) (.empty))))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 109833002775092)
  (.empty)))) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.leaf 321406321427923) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 1478494159499430) (.empty))))) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 189137388316695) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 244318391412170) (.empty)))) (.empty)) (.empty))) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1268451065652454)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.node (.leaf 70009660399490) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 360301577520469) (.empty)))) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 430438742244430) (.empty))))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 136570414595652) (.empty)))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  176860184721448) (.empty)))) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  63466599088393) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node
  (.leaf 206286275052072) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  570068079171198) (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.leaf 450920924714754) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 38139992640794) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 666634471048008) (.empty)))) (.empty))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 150146178558421) (.empty))))) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 94073837306014)
  (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 171531663830473) (.empty)))) (.empty)) (.empty))) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 243706908617195) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node
  (.leaf 92245601205939) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 247725236354614) (.empty)))) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  264152167283897) (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.leaf 103937892507427) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  13379988274190) (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 125504113926778) (.empty)))) (.empty)) (.empty))) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 484469824593462) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node
  (.leaf 103963987490433) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 1544798969645093) (.empty)))) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 305023307139504) (.empty))))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 535394163288529) (.empty)))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  85535398053285) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 309308043565453) (.empty)))) (.empty)) (.empty)) (.empty)))))))))

end Papers.arxiv_2110_07264

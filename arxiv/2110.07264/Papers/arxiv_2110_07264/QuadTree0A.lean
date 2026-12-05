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
# Precomputed 15-slice sum tree 0 (part A)
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `quadSub0_0`. -/
def quadSub0_0 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  44909849401461) (.empty)) (.node (.leaf 39766678500400) (.empty))) (.node (.empty) (.node (.leaf
  829268533473808) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  96435261315730) (.empty)))) (.node (.node (.empty) (.node (.leaf 17566201369187) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 8890294307287) (.empty)) (.node
  (.leaf 36408385373468) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 148239746882325)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 596054404487584) (.empty)))) (.empty))))
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 52980528672530) (.empty)) (.node
  (.leaf 9880451004339) (.empty))) (.node (.empty) (.node (.leaf 335331864836235) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 50918428421916) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 35218283525179) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.leaf 36546537661441) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 36529012459457)
  (.empty)) (.node (.leaf 103016190068072) (.empty))) (.empty))) (.node (.node (.node (.node
  (.leaf 19765788951684) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 81338894683867)
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 104353110147526) (.empty)))) (.node (.node (.node (.leaf 193102671114510) (.empty))
  (.node (.leaf 215480542066841) (.empty))) (.node (.empty) (.node (.leaf 33543163350904)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 93301269168061) (.empty))))
  (.node (.node (.empty) (.node (.leaf 56088948548633) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.leaf 22566733507596) (.empty)) (.node (.leaf 301290104558095)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 41903121974697) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 26204979251588) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 81940576485693) (.empty)) (.node (.leaf 8578063638768)
  (.empty))) (.node (.empty) (.node (.leaf 49009006497246) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 106043754248789) (.empty)))) (.node (.node (.empty) (.node (.leaf
  72546139452441) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 383016913335017) (.empty)))) (.node (.node (.empty) (.node (.leaf 35678649980330)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 18370895331317) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 26677074285267) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 22639658527238) (.empty)))) (.node
  (.node (.node (.leaf 166460091778500) (.empty)) (.node (.leaf 28186943004503) (.empty))) (.node
  (.empty) (.node (.leaf 50539581391424) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 49824419978411) (.empty)))) (.node (.node (.empty) (.node (.leaf 13243351052548)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 13250300689638)
  (.empty)) (.node (.leaf 37158263977891) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  54718573794854) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 28819708555081) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 49421896466462) (.empty))
  (.node (.leaf 6565927479780) (.empty))) (.node (.empty) (.node (.leaf 80578554681693)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 141298774125570) (.empty))))
  (.node (.node (.empty) (.node (.leaf 88251859329707) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.leaf 50803296617967) (.empty)) (.node (.leaf 29073268413266)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 26420661959386) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 47756127905513) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 425728125037850) (.empty)) (.node (.leaf
  17249136208332) (.empty))) (.node (.empty) (.node (.leaf 67412222382820) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 40637531827878) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 25966804684319) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  181862171183325) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 276794976222139)
  (.empty)) (.node (.leaf 127451962925262) (.empty))) (.empty))) (.node (.node (.node (.node
  (.leaf 88202263266864) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 31499509957092)
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  11750155280256) (.empty)) (.node (.leaf 58848803553688) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 118077842548077) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  68447601374834) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 131446193270635) (.empty)))) (.node (.node (.empty) (.node (.leaf 12574227831265)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 55195807945061) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 44045219697588) (.empty)))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 67681858767124) (.empty))))
  (.node (.node (.node (.leaf 36079495019657) (.empty)) (.node (.leaf 16674425544042) (.empty)))
  (.node (.empty) (.node (.leaf 25861649455338) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 153513433548840) (.empty)))) (.node (.node (.empty) (.node (.leaf
  9225202360371) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf
  164617994498556) (.empty)) (.node (.leaf 13119548618709) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 46475605564163) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  315873944216433) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 18326184490590) (.empty)) (.node (.leaf 121122601132524) (.empty))) (.node (.empty)
  (.node (.leaf 149292678259796) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  123356345416911) (.empty)))) (.node (.node (.empty) (.node (.leaf 29884764396090) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 106284590539209) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 21343082186921) (.empty)) (.node (.leaf 23813511170654)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 13663933712172) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 95055447357403) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 73507767938341) (.empty)))) (.node (.node
  (.node (.leaf 141451648721921) (.empty)) (.node (.leaf 12901398523010) (.empty))) (.node
  (.empty) (.node (.leaf 67071193124174) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 164326756011851) (.empty)))) (.node (.node (.empty) (.node (.leaf 40713046787941)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 128748230211873) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 16828920676999) (.empty)) (.node (.leaf
  97098801756554) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 66444808320258)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 131292825341137) (.empty)))) (.empty))))
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 26483451073035) (.empty)) (.node
  (.leaf 19253605284629) (.empty))) (.node (.empty) (.node (.leaf 69589092807492) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 43245351545178) (.empty)))) (.empty)))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 81497340826986) (.empty)))) (.node
  (.node (.empty) (.node (.leaf 142851061445850) (.empty))) (.empty))) (.node (.node (.node (.node
  (.leaf 234025650277486) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 32179402044761)
  (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 187385908243548) (.empty)))) (.node (.node (.node (.leaf 41880429531166) (.empty))
  (.node (.leaf 9136788901895) (.empty))) (.node (.empty) (.node (.leaf 37133779289906)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 82138853181723) (.empty))))
  (.node (.node (.empty) (.node (.leaf 18702908306636) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.leaf 19164706813825) (.empty)) (.node (.leaf 40935336044182)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 52818194981864) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 45599393763184) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 43815934756842) (.empty)) (.node (.leaf 17846898921958)
  (.empty))) (.node (.empty) (.node (.leaf 337785019697980) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 115198503043786) (.empty)))) (.node (.node (.empty) (.node (.leaf
  34084187747230) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 175994301310545) (.empty)))) (.node (.node (.node (.leaf 217176283608523) (.empty))
  (.node (.leaf 105495873740377) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  87840099371103) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 50043328797818) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 58964842797933)
  (.empty)) (.node (.leaf 14373307129946) (.empty))) (.node (.empty) (.node (.leaf
  163012911614184) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  52976965147694) (.empty)))) (.node (.node (.empty) (.node (.leaf 32460982757828) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 305525858668769) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 11966098672271) (.empty)) (.node (.leaf 27355901844508)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 28854218419053) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 47287453858582) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 24238064450224) (.empty)) (.node (.leaf 32148922426302)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 54422769883612) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 60754951085321) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 190441417965132) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 59500417832985) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  171943623464557) (.empty)) (.node (.leaf 173974331658021) (.empty))) (.node (.empty) (.node
  (.leaf 24344206866768) (.empty)))) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 34949950178461) (.empty)) (.node (.leaf
  30702979351602) (.empty))) (.node (.empty) (.node (.leaf 25969997511676) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 85741571965509) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 11833641965630) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.leaf 16222985929834) (.empty)) (.node (.leaf 25798241759911) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 30380196524109) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  145768902720652) (.empty)))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 64968259604132) (.empty)))) (.node (.node (.node (.leaf 118961401442715) (.empty))
  (.node (.leaf 22851739197438) (.empty))) (.node (.empty) (.node (.leaf 144322232708618)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 41804079659290) (.empty))))
  (.node (.node (.empty) (.node (.leaf 29086533232062) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 73122812172706) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  50442746354329) (.empty)) (.node (.leaf 39757415313812) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 68245620434536) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  169597897440000) (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 26252860705954) (.empty)))) (.node (.node (.node (.leaf 500327095295818)
  (.empty)) (.node (.leaf 29938071348462) (.empty))) (.node (.empty) (.node (.leaf 52396195448434)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 52148749935907) (.empty))))
  (.node (.node (.empty) (.node (.leaf 17054514554098) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 196076117896357) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  19368527847444) (.empty)) (.node (.leaf 23907626408268) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 83073288809777) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  59619561604416) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 49593686205639) (.empty)) (.node (.leaf 16944700864264) (.empty))) (.node (.empty) (.node
  (.leaf 131244388501975) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  49366987430801) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 366662814805499) (.empty)))) (.node (.node (.empty) (.node (.leaf 70672769557683)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 54454357180747) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 16672848499078) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 72059113608923) (.empty)))) (.node
  (.node (.node (.leaf 69806171219648) (.empty)) (.node (.leaf 14759375353270) (.empty))) (.node
  (.empty) (.node (.leaf 333109041296794) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 182596856550277) (.empty)))) (.node (.node (.empty) (.node (.leaf 30194066659970)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 17413331693562)
  (.empty)) (.node (.leaf 17556631489839) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  66399699849791) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 310264807211738) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 46701424807244) (.empty))
  (.node (.leaf 9942374077868) (.empty))) (.node (.empty) (.node (.leaf 39927230366742)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 71442966706608) (.empty))))
  (.node (.node (.empty) (.node (.leaf 86829676510150) (.empty))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 416310370541585) (.empty)))) (.node (.node (.node (.leaf
  119498218428116) (.empty)) (.node (.leaf 62727648276270) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 23772404242550) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  20744017330008) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 57209763839839) (.empty)) (.node (.leaf 598883986998910) (.empty))) (.node
  (.empty) (.node (.leaf 77343943568926) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 57162927058729) (.empty)))) (.node (.node (.empty) (.node (.leaf 29284856259936)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 429142311401338) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 20211411507611) (.empty)) (.node (.leaf
  473261515751740) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 40177839170846)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 43045797676710) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 30626939082321) (.empty)) (.node (.leaf
  56442815721948) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 56237675268320)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 151979807995888) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 151672403720260) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 13924616595188) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  101029004328077) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 17981789674298) (.empty))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 46239863194532) (.empty)))) (.node (.node (.node (.leaf 59583570015939) (.empty)) (.node
  (.leaf 39218415442264) (.empty))) (.node (.empty) (.node (.leaf 20529616388579) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 117652386888756) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 45502879776215) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.leaf 114907431751001) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  30677633330045) (.empty)) (.node (.leaf 84246740690072) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 45532931537760) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  102899854294753) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 35547368434879) (.empty)) (.node (.leaf 12011704858904) (.empty))) (.node (.empty) (.node
  (.leaf 137279709625672) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  299281664276079) (.empty)))) (.node (.node (.empty) (.node (.leaf 18856346541464) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 39632306774618) (.empty)) (.node
  (.leaf 23209476643394) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 17710503988672)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 51456282989477) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 111863938948146)
  (.empty)))) (.node (.node (.node (.leaf 34738446902495) (.empty)) (.node (.leaf 14702208384045)
  (.empty))) (.node (.empty) (.node (.leaf 29704679823683) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 35589035881222) (.empty)))) (.node (.node (.empty) (.node (.leaf
  49828992053853) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 43783065163089)
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 39108592375803) (.empty)) (.node
  (.leaf 342709569083512) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 27199546920126)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 17342980535391) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 23227061469564) (.empty)) (.node (.leaf
  35785222878169) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  40786301418489) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 143774792706568) (.empty)))) (.node (.node (.empty) (.node (.leaf 37612321880230)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 115825035211321) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 247543360782523) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 247874585824726) (.empty)))) (.node
  (.node (.node (.leaf 754246770186182) (.empty)) (.node (.leaf 15332705371274) (.empty))) (.node
  (.empty) (.node (.leaf 20113959471736) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 54359271674438) (.empty)))) (.node (.node (.empty) (.node (.leaf 25834128023830)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 789381915091066)
  (.empty)) (.node (.leaf 40497013906011) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  48194651559982) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 67438987232963) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 77304565594425) (.empty))
  (.node (.leaf 22481211198918) (.empty))) (.node (.empty) (.node (.leaf 134071793632911)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 188738318799390) (.empty))))
  (.node (.node (.empty) (.node (.leaf 34215408556307) (.empty))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 174608503380312) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 61791377852631) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  20282882987186) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 40969240290395) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 25112668103220)
  (.empty)) (.node (.leaf 13061373074211) (.empty))) (.node (.empty) (.node (.leaf
  312886252522248) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  188324542727720) (.empty)))) (.node (.node (.empty) (.node (.leaf 43383174868435) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 115743921763436) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 19280000268939) (.empty)) (.node (.leaf 44085849043388)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 46386577142933) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 41483533965056) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 13509861100843) (.empty)) (.node (.leaf 33790057784992)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 146204923010826) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 37395551949748) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 113993279131894) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 15981705702170) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  98347840446105) (.empty)) (.node (.leaf 95177409478484) (.empty))) (.node (.empty) (.node (.leaf
  23786138595100) (.empty)))) (.empty))))))))

/-- Certificate definition `quadSub0_1`. -/
def quadSub0_1 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  43850676351694) (.empty)) (.node (.leaf 20125038261667) (.empty))) (.node (.empty) (.node (.leaf
  110449236593780) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  119001313595244) (.empty)))) (.node (.node (.empty) (.node (.leaf 8981926131784) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 9694987040812) (.empty)) (.node
  (.leaf 15982926325336) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 61361658532374)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 400269601158694) (.empty)))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 67333177611079) (.empty))))
  (.node (.node (.node (.leaf 33357963795318) (.empty)) (.node (.leaf 18389074557223) (.empty)))
  (.node (.empty) (.node (.leaf 219052886218158) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 36358748081438) (.empty)))) (.node (.node (.empty) (.node (.leaf
  73710254521902) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 37999147296789)
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 29060089315199) (.empty)) (.node
  (.leaf 194718285315414) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 36582375489014)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 135192780605268) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 30809932440873)
  (.empty)))) (.node (.node (.node (.leaf 1152698545244541) (.empty)) (.node (.leaf
  47388433818249) (.empty))) (.node (.empty) (.node (.leaf 106147139093716) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 137766788773258) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 30259807245697) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.leaf 793932745749239) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  46798134240692) (.empty)) (.node (.leaf 62613877082000) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 96786835034541) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  26312011233418) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 26462326797504) (.empty)) (.node (.leaf 12122296133402) (.empty))) (.node (.empty) (.node
  (.leaf 93007560166719) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  30284214900165) (.empty)))) (.node (.node (.empty) (.node (.leaf 175803618262824) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 174841882621809)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 29572899359984) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 31277064297316) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  25607239711793) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 27544991186676) (.empty)))) (.node (.node (.node (.leaf
  66293975782673) (.empty)) (.node (.leaf 53617402784496) (.empty))) (.node (.empty) (.node (.leaf
  71014584972416) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  85186756902974) (.empty)))) (.node (.node (.empty) (.node (.leaf 34330942699599) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 14340981300577) (.empty)) (.node
  (.leaf 17969960930087) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 28570598143680)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 72241812790007) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 132843195793040) (.empty)) (.node (.leaf
  9347865493391) (.empty))) (.node (.empty) (.node (.leaf 68446508851703) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 57667356064472) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 39496822252898) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 1030636886820127) (.empty)))) (.node (.node (.node (.leaf
  181508148289360) (.empty)) (.node (.leaf 17564193637820) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 45084104853761) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  29405266493042) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 162256288533010) (.empty)) (.node (.leaf 77465744574707) (.empty))) (.node
  (.empty) (.node (.leaf 42400992738830) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 30538735119835) (.empty)))) (.node (.node (.empty) (.node (.leaf 34815439416334)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 85322376100353) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 28049577568566) (.empty)) (.node (.leaf
  344761817766308) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 31102236262033)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 20166957859717) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 23988466541858) (.empty)) (.node (.leaf
  95791051986253) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 73484376828842)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 338194922524536) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 313465269915612) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 10751758525983) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  61933587361684) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 34180106309213) (.empty))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 48532029289504) (.empty)))) (.node (.node (.node (.leaf 67563491290428) (.empty)) (.node
  (.leaf 37032537202195) (.empty))) (.node (.empty) (.node (.leaf 21878929802118) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 61599369689388) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 17052341553128) (.empty))) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.leaf 38630743648765) (.empty)) (.node (.leaf 21269910976032) (.empty)))
  (.empty))) (.node (.node (.node (.node (.leaf 23885143785899) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 78571490975145) (.empty)))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 32245212918122) (.empty)) (.node (.leaf 17514344880148) (.empty)))
  (.node (.empty) (.node (.leaf 418590465454053) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 2222028974057933) (.empty)))) (.node (.node (.empty) (.node (.leaf
  23338328462865) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  411367006689833) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 31722034638424)
  (.empty)) (.node (.leaf 15369634799684) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  24737294099979) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 148288732921716) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  62771098367302) (.empty)))) (.node (.node (.node (.leaf 57157300065017) (.empty)) (.node (.leaf
  12553821219878) (.empty))) (.node (.empty) (.node (.leaf 58906655121040) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 63554597970069) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 20371906934914) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  52685357117860) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 37460681068882)
  (.empty)) (.node (.leaf 72330775189668) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  59262040616875) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 28627995745354) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 14097377554561) (.empty))
  (.node (.leaf 58781586398638) (.empty))) (.node (.empty) (.node (.leaf 196854025814790)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 27174293599101) (.empty))))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 99929752414686)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 959526763456916) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 149133450613996) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  44434753690636) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 2449447734590335) (.empty)))) (.node (.node (.node (.leaf
  50833302463398) (.empty)) (.node (.leaf 9671384238090) (.empty))) (.node (.empty) (.node (.leaf
  21356824790851) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  54499836362601) (.empty)))) (.node (.node (.empty) (.node (.leaf 18346948396125) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 80228493722900) (.empty)) (.node
  (.leaf 109483562333355) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 63852115712858)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 118949687942867) (.empty)))) (.empty))))
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 57117001673305) (.empty)) (.node
  (.leaf 12970469309472) (.empty))) (.node (.empty) (.node (.leaf 79896621811252) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 47106501720705) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 36676854877376) (.empty))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 197227715482694) (.empty)))) (.node (.node (.empty) (.node (.leaf
  25994330451352) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 20086171341195)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 31082777349662) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 40012314725033) (.empty))
  (.node (.leaf 25487246550698) (.empty))) (.node (.empty) (.node (.leaf 90461484747347)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 83645970836777) (.empty))))
  (.node (.node (.empty) (.node (.leaf 54086473842861) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 66989701649895) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  17147384721206) (.empty)) (.node (.leaf 36139647668499) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 30953422094320) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  85562283519537) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 49215128156532) (.empty)) (.node (.leaf 57660054884162) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 349276794616726) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  48971021999135) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 192676968153016) (.empty)))) (.node (.node (.empty) (.node (.leaf 26835173040237)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 832766880831858) (.empty)) (.node
  (.leaf 47371848782758) (.empty))) (.node (.empty) (.node (.leaf 43978409209036) (.empty))))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 264117775783967) (.empty)))) (.node (.node (.node (.leaf 23403018901055) (.empty))
  (.node (.leaf 24877955624851) (.empty))) (.node (.empty) (.node (.leaf 52073299913270)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 202359306903443) (.empty))))
  (.node (.node (.empty) (.node (.leaf 16765289805744) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.leaf 23584698396846) (.empty)) (.node (.leaf 23239682038076)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 37424987437037) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 736647376899442) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 29967308572048) (.empty)) (.node (.leaf 28516955861974)
  (.empty))) (.node (.empty) (.node (.leaf 295410351697703) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 76109839284538) (.empty)))) (.node (.node (.empty) (.node (.leaf
  15383336719512) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 77535847889845)
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 47072427681792) (.empty)) (.node
  (.leaf 45200859963917) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 25373845366764)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 54055828740293) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 30897631241592)
  (.empty)))) (.node (.node (.node (.leaf 106649039085993) (.empty)) (.node (.leaf 29027763432655)
  (.empty))) (.node (.empty) (.node (.leaf 41968617238097) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 92130835405135) (.empty)))) (.node (.node (.empty) (.node (.leaf
  36737417405945) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  106086877257442) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 16504162439974)
  (.empty)) (.node (.leaf 38946767447358) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  33177600503937) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 35417367880480) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 81167247072639) (.empty))
  (.node (.leaf 10257556184280) (.empty))) (.node (.empty) (.node (.leaf 219095965887034)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 54483605283940) (.empty))))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 153386790049671)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 95151333376387) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 1564734820872596) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  18026880801982) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 41010347092132) (.empty)))) (.node (.node (.node (.leaf
  56588858743062) (.empty)) (.node (.leaf 13075217420510) (.empty))) (.node (.empty) (.node (.leaf
  49610357825752) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  61649170905457) (.empty)))) (.node (.node (.empty) (.node (.leaf 20067509500332) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 34223779780864) (.empty)) (.node
  (.leaf 27868448827212) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 88674303054618)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 122269733881216) (.empty)))) (.empty))))
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 79875555742905) (.empty)) (.node
  (.leaf 36313908459418) (.empty))) (.node (.empty) (.node (.leaf 58361685563950) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 79604471421954) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 207690385307517) (.empty))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 231092392650831) (.empty)))) (.node (.node (.node (.leaf
  59814109638462) (.empty)) (.node (.leaf 515681848050914) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 39857097583993) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  39756532173552) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 152304716430106) (.empty)) (.node (.leaf 60075124695215) (.empty))) (.node
  (.empty) (.node (.leaf 241303156845415) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 92867863331536) (.empty)))) (.node (.node (.empty) (.node (.leaf 38149286352396)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 4151569007123925) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 12686398391318) (.empty)) (.node (.leaf
  33390219895700) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 28580384390043)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 144649765779351) (.empty)))) (.empty))))
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 17693523211060) (.empty)) (.node
  (.leaf 42456112416307) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 58474066486786)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 60445520415373) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 82935187654329) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 13722278642504) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  41877535252294) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 20200699444318) (.empty))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 23669094974769) (.empty)))) (.node (.node (.node (.leaf 286612344900600) (.empty)) (.node
  (.leaf 22539155312151) (.empty))) (.node (.empty) (.node (.leaf 42854573668044) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 104440223349252) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 24394640067516) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.leaf 116236989467914) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  24841595735769) (.empty)) (.node (.leaf 23551155805130) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 115931671407862) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  48320664747073) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 22018304033028) (.empty)) (.node (.leaf 7170132275631) (.empty))) (.node (.empty) (.node
  (.leaf 54861250487630) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  196596946217394) (.empty)))) (.node (.node (.empty) (.node (.leaf 37611770067263) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 25836550392017) (.empty)) (.node
  (.leaf 29032947811209) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 13416592006355)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 28763660634448) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 454253730677070)
  (.empty)))) (.node (.node (.node (.leaf 90490544706970) (.empty)) (.node (.leaf 36070516289098)
  (.empty))) (.node (.empty) (.node (.leaf 43297555521642) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 64552097457400) (.empty)))) (.node (.node (.empty) (.node (.leaf
  60993294792189) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 51155694827760)
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 61012384687543) (.empty)) (.node
  (.leaf 735533298772226) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 47619408044874)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 29116283267105) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 16635469554716) (.empty)) (.node (.leaf
  19101213111156) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 297351210854181)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 82370275226063) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 72140731751694) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 21596272731739) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  47174158560952) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 55054879595803) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  49921216596245) (.empty)))) (.node (.node (.node (.leaf 548132560273303) (.empty)) (.node (.leaf
  21246761441087) (.empty))) (.node (.empty) (.node (.leaf 31166752207248) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 62647181390133) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 19864741608306) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.leaf 100985992116101) (.empty)) (.node (.leaf 115868530960279) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 55950656899180) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  45591901250913) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 130276970552536) (.empty)) (.node (.leaf 17490543134333) (.empty))) (.node (.empty)
  (.node (.leaf 54007587671944) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  856198496056144) (.empty)))) (.node (.node (.empty) (.node (.leaf 44244500566540) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 971935738823238)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 40189966391925) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 15732178590934) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  85703033510424) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 25526400799200) (.empty)) (.node (.leaf 10737477098006) (.empty))) (.node (.empty)
  (.node (.leaf 621514655418904) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  49559961734683) (.empty)))) (.node (.node (.empty) (.node (.leaf 18548418609371) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 44627404039492) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 69832645536200) (.empty)) (.node (.leaf 42345813934283)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 51392116298380) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 52243393976761) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 12679510186242) (.empty)) (.node (.leaf 94803577230662)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 64514150283563) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 44263440989613) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 129231223837473) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 30134951512458) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  27434574733339) (.empty)) (.node (.leaf 143831796162184) (.empty))) (.node (.empty) (.node
  (.leaf 97638025520872) (.empty)))) (.empty))))))))

/-- Certificate definition `quadSub0_2`. -/
def quadSub0_2 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  145868638237488) (.empty)) (.node (.leaf 24512401589113) (.empty))) (.node (.empty) (.node
  (.leaf 41340308438480) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  64034306572374) (.empty)))) (.node (.node (.empty) (.node (.leaf 15308272377983) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 50708771107196) (.empty)) (.node
  (.leaf 19480052944464) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 101005000946106)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 131482876161938) (.empty)))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 40559305788716) (.empty))))
  (.node (.node (.node (.leaf 29737261558402) (.empty)) (.node (.leaf 13983150136621) (.empty)))
  (.node (.empty) (.node (.leaf 416333520598760) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 74725968692489) (.empty)))) (.node (.node (.empty) (.node (.leaf
  13307283615275) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 66759844779846)
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 16263793847424) (.empty)) (.node
  (.leaf 143826507723741) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 21394603562013)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 124311308538668) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 92083543625520)
  (.empty)))) (.node (.node (.node (.leaf 629821970482028) (.empty)) (.node (.leaf 35247104430476)
  (.empty))) (.node (.empty) (.node (.leaf 49948832848838) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 448911668962747) (.empty)))) (.node (.node (.empty) (.node (.leaf
  33820363493953) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf
  40929336356116) (.empty)) (.node (.leaf 30854724202666) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 33318531415337) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  31598443339012) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 48545121414450) (.empty)) (.node (.leaf 23264009168513) (.empty))) (.node (.empty) (.node
  (.leaf 143810305281173) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  28080795320573) (.empty)))) (.node (.node (.empty) (.node (.leaf 77984274781300) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 118291679311482)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 71104079211364) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 57264987283008) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  21044178322268) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 33881030526015) (.empty)))) (.node (.node (.node (.leaf
  78670890189032) (.empty)) (.node (.leaf 15784456792455) (.empty))) (.node (.empty) (.node (.leaf
  35992153648715) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  56827134358667) (.empty)))) (.node (.node (.empty) (.node (.leaf 21419255875558) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 26248217479640) (.empty)) (.node
  (.leaf 13527582578240) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 31293615136626)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 30255666390998) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 59707095444330) (.empty)) (.node (.leaf
  14346328454813) (.empty))) (.node (.empty) (.node (.leaf 1047223253420425) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 84451159976579) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 62149544030112) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 1898551462458316) (.empty)))) (.node (.node (.node (.leaf 27089528048696)
  (.empty)) (.node (.leaf 25187891197718) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  40638500297129) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 127724702134525) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 51508119381349)
  (.empty)) (.node (.leaf 13784382110988) (.empty))) (.node (.empty) (.node (.leaf 48352155418526)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 72457858328524) (.empty))))
  (.node (.node (.empty) (.node (.leaf 18008797439764) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 162924990499937) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  43725021297597) (.empty)) (.node (.leaf 77784349797036) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 27410544606267) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  89178775032766) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 18693534139747) (.empty)) (.node (.leaf 656647784903905) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 279535327338954) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  77372885996850) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 56313509889111) (.empty)))) (.node (.node (.empty) (.node (.leaf 65889560159023)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 66684131527140) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 27649418351404) (.empty)))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 33187840432435) (.empty))))
  (.node (.node (.node (.leaf 29222552680570) (.empty)) (.node (.leaf 25353577694647) (.empty)))
  (.node (.empty) (.node (.leaf 29662019579188) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 78929467789185) (.empty)))) (.node (.node (.empty) (.node (.leaf
  10995696274629) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  151095961645087) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 32177154566317)
  (.empty)) (.node (.leaf 14448041232084) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  32028819006579) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 136862927142003) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 71759548996597) (.empty))
  (.node (.leaf 28053559344648) (.empty))) (.node (.empty) (.node (.leaf 157401574399931)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 208225080785843) (.empty))))
  (.node (.node (.empty) (.node (.leaf 77476338826160) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 80358073318149) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  65210600554194) (.empty)) (.node (.leaf 20376966919741) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 17242565471432) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  30248094772274) (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 58828962762365) (.empty)))) (.node (.node (.node (.leaf 546549122202991)
  (.empty)) (.node (.leaf 23980172399682) (.empty))) (.node (.empty) (.node (.leaf 83906540648624)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 29479882533932) (.empty))))
  (.node (.node (.empty) (.node (.leaf 121026061487902) (.empty))) (.empty)))) (.node (.node
  (.node (.node (.node (.leaf 80691074622122) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.leaf 24844403789255) (.empty)) (.node (.leaf 286151418486873) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 1478812614379463) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  33789891903102) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 17182037734908) (.empty)) (.node (.leaf 9624055611424) (.empty))) (.node (.empty) (.node
  (.leaf 59638136569024) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  75394391103465) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 173878528251093) (.empty)))) (.node (.node (.empty) (.node (.leaf 127533187642374)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 114940742205364) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 28529569841200) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 80048281822068) (.empty)))) (.node
  (.node (.node (.leaf 40250384577804) (.empty)) (.node (.leaf 52321193605397) (.empty))) (.node
  (.empty) (.node (.leaf 57169844215713) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 39294509178945) (.empty)))) (.node (.node (.empty) (.node (.leaf 23509633060578)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 16283500527168)
  (.empty)) (.node (.leaf 189140574891091) (.empty))) (.empty))) (.node (.node (.node (.node
  (.leaf 71811114445900) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 84469885302422)
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  66644044315367) (.empty)) (.node (.leaf 7564106158310) (.empty))) (.node (.empty) (.node (.leaf
  99143013880760) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  94189315719728) (.empty)))) (.node (.node (.empty) (.node (.leaf 30361789909977) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 314461368181896)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 20819253209952) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 28003373981336) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  32766907526726) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 52944255937328) (.empty)) (.node (.leaf 22655281127702) (.empty))) (.node (.empty)
  (.node (.leaf 93499661220770) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  32682550156346) (.empty)))) (.node (.node (.empty) (.node (.leaf 76669985640441) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 56159974091878) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 27164745459623) (.empty)) (.node (.leaf 70594508840795)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 45916897349121) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 44146512469945) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 13458568657895) (.empty)) (.node (.leaf 22497628633142)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 71264292831766) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 504265073314832) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 1301414250191212) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 13972348039170) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  54368535537600) (.empty)) (.node (.leaf 99855147636891) (.empty))) (.node (.empty) (.node (.leaf
  75453782463136) (.empty)))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 61343802123360) (.empty)) (.node (.leaf 122198987895498)
  (.empty))) (.node (.empty) (.node (.leaf 45276306212211) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 70264211119081) (.empty)))) (.node (.node (.empty) (.node (.leaf
  43981603219650) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf
  14797545884272) (.empty)) (.node (.leaf 382692516346938) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 67754423957359) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  423647387888854) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 34977252650876) (.empty)) (.node (.leaf 15635159917654) (.empty))) (.node (.empty) (.node
  (.leaf 100053807359728) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  127088974343390) (.empty)))) (.node (.node (.empty) (.node (.leaf 17755815792415) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 57470017740230) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 67317271733286) (.empty)) (.node (.leaf 29822459194616)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 11736232462825) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 97528263605358) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 50230891853054) (.empty)))) (.node (.node
  (.node (.leaf 184224643614919) (.empty)) (.node (.leaf 23656815441660) (.empty))) (.node
  (.empty) (.node (.leaf 23842152009827) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 57621924952386) (.empty)))) (.node (.node (.empty) (.node (.leaf 82429566890953)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 76682451865533) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 23331537002913) (.empty)) (.node (.leaf
  31086544741683) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 42785820295447)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 33376966363199) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 15660438554660) (.empty)) (.node (.leaf
  12149901073306) (.empty))) (.node (.empty) (.node (.leaf 554507480963657) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 182122196986016) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 249222015004474) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 60917643587615) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  90524946620596) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 90346974710426) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  65546433406091) (.empty)))) (.node (.node (.node (.leaf 608285399623663) (.empty)) (.node (.leaf
  11191866068106) (.empty))) (.node (.empty) (.node (.leaf 79484167754309) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 56470613203313) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 35823533785241) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.leaf 54741267783517) (.empty)) (.node (.leaf 41745179817808) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 584255921238942) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  39884450691593) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 40855187857336) (.empty)) (.node (.leaf 14390168450419) (.empty))) (.node (.empty) (.node
  (.leaf 42199476464474) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  82743740851885) (.empty)))) (.node (.node (.empty) (.node (.leaf 40227751692210) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 888319659074245)
  (.empty)))) (.node (.node (.node (.leaf 58163066010585) (.empty)) (.node (.leaf 29514647071980)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 14787495795144) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 32913865874506) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 109499743147867) (.empty)) (.node (.leaf
  25711378128676) (.empty))) (.node (.empty) (.node (.leaf 40068529751735) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 86446738333959) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 46668215886033) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  145951595464986) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 33948886607657)
  (.empty)) (.node (.leaf 41156406990164) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  20363663926387) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 52341009649464) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 19836701839789) (.empty))
  (.node (.leaf 75092763550392) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  101132484536220) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 71303954444200) (.empty))))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 93422121797011)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 11493201016369) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 83441542418495) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  37235314908592) (.empty)))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 34256193667301) (.empty)))) (.node (.node (.node (.leaf
  64243178970909) (.empty)) (.node (.leaf 24464789638336) (.empty))) (.node (.empty) (.node (.leaf
  29692012900523) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  2374311354542144) (.empty)))) (.node (.node (.empty) (.node (.leaf 8650976636859) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 167502828113813) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 19898153246212) (.empty)) (.node (.leaf 25900266642505)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 19770569659778) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 386104056502717) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 103769741315786) (.empty)) (.node (.leaf 20007309713912)
  (.empty))) (.node (.empty) (.node (.leaf 68132382520275) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 153484760069205) (.empty)))) (.node (.node (.empty) (.node (.leaf
  34290997440730) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf
  29405366736699) (.empty)) (.node (.leaf 26813976970337) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 32407483432915) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  35936231386006) (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 73818533171025) (.empty)))) (.node (.node (.node (.leaf 36060448826946)
  (.empty)) (.node (.leaf 43560968933398) (.empty))) (.node (.empty) (.node (.leaf 82876192749060)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 44374703810175) (.empty))))
  (.node (.node (.empty) (.node (.leaf 57118861080545) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 67865184498629) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  28138563770934) (.empty)) (.node (.leaf 653238033285666) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 31418974391486) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  66228472941236) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 72142715413575) (.empty)) (.node (.leaf 19798712822008) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 518560376278175) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  33157446851362) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 96872405681116) (.empty)))) (.node (.node (.empty) (.node (.leaf 20809700383166)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 69546601440194) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 47151009370605) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 38728685635650) (.empty)))) (.node
  (.node (.node (.leaf 170009455448221) (.empty)) (.node (.leaf 13874995562732) (.empty))) (.node
  (.empty) (.node (.leaf 45494834353121) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 93310690441687) (.empty)))) (.node (.node (.empty) (.node (.leaf 14275135270388)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 36204681490064)
  (.empty)) (.node (.leaf 35772947419554) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  31776482806991) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 56875154045437) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 132988887043057) (.empty))
  (.node (.leaf 25639216636739) (.empty))) (.node (.empty) (.node (.leaf 42139573116441)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 59271933157735) (.empty))))
  (.node (.node (.empty) (.node (.leaf 246171551521571) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 232183290649244) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 111856268648376) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  31789101519387) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 23561130618156) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 30594184551516)
  (.empty)) (.node (.leaf 14857457376073) (.empty))) (.node (.empty) (.node (.leaf
  5711099165099782) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  70661209346389) (.empty)))) (.node (.node (.empty) (.node (.leaf 28243093367213) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 142271224169514) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 28144441708779) (.empty)) (.node (.leaf 149695805668733)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 226230615696186) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 60615683404900) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 10627428541987) (.empty)) (.node (.leaf 33512798761790)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 43379943397645) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 35475600931116) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 153785736501140) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 20420204457659) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  25185834880582) (.empty)) (.node (.leaf 26794172219100) (.empty))) (.node (.empty) (.node (.leaf
  20151694392563) (.empty)))) (.empty))))))))

/-- Certificate definition `quadSub0_3`. -/
def quadSub0_3 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  40782978535288) (.empty)) (.node (.leaf 22849154125068) (.empty))) (.node (.empty) (.node (.leaf
  21342508504011) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  61089856167239) (.empty)))) (.node (.node (.empty) (.node (.leaf 21562140762702) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 26997350301350) (.empty)) (.node
  (.leaf 76132712816244) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 55539591970064)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 91289842926373) (.empty)))) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 94911883499367) (.empty)))) (.node
  (.node (.node (.leaf 36740689310025) (.empty)) (.node (.leaf 14714274342035) (.empty))) (.node
  (.empty) (.node (.leaf 244141785744110) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 210622267943746) (.empty)))) (.node (.node (.empty) (.node (.leaf 12661726105328)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 54795404392327) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 31558452635344) (.empty)) (.node (.leaf
  43273044559627) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 12934380249693)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 869819324771913) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 40396362815567)
  (.empty)))) (.node (.node (.node (.leaf 965646338783962) (.empty)) (.node (.leaf 21604150013736)
  (.empty))) (.node (.empty) (.node (.leaf 30386414146839) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 84105613143245) (.empty)))) (.node (.node (.empty) (.node (.leaf
  19777924920877) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  126624472012630) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 57584368104724)
  (.empty)) (.node (.leaf 24846540169920) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  95221621525178) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 19950290564073) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 27383390936336) (.empty))
  (.node (.leaf 52370644097746) (.empty))) (.node (.empty) (.node (.leaf 104146129315922)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 42687200366066) (.empty))))
  (.node (.node (.empty) (.node (.leaf 307237532784568) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 263301359499054) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 43234647476634) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  30182264592214) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 36831554762592) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  87251387963294) (.empty)))) (.node (.node (.node (.leaf 241183988077851) (.empty)) (.node (.leaf
  21544352271506) (.empty))) (.node (.empty) (.node (.leaf 57539563632023) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 95703278195605) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 148803465202224) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.node (.leaf 19851017164942) (.empty)) (.node (.leaf 21429885023914) (.empty))) (.empty)))
  (.node (.node (.node (.node (.leaf 43456534224060) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 34725974398710) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 46737398043056) (.empty)) (.node (.leaf 7831705205691) (.empty))) (.node (.empty)
  (.node (.leaf 141037806677089) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  143926108532676) (.empty)))) (.node (.node (.empty) (.node (.leaf 26395131995180) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 443441720211334)
  (.empty)))) (.node (.node (.node (.leaf 33906325318093) (.empty)) (.node (.leaf 16085072793200)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 30473908001579) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 54458786513053) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 50959698280020) (.empty)) (.node (.leaf
  27512207906900) (.empty))) (.node (.empty) (.node (.leaf 53214577310214) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 51504034523208) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 19439094007687) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  65486334262010) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 18284999980827)
  (.empty)) (.node (.leaf 109300968854950) (.empty))) (.empty))) (.node (.node (.node (.node
  (.leaf 22273437432514) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 23973120193503)
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  35117149696679) (.empty)) (.node (.leaf 99066153291700) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 414107817261496) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  215658551889461) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 58393952508174) (.empty)))) (.node (.node (.empty) (.node (.leaf 21686793606399)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 171457386971378) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 25452901023292) (.empty)))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 36431432788873) (.empty))))
  (.node (.node (.node (.leaf 44435232516421) (.empty)) (.node (.leaf 52865386680208) (.empty)))
  (.node (.empty) (.node (.leaf 41265789956028) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 358330131426152) (.empty)))) (.node (.node (.empty) (.node (.leaf
  7866872193235) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf
  21042342764138) (.empty)) (.node (.leaf 24779046517858) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 27441019736367) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  275357067623379) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 526559212412593) (.empty)) (.node (.leaf 10966006290951) (.empty))) (.node (.empty)
  (.node (.leaf 171491391493576) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  274663680447341) (.empty)))) (.node (.node (.empty) (.node (.leaf 42056610769984) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 154622993091810) (.empty)) (.node
  (.leaf 40850338295880) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 66027013074688)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 25724580192404) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 45098739901034)
  (.empty)))) (.node (.node (.node (.leaf 45438910683078) (.empty)) (.node (.leaf 17785779603327)
  (.empty))) (.node (.empty) (.node (.leaf 45995464867353) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 43250067241672) (.empty)))) (.node (.node (.empty) (.node (.leaf
  26050515903520) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 84142405809336)
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 30496764601565) (.empty)) (.node
  (.leaf 123522242759692) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  131060978381031) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 19107318468984) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 16670994342851) (.empty))
  (.node (.leaf 11334905397802) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 35641058432468) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 326253719110584) (.empty)))) (.node (.node (.empty) (.node (.leaf
  62775927470295) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 99945874977687)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 72314501345770) (.empty)))) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 86296919413006)
  (.empty)))) (.node (.node (.node (.leaf 62290770394083) (.empty)) (.node (.leaf 25823121764777)
  (.empty))) (.node (.empty) (.node (.leaf 108709393364588) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 68148422561720) (.empty)))) (.node (.node (.empty) (.node (.leaf
  13047855517825) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf
  34051062486534) (.empty)) (.node (.leaf 78615910373193) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 78031424515451) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  316076304408139) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 103330101792968) (.empty)) (.node (.leaf 14578670615354) (.empty))) (.node (.empty)
  (.node (.leaf 77900543219415) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  37561496319098) (.empty)))) (.node (.node (.empty) (.node (.leaf 62167852011438) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 159265146655812)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 51021595865269) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 16784827665095) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  18075941783682) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 59745207581276) (.empty)) (.node (.leaf 41193684272529) (.empty))) (.node (.empty)
  (.node (.leaf 175538395499118) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  45309727977814) (.empty)))) (.node (.node (.empty) (.node (.leaf 350543829183931) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 105590944058004) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 14651733745776) (.empty)) (.node (.leaf 380075132581634)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 54994910528451) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 29791234360858) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 19567671349157) (.empty)) (.node (.leaf 29390896818128)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 66642057541012) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 93750641304922) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 267008598704219) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 9959638141818) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  46852632081469) (.empty)) (.node (.leaf 45783793619549) (.empty))) (.node (.empty) (.node (.leaf
  38571382814583) (.empty)))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 50858648738457) (.empty)))) (.node (.node (.node
  (.leaf 31028610316111) (.empty)) (.node (.leaf 51416147805085) (.empty))) (.node (.empty) (.node
  (.leaf 77650527664629) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  178106053739252) (.empty)))) (.node (.node (.empty) (.node (.leaf 11654311567034) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 37742930458182) (.empty)) (.node
  (.leaf 51276133027815) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 123147690052981)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 588902493292380) (.empty)))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 85370920210804) (.empty))))
  (.node (.node (.node (.leaf 20234021855922) (.empty)) (.node (.leaf 23838216059491) (.empty)))
  (.node (.empty) (.node (.leaf 143718929007225) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 70919341317817) (.empty)))) (.node (.node (.empty) (.node (.leaf
  20542777170888) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 52753345514490)
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 32559040193996) (.empty)) (.node
  (.leaf 19345904197880) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 16259376871268)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 57647009890851) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 46952644613236)
  (.empty)))) (.node (.node (.node (.leaf 411870310081948) (.empty)) (.node (.leaf 19102449090001)
  (.empty))) (.node (.empty) (.node (.leaf 43118177552895) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 32537649262818) (.empty)))) (.node (.node (.empty) (.node (.leaf
  902143216204180) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  103181259989380) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 31451303821235)
  (.empty)) (.node (.leaf 383598264832228) (.empty))) (.empty))) (.node (.node (.node (.node
  (.leaf 200937839719950) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 41035395681034)
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  13270175589837) (.empty)) (.node (.leaf 12497249080402) (.empty))) (.node (.empty) (.node (.leaf
  150099896991842) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  48599980402411) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 149612326775804) (.empty)))) (.node (.node (.empty) (.node (.leaf 72905108733734)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 203045339852250) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 49520684665613) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 34159799557508) (.empty)))) (.node
  (.node (.node (.leaf 109220387011231) (.empty)) (.node (.leaf 20786350481286) (.empty))) (.node
  (.empty) (.node (.leaf 32683968522046) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 45750522325571) (.empty)))) (.node (.node (.empty) (.node (.leaf 29657551489390)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 30390469631173)
  (.empty)) (.node (.leaf 36847228745334) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  128207655691161) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 41678805731101) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 30803928426919) (.empty))
  (.node (.leaf 9898266924668) (.empty))) (.node (.empty) (.node (.leaf 68257950266533)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 217239607318605) (.empty))))
  (.node (.node (.empty) (.node (.leaf 44965836986228) (.empty))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 1211442119243803) (.empty)))) (.node (.node (.node (.leaf
  124839052612506) (.empty)) (.node (.leaf 33890656823135) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 20707796063292) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  57474691863566) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 274580779588526) (.empty)) (.node (.leaf 12249682639960) (.empty))) (.node
  (.empty) (.node (.leaf 48728723369453) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 63060472208841) (.empty)))) (.node (.node (.empty) (.node (.leaf 44355062511462)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 133247256701197) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 68440388708657) (.empty)) (.node (.leaf
  26278144048784) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 36352596822609)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 50718899785072) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 10301391404348) (.empty)) (.node (.leaf
  49460985621404) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 48645966438523)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 211870866663137) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 122969985382095) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 19149516721002) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  33248901932702) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 27095514782923) (.empty))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 41534021653504) (.empty)))) (.node (.node (.node (.leaf 232212760545096) (.empty)) (.node
  (.leaf 12579133560884) (.empty))) (.node (.empty) (.node (.leaf 34997097075400) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 229331079654139) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 14385675100254) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.leaf 69496039069762) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 18787780742888)
  (.empty)) (.node (.leaf 20912406561392) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  20731828475045) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 37812186175992) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 26695281199364) (.empty))
  (.node (.leaf 37483928259915) (.empty))) (.node (.empty) (.node (.leaf 260140710333734)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 123385239852015) (.empty))))
  (.node (.node (.empty) (.node (.leaf 61441860954940) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.leaf 31495265729615) (.empty)) (.node (.leaf 96145722381666)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 22828154309118) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 33654231299669) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 44170721841002) (.empty)) (.node (.leaf
  31523842390214) (.empty))) (.node (.empty) (.node (.leaf 201634902120606) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 153915391264615) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 20882856962364) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.leaf 151804700909086) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  45718736430328) (.empty)) (.node (.leaf 398587459370112) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 53074920341531) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  438313258553379) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 31972206042886) (.empty)) (.node (.leaf 34915611196100) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 128898312170883) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  53930730124887) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 84318690932827) (.empty)))) (.node (.node (.empty) (.node (.leaf 39282105648911)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 110471882137335) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 30518181602829) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 93508204720439) (.empty)))) (.node
  (.node (.node (.leaf 119316468673048) (.empty)) (.node (.leaf 33052070165572) (.empty))) (.node
  (.empty) (.node (.leaf 25890429799046) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 105332206047663) (.empty)))) (.node (.node (.empty) (.node (.leaf 17518093576644)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 18105490394298)
  (.empty)) (.node (.leaf 36281992552717) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  28835450865408) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 67624194695648) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 876218409413513) (.empty))
  (.node (.leaf 13671901021335) (.empty))) (.node (.empty) (.node (.leaf 59814965119420)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 50846845484417) (.empty))))
  (.node (.node (.empty) (.node (.leaf 165509838263268) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 182626065383443) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 42498776912293) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  96741703988246) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 39458999964447) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 19196026914483)
  (.empty)) (.node (.leaf 19611665126282) (.empty))) (.node (.empty) (.node (.leaf
  579754397438756) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  41362355046020) (.empty)))) (.node (.node (.empty) (.node (.leaf 20388785419990) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 54756025709247) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 20459918324301) (.empty)) (.node (.leaf 49647849631661)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 32096416623938) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 109446956293697) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 19459049004670) (.empty)) (.node (.leaf 44017859929821)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 104603083231948) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 54560144156668) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 156322073240672) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 27020376752816) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  39042731958848) (.empty)) (.node (.leaf 21310654409601) (.empty))) (.node (.empty) (.node (.leaf
  40013952763415) (.empty)))) (.empty))))))))

end Papers.arxiv_2110_07264

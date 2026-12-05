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

public import Papers.arxiv_2110_07264.QuadTree2A

/-!
# Precomputed 15-slice sum tree 2 (part B)
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `quadSub2_4`. -/
def quadSub2_4 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  28856962910575) (.empty))) (.node (.node (.leaf 19835412923692) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 49482076479023)) (.node (.leaf 36124395716315)
  (.empty))) (.node (.node (.leaf 124376283967745) (.empty)) (.empty))) (.node (.node (.node
  (.leaf 58212551011197) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.leaf 24412624664547)) (.empty)) (.node (.node (.leaf 205018966357414) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 57778853841927)) (.node (.leaf
  28603261764382) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 11192542263852)) (.empty)) (.node (.node (.leaf 236978804536436) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 341308347500893)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 20021527025184) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 106892032236183)) (.node (.leaf 59784823579953)
  (.empty))) (.node (.node (.leaf 185952072161531) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 24784704664131) (.empty))) (.empty)) (.node (.node (.node (.leaf
  25646857674561) (.empty)) (.empty)) (.node (.node (.leaf 368232786024089) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 93257383911196))
  (.empty)) (.node (.node (.leaf 40383627820809) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 144264705163344)) (.node (.leaf 16369413231144) (.empty))) (.node
  (.node (.leaf 18952274229335) (.empty)) (.empty))) (.node (.node (.node (.leaf 22101267142190)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  144971079769418)) (.node (.leaf 42596342626227) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 10039444857533) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.leaf 35417987933409) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 102826301596646)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 96805531489356)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 30208027730960)) (.node (.leaf 37518950361361) (.empty))) (.node (.node
  (.leaf 111897447086066) (.empty)) (.empty))) (.node (.node (.node (.leaf 30850369332864)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 24131531416809)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 36554571331544) (.empty)) (.empty)) (.node
  (.node (.leaf 41450674322780) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 44608792601966)) (.node (.leaf 210531463725561) (.empty)))
  (.node (.node (.leaf 22834682845430) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 183422709836748)) (.node (.leaf 22652275258812) (.empty))) (.node (.node (.leaf
  51830228937068) (.empty)) (.empty))) (.node (.node (.node (.leaf 26564155716404) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 25377227950750)) (.node
  (.leaf 62959907265458) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 493664093524605)) (.node (.leaf 19289297018832) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 46460011589033)) (.node (.leaf
  62096209606634) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  517067054276007)) (.empty)) (.empty)) (.node (.node (.node (.leaf 58876794949906) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 19485723808305)) (.node
  (.leaf 18914529570518) (.empty))) (.node (.node (.leaf 60562275091199) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 29798925868566) (.empty))) (.empty))
  (.node (.node (.node (.leaf 63573285444123) (.empty)) (.empty)) (.node (.node (.leaf
  60346458170932) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 115435915401682)) (.empty)) (.node (.node (.leaf 73350655187065) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 351044869352590)) (.empty))
  (.node (.node (.leaf 21784890108405) (.empty)) (.empty))) (.node (.node (.node (.leaf
  58284290348158) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 256369502302671)) (.node (.leaf 31723842284097) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 9909236519755) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 63298732596380) (.empty)) (.empty)) (.node (.node (.leaf 38716932560849) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 48668617263750))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 47342923808064))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  104445058146625)) (.node (.leaf 34896285078323) (.empty))) (.node (.node (.leaf 87948389463511)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 16845721028780) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.leaf 143602534221102) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 28353862987751) (.empty)) (.empty)) (.node (.node (.leaf 13265758468703) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  20887574737074)) (.node (.leaf 54948861128585) (.empty))) (.node (.node (.leaf 649300277277424)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 484906196600582))
  (.node (.leaf 53345006294544) (.empty))) (.node (.node (.leaf 61602005494166) (.empty))
  (.empty))) (.node (.node (.node (.leaf 18012571785484) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 93247893085150)) (.empty)) (.node (.node (.leaf
  204687720847030) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  270342494197323)) (.node (.leaf 15799593766283) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 15422036645647)) (.node (.leaf 41903248684582)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 78081471696826))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 23561174645118) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 21521913974161)) (.node (.leaf
  27689196632597) (.empty))) (.node (.node (.leaf 39221125804206) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.leaf 21122804302357) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 47499347128407) (.empty)) (.empty)) (.node (.node (.leaf 33380923831314) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 21304841198626))
  (.empty)) (.node (.node (.leaf 38653029740601) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 289684546589998)) (.node (.leaf 25413058082650) (.empty))) (.node
  (.node (.leaf 69106641384213) (.empty)) (.empty))) (.node (.node (.node (.leaf 27440090894913)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  71497924100540)) (.node (.leaf 26923101057640) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 25694431278615) (.empty))) (.empty)) (.node (.node (.node (.leaf
  11449755017048) (.empty)) (.empty)) (.node (.node (.leaf 18649968080184) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 45232941530392)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 92782318095636)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 105009081549672)) (.node (.leaf
  29073311313964) (.empty))) (.node (.node (.leaf 130475900703068) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 58162722010806) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 25047878078646) (.empty))) (.empty)) (.node (.node (.node (.leaf
  21994980712421) (.empty)) (.empty)) (.node (.node (.leaf 572597319953368) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  50310530809407)) (.empty)) (.node (.node (.leaf 47129295263972) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 382538642861623)) (.empty)) (.node (.node (.leaf
  29315450506523) (.empty)) (.empty))) (.node (.node (.node (.leaf 11422734675955) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 46043395327102)) (.node
  (.leaf 240159979568970) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 267737539286811)) (.node (.leaf 45209916452166) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.leaf 110290623537300) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 101338011147113)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.empty) (.leaf 139436603376597)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.leaf 156038862628384)) (.node (.leaf 20575556164275) (.empty))) (.node
  (.node (.leaf 36548671591821) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.node (.leaf 19722827263608) (.empty))) (.empty)) (.node (.node (.node (.leaf 36904650191306)
  (.empty)) (.empty)) (.node (.node (.leaf 71062149902491) (.empty)) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 31545327220525)) (.empty)) (.node (.node
  (.leaf 87025109310355) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 60191413597589)) (.empty)) (.empty)) (.node (.node (.node (.leaf 14681553152273)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  62482125892991)) (.node (.leaf 30691460530571) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 43939960607738) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.leaf 10884492159341) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 34796524993403)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 63994482568208)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 79369896331883)) (.node (.leaf 22488616799215) (.empty))) (.node (.node
  (.leaf 74435755008374) (.empty)) (.empty))) (.node (.node (.node (.leaf 33457112409418)
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.leaf 34203683895299)
  (.empty)) (.empty)) (.node (.node (.leaf 52426063055397) (.empty)) (.empty)))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 38477575121091))
  (.node (.leaf 37465665555844) (.empty))) (.node (.node (.leaf 18182554931737) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 41829496992947)) (.node (.leaf
  531008066273800) (.empty))) (.node (.node (.leaf 59911718868577) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 22615505626016) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 18553040867311)) (.empty)) (.node (.node (.leaf 79318906042792) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 48265360713993)) (.node (.leaf
  74318089316387) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 63544610449580)) (.empty)) (.node (.node (.leaf 515113736564079) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 205994557486074)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 75174473571740) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 527245312077738)) (.node (.leaf 15965812879804)
  (.empty))) (.node (.node (.leaf 53465923578060) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 11003538690056) (.empty))) (.empty)) (.node (.node (.node (.leaf
  24038130039740) (.empty)) (.empty)) (.node (.node (.leaf 66252692614444) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 66163396409278))
  (.empty)) (.node (.node (.leaf 21909832497512) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 188776671948413)) (.node (.leaf 7792867741795) (.empty))) (.node
  (.node (.leaf 81575741550544) (.empty)) (.empty))) (.node (.node (.node (.leaf 15509268088644)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  27671959435205)) (.node (.leaf 30536693246781) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 25490178776116) (.empty))) (.empty)) (.node (.node (.node (.leaf
  28760135364331) (.empty)) (.empty)) (.node (.node (.leaf 26669539768652) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 104243713722703)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 147510592521604)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 47285915070082)) (.node (.leaf
  26829023738044) (.empty))) (.node (.node (.leaf 24652447306614) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 37908188111569) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 32535270636312) (.empty))) (.empty)) (.node (.node (.node (.leaf
  31299995001555) (.empty)) (.empty)) (.node (.node (.leaf 81600553809240) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  28700599422120)) (.empty)) (.node (.node (.leaf 18655428913193) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 760783333764380)) (.empty)) (.node (.node (.leaf
  41565865470969) (.empty)) (.empty))) (.node (.node (.node (.leaf 23405502007453) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 25378310546154)) (.node
  (.leaf 67199429653199) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 235553368292724)) (.node (.leaf 16019407493418) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 49492207766035)) (.node (.leaf
  268298821916346) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  340369900868800)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 89351060731696)) (.node (.leaf 16829274446412) (.empty))) (.node (.node (.leaf
  67239169529752) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  12726463090320) (.empty))) (.empty)) (.node (.node (.node (.leaf 37302206360139) (.empty))
  (.empty)) (.node (.node (.leaf 3989805931738192) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 27340309537495)) (.empty)) (.node (.node (.leaf
  35450444651130) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  81220699937655)) (.empty)) (.node (.node (.leaf 38986650947474) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 14279930889450) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 15528445704338)) (.node (.leaf 50590722675901) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 20004017607981) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.leaf 15441008771100) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 41334557656954)) (.empty)) (.node (.node (.leaf
  366422520204372) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  186067806904360)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 48921902488145)) (.node (.leaf 32688840654488) (.empty))) (.node (.node (.leaf
  160514121043450) (.empty)) (.empty))) (.node (.node (.node (.leaf 38408675492014) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 58931408174012) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 176661383975570) (.empty)) (.empty)) (.node (.node (.leaf
  19415960695478) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 36305671294062)) (.node (.leaf 138262249913632) (.empty))) (.node
  (.node (.leaf 22243863540972) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 352418246723843)) (.node (.leaf 14541463530894) (.empty))) (.node (.node (.leaf
  57112957206670) (.empty)) (.empty))) (.node (.node (.node (.leaf 18024888780105) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 82369583432472)) (.node
  (.leaf 260481066875396) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 86070914242158)) (.node (.leaf 14809043860310) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 62616741316989)) (.node (.leaf
  99602516097568) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  247640624160069)) (.empty)) (.empty)) (.node (.node (.node (.leaf 18436137635968) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 16080532210674)) (.node
  (.leaf 24852236727289) (.empty))) (.node (.node (.leaf 307514787925734) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 35684493438986) (.empty))) (.empty))
  (.node (.node (.node (.leaf 112131220719993) (.empty)) (.empty)) (.node (.node (.leaf
  37110745138481) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 18884109036838)) (.empty)) (.node (.node (.leaf 56430077909795) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 157983379228269)) (.node (.leaf
  108181787183749) (.empty))) (.node (.node (.leaf 24152081375943) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 19590569750520) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 17352737325992)) (.node (.leaf 104975919686525) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 15797353142271) (.empty))) (.empty))
  (.node (.node (.node (.leaf 27098216324691) (.empty)) (.empty)) (.node (.node (.leaf
  55177814519632) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 51500825175692)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 37101928781488)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.leaf 123218512272229)) (.node (.leaf 12087220900327) (.empty))) (.node (.node (.leaf
  110171961872652) (.empty)) (.empty))) (.node (.node (.node (.leaf 57175210794899) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 27351611239565) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 13847182882279) (.empty)) (.empty)) (.node (.node (.leaf
  19889124241693) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 39641671432036)) (.empty)) (.node (.node (.leaf 350621564210299)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 1181156027917811))
  (.empty)) (.node (.node (.leaf 26508656703512) (.empty)) (.empty))) (.node (.node (.node (.leaf
  45445352514282) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 985339656491452)) (.node (.leaf 49373729530398) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 413962681102562)) (.node (.leaf 14895657462809) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.leaf 74618282318791) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 41650577989487)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 60384882599738)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 35533392950029)) (.node (.leaf
  58377540729490) (.empty))) (.node (.node (.leaf 19221157917019) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 77092861300032) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 60574755257217) (.empty))) (.empty)) (.node (.node (.node (.leaf
  14926796994213) (.empty)) (.empty)) (.node (.node (.leaf 40625268262766) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 18573508923517))
  (.empty)) (.node (.node (.leaf 101441619303074) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 126715839248448)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  19677030209165) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 22193009828222)) (.node (.leaf 33602318198382) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 51249165956270) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 25073784481759) (.empty)) (.empty)) (.node (.node (.leaf 17310106975504) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 26395821932915))
  (.empty)) (.node (.node (.leaf 82405706033964) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 83852444052068)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.empty) (.leaf 45562999359675)) (.node (.leaf 15963570600087) (.empty)))
  (.node (.node (.leaf 158165764899861) (.empty)) (.empty))) (.node (.node (.node (.leaf
  40963944432648) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.leaf
  13719442856075) (.empty)) (.empty)) (.node (.node (.leaf 81395975180169) (.empty))
  (.empty))))))))))

/-- Certificate definition `quadSub2_5`. -/
def quadSub2_5 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  43334018762632) (.empty))) (.node (.node (.leaf 32169436772701) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 57067510337392)) (.node (.leaf 56419567400144)
  (.empty))) (.node (.node (.leaf 151489648006440) (.empty)) (.empty))) (.node (.node (.node
  (.leaf 36412382032662) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.leaf 23362836057438)) (.empty)) (.node (.node (.leaf 244255762030578) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 80866313574804)) (.node (.leaf
  48188692131969) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 22251453032143)) (.empty)) (.node (.node (.leaf 134478753215062) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 194206690405714)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 31740679165827) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 70088564500238)) (.node (.leaf 36305902736509)
  (.empty))) (.node (.node (.leaf 73705906522467) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 12963113653669) (.empty))) (.empty)) (.node (.node (.node (.leaf
  46585211768001) (.empty)) (.empty)) (.node (.node (.leaf 96648133772377) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  924714842971470)) (.empty)) (.node (.node (.leaf 22883814886969) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 211674656259756)) (.node (.leaf 13100247951820)
  (.empty))) (.node (.node (.leaf 41884049461523) (.empty)) (.empty))) (.node (.node (.node (.leaf
  14496742823475) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 47614485968587)) (.node (.leaf 24406072360945) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 18863657694032) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 16890008714373) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 45004767856653)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 124490411604861)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 19503457537520)) (.node (.leaf 65407784700422) (.empty))) (.node (.node
  (.leaf 50933858617799) (.empty)) (.empty))) (.node (.node (.node (.leaf 42975297253113)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 36705212312131)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 23214721037615) (.empty)) (.empty)) (.node
  (.node (.leaf 98060517853983) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 13439532305968)) (.empty)) (.node (.node (.leaf
  19583124603994) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  408693394608839)) (.node (.leaf 26490192358667) (.empty))) (.node (.node (.leaf 20588162286589)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 12371834861865) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 25407680190625)) (.node (.leaf
  50289879843276) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  279363700484674)) (.node (.leaf 24795127348243) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 42510587495614)) (.node (.leaf 153915577834372)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 3717962033030230))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  142530427038367)) (.node (.leaf 26156321716915) (.empty))) (.node (.node (.leaf 162209208780824)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 23124369497872)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 100747727897873) (.empty)) (.empty)) (.node
  (.node (.leaf 283591740617502) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 54204777767556)) (.empty)) (.node (.node (.leaf 69616035940284)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 94278374987182))
  (.empty)) (.node (.node (.leaf 26384673508228) (.empty)) (.empty))) (.node (.node (.node (.leaf
  24331171111969) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 49990263164557)) (.node (.leaf 74809955529571) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 11974485615445) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 71569048335060) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 78520859777461)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 49865257375185)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 44334070205628)) (.node (.leaf 21157336646051) (.empty))) (.node (.node
  (.leaf 72440309491448) (.empty)) (.empty))) (.node (.node (.node (.leaf 21392417393524)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 100798412041136)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 39230851447760) (.empty)) (.empty)) (.node
  (.node (.leaf 16453544042276) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 11393907942665)) (.node (.leaf 234711503151514)
  (.empty))) (.node (.node (.leaf 95687811042227) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 147961317446222)) (.node (.leaf 32648302364205) (.empty))) (.node
  (.node (.leaf 65230317707582) (.empty)) (.empty))) (.node (.node (.node (.leaf 25569139209843)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  37241343986516)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  161060859344123)) (.node (.leaf 26748158005486) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 38443948975323)) (.node (.leaf 32494773513306)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 90221289090241))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 15875197120342) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 18073219812749)) (.node (.leaf
  13915222426698) (.empty))) (.node (.node (.leaf 39273923463118) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.leaf 25634789348059) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 82395752915441) (.empty)) (.empty)) (.node (.node (.leaf 30595171974897) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 17471926598087))
  (.empty)) (.node (.node (.leaf 113606484434030) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 280720989999806)) (.node (.leaf 20556244167520) (.empty))) (.node
  (.node (.leaf 145272120373832) (.empty)) (.empty))) (.node (.node (.node (.leaf 50327198781831)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  36075284641679)) (.node (.leaf 46231265847594) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 21403169664710) (.empty))) (.empty)) (.node (.node (.node (.leaf
  12006768557391) (.empty)) (.empty)) (.node (.node (.leaf 45486954338237) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 55571467487529)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 62354750663386)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 39606470218444)) (.node (.leaf
  16006307353159) (.empty))) (.node (.node (.leaf 79397668736328) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 32749250857400) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 43692951894227) (.empty))) (.empty)) (.node (.node (.node (.leaf
  21817096277403) (.empty)) (.empty)) (.node (.node (.leaf 30250028530182) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  22387341977284)) (.empty)) (.node (.node (.leaf 70830759992184) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 809928473965511)) (.empty)) (.node (.node (.leaf
  14653209063798) (.empty)) (.empty))) (.node (.node (.node (.leaf 21328242275821) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 108298041999713))
  (.node (.leaf 93333388200424) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 159339717031260)) (.node (.leaf 15129951291380) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.leaf 34378458675807) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 83509688658251)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 74292029238108)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 121861897016951)) (.node (.leaf 31092838351836)
  (.empty))) (.node (.node (.leaf 35930771355442) (.empty)) (.empty))) (.node (.node (.node (.leaf
  141605052475598) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf
  20905933301534) (.empty))) (.empty)) (.node (.node (.node (.leaf 20797566844528) (.empty))
  (.empty)) (.node (.node (.leaf 145890752861414) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 14431315457909)) (.empty)) (.node (.node (.leaf
  56369631718820) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  92283368266364)) (.empty)) (.empty)) (.node (.node (.node (.leaf 11189097554299) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 51541196017594)) (.node
  (.leaf 24466917220546) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.leaf 364411375323640) (.empty))) (.empty)) (.node (.node (.node (.leaf 10817120707229)
  (.empty)) (.empty)) (.node (.node (.leaf 11907371253920) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 74508088359602)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 112210523619114)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.leaf 388238137951662)) (.node (.leaf
  23936997443570) (.empty))) (.node (.node (.leaf 172150962013984) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 76888849428213) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.leaf 24586134386674) (.empty)) (.empty)) (.node (.node (.leaf 38773770041243)
  (.empty)) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 47109452511048)) (.node (.leaf 24968298652805) (.empty))) (.node (.node
  (.leaf 72694568263152) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 97675954252992)) (.node (.leaf 69694041252956) (.empty))) (.node (.node (.leaf
  71733378650866) (.empty)) (.empty))) (.node (.node (.node (.leaf 21540906077010) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 41327203828492))
  (.empty)) (.node (.node (.leaf 132296982889311) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 90378500013017)) (.node (.leaf 27254566192073) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 30928638061247))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 84654361332497))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 21818916653651) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 39258628995538)) (.node (.leaf
  29887183664188) (.empty))) (.node (.node (.leaf 41507328295226) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.leaf 10090945546873) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 32861563632494) (.empty)) (.empty)) (.node (.node (.leaf 66925319646233) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 31753237813739))
  (.empty)) (.node (.node (.leaf 35537139163435) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 123068962030934)) (.node (.leaf 11798569334288) (.empty))) (.node
  (.node (.leaf 35405520478874) (.empty)) (.empty))) (.node (.node (.node (.leaf 17892683412605)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  61582192744677)) (.node (.leaf 53732978412206) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 117571988994381) (.empty))) (.empty)) (.node (.node (.node (.leaf
  19848488396284) (.empty)) (.empty)) (.node (.node (.leaf 26920328347114) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 104778759394766)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 613329069681139)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 220235687789229)) (.node (.leaf
  15694819196227) (.empty))) (.node (.node (.leaf 58716773044507) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 145569478285998) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 17158159162897) (.empty))) (.empty)) (.node (.node (.node (.leaf
  67861514808471) (.empty)) (.empty)) (.node (.node (.leaf 145834396320599) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  57709413507868)) (.empty)) (.node (.node (.leaf 41342992081127) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 1542929467633287)) (.empty)) (.node (.node (.leaf
  85085188848747) (.empty)) (.empty))) (.node (.node (.node (.leaf 22391269630752) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 32056114149655)) (.node
  (.leaf 58046740527388) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 164223198505450)) (.node (.leaf 21004086092357) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 40643955100790)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 82296579430676)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 52297138473260)) (.node (.leaf
  17398270075574) (.empty))) (.node (.node (.leaf 29319343584357) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.leaf 12062357013515) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 21526509282409) (.empty)) (.empty)) (.node (.node (.leaf 360201072130170)
  (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  62887945903815)) (.empty)) (.node (.node (.leaf 52823172135381) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 57477565841004)) (.empty)) (.node (.node (.leaf
  79838667213582) (.empty)) (.empty))) (.node (.node (.node (.leaf 26801902757470) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 29113332140472)) (.node
  (.leaf 30785082494248) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.leaf 10907941723113) (.empty))) (.empty)) (.node (.empty) (.node (.node (.leaf 13608574843287)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  17135464949090)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  90488483635968)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 152025510432518)) (.node (.leaf 76326000126793) (.empty))) (.node (.node (.leaf
  184919792337465) (.empty)) (.empty))) (.node (.node (.node (.leaf 19589932361417) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 207895042823368) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 39374920247893) (.empty)) (.empty)) (.node (.node (.leaf
  91786024901997) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 190336616428516)) (.node (.leaf 58824432483784) (.empty))) (.node
  (.node (.leaf 47222942825095) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 124674616409481)) (.node (.leaf 20126795042026) (.empty))) (.node (.node (.leaf
  87388415063728) (.empty)) (.empty))) (.node (.node (.node (.leaf 47306008369180) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 178162213444691))
  (.node (.leaf 129801078878884) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 257412578583348)) (.node (.leaf 10527123883148) (.empty))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 40386974615518)) (.node (.leaf
  226236845935955) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  111505197241050)) (.empty)) (.empty)) (.node (.node (.node (.leaf 36762244653104) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 16143016247915)) (.node
  (.leaf 55790885830746) (.empty))) (.node (.node (.leaf 143173940684500) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 172729940297041) (.empty))) (.empty))
  (.node (.node (.node (.leaf 37409354433264) (.empty)) (.empty)) (.node (.node (.leaf
  106949957815946) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 19114127594846)) (.empty)) (.node (.node (.leaf 47856688550808) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 191140487812179)) (.empty))
  (.node (.node (.leaf 23636549179953) (.empty)) (.empty))) (.node (.node (.node (.leaf
  32953475105764) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 57518394472171)) (.node (.leaf 54385518262803) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 8493602180136) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 16574609489084) (.empty)) (.empty)) (.node (.node (.leaf 27103813824094) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 62382988265121))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 33685795711218))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  146170909169104)) (.node (.leaf 21410454437268) (.empty))) (.node (.node (.leaf 87007196179488)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 29345316905962) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.leaf 48050165788065) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 15120980417859) (.empty)) (.empty)) (.node (.node (.leaf 14244554093877) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  122650036864839)) (.empty)) (.node (.node (.leaf 51513410819411) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 295771764397501)) (.empty)) (.node (.node (.leaf
  24532950298450) (.empty)) (.empty))) (.node (.node (.node (.leaf 15855294654410) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 108366868852868))
  (.node (.leaf 89119227993131) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.leaf 9276125572548) (.empty))) (.empty)) (.node (.empty) (.node (.node (.leaf
  130802325121785) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 98041739772922)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 54423480248823)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.leaf 51311767091669)) (.node (.leaf 22274636274969) (.empty))) (.node (.node (.leaf
  39271461996348) (.empty)) (.empty))) (.node (.node (.node (.leaf 37592509437020) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 29327035392388) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 27407652142698) (.empty)) (.empty)) (.node (.node (.leaf
  34483141444594) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 20414705130101)) (.empty)) (.node (.node (.leaf 325169204723130) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 1577870405006875)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 33265900802295) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 33767963108885)) (.node (.leaf 23575777194426)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 12206543287296)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 73228491511267) (.empty)) (.empty)) (.node
  (.node (.leaf 27024871820270) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 13117830734238)) (.empty)) (.node (.node (.leaf 55967247767693) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 41329170819510)) (.node (.leaf
  88380373971198) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 31399078651812)) (.node (.leaf 18336205344709) (.empty))) (.node (.node (.leaf
  64747181466732) (.empty)) (.empty))) (.node (.node (.node (.leaf 24107171147136) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.leaf 16259574848674) (.empty))
  (.empty)) (.node (.node (.leaf 77443390486233) (.empty)) (.empty))))))))))

/-- Certificate definition `quadSub2_6`. -/
def quadSub2_6 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  100267618647132) (.empty))) (.node (.node (.leaf 62791503146666) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 670906197786058)) (.node (.leaf 32779085690156)
  (.empty))) (.node (.node (.leaf 135483117537542) (.empty)) (.empty))) (.node (.node (.node
  (.leaf 214419714850203) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.leaf 80012303625938)) (.empty)) (.node (.node (.leaf 327949827642604) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 244301467963637)) (.node (.leaf
  31376205744492) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 12811333780530)) (.empty)) (.node (.node (.leaf 137990263120399) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 142908947799540)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 12528835248556) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 73383427852416)) (.node (.leaf 42208785753858)
  (.empty))) (.node (.node (.leaf 82641000655336) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 38680932972130) (.empty))) (.empty)) (.node (.node (.node (.leaf
  23473767605131) (.empty)) (.empty)) (.node (.node (.leaf 70152949231932) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  149548526955169)) (.empty)) (.node (.node (.leaf 59888797580561) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 160961005955161)) (.node (.leaf 14086183118528)
  (.empty))) (.node (.node (.leaf 32963884299460) (.empty)) (.empty))) (.node (.node (.node (.leaf
  10330214027761) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 41921001724023)) (.node (.leaf 43781668772762) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 27591254741096) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 19698207147784) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 283676941330230)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 76979865270522)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 23855310045408)) (.node (.leaf 13454643946530) (.empty))) (.node (.node
  (.leaf 18711479439604) (.empty)) (.empty))) (.node (.node (.node (.leaf 59329434753369)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 23766287673551)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 24320827314778) (.empty)) (.empty)) (.node
  (.node (.leaf 63098560556632) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 11822486879651)) (.empty)) (.node (.node (.leaf
  26384962069469) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  499517171242821)) (.node (.leaf 62564624362495) (.empty))) (.node (.node (.leaf 33760692801461)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 15080404394726) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 21835209887132)) (.node (.leaf
  301966760752848) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  556615430365722)) (.node (.leaf 27823531854923) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 58916249424685)) (.node (.leaf 39513069636161)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 171713291421552))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 103364231423117) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 25781926689225)) (.node (.leaf
  14409051917572) (.empty))) (.node (.node (.leaf 110496178665944) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.leaf 19942022099884) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 20931703950860) (.empty)) (.empty)) (.node (.node (.leaf 49633281038723) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 25278714768295))
  (.empty)) (.node (.node (.leaf 97422363147840) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 137491281573643)) (.empty)) (.node (.node (.leaf 154775732283242)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 11051335012650) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 20899755217848)) (.node (.leaf
  46761014798855) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  13022756852377) (.empty))) (.empty)) (.node (.empty) (.node (.node (.leaf 20026144499517)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  117275458789202)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  39600170277781)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 162042855031426)) (.node (.leaf 23997416895172) (.empty))) (.node (.node (.leaf
  45897780949954) (.empty)) (.empty))) (.node (.node (.node (.leaf 36074230736733) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 30247850851390) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 24940944233160) (.empty)) (.empty)) (.node (.node (.leaf
  29703700064364) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 17144312557845)) (.node (.leaf 29752358711483) (.empty))) (.node
  (.node (.leaf 33720258043176) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 185406480271944)) (.node (.leaf 28493332494265) (.empty))) (.node (.node (.leaf
  83266668782395) (.empty)) (.empty))) (.node (.node (.node (.leaf 12455971682865) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 63395757713922))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 51912102238687))
  (.node (.leaf 18505716967326) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 25055429796851)) (.node (.leaf 96824263781229) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 112391720808059)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 32194217081092) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 53303363325236)) (.node (.leaf 63947312773899)
  (.empty))) (.node (.node (.leaf 34001053863202) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 17342300931613) (.empty))) (.empty)) (.node (.node (.node (.leaf
  80245735683915) (.empty)) (.empty)) (.node (.node (.leaf 56364778910290) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  124371385794430)) (.empty)) (.node (.node (.leaf 58533937119678) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 409117430997999)) (.node (.leaf 16793670498758)
  (.empty))) (.node (.node (.leaf 32294494378024) (.empty)) (.empty))) (.node (.node (.node (.leaf
  141542776010068) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 206172412763383)) (.node (.leaf 32548723269811) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 14776374086066) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 13933794674468) (.empty)) (.empty)) (.node (.node (.leaf 29260732156636) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 29289747641792))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 57314950228356))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  34980415045679)) (.node (.leaf 60077738317240) (.empty))) (.node (.node (.leaf 205953796293330)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 21241795916550) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.leaf 116840601609553) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 17633940739932) (.empty)) (.empty)) (.node (.node (.leaf 45515304231034) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  96675645317197)) (.empty)) (.node (.node (.leaf 34249918926536) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 353188912537470)) (.empty)) (.node (.node (.leaf
  16763406116505) (.empty)) (.empty))) (.node (.node (.node (.leaf 13344896543376) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 50195860439158)) (.node
  (.leaf 48636182594086) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 133824012142724)) (.node (.leaf 22647536095552) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.leaf 68288851295022) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 91745121182477)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.empty) (.leaf 239026947504472)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.leaf 195535546482569)) (.node (.leaf 34556775747063) (.empty))) (.node
  (.node (.leaf 122868406927278) (.empty)) (.empty))) (.node (.node (.node (.leaf 259592053461666)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 16149120008714)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 87222230989032) (.empty)) (.empty)) (.node
  (.node (.leaf 131911481749103) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 25244286002365)) (.empty)) (.node (.node (.leaf 62581234778830)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 158456607156414))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 25143594988321) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 43243325835224)) (.node (.leaf
  37165168809575) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  18219255274095) (.empty))) (.empty)) (.node (.empty) (.node (.node (.leaf 68710692050013)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  12707056330206)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  73229607848466)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 113469661126155)) (.node (.leaf 18975593906966) (.empty))) (.node (.node (.leaf
  501056712981632) (.empty)) (.empty))) (.node (.node (.node (.leaf 14668757634920) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.leaf 19821966489661) (.empty))
  (.empty)) (.node (.node (.leaf 21561109096913) (.empty)) (.empty)))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 31936710207536)) (.node (.leaf
  28959999113968) (.empty))) (.node (.node (.leaf 15749031483406) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 50311440635372)) (.node (.leaf 71313510519114)
  (.empty))) (.node (.node (.leaf 39142377051341) (.empty)) (.empty))) (.node (.node (.node (.leaf
  31550000520086) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 33200818922984)) (.empty)) (.node (.node (.leaf 44773097752391) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 58595890768249)) (.node (.leaf
  13451212105444) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 11068531089632)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 127889887563918)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  31499897941258) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 57162346260761)) (.node (.leaf 85147017020096) (.empty))) (.node (.node (.leaf
  335067327105081) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  20818346458888) (.empty))) (.empty)) (.node (.node (.node (.leaf 37689571444151) (.empty))
  (.empty)) (.node (.node (.leaf 52580498682276) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 33185620486438)) (.empty)) (.node (.node (.leaf
  50627592124944) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  408112035849766)) (.node (.leaf 10187312619333) (.empty))) (.node (.node (.leaf 54542646371578)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 25953068011494) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 116754786066049)) (.node (.leaf
  103266903232182) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  42217695158208) (.empty))) (.empty)) (.node (.node (.node (.leaf 24322209760152) (.empty))
  (.empty)) (.node (.node (.leaf 122213845603229) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 115564275974487)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 125756851163072)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 24637318712018)) (.node (.leaf 19445067729947)
  (.empty))) (.node (.node (.leaf 39204117776293) (.empty)) (.empty))) (.node (.node (.node (.leaf
  53440170555073) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf
  26506972991278) (.empty))) (.empty)) (.node (.node (.node (.leaf 18123751599384) (.empty))
  (.empty)) (.node (.node (.leaf 58283608721541) (.empty)) (.empty)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 162927725369640)) (.empty)) (.node (.node
  (.leaf 27312509442040) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 7240685450730876)) (.node (.leaf 9278093991657) (.empty))) (.node (.node (.leaf
  14757565868696) (.empty)) (.empty))) (.node (.node (.node (.leaf 449544774113355) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 194677556497593))
  (.node (.leaf 52419447607038) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 272164987734340)) (.node (.leaf 9376510083443) (.empty))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 26767312304098)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 71381301749542)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 29947735228425)) (.node (.leaf
  21585065476143) (.empty))) (.node (.node (.leaf 53046992937985) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.leaf 63032868964282) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 27124275892414) (.empty)) (.empty)) (.node (.node (.leaf 127476154924190)
  (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  42317845161509)) (.empty)) (.node (.node (.leaf 101473581599691) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 132623057815256)) (.empty)) (.node (.node (.leaf
  40557801043569) (.empty)) (.empty))) (.node (.node (.node (.leaf 17941352173048) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 23835681587563)) (.node
  (.leaf 63856167559404) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.leaf 17486655183119) (.empty))) (.empty)) (.node (.empty) (.node (.node (.leaf 11907212331804)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  27327595927931)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  49778477014176)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 39128886712949)) (.node (.leaf 18246020858411) (.empty))) (.node (.node (.leaf
  204585659725510) (.empty)) (.empty))) (.node (.node (.node (.leaf 25401379213184) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 113333203010708) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 35295116818656) (.empty)) (.empty)) (.node (.node (.leaf
  27245992198176) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 15542411057695)) (.node (.leaf 53207057198788) (.empty))) (.node
  (.node (.leaf 40652944588314) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 90133134410878)) (.node (.leaf 40005924915614) (.empty))) (.node (.node (.leaf
  119313677719084) (.empty)) (.empty))) (.node (.node (.node (.leaf 15884034548361) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 36350894625821)) (.node
  (.leaf 126445009367872) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 154157704221783)) (.node (.leaf 26643822440042) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 86111943079682)) (.node (.leaf
  174430847693307) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  215442896140164)) (.empty)) (.empty)) (.node (.node (.node (.leaf 56799848151534) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 34192536347592)) (.node
  (.leaf 28273036766084) (.empty))) (.node (.node (.leaf 60802497898168) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 29474695965734) (.empty))) (.empty))
  (.node (.node (.node (.leaf 64583791007871) (.empty)) (.empty)) (.node (.node (.leaf
  116944755079582) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 16146904924243)) (.empty)) (.node (.node (.leaf 26718309045496) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 86472949165190)) (.empty))
  (.node (.node (.leaf 20274372161664) (.empty)) (.empty))) (.node (.node (.node (.leaf
  22418484426866) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 15385192427052)) (.node (.leaf 20823475322676) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 11926558193103) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 15423665073488) (.empty)) (.empty)) (.node (.node (.leaf 34267781092491) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 78398737461866))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 193688574316922))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  605696137104664)) (.node (.leaf 20453829840087) (.empty))) (.node (.node (.leaf 138345841339476)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 45414406109289) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.leaf 35052110195439) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 73708744955752) (.empty)) (.empty)) (.node (.node (.leaf 38930832897661) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  35206469680763)) (.empty)) (.node (.node (.leaf 82391829960155) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 164172589062930)) (.empty)) (.node (.node (.leaf
  88261380969114) (.empty)) (.empty))) (.node (.node (.node (.leaf 14576811773509) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 169731652999524))
  (.node (.leaf 63809332536208) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 233333723148141)) (.node (.leaf 20450557099236) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.leaf 22270061244274) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 237546739725503)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 108894812482228)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 133767414651350)) (.node (.leaf 35063584604853)
  (.empty))) (.node (.node (.leaf 21542347629828) (.empty)) (.empty))) (.node (.node (.node (.leaf
  125832002982058) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf
  17416567335757) (.empty))) (.empty)) (.node (.node (.node (.leaf 24053889978262) (.empty))
  (.empty)) (.node (.node (.leaf 53976389333393) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 66121344907455)) (.empty)) (.node (.node (.leaf
  54029627698183) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  194294648179383)) (.empty)) (.empty)) (.node (.node (.node (.leaf 29708164077312) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 28281414749406)) (.node
  (.leaf 17510147524246) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.leaf 10036741368932) (.empty))) (.empty)) (.node (.node (.node (.leaf 30712262859053)
  (.empty)) (.empty)) (.node (.node (.leaf 16549248886246) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 14837914920245)) (.empty)) (.node (.node (.leaf
  224462941600896) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  66526464061772)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 32787250824521)) (.node (.leaf 88165360280869) (.empty))) (.node (.node (.leaf
  365794213667272) (.empty)) (.empty))) (.node (.node (.node (.leaf 27900753004332) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.leaf 29551624478372) (.empty))
  (.empty)) (.node (.node (.leaf 113961212653015) (.empty)) (.empty))))))))))

/-- Certificate definition `quadSub2_7`. -/
def quadSub2_7 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  215573234813214) (.empty))) (.node (.node (.leaf 28274562096470) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 178463413203532)) (.node (.leaf 97991109907636)
  (.empty))) (.node (.node (.leaf 47691819471272) (.empty)) (.empty))) (.node (.node (.node (.leaf
  44316567714704) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 44989161696005)) (.empty)) (.node (.node (.leaf 138066857480430) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 57723542694085)) (.node (.leaf
  15630133517063) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 10144785881696)) (.empty)) (.node (.node (.leaf 275797513015407) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 168930135327718)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 17610561034052) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 109518614869095)) (.node (.leaf 19800116361453)
  (.empty))) (.node (.node (.leaf 198192434224548) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 14656655912297) (.empty))) (.empty)) (.node (.node (.node (.leaf
  16885201721985) (.empty)) (.empty)) (.node (.node (.leaf 45500835135255) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  107342922203466)) (.empty)) (.node (.node (.leaf 115467246884293) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 986566756320394)) (.node (.leaf 22990776584417)
  (.empty))) (.node (.node (.leaf 67229706322302) (.empty)) (.empty))) (.node (.node (.node (.leaf
  19151426422746) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 36139511484286)) (.node (.leaf 51334523344024) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 16450305807735) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 128440921788384) (.empty)) (.empty)) (.node (.node (.leaf 20056520579674) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 57349175193639))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 83923070671583))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  21326026958363)) (.node (.leaf 12311384796004) (.empty))) (.node (.node (.leaf 25809639950109)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 33605079622055) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.leaf 45937825002834) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 13702487968937) (.empty)) (.empty)) (.node (.node (.leaf 77964259279524) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  22972346129120)) (.empty)) (.node (.node (.leaf 37532650907482) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 530389800924368)) (.node (.leaf 21616219240398)
  (.empty))) (.node (.node (.leaf 21491866104547) (.empty)) (.empty))) (.node (.node (.node (.leaf
  63476691276402) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 47282988921888)) (.node (.leaf 94118535399530) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 361789322630936)) (.node (.leaf 16426484287778) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 29043296968430))
  (.node (.leaf 57574380135574) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 153611387219040)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 38875423607755)) (.node (.leaf 12099346448510) (.empty))) (.node (.node
  (.leaf 112948861978215) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.leaf 33746223281548) (.empty))) (.empty)) (.node (.node (.node (.leaf 18193065034323)
  (.empty)) (.empty)) (.node (.node (.leaf 119481575776183) (.empty)) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 17468367491197)) (.empty)) (.node (.node
  (.leaf 53840512197741) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 70406742711882)) (.empty)) (.node (.node (.leaf 87711967319818) (.empty)) (.empty)))
  (.node (.node (.node (.leaf 17646009257366) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.leaf 14273723373872)) (.node (.leaf 317426032728631) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 37268170353858) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.leaf 21629199360000) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 465685739849051)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 71785608967700)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 53207526566096)) (.node (.leaf
  13112690005365) (.empty))) (.node (.node (.leaf 53782601381822) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 74155699891765) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 62384098649798) (.empty))) (.empty)) (.node (.node (.node (.leaf
  65178001948999) (.empty)) (.empty)) (.node (.node (.leaf 14620914075578) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  10577151663719)) (.node (.leaf 37926483417852) (.empty))) (.node (.node (.leaf 17959454077083)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 170503460859701))
  (.node (.leaf 20731718918995) (.empty))) (.node (.node (.leaf 83671488724169) (.empty))
  (.empty))) (.node (.node (.node (.leaf 13497640677505) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 24381390343452)) (.node (.leaf 489149180241205)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 89880416194362))
  (.node (.leaf 63310699860458) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 333404602639202)) (.node (.leaf 57123942455378) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 261710081318987)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 87959402887612) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 123896392056078)) (.node (.leaf 16033867257212)
  (.empty))) (.node (.node (.leaf 50480290822460) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 18346039094184) (.empty))) (.empty)) (.node (.node (.node (.leaf
  608077351926314) (.empty)) (.empty)) (.node (.node (.leaf 46802950126223) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 33725456928340))
  (.empty)) (.node (.node (.leaf 33482686751039) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 171472427926710)) (.node (.leaf 24301891047004) (.empty))) (.node
  (.node (.leaf 32196312215989) (.empty)) (.empty))) (.node (.node (.node (.leaf 30416538538384)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  29047943762884)) (.node (.leaf 19967651857769) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 12803679814556) (.empty))) (.empty)) (.node (.node (.node (.leaf
  9179658597033) (.empty)) (.empty)) (.node (.node (.leaf 67832551113192) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 34150006458391)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 104847243036866)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 82765442981612)) (.node (.leaf
  27620523042632) (.empty))) (.node (.node (.leaf 110370219052000) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 40522349984476) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 30891423735112) (.empty))) (.empty)) (.node (.node (.node (.leaf
  30209040491591) (.empty)) (.empty)) (.node (.node (.leaf 18968006805666) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  29369746507716)) (.empty)) (.node (.node (.leaf 56165688810389) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 213816811111209)) (.empty)) (.node (.node (.leaf
  18950919086848) (.empty)) (.empty))) (.node (.node (.node (.leaf 24377098440452) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 176770380241368))
  (.node (.leaf 32574903646664) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 150011591792039)) (.node (.leaf 12036962574305) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.leaf 32881133362515) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 50819832903747)) (.node (.leaf 250755854599634) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 83561704770676)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 56230616428889)) (.node
  (.leaf 154959084317821) (.empty))) (.node (.node (.leaf 25635350065939) (.empty)) (.empty)))
  (.node (.node (.node (.leaf 73173838885552) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 31653944179899) (.empty))) (.empty)) (.node (.node (.node (.leaf
  37344473084258) (.empty)) (.empty)) (.node (.node (.leaf 122280651063504) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 35693392521091))
  (.empty)) (.node (.node (.leaf 72132710292689) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 83718306207712)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  19102149014226) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 92801031939534)) (.node (.leaf 16697581837976) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 18982181773920) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 33401120967926) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 11814824744915)) (.empty)) (.node (.node (.leaf 391278028696729) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 123851315814825)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 54318716661639)) (.node
  (.leaf 32799178915529) (.empty))) (.node (.node (.leaf 5404793112015375) (.empty)) (.empty)))
  (.node (.node (.node (.leaf 15463950106998) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.leaf 19109177474894) (.empty)) (.empty)) (.node (.node (.leaf
  48875672945892) (.empty)) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 148655036179830)) (.node (.leaf 28905899279211) (.empty)))
  (.node (.node (.leaf 31337690388824) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 124232822548564)) (.node (.leaf 40992461933796) (.empty))) (.node (.node (.leaf
  42349821437373) (.empty)) (.empty))) (.node (.node (.node (.leaf 26227802802429) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 68202320559092))
  (.empty)) (.node (.node (.leaf 57322663191592) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 44585872076859)) (.node (.leaf 20047747217851) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 16196146794506))
  (.node (.leaf 151740039903410) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 151457648577751)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  18604770591690) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 22343580898374)) (.node (.leaf 572513585316136) (.empty))) (.node (.node (.leaf
  75865789048370) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  14566724351484) (.empty))) (.empty)) (.node (.node (.node (.leaf 61956260598784) (.empty))
  (.empty)) (.node (.node (.leaf 48793309594262) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 71669941345503)) (.empty)) (.node (.node (.leaf
  29419710088594) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  183051110022846)) (.node (.leaf 9689601019449) (.empty))) (.node (.node (.leaf 22474786295712)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 31066271355098) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 51102661798578)) (.node (.leaf
  35414621321976) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  22696482122544) (.empty))) (.empty)) (.node (.node (.node (.leaf 29999694965534) (.empty))
  (.empty)) (.node (.node (.leaf 57877638069077) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 34631811117754)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 149279447826998)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 30393059910011)) (.node (.leaf 19551950038191)
  (.empty))) (.node (.node (.leaf 806210747509960) (.empty)) (.empty))) (.node (.node (.node
  (.leaf 31076097648045) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node
  (.leaf 46684679395140) (.empty))) (.empty)) (.node (.node (.node (.leaf 32682678452806)
  (.empty)) (.empty)) (.node (.node (.leaf 94775854418549) (.empty)) (.empty)))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 41005386192016)) (.empty)) (.node
  (.node (.leaf 34106437941154) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 875584519572291)) (.empty)) (.node (.node (.leaf 13452949836618) (.empty))
  (.empty))) (.node (.node (.node (.leaf 53762757213674) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 115083162256654)) (.node (.leaf 80735753729959)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 111894349973978))
  (.node (.leaf 12293540436692) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 32350058885827)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 124747654737233)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.empty) (.leaf 90204608013419)) (.node (.leaf 30222862339766) (.empty)))
  (.node (.node (.leaf 71148543848077) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.leaf 27481962376069) (.empty))) (.empty)) (.node (.node (.node (.leaf
  25489457212665) (.empty)) (.empty)) (.node (.node (.leaf 55101921189196) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 50776564506109))
  (.empty)) (.node (.node (.leaf 259893225967000) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 332477904380258)) (.empty)) (.node (.node (.leaf 128664622126946)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 54080207096765) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 193981481099902)) (.node (.leaf
  42283309578414) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  9325426369033) (.empty))) (.empty)) (.node (.empty) (.node (.node (.leaf 23801789022873)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  18035769986195)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  37670867020187)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 89005072164991)) (.node (.leaf 32622424152815) (.empty))) (.node (.node (.leaf
  97271954421553) (.empty)) (.empty))) (.node (.node (.node (.leaf 23870498969677) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.leaf 23317141536734) (.empty))
  (.empty)) (.node (.node (.leaf 27023993621046) (.empty)) (.empty))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 16415854575518)) (.node (.leaf
  129524822197606) (.empty))) (.node (.node (.leaf 67085867719766) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 199953162822669)) (.node (.leaf 22019835059333)
  (.empty))) (.node (.node (.leaf 450795174692356) (.empty)) (.empty))) (.node (.node (.node
  (.leaf 30738654002147) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.leaf 33066606887545)) (.node (.leaf 221875680971804) (.empty))) (.empty)) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 3824080164078108)) (.node (.leaf 16808440859076)
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  58530462583356)) (.node (.leaf 140886590577766) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 86806913680655)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  33573029282153) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 14898319579567)) (.node (.leaf 17595511200092) (.empty))) (.node (.node (.leaf
  40133154498189) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  48310068370067) (.empty))) (.empty)) (.node (.node (.node (.leaf 41136877373176) (.empty))
  (.empty)) (.node (.node (.leaf 97852400304871) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 25431059799859)) (.empty)) (.node (.node (.leaf
  46802391443868) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  106601179890870)) (.empty)) (.node (.node (.leaf 42376611242135) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 11973478866522) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 21684836726066)) (.node (.leaf 36800985946583) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 18195631562821) (.empty))) (.empty))
  (.node (.node (.node (.leaf 19253477581200) (.empty)) (.empty)) (.node (.node (.leaf
  15525314984973) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 68472914383583)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 72835896828398)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.leaf 99456021509807)) (.node (.leaf 32139057776956) (.empty))) (.node (.node (.leaf
  56620431433422) (.empty)) (.empty))) (.node (.node (.node (.leaf 29739208519207) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 24896938819373) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 42124119744626) (.empty)) (.empty)) (.node (.node (.leaf
  84541240421714) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 91345642738098)) (.empty)) (.node (.node (.leaf 34867465949853) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 174593187680696)) (.node (.leaf
  53910365704040) (.empty))) (.node (.node (.leaf 47535454331745) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 12050392469712) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 105913602847839)) (.node (.leaf 66782328802483) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 48782190798612) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.leaf 18303489537438) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 3084628474248894)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 76212260152707)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.leaf 234844198039682)) (.node (.leaf
  25350886130821) (.empty))) (.node (.node (.leaf 17478070906193) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 178923480549366) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 13692370311512) (.empty))) (.empty)) (.node (.node (.node (.leaf
  39838641695294) (.empty)) (.empty)) (.node (.node (.leaf 65722407441342) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 14531860861357))
  (.empty)) (.node (.node (.leaf 67471831047582) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 239705308237857)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  23034804325346) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 28995838083066)) (.node (.leaf 20393239260430) (.empty))) (.node (.node (.leaf
  301724632462830) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  21419515551628) (.empty))) (.empty)) (.node (.node (.node (.leaf 26454657850868) (.empty))
  (.empty)) (.node (.node (.leaf 41423058900486) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 17348409897819)) (.empty)) (.node (.node (.leaf
  87205544338690) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  110155551204735)) (.node (.leaf 50188383694773) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.empty) (.leaf 104294469009663)) (.node (.leaf 55564818653429) (.empty)))
  (.node (.node (.leaf 78070621790382) (.empty)) (.empty))) (.node (.node (.node (.leaf
  36008074247560) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.leaf
  21385360624678) (.empty)) (.empty)) (.node (.node (.leaf 43848189859217) (.empty))
  (.empty))))))))))

/-- Certificate definition `quadTree2Val`. -/
def quadTree2Val : NatTree :=
  .node
    (.node (.node quadSub2_0 quadSub2_1) (.node quadSub2_2 quadSub2_3))
    (.node (.node quadSub2_4 quadSub2_5) (.node quadSub2_6 quadSub2_7))

theorem quadTree2Val_def :
    quadTree2Val =
      .node
        (.node (.node quadSub2_0 quadSub2_1) (.node quadSub2_2 quadSub2_3))
        (.node (.node quadSub2_4 quadSub2_5) (.node quadSub2_6 quadSub2_7)) := rfl

end Papers.arxiv_2110_07264

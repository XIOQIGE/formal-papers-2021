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

public import Papers.arxiv_2110_07264.QuadTree0A

/-!
# Precomputed 15-slice sum tree 0 (part B)
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `quadSub0_4`. -/
def quadSub0_4 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  129431950187671) (.empty)) (.node (.leaf 82172413040360) (.empty))) (.node (.empty) (.node
  (.leaf 134376284833635) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  51695873117624) (.empty)))) (.node (.node (.empty) (.node (.leaf 25406856362235) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 14284752772596) (.empty)) (.node
  (.leaf 65753382180757) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 627152423643062)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 223068453945371) (.empty)))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 55612920176329) (.empty))))
  (.node (.node (.node (.leaf 17832696662138) (.empty)) (.node (.leaf 7507003380942) (.empty)))
  (.node (.empty) (.node (.leaf 181133478578778) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 174397548607050) (.empty)))) (.node (.node (.empty) (.node (.leaf
  19167386786988) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 25144298769872)
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 13641953227749) (.empty)) (.node
  (.leaf 99997385774883) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 41485619295480)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 46501494267438) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 281922444459300)
  (.empty)))) (.node (.node (.node (.leaf 769422793346028) (.empty)) (.node (.leaf 46945866602233)
  (.empty))) (.node (.empty) (.node (.leaf 74268622472089) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 100360862956841) (.empty)))) (.node (.node (.empty) (.node (.leaf
  92706604500292) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf
  79026720922096) (.empty)) (.node (.leaf 61438455166833) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 23141627608282) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  17109878705160) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 89327649842485) (.empty)) (.node (.leaf 7606629214386) (.empty))) (.node (.empty) (.node
  (.leaf 89597454965213) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  62110863821440) (.empty)))) (.node (.node (.empty) (.node (.leaf 137465302501111) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 111339202660292)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 23590910511487) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 29537642129181) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  40945414242720) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 14808748294064) (.empty)))) (.node (.node (.node (.leaf
  257126117585166) (.empty)) (.node (.leaf 14917544009264) (.empty))) (.node (.empty) (.node
  (.leaf 22541875693729) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  58149690563155) (.empty)))) (.node (.node (.empty) (.node (.leaf 29972430424356) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 21027305432291) (.empty)) (.node
  (.leaf 22847764036213) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 89933191391625)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 43684785825156) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 39926703826913) (.empty)) (.node (.leaf
  8200026625327) (.empty))) (.node (.empty) (.node (.leaf 244762997773623) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 395971448521644) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 29553751804382) (.empty))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 17723752440976768) (.empty)))) (.node (.node (.node (.leaf
  30898309694199) (.empty)) (.node (.leaf 24599391321211) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 16117030734484) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  209744933690188) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 122694118494100) (.empty)) (.node (.leaf 16143013069118) (.empty))) (.node
  (.empty) (.node (.leaf 105605965084296) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 39904180995370) (.empty)))) (.node (.node (.empty) (.node (.leaf 11756872426544)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 107314445520755) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 236475749966185) (.empty)) (.node (.leaf
  70456330473380) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 23944065086928)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 60984845625380) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 9053066680392) (.empty)) (.node (.leaf
  395234323842409) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 272119644764871)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 46187517924766) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 73579812614879) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 23177843071596) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  32264405449137) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 49025774058686) (.empty))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 23641133925092) (.empty)))) (.node (.node (.node (.leaf 19085489758412) (.empty)) (.node
  (.leaf 12859548269541) (.empty))) (.node (.empty) (.node (.leaf 16964354643215) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 289656959308386) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 19848669590132) (.empty))) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.leaf 36987292452096) (.empty)) (.node (.leaf 16095849846688) (.empty)))
  (.empty))) (.node (.node (.node (.node (.leaf 62577977887975) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 390051474886508) (.empty)))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 39510832341698) (.empty)) (.node (.leaf 163249488570845) (.empty)))
  (.node (.empty) (.node (.leaf 85568479431970) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 247682804131564) (.empty)))) (.node (.node (.empty) (.node (.leaf
  138383643821615) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  68739818634191) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 19754830930462)
  (.empty)) (.node (.leaf 76641943805996) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  27197188040988) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 47839444750414) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  29603801673635) (.empty)))) (.node (.node (.node (.leaf 211322854363690) (.empty)) (.node (.leaf
  19795594197878) (.empty))) (.node (.empty) (.node (.leaf 360520905989147) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 46418194185322) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 90235552712692) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  419792895195028) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 13267427338377)
  (.empty)) (.node (.leaf 137124251912666) (.empty))) (.empty))) (.node (.node (.node (.node
  (.leaf 243771957571932) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 101056304142456)
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  57757463386999) (.empty)) (.node (.leaf 11353548268301) (.empty))) (.node (.empty) (.node (.leaf
  91117540209482) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  25612230493752) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 66950318010082) (.empty)))) (.node (.node (.empty) (.node (.leaf 104513640820806)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 76704356269606) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 65577385390515) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 149970455049019) (.empty)))) (.node
  (.node (.node (.leaf 57105425278166) (.empty)) (.node (.leaf 15014124703005) (.empty))) (.node
  (.empty) (.node (.leaf 113124893198458) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 63530070636221) (.empty)))) (.node (.node (.empty) (.node (.leaf 11046727861248)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 18944101812067)
  (.empty)) (.node (.leaf 37939112074830) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  34454054776542) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 130877473294944) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 193845145841708) (.empty))
  (.node (.leaf 6416321089248) (.empty))) (.node (.empty) (.node (.leaf 74090912568156)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 71315969670298) (.empty))))
  (.node (.node (.empty) (.node (.leaf 58955334561933) (.empty))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 193731707519886) (.empty)))) (.node (.node (.node (.leaf
  1617431219543743) (.empty)) (.node (.leaf 39480068310537) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 118331107377009) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  20641633012806) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 36147225962540) (.empty)) (.node (.leaf 45031435695316) (.empty))) (.node (.empty)
  (.node (.leaf 251902385870909) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  25031567099229) (.empty)))) (.node (.node (.empty) (.node (.leaf 24359504389366) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 110499933190080) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 15414627200867) (.empty)) (.node (.leaf 71253723714946)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 50326986601809) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 23432541535605) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 13155366772288) (.empty)) (.node (.leaf 18819661533848)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 101239236056474) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 153622433087261) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 1016269218289877) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 18535696183364) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  118274271687320) (.empty)) (.node (.leaf 159358105441122) (.empty))) (.node (.empty) (.node
  (.leaf 20624076098280) (.empty)))) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 21105384271933) (.empty)) (.node (.leaf
  120874114712696) (.empty))) (.node (.empty) (.node (.leaf 87073618172802) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 47605586532936) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 14160238116451) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.leaf 31735583222590) (.empty)) (.node (.leaf 78647290219865) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 25641689036466) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  538107097486545) (.empty)))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 96144976970327) (.empty)))) (.node (.node (.node (.leaf 102779327319511) (.empty))
  (.node (.leaf 9834455142366) (.empty))) (.node (.empty) (.node (.leaf 88349805436590)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 64940566900020) (.empty))))
  (.node (.node (.empty) (.node (.leaf 54894255505663) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 32464118363322) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  291693819637615) (.empty)) (.node (.leaf 16563164163900) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 18932104449845) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  199500403502320) (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 18858131285071) (.empty)))) (.node (.node (.node (.leaf 600228704684846)
  (.empty)) (.node (.leaf 41981841577019) (.empty))) (.node (.empty) (.node (.leaf 19588628916912)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 116420882471792) (.empty))))
  (.node (.node (.empty) (.node (.leaf 34623883336825) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 60688113473140) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  13130093705936) (.empty)) (.node (.leaf 55659229486798) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 158944636756756) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  19593872673834) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 25363641432967) (.empty)) (.node (.leaf 25166600278043) (.empty))) (.node (.empty) (.node
  (.leaf 108164434915769) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  143576427325363) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 1494960528399427) (.empty)))) (.node (.node (.empty) (.node (.leaf 31756616804052)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 98863053371660) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 26188442044633) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 50765881051620) (.empty)))) (.node
  (.node (.node (.leaf 180018498465730) (.empty)) (.node (.leaf 22821051672325) (.empty))) (.node
  (.empty) (.node (.leaf 462062157048076) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 48481177032738) (.empty)))) (.node (.node (.empty) (.node (.leaf 23510678197988)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 15046072428930)
  (.empty)) (.node (.leaf 31874983316737) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  341645452773064) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 90770260530108) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 22755989721489) (.empty))
  (.node (.leaf 20835912561455) (.empty))) (.node (.empty) (.node (.leaf 49702976845981)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 40681601872585) (.empty))))
  (.node (.node (.empty) (.node (.leaf 50220883357132) (.empty))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 995166667838818) (.empty)))) (.node (.node (.node (.leaf
  144094908112407) (.empty)) (.node (.leaf 46257212143099) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 11449196384429) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  15773007758606) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 171236342620070) (.empty)) (.node (.leaf 80391289969438) (.empty))) (.node
  (.empty) (.node (.leaf 45588225981938) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 34747339936629) (.empty)))) (.node (.node (.empty) (.node (.leaf 146707249882259)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 334669447312828) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 58950630535158) (.empty)) (.node (.leaf
  135726358478565) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 32551652013824)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 36530889884610) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 12329689603579) (.empty)) (.node (.leaf
  32432153685405) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 63332089305499)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 230745365766373) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 280696771215610) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 24300900032157) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  62174549406759) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 28619684088224) (.empty))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 156952332239942) (.empty)))) (.node (.node (.node (.leaf 40010052430627) (.empty)) (.node
  (.leaf 16153412061021) (.empty))) (.node (.empty) (.node (.leaf 16147911743248) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 417373938695003) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 15227805428938) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.leaf 53206053377220) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 34922051770198)
  (.empty)) (.node (.leaf 20205576402330) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  25948798210116) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 145946819590814) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 71545051201218) (.empty))
  (.node (.leaf 34634818826839) (.empty))) (.node (.empty) (.node (.leaf 237865946373961)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 99331352865638) (.empty))))
  (.node (.node (.empty) (.node (.leaf 15051245067436) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.leaf 58195354548190) (.empty)) (.node (.leaf 12514200847844)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 17634465581198) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 126260361787998) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 73876764427496) (.empty)))) (.node (.node
  (.node (.leaf 50818483707114) (.empty)) (.node (.leaf 12633140592476) (.empty))) (.node (.empty)
  (.node (.leaf 26328807662500) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  69235608778895) (.empty)))) (.node (.node (.empty) (.node (.leaf 34643200916411) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 29920778621569) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 18026265922541) (.empty)) (.node (.leaf 168592257886965)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 31370288552046) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 37512106414543) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 98074493961353) (.empty)) (.node (.leaf 53132141094460)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 3943582273730347) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 22033354371028) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 201789719480043) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 50440677894674) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  331160480239137) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 54032054941193) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  70639266858788) (.empty)))) (.node (.node (.node (.leaf 290915441233028) (.empty)) (.node (.leaf
  29179638885630) (.empty))) (.node (.empty) (.node (.leaf 25426666608138) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 95496636409988) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 9481221358800) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.leaf 124772831390833) (.empty)) (.node (.leaf 53086736884051) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 25392913331060) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  39374261796351) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 47328791723106) (.empty)) (.node (.leaf 117528155309948) (.empty))) (.node (.empty)
  (.node (.leaf 73657533820840) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  128133073826668) (.empty)))) (.node (.node (.empty) (.node (.leaf 55137128709731) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 349233234178231)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 190973496795030) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 67193863225558) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  22405473785006) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 16231622884846) (.empty)) (.node (.leaf 8652133331404) (.empty))) (.node (.empty)
  (.node (.leaf 2520150391704956) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 313688092486296) (.empty)))) (.node (.node (.empty) (.node (.leaf 53706590968568)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 308420692684524) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 39338733851356) (.empty)) (.node (.leaf
  87850304080644) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 51678589331478)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 174983199059131) (.empty)))) (.empty))))
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 21113395698531) (.empty)) (.node
  (.leaf 19514622828940) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 41875501940634)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 51573097257194) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 73136010011181) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 30356676334518) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  55036294305058) (.empty)) (.node (.leaf 47713874674321) (.empty))) (.node (.empty) (.node (.leaf
  23761482054091) (.empty)))) (.empty))))))))

/-- Certificate definition `quadSub0_5`. -/
def quadSub0_5 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  25249637060820) (.empty)) (.node (.leaf 38771225281600) (.empty))) (.node (.empty) (.node (.leaf
  41276272802800) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  42857904052898) (.empty)))) (.node (.node (.empty) (.node (.leaf 7675416386967) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 14303869945355) (.empty)) (.node
  (.leaf 31027725288854) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 85162980297888)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 105613257227834) (.empty)))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 431969455119774) (.empty))))
  (.node (.node (.node (.leaf 20591676130706) (.empty)) (.node (.leaf 8560654954399) (.empty)))
  (.node (.empty) (.node (.leaf 114993026278630) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 56610903046821) (.empty)))) (.node (.node (.empty) (.node (.leaf
  21099327826448) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 28371648224973)
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 44616117951743) (.empty)) (.node
  (.leaf 40050173760871) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 19375272040715)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 147007625417550) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 22254770882947)
  (.empty)))) (.node (.node (.node (.leaf 10461675150611218) (.empty)) (.node (.leaf
  15661029428607) (.empty))) (.node (.empty) (.node (.leaf 34073839587766) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 175034420351273) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 60761732942752) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.leaf 184978405421208) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  131562289832964) (.empty)) (.node (.leaf 64710233941250) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 267242499902278) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  15595609471454) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 54409526592634) (.empty)) (.node (.leaf 16220204972261) (.empty))) (.node (.empty) (.node
  (.leaf 46339764498688) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  82770460849399) (.empty)))) (.node (.node (.empty) (.node (.leaf 254255377551526) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 407422841646542)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 24979329572423) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 61268954214087) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  86202400890779) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 24780678776424) (.empty)))) (.node (.node (.node (.leaf
  135406194206689) (.empty)) (.node (.leaf 100614343682270) (.empty))) (.node (.empty) (.node
  (.leaf 48133318695343) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  74404832685356) (.empty)))) (.node (.node (.empty) (.node (.leaf 200032556555635) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 8901683260348) (.empty)) (.node
  (.leaf 67869940865671) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 63739390113558)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 46532896702647) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 35523615226463) (.empty)) (.node (.leaf
  17032711904290) (.empty))) (.node (.empty) (.node (.leaf 101822074092133) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 90332608211177) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 20457568666955) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 1253338597242836) (.empty)))) (.node (.node (.node (.leaf 66921805181130)
  (.empty)) (.node (.leaf 19555244566270) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  16849837736336) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 31060415298817) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 110498659977893)
  (.empty)) (.node (.leaf 57927689933732) (.empty))) (.node (.empty) (.node (.leaf 94572640602138)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 23547843888347) (.empty))))
  (.node (.node (.empty) (.node (.leaf 29455673406436) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 74251765446013) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  40422933653260) (.empty)) (.node (.leaf 167563764722895) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 13823766349325) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  25474332012482) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 13088143691770) (.empty)) (.node (.leaf 72023921926664) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 155307259060531) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  914914703503174) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 99434250617966) (.empty)))) (.node (.node (.empty) (.node (.leaf 12780925242658)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 48093545916195) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 110264994270903) (.empty)))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 62849457673416) (.empty))))
  (.node (.node (.node (.leaf 25644519919258) (.empty)) (.node (.leaf 18387164578022) (.empty)))
  (.node (.empty) (.node (.leaf 14803433917980) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 113322942721614) (.empty)))) (.node (.node (.empty) (.node (.leaf
  9794893720742) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf
  14083835709556) (.empty)) (.node (.leaf 20598959887582) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 49055062389860) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  84186307183754) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 85125886708467) (.empty)) (.node (.leaf 24552129732803) (.empty))) (.node (.empty) (.node
  (.leaf 560285923243528) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  364286740074338) (.empty)))) (.node (.node (.empty) (.node (.leaf 22010866480362) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 46928623202379) (.empty)) (.node
  (.leaf 25972314113122) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 110938522509452)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 39415611120838) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 30124400774980)
  (.empty)))) (.node (.node (.node (.leaf 61646348663814) (.empty)) (.node (.leaf 8059497080852)
  (.empty))) (.node (.empty) (.node (.leaf 90126413456525) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 145278187865863) (.empty)))) (.node (.node (.empty) (.node (.leaf
  23810111517066) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 78601695418166)
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 16113028661296) (.empty)) (.node
  (.leaf 65715767409076) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 102267855985952)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 54013678797192) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 27213271533720) (.empty)) (.node (.leaf
  20883535000484) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  20606186337894) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 107775304809998) (.empty)))) (.node (.node (.empty) (.node (.leaf 409451887129726)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 188819099536177) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 95990876757445) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 334028821378706) (.empty)))) (.node
  (.node (.node (.leaf 67310058550040) (.empty)) (.node (.leaf 13934325505223) (.empty))) (.node
  (.empty) (.node (.leaf 35869751010297) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 226464883217402) (.empty)))) (.node (.node (.empty) (.node (.leaf 9812602493248)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 61599482338050)
  (.empty)) (.node (.leaf 82775009211475) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  31880315105250) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 499311887309200) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 107868937778218) (.empty))
  (.node (.leaf 21070341410862) (.empty))) (.node (.empty) (.node (.leaf 38317396302915)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 47047381891616) (.empty))))
  (.node (.node (.empty) (.node (.leaf 121059572896236) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 324986085507141) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 91675404810785) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  32717616488077) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 13923282767636) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 22675276939924)
  (.empty)) (.node (.leaf 70318971820991) (.empty))) (.node (.empty) (.node (.leaf
  222514045513463) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  46986940272180) (.empty)))) (.node (.node (.empty) (.node (.leaf 76314766917084) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 217051518740006) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 31239852989308) (.empty)) (.node (.leaf 72592149295071)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 20457076809494) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 48589420043404) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 89632281971460) (.empty)) (.node (.leaf 18944798116405)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 106218619820522) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 62967870939380) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 183897894170669) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 8827809714346) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  123252771411808) (.empty)) (.node (.leaf 89049032910144) (.empty))) (.node (.empty) (.node
  (.leaf 31845225091344) (.empty)))) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 62104209988525) (.empty)))) (.node (.node
  (.node (.leaf 17714433940348) (.empty)) (.node (.leaf 29604888996738) (.empty))) (.node (.empty)
  (.node (.leaf 148201785339596) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  510149710291625) (.empty)))) (.node (.node (.empty) (.node (.leaf 24155565914772) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 46844288359954) (.empty)) (.node
  (.leaf 37317077724345) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 41346185016123)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 5540516504755486) (.empty)))) (.empty))))
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 57322126292055) (.empty)) (.node
  (.leaf 18842960248577) (.empty))) (.node (.empty) (.node (.leaf 90951023556625) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 155744185360645) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 31821482444081) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.leaf 34393746979091) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 71429447079852)
  (.empty)) (.node (.leaf 34844344505275) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  52640070740702) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 120905716486425) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  24033204477511) (.empty)))) (.node (.node (.node (.leaf 119753363248728) (.empty)) (.node (.leaf
  91952421036187) (.empty))) (.node (.empty) (.node (.leaf 62248781967242) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 48101223174446) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 113710837020192) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  178991020523138) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 11435272320949)
  (.empty)) (.node (.leaf 131953929042585) (.empty))) (.empty))) (.node (.node (.node (.node
  (.leaf 60573889692148) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 22049379940177)
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  20928766770744) (.empty)) (.node (.leaf 21860372149120) (.empty))) (.node (.empty) (.node (.leaf
  152397125709670) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  30433689455107) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 215547661000285) (.empty)))) (.node (.node (.empty) (.node (.leaf 42740536139890)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 273544977495794) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 25960625925817) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 38552094347941) (.empty)))) (.node
  (.node (.node (.leaf 73892011429288) (.empty)) (.node (.leaf 41179173449273) (.empty))) (.node
  (.empty) (.node (.leaf 69996027639699) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 27666019049642) (.empty)))) (.node (.node (.empty) (.node (.leaf 12631847824623)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 25020888410304)
  (.empty)) (.node (.leaf 15314313615513) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  87124121255684) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 93153032774091) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 49297066714211) (.empty))
  (.node (.leaf 11694857282388) (.empty))) (.node (.empty) (.node (.leaf 61380503003628)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 60350414189855) (.empty))))
  (.node (.node (.empty) (.node (.leaf 171155971178072) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 468920027772138) (.empty)))) (.node (.node (.node
  (.leaf 160124109002781) (.empty)) (.node (.leaf 107985666284380) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 22315913985575) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  21941138513938) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 623712771632732) (.empty)) (.node (.leaf 24566494116971) (.empty))) (.node
  (.empty) (.node (.leaf 89528852900889) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 35824232330545) (.empty)))) (.node (.node (.empty) (.node (.leaf 67745096011538)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 455059279669780) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 22014225879628) (.empty)) (.node (.leaf
  60951502068654) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 121555567546147)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 37341060725776) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 8032593116739) (.empty)) (.node (.leaf
  23255374055296) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 92815294374689)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 124293531316717) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 178937069631374) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 28157365960930) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  41209751155583) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 12315732634676) (.empty))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 36835952843288) (.empty)))) (.node (.node (.node (.leaf 950491085216132) (.empty)) (.node
  (.leaf 9947696390802) (.empty))) (.node (.empty) (.node (.leaf 19242061813646) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 176457747335238) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 40986025525045) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.leaf 45555953136196) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 81630298981209)
  (.empty)) (.node (.leaf 11123880597629) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  36452214334548) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 53259342773171) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 27489911072100) (.empty))
  (.node (.leaf 12508395252516) (.empty))) (.node (.empty) (.node (.leaf 104930876953117)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 236327735898620) (.empty))))
  (.node (.node (.empty) (.node (.leaf 25266291911292) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.leaf 52432462443102) (.empty)) (.node (.leaf 23059632049387)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 10481112573390) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 54103542232884) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 59355938781726) (.empty)) (.node (.leaf
  22965486110002) (.empty))) (.node (.empty) (.node (.leaf 60255496334182) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 298969079553485) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 18018520664810) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.leaf 45935767960929) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 41184154997857)
  (.empty)) (.node (.leaf 176229218701395) (.empty))) (.empty))) (.node (.node (.node (.node
  (.leaf 40330540121450) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 75610643709888)
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  18046717358607) (.empty)) (.node (.leaf 46401680332376) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 376778525198577) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  30595438594372) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 156982066302704) (.empty)))) (.node (.node (.empty) (.node (.leaf 57988587655363)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 73407074949291) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 20109066859617) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 185705301221377) (.empty)))) (.node
  (.node (.node (.leaf 142329330240400) (.empty)) (.node (.leaf 41495178883734) (.empty))) (.node
  (.empty) (.node (.leaf 59372690379205) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 40034564192429) (.empty)))) (.node (.node (.empty) (.node (.leaf 11632310967136)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 34153683734610)
  (.empty)) (.node (.leaf 68120217104434) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  20459100768559) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 25163190753277) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 153695171571948) (.empty))
  (.node (.leaf 26127033411322) (.empty))) (.node (.empty) (.node (.leaf 190294259854321)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 130583743123866) (.empty))))
  (.node (.node (.empty) (.node (.leaf 82816736147418) (.empty))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 286801752137610) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 24107454449236) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  25046153391979) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 189563938721580) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 14821049612590)
  (.empty)) (.node (.leaf 7163023880818) (.empty))) (.node (.empty) (.node (.leaf 453299939934078)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 79117235536621) (.empty))))
  (.node (.node (.empty) (.node (.leaf 38085612567356) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 31362097016452) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  22984205981637) (.empty)) (.node (.leaf 62024846363749) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 62022632624217) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  99547638099670) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 41258048677708) (.empty)) (.node (.leaf 136060226860835) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 158995265182659) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  60372608726858) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 65027541911306) (.empty)))) (.node (.node (.empty) (.node (.leaf 140489983814806)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 76084473354302) (.empty)) (.node (.leaf
  33837049159596) (.empty))) (.node (.empty) (.node (.leaf 73466102872030) (.empty))))
  (.empty))))))))

/-- Certificate definition `quadSub0_6`. -/
def quadSub0_6 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  35052874824027) (.empty)) (.node (.leaf 40619271617191) (.empty))) (.node (.empty) (.node (.leaf
  81889858710084) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  97232690944763) (.empty)))) (.node (.node (.empty) (.node (.leaf 7009672221086) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 16900586634348) (.empty)) (.node
  (.leaf 19943171514014) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 41473682261810)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 200902989633163) (.empty)))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 26410107549268) (.empty))))
  (.node (.node (.node (.leaf 15788235795335) (.empty)) (.node (.leaf 60550390144091) (.empty)))
  (.node (.empty) (.node (.leaf 434460698393988) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 43218596378904) (.empty)))) (.node (.node (.empty) (.node (.leaf
  23295360484290) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 59277485574976)
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 12845884662870) (.empty)) (.node
  (.leaf 591054050973161) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 60616634405014)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 90962552030539) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 27611463508503)
  (.empty)))) (.node (.node (.node (.leaf 269803603565130) (.empty)) (.node (.leaf 32029218357594)
  (.empty))) (.node (.empty) (.node (.leaf 244200278448781) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 856006882284129) (.empty)))) (.node (.node (.empty) (.node (.leaf
  25496117958638) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf
  30033871672807) (.empty)) (.node (.leaf 41246842305996) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 28823679614136) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  97960095970912) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 64411346567377) (.empty)) (.node (.leaf 13118236776178) (.empty))) (.node (.empty) (.node
  (.leaf 50456113839108) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  34307091922855) (.empty)))) (.node (.node (.empty) (.node (.leaf 223224306232562) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 90424264675811)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 46330855751227) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 83790548333244) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  48631167764505) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 19355522928351) (.empty)))) (.node (.node (.node (.leaf
  96534376066715) (.empty)) (.node (.leaf 17682012673596) (.empty))) (.node (.empty) (.node (.leaf
  24664624138781) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  170326126566556) (.empty)))) (.node (.node (.empty) (.node (.leaf 41750945349380) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 9582155206278) (.empty)) (.node
  (.leaf 10414488814176) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 58008011523112)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 79964372803081) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 184511881367425) (.empty)) (.node (.leaf
  30441433996924) (.empty))) (.node (.empty) (.node (.leaf 167847790333735) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 49447888889930) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 94526285430019) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 1607525243265273) (.empty)))) (.node (.node (.node (.leaf 42954404675779)
  (.empty)) (.node (.leaf 48892335138040) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  211127521463648) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 38812752135659) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 95483970440544)
  (.empty)) (.node (.leaf 25901170819448) (.empty))) (.node (.empty) (.node (.leaf 79268545840325)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 25780927997216) (.empty))))
  (.node (.node (.empty) (.node (.leaf 12702159527282) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 322552834984013) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  54952581212739) (.empty)) (.node (.leaf 91430589207635) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 18239211692532) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  40198560282303) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 35858038258152) (.empty)) (.node (.leaf 114847001526068) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 140073088131340) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  69265224890283) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 92359061498619) (.empty)))) (.node (.node (.empty) (.node (.leaf 17066163603283)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 37595878999965) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 15985139066385) (.empty)))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 21648270576393) (.empty))))
  (.node (.node (.node (.leaf 52477222914487) (.empty)) (.node (.leaf 56228030437607) (.empty)))
  (.node (.empty) (.node (.leaf 13564586127959) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 72815683897769) (.empty)))) (.node (.node (.empty) (.node (.leaf
  35695475808852) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf
  25555376515424) (.empty)) (.node (.leaf 40785033274137) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 49672750738020) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  70105686824088) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 52094010335347) (.empty)) (.node (.leaf 34758744513289) (.empty))) (.node (.empty) (.node
  (.leaf 111903525500574) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  1403843596137353) (.empty)))) (.node (.node (.empty) (.node (.leaf 25862342484628) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 97095936920485) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 37493672111674) (.empty)) (.node (.leaf 11680567755376)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 35511548235027) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 53808883969566) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 102151306338016) (.empty)))) (.node (.node
  (.node (.leaf 194955002230208) (.empty)) (.node (.leaf 8720740373770) (.empty))) (.node (.empty)
  (.node (.leaf 30985903924066) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  36173927603736) (.empty)))) (.node (.node (.empty) (.node (.leaf 37506037416556) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 41138226150046) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 118950753855500) (.empty)) (.node (.leaf 81904930789313)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 183041209956308) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 28003868985078) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 30020335840190) (.empty)) (.node (.leaf 15184322279346)
  (.empty))) (.node (.empty) (.node (.leaf 124289706864880) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 46375784214525) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 91295200465337) (.empty)))) (.node (.node (.empty) (.node
  (.leaf 166924975452554) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 67976469542401)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 61673136689553) (.empty)))) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  274976858896336) (.empty)))) (.node (.node (.node (.leaf 93318877232261) (.empty)) (.node (.leaf
  16792585697716) (.empty))) (.node (.empty) (.node (.leaf 30262110476464) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 29525259596618) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 78321104379586) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.leaf 32555581499206) (.empty)) (.node (.leaf 449148248531568) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 113279122209696) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  97037675605351) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 31574760959912) (.empty)) (.node (.leaf 5896721779974) (.empty))) (.node (.empty) (.node
  (.leaf 51300261511980) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  166960813229830) (.empty)))) (.node (.node (.empty) (.node (.leaf 58939166874475) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 681501421742404)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 25864597782435) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 40978333715603) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  47824548450004) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 21971382990420) (.empty)) (.node (.leaf 18743397999138) (.empty))) (.node (.empty)
  (.node (.leaf 196282464309840) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  28228684324396) (.empty)))) (.node (.node (.empty) (.node (.leaf 52026269985074) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 63236910539626) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 54170155908497) (.empty)) (.node (.leaf 47428302434222)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 19504620346234) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 27397661809718) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 15861810560316) (.empty)) (.node (.leaf 35876865859882)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 267328185148163) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 96577671082505) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 273556555091446) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 15050844558981) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  175671692481003) (.empty)) (.node (.leaf 127772282193354) (.empty))) (.node (.empty) (.node
  (.leaf 123748433435063) (.empty)))) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 39525280618793) (.empty)) (.node (.leaf
  37076834318169) (.empty))) (.node (.empty) (.node (.leaf 35159319379184) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 59623828979874) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 75651639325557) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.leaf 33094738076289) (.empty)) (.node (.leaf 61256551502149) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 35319192564596) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  184349861476840) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 28931274016940) (.empty)) (.node (.leaf 10431052937906) (.empty))) (.node (.empty) (.node
  (.leaf 159529126641828) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  214748333693729) (.empty)))) (.node (.node (.empty) (.node (.leaf 31933695561235) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 98996217760589) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 23523633357693) (.empty)) (.node (.leaf 17130401151328)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 14607452494889) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 126761656717271) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 46372513847178) (.empty)))) (.node (.node
  (.node (.leaf 97073634287004) (.empty)) (.node (.leaf 12424622540066) (.empty))) (.node (.empty)
  (.node (.leaf 18480354240116) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  168684052462634) (.empty)))) (.node (.node (.empty) (.node (.leaf 64040293339760) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 51502075536885) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 10568741853676) (.empty)) (.node (.leaf 42075753152029)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 38717767141408) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 17077801705519) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 28889684712340) (.empty)) (.node (.leaf 19812562814590)
  (.empty))) (.node (.empty) (.node (.leaf 993479971162553) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 42756665109341) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 105439117380070) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 115227184423684) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  582561601189050) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 30440811709542) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  134166347376610) (.empty)))) (.node (.node (.node (.leaf 114166584317352) (.empty)) (.node
  (.leaf 23791879810396) (.empty))) (.node (.empty) (.node (.leaf 106695665914511) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 36531979039929) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 13281245625946) (.empty))) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.leaf 94505828910016) (.empty)) (.node (.leaf 15822475304407) (.empty)))
  (.empty))) (.node (.node (.node (.node (.leaf 127675266527556) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 71212645356248) (.empty)))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 26205464311153) (.empty)) (.node (.leaf 65797078343475) (.empty)))
  (.node (.empty) (.node (.leaf 112081662746397) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 46894803883576) (.empty)))) (.node (.node (.empty) (.node (.leaf
  62986521811680) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 432326008221761) (.empty)))) (.node (.node (.node (.leaf 113510643557332) (.empty))
  (.node (.leaf 77605780219880) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  13121743638076) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 60159638787884) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 117173347323667)
  (.empty)) (.node (.leaf 46196064419373) (.empty))) (.node (.empty) (.node (.leaf 61274604384695)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 431060578077034) (.empty))))
  (.node (.node (.empty) (.node (.leaf 19297086680251) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 575200269998747) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  18293582072001) (.empty)) (.node (.leaf 44531793143934) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 15260426469435) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  163739431172931) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 28649622670500) (.empty)) (.node (.leaf 80220599649480) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 191495415313340) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  89573008499629) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 179504913744155) (.empty)))) (.node (.node (.empty) (.node (.leaf 22345293335706)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 149625136969543) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 13395645366231) (.empty)))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 17746939651793) (.empty))))
  (.node (.node (.node (.leaf 59576622609465) (.empty)) (.node (.leaf 34526191190703) (.empty)))
  (.node (.empty) (.node (.leaf 135579925417075) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 310869461348345) (.empty)))) (.node (.node (.empty) (.node (.leaf
  12912519678434) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  757206816578170) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 11532875703740)
  (.empty)) (.node (.leaf 14552115002791) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  33132662730780) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 169413466025860) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 42968954763659) (.empty))
  (.node (.leaf 10594136629365) (.empty))) (.node (.empty) (.node (.leaf 70345821424919)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 88730031589590) (.empty))))
  (.node (.node (.empty) (.node (.leaf 52465141710215) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.leaf 49758418734183) (.empty)) (.node (.leaf 16598973661290)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 11502507636861) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 65408221018457) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 105431201377286) (.empty)))) (.node (.node
  (.node (.leaf 93819952546908) (.empty)) (.node (.leaf 101428249815270) (.empty))) (.node
  (.empty) (.node (.leaf 47816873435815) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 96970664750591) (.empty)))) (.node (.node (.empty) (.node (.leaf 160671522142406)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 37208977867869) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 20278353506291) (.empty)) (.node (.leaf
  6848747308317356) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 95960592914318)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 47278608608592) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 22328045921297) (.empty)) (.node (.leaf
  39335241150008) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 413170471421468)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 59855349701619) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 147279594754434) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 42512126689143) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  39955100295615) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 36868870267917) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  43971385041080) (.empty)))) (.node (.node (.node (.leaf 267564983713834) (.empty)) (.node (.leaf
  30674479464211) (.empty))) (.node (.empty) (.node (.leaf 103247918809791) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 38787920169106) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 8848638648492) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.leaf 75593773743475) (.empty)) (.node (.leaf 76886612767966) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 47899329124366) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  24039584973064) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 96477319629359) (.empty)) (.node (.leaf 9569819550036) (.empty))) (.node (.empty) (.node
  (.leaf 32110949053800) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  187580205598515) (.empty)))) (.node (.node (.empty) (.node (.leaf 91924693850680) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 899984952796582)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 31014184848997) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 18747451892523) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  27227182922614) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 96596670931264) (.empty)) (.node (.leaf 6657573736002) (.empty))) (.node (.empty)
  (.node (.leaf 781803827274999) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  107923519815620) (.empty)))) (.node (.node (.empty) (.node (.leaf 41246772126972) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 40248844133150) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 131448405327462) (.empty)) (.node (.leaf 87644018063937)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 298604602516286) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 30075022193196) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 23118839809738) (.empty)) (.node (.leaf 25524174765526)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 33716271646172) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 80812555365595) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 231980103853325) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 11273383389165) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  30510772809211) (.empty)) (.node (.leaf 53187338547196) (.empty))) (.node (.empty) (.node (.leaf
  40218276467850) (.empty)))) (.empty))))))))

/-- Certificate definition `quadSub0_7`. -/
def quadSub0_7 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  18961227791724) (.empty)) (.node (.leaf 44968186659964) (.empty))) (.node (.empty) (.node (.leaf
  25261178191621) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  39299892252202) (.empty)))) (.node (.node (.empty) (.node (.leaf 11731169379546) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 46843226949620) (.empty)) (.node
  (.leaf 52445993203692) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 24349343532184)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 80953830422421) (.empty)))) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 30544604640695) (.empty)))) (.node
  (.node (.node (.leaf 28570737655046) (.empty)) (.node (.leaf 25810941656815) (.empty))) (.node
  (.empty) (.node (.leaf 656431231110657) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 74235950037290) (.empty)))) (.node (.node (.empty) (.node (.leaf 16547984764920)
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf 249299606340184) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 20759072370023) (.empty)) (.node (.leaf
  26787248985151) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 22851556121311)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 1262381826922702) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 17811384656292)
  (.empty)))) (.node (.node (.node (.leaf 252356942427546) (.empty)) (.node (.leaf 13863556586939)
  (.empty))) (.node (.empty) (.node (.leaf 28278249826765) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 115614697322227) (.empty)))) (.node (.node (.empty) (.node (.leaf
  19717867264887) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  129730019516482) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 16638388427110)
  (.empty)) (.node (.leaf 34851852203406) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  56795059914968) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 33971974027410) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 73308331615362) (.empty))
  (.node (.leaf 71715861257690) (.empty))) (.node (.empty) (.node (.leaf 70935793957103)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 42746499734988) (.empty))))
  (.node (.node (.empty) (.node (.leaf 2348175151495162) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 124896632964519) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 202893248731240) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  73247349301498) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 20697474125187) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  192616521856246) (.empty)))) (.node (.node (.node (.leaf 141679846437408) (.empty)) (.node
  (.leaf 30011947092406) (.empty))) (.node (.empty) (.node (.leaf 71109259681539) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 265367543515570) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 33820133816658) (.empty))) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.leaf 11543695125238) (.empty)) (.node (.leaf 11375056033810) (.empty)))
  (.empty))) (.node (.node (.node (.node (.leaf 81584951805098) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 67459490452515) (.empty)))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 27061771966337) (.empty)) (.node (.leaf 15550488692879) (.empty)))
  (.node (.empty) (.node (.leaf 90677664312613) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 47053214848083) (.empty)))) (.node (.node (.empty) (.node (.leaf
  25189084845326) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 831730440266985) (.empty)))) (.node (.node (.node (.leaf 59946063132115) (.empty)) (.node
  (.leaf 35074758477050) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 45215859676721)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 18019810007929) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 75803715434713) (.empty))
  (.node (.leaf 95335577506279) (.empty))) (.node (.empty) (.node (.leaf 188252356154112)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 83846922775345) (.empty))))
  (.node (.node (.empty) (.node (.leaf 15489526218327) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.leaf 118203186294785) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  38563180218150) (.empty)) (.node (.leaf 182072311293309) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 14783994076584) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  77518597047483) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 160514037030494) (.empty)) (.node (.leaf 34925031837262) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 91275490875850) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  147388961103206) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 82051340543315) (.empty)))) (.node (.node (.empty) (.node (.leaf 46348919934800)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 311433667272702) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 13866607080921) (.empty)))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 20420459211171) (.empty))))
  (.node (.node (.node (.leaf 24814776475830) (.empty)) (.node (.leaf 228152355606598) (.empty)))
  (.node (.empty) (.node (.leaf 32127062477624) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 262199743719246) (.empty)))) (.node (.node (.empty) (.node (.leaf
  12665859539386) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.leaf
  169955186265464) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 13243851319292)
  (.empty)) (.node (.leaf 72644013376970) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  84148693166664) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 133611375545245) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 107570295977601) (.empty))
  (.node (.leaf 23504631390240) (.empty))) (.node (.empty) (.node (.leaf 107714327209421)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 223518870016536) (.empty))))
  (.node (.node (.empty) (.node (.leaf 15875274224149) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.leaf 157030933732177) (.empty)) (.node (.leaf 13978417806878)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 21278027281876) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 29895074802355) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 35134611945916) (.empty)))) (.node (.node
  (.node (.leaf 81021824354150) (.empty)) (.node (.leaf 9989514266487) (.empty))) (.node (.empty)
  (.node (.leaf 22544760746564) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  80326007435033) (.empty)))) (.node (.node (.empty) (.node (.leaf 95547770316166) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 31651459908617) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 54107192878735) (.empty)) (.node (.leaf 413288225722261)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 55421505053065) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 21603916716232) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 34506880249439) (.empty)) (.node (.leaf 18315493720569)
  (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 131025433032814)
  (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  699214427780402) (.empty)))) (.node (.node (.empty) (.node (.leaf 68813948043354) (.empty)))
  (.empty))) (.node (.node (.node (.node (.leaf 51272559558234) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 439016496036852) (.empty)))) (.empty)))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 193345143142034) (.empty)))) (.node (.node
  (.node (.leaf 203288148855436) (.empty)) (.node (.leaf 44699218571010) (.empty))) (.node
  (.empty) (.node (.leaf 31944921512208) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 32864015666791) (.empty)))) (.node (.node (.empty) (.node (.leaf 20835229890289)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 106832555724140)
  (.empty)) (.node (.leaf 122608664479795) (.empty))) (.empty))) (.node (.node (.node (.node
  (.leaf 244397628378331) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 60631950647771)
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  44265048712217) (.empty)) (.node (.leaf 9037688035070) (.empty))) (.node (.empty) (.node (.leaf
  43898015681954) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  70925561297233) (.empty)))) (.node (.node (.empty) (.node (.leaf 38621883019494) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 300724743641174)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 38704861642205) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 35298351048687) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  14974483640996) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 45664058307739) (.empty)) (.node (.leaf 11292996355557) (.empty))) (.node (.empty)
  (.node (.leaf 340735672950570) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  58092203102450) (.empty)))) (.node (.node (.empty) (.node (.leaf 226136006955544) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 82585712913957) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 29821100425740) (.empty)) (.node (.leaf 111825516137906)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 36007080570845) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 24902663948820) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 28317892758967) (.empty)) (.node (.leaf 16462245886890)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 84722643151026) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 98919625938991) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 84737200116546) (.empty)))) (.node (.node (.empty) (.node
  (.leaf 7699334131724) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 72883925648072)
  (.empty)) (.node (.leaf 112568688494567) (.empty))) (.node (.empty) (.node (.leaf
  75324519406969) (.empty)))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 43884125488692) (.empty)))) (.node (.node (.node
  (.leaf 116623279105495) (.empty)) (.node (.leaf 15496907870338) (.empty))) (.node (.empty)
  (.node (.leaf 21826879545750) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  107269564394756) (.empty)))) (.node (.node (.empty) (.node (.leaf 18339366708677) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 218987818679495) (.empty)) (.node
  (.leaf 28361696258601) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 214041147768265)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 169139103108113) (.empty)))) (.empty))))
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 22518886914010) (.empty)) (.node
  (.leaf 27252117070244) (.empty))) (.node (.empty) (.node (.leaf 76090698917348) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 164635518389806) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 40625074228917) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.leaf 37373344878360) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf 16451647468532)
  (.empty)) (.node (.leaf 12620945483614) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  29225084362392) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 161352679228755) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  240808991801247) (.empty)))) (.node (.node (.node (.leaf 196354141395746) (.empty)) (.node
  (.leaf 10191688914431) (.empty))) (.node (.empty) (.node (.leaf 28089440248345) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 56066552135404) (.empty)))) (.node (.node
  (.empty) (.node (.leaf 147256512356768) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.node (.leaf 51138650329241) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  25878269858432) (.empty)) (.node (.leaf 148001969002683) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 149854721436404) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  30903311319884) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 15631512697085) (.empty)) (.node (.leaf 41980624453454) (.empty))) (.node (.empty) (.node
  (.leaf 221750270355361) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  22818161649070) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 64422397689443) (.empty)))) (.node (.node (.empty) (.node (.leaf 47635734095072)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 171525567826059) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 97149542743251) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 66810274275868) (.empty)))) (.node
  (.node (.node (.leaf 108915118177844) (.empty)) (.node (.leaf 11794729589970) (.empty))) (.node
  (.empty) (.node (.leaf 74617648190835) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 29836816433729) (.empty)))) (.node (.node (.empty) (.node (.leaf 32678091042780)
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf 60304771406185)
  (.empty)) (.node (.leaf 25100690056619) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  40208890868943) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 63514103655713) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 25700112672773) (.empty))
  (.node (.leaf 9694127119670) (.empty))) (.node (.empty) (.node (.leaf 202864524355776)
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 361298039219589) (.empty))))
  (.node (.node (.empty) (.node (.leaf 64527960943893) (.empty))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 275085818273021) (.empty)))) (.node (.node (.node (.leaf
  201847599563003) (.empty)) (.node (.leaf 72529559076958) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 27439276670788) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  255042654000673) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 54764018114352) (.empty)) (.node (.leaf 14243341405568) (.empty))) (.node (.empty)
  (.node (.leaf 80721008109091) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  94251609514088) (.empty)))) (.node (.node (.empty) (.node (.leaf 21062916393391) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 245731624250904) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 19626900555783) (.empty)) (.node (.leaf 37571960667253)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 17115457570428) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 27916699655026) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 8729241826937) (.empty)) (.node (.leaf 143396351978289)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 94829235569550) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 122649102773628) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 249279697840079) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 81094922142639) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  62495464382641) (.empty)) (.node (.leaf 1305026300013340) (.empty))) (.node (.empty) (.node
  (.leaf 15781480818113) (.empty)))) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 15613891743235) (.empty)))) (.node (.node (.node
  (.leaf 157284967032490) (.empty)) (.node (.leaf 10548417920579) (.empty))) (.node (.empty)
  (.node (.leaf 62501782292354) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  103090705612147) (.empty)))) (.node (.node (.empty) (.node (.leaf 27998452627672) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 94833094244616) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 10086246443762) (.empty)) (.node (.leaf 12541432803666)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 29891472671700) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 66301074298669) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 89421003708320) (.empty)) (.node (.leaf 10545881105542)
  (.empty))) (.node (.empty) (.node (.leaf 171892304895772) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 63696683430399) (.empty)))) (.node (.node (.empty) (.node (.leaf
  375700947864842) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.leaf
  105754169408140) (.empty)) (.node (.leaf 84211288843752) (.empty))) (.empty))) (.node (.node
  (.node (.node (.leaf 38197237780520) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  74749727638001) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 87859211461600) (.empty)) (.node (.leaf 60763079528283) (.empty))) (.node (.empty)
  (.node (.leaf 286322563840706) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  48670239008938) (.empty)))) (.node (.node (.empty) (.node (.leaf 14403939171733) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 490123278104529) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 60338391459800) (.empty)) (.node (.leaf 486445011181808)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 144989341057030) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 91120080451513) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 10432896729229) (.empty)) (.node (.leaf 64388888788281)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 220850146799408) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 29131886173487) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 266363890750357) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 20215513443249) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  36825370381554) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 18947649315008) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  62879582263951) (.empty)))) (.node (.node (.node (.leaf 108178478268039) (.empty)) (.node (.leaf
  177710323605758) (.empty))) (.node (.empty) (.node (.leaf 51080990846172) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 69329561183294) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 15252759524298) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.leaf 21203654554490) (.empty)) (.node (.leaf 87303100268041) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 18960151229976) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  48197793218418) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 553196527252790) (.empty)) (.node (.leaf 6610296475339) (.empty))) (.node (.empty) (.node
  (.leaf 33780671109380) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  77913250492414) (.empty)))) (.node (.node (.empty) (.node (.leaf 170434391483781) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 225356428558822)
  (.empty)))) (.node (.node (.empty) (.node (.leaf 20608077306224) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 33935585054387) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  59736624562095) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 32401065980042) (.empty)) (.node (.leaf 15701335543982) (.empty))) (.node (.empty)
  (.node (.leaf 198085051156872) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  92471432648818) (.empty)))) (.node (.node (.empty) (.node (.leaf 58893103207216) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.leaf 23884775317744) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 19364424977924) (.empty)) (.node (.leaf 159485116714200)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 44911999854723) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 44962026717081) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 11115465255982) (.empty)) (.node (.leaf 29127805735502)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 48983923449938) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 179711297048380) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 481077386600067) (.empty)))) (.node (.node (.empty)
  (.node (.leaf 10755689277193) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  38183411797823) (.empty)) (.node (.leaf 24255217610574) (.empty))) (.node (.empty) (.node (.leaf
  123738516588120) (.empty)))) (.empty))))))))

/-- Certificate definition `quadTree0Val`. -/
def quadTree0Val : NatTree :=
  .node
    (.node (.node quadSub0_0 quadSub0_1) (.node quadSub0_2 quadSub0_3))
    (.node (.node quadSub0_4 quadSub0_5) (.node quadSub0_6 quadSub0_7))

theorem quadTree0Val_def :
    quadTree0Val =
      .node
        (.node (.node quadSub0_0 quadSub0_1) (.node quadSub0_2 quadSub0_3))
        (.node (.node quadSub0_4 quadSub0_5) (.node quadSub0_6 quadSub0_7)) := rfl

end Papers.arxiv_2110_07264

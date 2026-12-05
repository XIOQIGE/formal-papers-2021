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
# Precomputed sparse incoming-weight trees (block 1) for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `subTree5Val`. -/
def subTree5Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 148239746882325) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  56088948548633) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  41903121974697) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 106043754248789) (.empty)))) (.empty))) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 88251859329707) (.empty))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 25966804684319) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.node (.node (.leaf 88202263266864) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  68447601374834) (.empty)))) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 43245351545178)
  (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 18702908306636) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.leaf 52818194981864) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  32460982757828) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  28854218419053) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 49366987430801) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 30194066659970) (.empty))) (.empty))))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  40177839170846) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 151979807995888) (.empty)))) (.empty))) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 40786301418489) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 25834128023830) (.empty)))
  (.empty)))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 188738318799390) (.empty)))) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 46386577142933) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 96786835034541) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 30284214900165) (.empty))))
  (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 34815439416334) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.leaf 31102236262033) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 338194922524536)
  (.empty)))) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 27174293599101) (.empty))))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 18346948396125) (.empty))) (.empty)))) (.node (.empty) (.node (.node
  (.node (.node (.leaf 29225958972644) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 47106501720705) (.empty))))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 54086473842861) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node
  (.leaf 30953422094320) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 54483605283940) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 20067509500332) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 88674303054618) (.empty))
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 17475130850640) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.leaf 28580384390043) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 60993294792189) (.empty))) (.empty)))) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 82370275226063) (.empty)))) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 19864741608306) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  55950656899180) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 856198496056144) (.empty)))) (.empty))) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 101005000946106) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 33318531415337)
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 28080795320573) (.empty)))) (.empty))) (.empty)))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 62149544030112)
  (.empty))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 18008797439764) (.empty))) (.empty)))) (.node (.empty) (.node (.node
  (.node (.node (.leaf 27410544606267) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 77372885996850) (.empty))))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 75394391103465) (.empty)))) (.empty))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  23509633060578) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  71811114445900) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 43112498299100) (.empty)))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 76669985640441)
  (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 45916897349121)
  (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  182122196986016) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 35823533785241) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.node (.node (.leaf 584255921238942) (.empty)) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  20363663926387) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty)))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  33157446851362) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 14275135270388) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.node (.node (.leaf 31776482806991) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  59271933157735) (.empty)))) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 226230615696186) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 42687200366066) (.empty)))) (.empty))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  148803465202224) (.empty))) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 19439094007687) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.node (.node (.leaf 22273437432514) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  215658551889461) (.empty)))) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 35641058432468)
  (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 13047855517825) (.empty))) (.empty)))) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 37561496319098) (.empty))))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 350543829183931) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node
  (.node (.leaf 54994910528451) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 48599980402411) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 29657551489390) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 128207655691161) (.empty))
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 44355062511462) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.leaf 36352596822609) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 61441860954940) (.empty))) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 20882856962364) (.empty)))
  (.empty)))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 53930730124887) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 17518093576644) (.empty))) (.empty))))
  (.node (.empty) (.node (.node (.node (.node (.leaf 28835450865408) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  50846845484417) (.empty)))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 104603083231948) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.leaf 627152423643062) (.empty)) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  23141627608282) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 62110863821440) (.empty)))) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  11756872426544) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  23944065086928) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 46187517924766) (.empty)))) (.empty))) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 25612230493752) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 11046727861248) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 34454054776542) (.empty))
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 24359504389366) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.leaf 50326986601809) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 143576427325363) (.empty)))) (.empty))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  23510678197988) (.empty))) (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.leaf 32551652013824) (.empty)) (.empty)) (.empty))
  (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 22033354371028) (.empty)))) (.empty))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  9481221358800) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  25392913331060) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 128133073826668) (.empty)))) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 51678589331478) (.empty))
  (.empty)) (.empty)) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  82770460849399) (.empty)))) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 29455673406436) (.empty))) (.empty))))
  (.node (.empty) (.node (.node (.node (.node (.leaf 13823766349325) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  914914703503174) (.empty)))) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 20606186337894)
  (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 9812602493248) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.leaf 31880315105250) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 47047381891616) (.empty))))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 76314766917084) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node
  (.leaf 20457076809494) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 30433689455107) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 12631847824623) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 87124121255684) (.empty))
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 67745096011538) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.leaf 121555567546147) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 18018520664810) (.empty))) (.empty)))) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 30595438594372) (.empty)))) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 11632310967136) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  20459100768559) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 130583743123866) (.empty)))) (.empty))) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 28823679614136) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 34307091922855)
  (.empty)))) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 12702159527282) (.empty))) (.empty)))) (.node (.empty)
  (.node (.node (.node (.node (.leaf 18239211692532) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 69265224890283)
  (.empty)))) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 46375784214525) (.empty))))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 78321104379586) (.empty))) (.empty)))) (.node (.empty) (.node (.node
  (.node (.node (.leaf 113279122209696) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 166960813229830) (.empty))))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 52026269985074) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node
  (.leaf 19504620346234) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 42756665109341) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 13281245625946) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 127675266527556) (.empty))
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 19297086680251) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.leaf 15260426469435) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 59855349701619) (.empty)))) (.empty))) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 8848638648492)
  (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 47899329124366)
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 187580205598515) (.empty)))) (.empty))) (.empty))) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 42746499734988) (.empty)))) (.empty))) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 33820133816658)
  (.empty))) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 15489526218327) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.leaf 14783994076584) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 147388961103206)
  (.empty)))) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 131025433032814) (.empty))))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 20835229890289) (.empty))) (.empty)))) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 70925561297233) (.empty)))) (.empty)))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  36007080570845) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 22818161649070) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 32678091042780) (.empty))) (.empty))))
  (.node (.empty) (.node (.node (.node (.node (.leaf 40208890868943) (.empty)) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 21062916393391) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node
  (.leaf 17115457570428) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  375700947864842) (.empty))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 14403939171733) (.empty))) (.empty)))) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 29131886173487) (.empty))))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 15252759524298) (.empty))) (.empty)))) (.node (.empty) (.node (.node
  (.node (.node (.leaf 18960151229976) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 77913250492414) (.empty))))
  (.empty))) (.empty))) (.empty)))))))

/-- Certificate definition `subTree6Val`. -/
def subTree6Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 596054404487584) (.empty)))) (.empty)))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  72546139452441) (.empty))) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 118077842548077) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 315873944216433) (.empty)))) (.empty)))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 34084187747230) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 54422769883612) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 60754951085321) (.empty)))) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 30380196524109) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 145768902720652) (.empty)))) (.empty)))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 24222100651890) (.empty)))
  (.empty)))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 86829676510150) (.empty))) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 56237675268320) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 37928814952020) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 102899854294753) (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 18856346541464) (.empty))) (.empty)))) (.empty))) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  34215408556307) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 146204923010826) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  37395551949748) (.empty)))) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 61361658532374) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 400269601158694) (.empty)))) (.empty)))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 73710254521902) (.empty))) (.empty))))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 175803618262824) (.empty))) (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 39496822252898) (.empty)))
  (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  73484376828842) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  78571490975145) (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 23338328462865) (.empty))) (.empty)))) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  36676854877376) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 349276794616726) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  48971021999135) (.empty)))) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.leaf 37424987437037) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 736647376899442) (.empty)))) (.empty)))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  207690385307517) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 58474066486786) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  60445520415373) (.empty)))) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.leaf 115931671407862) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 48320664747073) (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 37611770067263) (.empty))) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 297351210854181) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 44244500566540) (.empty))) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 64514150283563)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 44263440989613) (.empty)))) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 131482876161938) (.empty)))) (.empty)))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  77984274781300) (.empty))) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 279535327338954) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 136862927142003) (.empty)))) (.empty)))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 77476338826160) (.empty)))
  (.empty)))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 30361789909977) (.empty))) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 71264292831766) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 504265073314832) (.empty)))) (.empty))) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  67754423957359) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 423647387888854) (.empty))))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 40227751692210) (.empty))) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 101132484536220) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 71303954444200) (.empty)))) (.empty))) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 386104056502717) (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 34290997440730) (.empty))) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 518560376278175) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 246171551521571) (.empty))) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 43379943397645)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 35475600931116) (.empty)))) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 55539591970064) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  91289842926373) (.empty)))) (.empty)))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 307237532784568) (.empty))) (.empty))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 26395131995180) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 414107817261496) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 275357067623379) (.empty)))) (.empty)))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 42056610769984) (.empty)))
  (.empty)))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 62167852011438) (.empty))) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 66642057541012) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 93750641304922) (.empty)))) (.empty))) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  123147690052981) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 588902493292380) (.empty))))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 44965836986228) (.empty))) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 48645966438523) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 211870866663137) (.empty)))) (.empty))) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 37812186175992) (.empty)))) (.empty)))) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 128898312170883) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 165509838263268) (.empty))) (.empty)))) (.empty))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 54560144156668)
  (.empty)))) (.empty))) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 223068453945371)
  (.empty)))) (.empty)))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 137465302501111) (.empty))) (.empty)))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  29553751804382) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 272119644764871) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 390051474886508) (.empty)))) (.empty)))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  58955334561933) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 101239236056474) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  153622433087261) (.empty)))) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 25641689036466) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 538107097486545) (.empty)))) (.empty)))) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 50220883357132) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 63332089305499) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 230745365766373) (.empty)))) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.leaf 25948798210116) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 145946819590814) (.empty)))) (.empty)))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 15051245067436) (.empty))) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 3943582273730347)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 55137128709731) (.empty)))
  (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  41875501940634) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 51573097257194) (.empty))))
  (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 85162980297888) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 105613257227834) (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 21099327826448) (.empty))) (.empty)))) (.empty))) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 254255377551526)
  (.empty))) (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 20457568666955) (.empty))) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 155307259060531) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 84186307183754) (.empty)))) (.empty))))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 22010866480362)
  (.empty))) (.empty)))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 121059572896236) (.empty))) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 106218619820522)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 62967870939380) (.empty)))) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.leaf 41346185016123) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  5540516504755486) (.empty)))) (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 171155971178072) (.empty)))
  (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  92815294374689) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 124293531316717) (.empty))))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 36452214334548) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  53259342773171) (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 25266291911292) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 376778525198577) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 82816736147418) (.empty))) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 158995265182659) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 60372608726858) (.empty)))) (.empty))) (.empty))))))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.leaf 41473682261810) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 200902989633163)
  (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 23295360484290) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 223224306232562) (.empty))) (.empty))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 94526285430019) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 140073088131340) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 70105686824088) (.empty)))) (.empty)))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 25862342484628) (.empty)))
  (.empty)))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 58939166874475) (.empty))) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 267328185148163) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 96577671082505) (.empty)))) (.empty))) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  35319192564596) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 184349861476840) (.empty))))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 62986521811680) (.empty))) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 191495415313340) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 89573008499629) (.empty)))) (.empty))) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  33132662730780) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 169413466025860) (.empty))))
  (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  52465141710215) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 413170471421468) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 91924693850680) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 33716271646172) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 80812555365595) (.empty)))) (.empty))) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 24349343532184)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 80953830422421) (.empty)))) (.empty)))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 16547984764920) (.empty)))
  (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 2348175151495162) (.empty))) (.empty)))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  25189084845326) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 91275490875850) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 133611375545245) (.empty)))) (.empty)))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 15875274224149) (.empty))) (.empty)))) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 38621883019494) (.empty))) (.empty)))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 84722643151026) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 98919625938991) (.empty)))) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  169139103108113) (.empty)))) (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 64527960943893) (.empty)))
  (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  94829235569550) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 122649102773628) (.empty))))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 55224449008375) (.empty)))) (.empty)))) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 220850146799408) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 170434391483781) (.empty))) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 48983923449938)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 179711297048380) (.empty)))) (.empty)))
  (.empty)))))))))

/-- Certificate definition `subTree7Val`. -/
def subTree7Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 17566201369187) (.empty))) (.empty)))) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 35218283525179) (.empty)))
  (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 26204979251588) (.empty)))) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 54718573794854) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 28819708555081) (.empty)))) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.leaf 26420661959386) (.empty)) (.empty)) (.empty))
  (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 46475605564163) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 29884764396090) (.empty)))
  (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 131292825341137) (.empty)))) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 45599393763184)
  (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  87840099371103) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 59500417832985) (.empty)))
  (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 11833641965630) (.empty))) (.empty)))) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 4864432580172) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 68245620434536) (.empty))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 59619561604416) (.empty)))) (.empty)))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 66399699849791) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 310264807211738) (.empty)))) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.leaf 23772404242550) (.empty)) (.empty)) (.empty))
  (.empty))))) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 45502879776215) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.leaf 7604116585740) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 17710503988672) (.empty)) (.empty))
  (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 67438987232963) (.empty)))) (.empty)))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 43383174868435)
  (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 15981705702170) (.empty))) (.empty))) (.empty)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  8981926131784) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 36582375489014) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 26312011233418)
  (.empty)))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 28570598143680) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  72241812790007) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.leaf 45084104853761) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 23885143785899)
  (.empty)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 28627995745354) (.empty)))) (.empty))))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 118949687942867) (.empty)))) (.empty)))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 26835173040237) (.empty)))
  (.empty))) (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 15383336719512) (.empty))) (.empty)))) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  35417367880480) (.empty)))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 122269733881216) (.empty)))) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 39857097583993) (.empty))
  (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 24394640067516) (.empty))) (.empty)))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 13416592006355) (.empty))
  (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 45591901250913) (.empty)))) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  18548418609371) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 30134951512458) (.empty))) (.empty))) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 15308272377983) (.empty))) (.empty)))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 13307283615275) (.empty))) (.empty)))) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  31598443339012) (.empty)))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 31293615136626) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 30255666390998) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 40638500297129) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  32028819006579) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 33789891903102) (.empty))))
  (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 84469885302422) (.empty)))) (.empty)))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 13972348039170)
  (.empty))) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 43981603219650) (.empty))) (.empty)))) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 17755815792415)
  (.empty))) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 33376966363199) (.empty)))) (.empty)))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  39884450691593) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.leaf 14787495795144) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  1965434886225) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  19770569659778) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 32407483432915) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 56875154045437) (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 28243093367213) (.empty))) (.empty)))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 20420204457659)
  (.empty))) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 21562140762702) (.empty))) (.empty))))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  12661726105328) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  2941317944100) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 19950290564073) (.empty)))) (.empty))))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  43456534224060) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 34725974398710) (.empty))))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 30473908001579)
  (.empty)) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.leaf 27441019736367) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 66027013074688)
  (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 4345600039875) (.empty)))) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  316076304408139) (.empty)))) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 9959638141818) (.empty))) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 20542777170888) (.empty))) (.empty)))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  41035395681034) (.empty)))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 41678805731101) (.empty)))) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 20707796063292) (.empty))
  (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 20731828475045) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 22828154309118) (.empty))
  (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 67624194695648) (.empty)))) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  20388785419990) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 27020376752816) (.empty))) (.empty))) (.empty)))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 25406856362235) (.empty))) (.empty)))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 19167386786988) (.empty))) (.empty))))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 17109878705160) (.empty)))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.leaf 89933191391625) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 43684785825156) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 16117030734484) (.empty)) (.empty)) (.empty)) (.empty)))))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.leaf 62577977887975) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 138383643821615) (.empty))) (.empty)))) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  101056304142456) (.empty)))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 130877473294944) (.empty))))
  (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 18535696183364) (.empty))) (.empty))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  14160238116451) (.empty))) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 54894255505663) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.leaf 18932104449845) (.empty)) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  19593872673834) (.empty)))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 341645452773064) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 90770260530108) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 11449196384429) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  15227805428938) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 17634465581198) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  39374261796351) (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 53706590968568) (.empty))) (.empty)))) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 30356676334518) (.empty)))
  (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 7675416386967) (.empty))) (.empty)))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 19375272040715) (.empty))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 15595609471454) (.empty)))) (.empty)))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 63739390113558) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 46532896702647) (.empty)))) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.leaf 16849837736336) (.empty)) (.empty)) (.empty))
  (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 49055062389860) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  54013678797192) (.empty)))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 499311887309200) (.empty)))) (.empty))))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 8827809714346) (.empty))) (.empty))) (.empty))))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 31821482444081)
  (.empty))) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 22049379940177) (.empty)))) (.empty)))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  93153032774091) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.leaf 22315913985575) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  10481112573390) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 25163190753277)
  (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 38085612567356) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 140489983814806) (.empty))) (.empty)))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 7009672221086) (.empty))) (.empty)))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 97960095970912) (.empty)))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.leaf 58008011523112) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 79964372803081) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 211127521463648) (.empty)) (.empty)) (.empty)) (.empty)))))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.leaf 49672750738020) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 28003868985078)
  (.empty)))) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 97037675605351) (.empty)))) (.empty)))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  15050844558981) (.empty))) (.empty))) (.empty))))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 31933695561235) (.empty)))
  (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 17077801705519) (.empty)))) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 71212645356248)
  (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  13121743638076) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 12912519678434)
  (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.leaf 11502507636861) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 24039584973064)
  (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 41246772126972) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 11273383389165) (.empty))) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 11731169379546) (.empty))) (.empty)))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.leaf 22851556121311) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 33971974027410) (.empty)))) (.empty)))) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.leaf 81584951805098) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 67459490452515) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 45215859676721) (.empty)) (.empty)) (.empty)) (.empty)))))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 12665859539386) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node
  (.leaf 84148693166664) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 21278027281876) (.empty)) (.empty)) (.empty)) (.empty)))))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 60631950647771) (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 226136006955544) (.empty))) (.empty))))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  7699334131724) (.empty))) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.leaf 214041147768265) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 40625074228917) (.empty))) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 30903311319884) (.empty)))) (.empty))))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 63514103655713) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 27439276670788) (.empty)) (.empty)) (.empty)) (.empty)))))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.leaf 29891472671700) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 11076625290294)
  (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  38197237780520) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 48197793218418)
  (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 58893103207216) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 10755689277193) (.empty))) (.empty)))
  (.empty))))))))))

/-- Certificate definition `subTree8Val`. -/
def subTree8Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 19765788951684) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 81338894683867) (.empty)))) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 18370895331317) (.empty)) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  13243351052548) (.empty))) (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 31499509957092) (.empty))))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  12574227831265) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 9225202360371) (.empty))) (.empty))))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 13663933712172)
  (.empty)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 47287453858582) (.empty))))
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 169597897440000) (.empty)))) (.empty)))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  54454357180747) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 598883986998910) (.empty))) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 43045797676710)
  (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 13924616595188) (.empty))) (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 17342980535391)
  (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 37612321880230) (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.leaf 789381915091066) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 20282882987186)
  (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 41483533965056) (.empty)))) (.empty)))) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 135192780605268) (.empty)))) (.empty))))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 31277064297316) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 34330942699599) (.empty))) (.empty)))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  20166957859717) (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 10751758525983) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 17052341553128)
  (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.leaf 24737294099979) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 80228493722900) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  20086171341195) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 85562283519537) (.empty))))
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 16765289805744) (.empty))) (.empty)))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 25373845366764) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 54055828740293) (.empty)))) (.empty))))) (.empty)) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 60075124695215)
  (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 144649765779351) (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 13722278642504) (.empty))) (.empty))) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 29116283267105) (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 21596272731739) (.empty))) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 15732178590934)
  (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 51392116298380) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  52243393976761) (.empty)))) (.empty)))) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 21394603562013)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 124311308538668) (.empty)))) (.empty)))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  57264987283008) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 21419255875558) (.empty))) (.empty))))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 89178775032766) (.empty)))) (.empty)))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 65889560159023) (.empty))) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 10995696274629) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 17242565471432) (.empty)) (.empty)) (.empty)) (.empty)))))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.leaf 28003373981336) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 44146512469945) (.empty))))
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 11736232462825) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 97528263605358) (.empty)))) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 90524946620596) (.empty)) (.empty)) (.empty)) (.empty))))))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  25711378128676) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 52341009649464) (.empty)))) (.empty)))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 11493201016369) (.empty))) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 6685541750634) (.empty))) (.empty)))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 66228472941236) (.empty))))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  20809700383166) (.empty))) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.leaf 31789101519387) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 60615683404900) (.empty)))) (.empty)))) (.empty)))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  9993062305593) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 869819324771913) (.empty))))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  30182264592214) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 23973120193503)
  (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 21686793606399) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 7866872193235) (.empty)))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 14761718429109) (.empty)))) (.empty)))) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 62775927470295) (.empty))) (.empty)))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  34051062486534) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 16784827665095) (.empty)) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  29791234360858) (.empty)))) (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 11654311567034) (.empty)))
  (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  16259376871268) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  50718899785072) (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 19149516721002) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 14385675100254)
  (.empty))) (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 438313258553379) (.empty)))) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 39282105648911) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 96741703988246) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 32096416623938) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 109446956293697) (.empty)))) (.empty)))) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 41485619295480) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  46501494267438) (.empty)))) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 29537642129181) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  29972430424356) (.empty))) (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 60984845625380) (.empty))))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  23177843071596) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 19848669590132) (.empty))) (.empty))))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 27197188040988)
  (.empty)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.leaf 118331107377009) (.empty)) (.empty))
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 23432541535605) (.empty)))) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 199500403502320) (.empty)))) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 98863053371660) (.empty)) (.empty)) (.empty)) (.empty))))))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  80391289969438) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 36530889884610) (.empty)))) (.empty)))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 24300900032157) (.empty))) (.empty)))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 37512106414543) (.empty)))) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 50440677894674) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.leaf 124772831390833) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.leaf 67193863225558) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 174983199059131) (.empty)))) (.empty)))) (.empty)))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 147007625417550) (.empty)))) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 61268954214087) (.empty)) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  200032556555635) (.empty))) (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 25474332012482) (.empty))))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  12780925242658) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 9794893720742) (.empty))) (.empty))))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 110938522509452)
  (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 409451887129726) (.empty))) (.empty)))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  61599482338050) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 32717616488077) (.empty)) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  48589420043404) (.empty)))) (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 24155565914772) (.empty)))
  (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  52640070740702) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  37341060725776) (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 28157365960930) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 40986025525045)
  (.empty))) (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 75610643709888) (.empty)))) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 57988587655363) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 25046153391979) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 62022632624217) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 99547638099670) (.empty)))) (.empty)))) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.leaf 60616634405014) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 90962552030539)
  (.empty)))) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.leaf 83790548333244) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 41750945349380) (.empty)))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 40198560282303) (.empty)))) (.empty)))) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 17066163603283) (.empty))) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 35695475808852) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 35511548235027) (.empty)) (.empty)) (.empty)) (.empty)))))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.leaf 40978333715603) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 27397661809718) (.empty))))
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 75651639325557) (.empty))) (.empty)))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 14607452494889) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 126761656717271) (.empty)))) (.empty))))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 582561601189050) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 46196064419373) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 163739431172931) (.empty)))) (.empty)))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 22345293335706) (.empty)))
  (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 47278608608592) (.empty)))) (.empty)))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 42512126689143) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 18747451892523) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 298604602516286) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 30075022193196) (.empty)))) (.empty)))) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 1262381826922702) (.empty)))) (.empty))))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 73247349301498) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 95335577506279) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 77518597047483) (.empty)))) (.empty)))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 46348919934800) (.empty)))
  (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 21603916716232) (.empty)))) (.empty)))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 68813948043354) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.leaf 106832555724140) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.leaf 35298351048687) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 24902663948820) (.empty)))) (.empty)))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 18339366708677)
  (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.leaf 29225084362392) (.empty)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  27916699655026) (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 81094922142639) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 27998452627672)
  (.empty))) (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 91120080451513) (.empty)))) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 20215513443249) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 33935585054387) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 44911999854723) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 44962026717081) (.empty)))) (.empty)))) (.empty))))))))

/-- Certificate definition `subTree9Val`. -/
def subTree9Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 9880451004339) (.empty))) (.empty))) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 22566733507596)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 26677074285267) (.empty)))) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 13250300689638) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 47756127905513) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 17249136208332) (.empty))) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 164617994498556) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 121122601132524) (.empty))) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 95055447357403) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  12901398523010) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.leaf 16828920676999) (.empty)) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 19164706813825) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 50043328797818) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 14373307129946) (.empty))) (.empty))) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 22851739197438) (.empty))) (.empty))) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 17413331693562)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 20744017330008) (.empty)))) (.empty))))) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 30677633330045)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 51456282989477) (.empty)))) (.empty))))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  40969240290395) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 13061373074211) (.empty))) (.empty))) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 18389074557223) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 46798134240692) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 14340981300577) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 29405266493042) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  77465744574707) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 38630743648765) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 148288732921716) (.empty)))) (.empty))))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.leaf 37460681068882) (.empty)) (.empty)) (.empty)))
  (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 31082777349662) (.empty)))) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 25487246550698) (.empty)))
  (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 28516955861974) (.empty))) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  29027763432655) (.empty))) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 34223779780864) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 39756532173552) (.empty)))) (.empty))))) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 24841595735769) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 28763660634448) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 36070516289098) (.empty))) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  100985992116101) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 85703033510424) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 10737477098006)
  (.empty))) (.empty))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  13983150136621) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.leaf 40929336356116) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  21044178322268) (.empty)))) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 26248217479640) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 127724702134525)
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 13784382110988) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 32177154566317)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 30248094772274) (.empty)))) (.empty))))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 24844403789255) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 16283500527168) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 32766907526726) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  22655281127702) (.empty))) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  15635159917654) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 16471153339365) (.empty))) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  54741267783517) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 32913865874506) (.empty)))) (.empty)))))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 19898153246212) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 35936231386006) (.empty)))) (.empty)))))
  (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  36204681490064) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 23561130618156) (.empty)))) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 14857457376073) (.empty)))
  (.empty))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 14714274342035) (.empty)))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 19851017164942) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 54458786513053)
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 27512207906900) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 21042342764138)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 25724580192404) (.empty)))) (.empty))))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 21241860024080) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 18075941783682) (.empty)))) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 41193684272529) (.empty)))
  (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 23838216059491) (.empty))) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 57647009890851)
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 19102449090001) (.empty))) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 30390469631173) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 57474691863566) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 12249682639960) (.empty))) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 18787780742888) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 33654231299669) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 31523842390214)
  (.empty))) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.leaf 18105490394298) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  39458999964447) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 19611665126282) (.empty))) (.empty))) (.empty)) (.empty)) (.empty))))))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 7507003380942) (.empty))) (.empty))) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 79026720922096) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 40945414242720) (.empty)))) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 21027305432291) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 209744933690188) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 16143013069118) (.empty))) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 36987292452096) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 47839444750414) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 19795594197878)
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf
  13267427338377) (.empty)) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 18944101812067) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 20641633012806) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 45031435695316) (.empty))) (.empty))) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 9834455142366) (.empty))) (.empty))) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 15046072428930)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 15773007758606) (.empty)))) (.empty))))) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 34922051770198)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 126260361787998) (.empty)))) (.empty))))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  22405473785006) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 8652133331404) (.empty))) (.empty))) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 8560654954399) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 131562289832964) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 8901683260348) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 31060415298817) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  57927689933732) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 14083835709556) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 39415611120838) (.empty)))) (.empty))))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  13923282767636) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 70318971820991) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 18842960248577) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 120905716486425) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 91952421036187) (.empty))) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 25020888410304) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 21941138513938) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  24566494116971) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 81630298981209) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 54103542232884) (.empty)))) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 22965486110002) (.empty))) (.empty))) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 34153683734610) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 189563938721580) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 7163023880818)
  (.empty))) (.empty))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  60550390144091) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.leaf 30033871672807) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  33867371912245) (.empty)))) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 9582155206278) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 38812752135659)
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 25901170819448) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 25555376515424)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 53808883969566) (.empty)))) (.empty))))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 118950753855500) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 32555581499206) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 47824548450004) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  18743397999138) (.empty))) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  10431052937906) (.empty))) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 94505828910016) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 60159638787884) (.empty)))) (.empty))))) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 11532875703740) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 65408221018457) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 101428249815270) (.empty))) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  75593773743475) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 27227182922614) (.empty)))) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 6657573736002) (.empty)))
  (.empty))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 25810941656815) (.empty)))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 11543695125238) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 18019810007929)
  (.empty)))) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 13243851319292) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 29895074802355)
  (.empty)))) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 14974483640996) (.empty)))) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 11292996355557) (.empty)))
  (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 27252117070244) (.empty))) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 161352679228755)
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 10191688914431) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.leaf 25878269858432) (.empty)) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 60304771406185) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 255042654000673) (.empty)))) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 14243341405568) (.empty))) (.empty))) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.leaf 10086246443762) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 74749727638001) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  60763079528283) (.empty))) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 21203654554490) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 59736624562095) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 15701335543982) (.empty))) (.empty))) (.empty)) (.empty))
  (.empty))))))))

end Papers.arxiv_2110_07264

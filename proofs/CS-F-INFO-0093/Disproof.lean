import Boundless.Problems.Curated.BinarySidonSpaceHalfDimension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Nat.Bitwise

/-!
Refutation of `Goal` at `k = 5`: no field with `2^10` elements contains a `5`-dimensional binary
Sidon space.

* A root `β` of `X^10 + X^3 + 1` exists in every field `F` with `2^10` elements (via `AdjoinRoot`,
  which is shown to be a field with `2^10` elements, and uniqueness of finite fields).
* `psi β : ℕ → F` reads a code `n < 1024` as `Σ bit_i(n) β^i`; it is a bijection onto `F`, additive
  for `xor` and multiplicative for the table multiplication `mulC` (log/antilog tables, checked by
  `decide`).
* A Sidon space is normalized (scaling and a Frobenius power) so that it contains `1` and the
  representative of the smallest pair class occurring in it; the resulting code set satisfies `Good`.
* An exhaustive search over greedy bases, evaluated by the kernel in many small theorems, shows that
  no `Good` set exists.
-/

namespace BRSidon

/-- exponent table of the class of `x` in `F_2[x]/(x^10+x^3+1)`, 2046 entries of 10 bits -/
def EX : Nat := 597410897072314551808333026308513396920477955721218048417759727388258105470324131416179154458326457128420885760755785703504684956741267928475869478349289795151196712711064215515599054330103014078009863146243853923112129304032162310470210461334320412486270759734766364927111551755537067471866204154659648982357611734304144297847118765057100188210673193549355814237244055982689449324113892712719295652173706341931216755532706722593863852029212499613128098335976374887752962928609926790131178385845799440926645831603919216351464685813374497079063925038778107534385814018871305234032158107034553166413585260628833300316398602156771661730968318249545941047155052705809396674905767220923295429022028093402141759630787964094608279268550714726935534571695959700580328007805897386322718028247003583127179757750063356765751035063926740638608649753938856652195543258342758320594948497082187918288268806035078906676442797920967763272433531111131008792715579858032616229630283417766536791795128480049334935281683575041323755339869249775630635246124267204236330216962179069191252979675629049641585958948350960598563492973056821158103000513254667864740067362937910261260471657063007849797291474406444058171027351511090926338533734137516641312548805189280912081726998885904951672010304136674739588363697709302724074200270623001604813011907096112666153039835632595830273532975975308837088801950793573908246737256908937921399069201153251444868304520205681817856649027098927020863032261631183644180129482639970230619594610253687098448298215884325639665444503454330995305147326035229560127336922988400327112987250991488863913987842891196030956625444206426752734282590977993487803090236133694673265366977954496740790050870509882316652800381836540760218485422829791972975481139350780911848057517357378520292400523650481151333670116066425438820017647004020792516677236353783071196302371369602032190607394325945218372527230994509729104893377558372457891551289247924928754911925919132689877845608140191928235378993382780217831797395173150640301077729657652975632169836890651913216588716006990930390035027756175584922056350291807641967423409149877151521856642893382549504332992563874290306075404971543773877652239670122774308191418461625021872529614529858231314719910536328197293637329998071049952856533384085653275289533393782730684137840937433236552758030753265594171288587397051600727130155978469852692945897394792402407573252780276604886227981224273984302327681278131311022510338504022285540128568926840228845660207435845032455422454751149980145268851769307959242489958099174992653539614431543750550229704456514483479813089448793688444943930572631810189030661085016130318866307187530749753802658945183909880929562386197787068244875153209128451612685186049410852204035992514520272744455248471920059551209849814631578998736657502847258210747100567804137640756994064182978102275540715591938889058953710145752481635756902263678595351335478486515965888810028665397938474667624454564159919351893821018142270045033665877119659687466804980346423435480785756737916760808393758837340618321414008502717400044770780953672514670596527249905027621006133696919226610733034228112568415539452004835638648576285298691838140020781725784820181894174282458027500217918602177734685638498228298778418722907404593571265648358573571221935976161218193187421885327589693068149769587886952886781633873912450447505015132621669735674166464875060995478216752396562344467905462326816169694152266490008577087349803422996177619598443399219078110625164260003615569489817569274047839538886133974860858861310676797203577560521058409635991056342401976216004727899919541144766711510945131104398802814699086789929551129616921945690134157333095023339496903383890903456889114001390985247343307203095537040802403857416181206342229436804747083927983178188384138716002436428856903287660811385435696549171476987165416922616288927508433346308420399970269232452266950302766432230746728746776868332465193810704909090100571077446642734803350990024332360995790635226658585712132453694951977264933235094773483987689844431097130653959688981790705715458510511137885029411910712963018514766853507933861430476337566360950367723534790756003105209900776801620216566424159318983613229137029446912323389852161972038351294643514591690156755382920913960585882388488147459711245687485775555572903802237872144657122306765525385855584128623910634814356065967631788199397357613502963701014956760295033775650659857699002297554959989451735808716835056324156787096293061378494322172118507226300511875538389539676199329035529017089760207347772127161987368875273790060858956520284933851167656433122299084314775334631975447802238549869108961104115546612809437842172104511065849284733200293879499050428476741912277824276713537932573602533605766304560205578570946009031177461891231370336424204261553637932656353705275945585916829364621331520901814556061091947278964790235726046321117525126064576407070178475045887002438963027297815561321338170229153491873052488767388932304344331779627755468181630187140659012876888020594794952410595819181954524984110809544482700458780419808917020205498111301042076870930577172018736453950533167576698900549768564671794522532446097665510706710666737819700696435807377361516455228964763304157480607807134786272166993877694821560511947475868038801349014336646980665605759290865202892004580309422678842901757626498775040304477232527797119291420617832159463551661934992316094468820586315268202767218221088717781938137861313519766486500905357734140609264594019047625755276413765808227107211432406815078062371513114119279735457512908033630326060207130479025196328260064581608891820783102259026046770760488007152075699501261671487113075581903036948197868958753313007445555228271106124199140324882714797471569060620810604184612505746255773740771964845093567065731964115924750872497527399298770624519786143340604536986013675050518080615979499591477809810604580986344655002860989063590845270831149632192652640766570280427285778082413817028540727622213767347629866403609640784315207695392620540403306195730722355530331778298878038856213592731794537929377201111894103236139774053066127061747941944542743689939918651123097496375527425
/-- discrete logarithm table -/
def LG : Nat := 32676313810132282587335190416012640835162842861250625863033035241603158993881332222898349308058649339728883632269307387096105388442994805573800031132395782993548655089462061974204000620306269399557216573569185191754648648189719213438729893318247266026281606555730441727296064022406281767902119341152583316872886209483772192952537030808418558222367629793839655103469303393485098414041726827614296377943808755848345994569963798387651405985133484146058231818607094001360094837695497019427306859077991540779971925915471752916000437251001775955038127488197693873681578877841143858135934525815086912075140703671518014206075162497444832041054992337462526690014281684979968305799993164786776510693390887750012322706507484585717238916760263551645024713261417430240810520403776851298826733216828522438267743179083588753215343430487368287126122698242123313839272683731551266032115100218465463914842202570119123564600431539084299292784083537789367702612535335951776464480271278096212094710708642666176816369568044266587008844886076369169389529210810164469806563244307878615377540530235136350548297621441072683219232281124591403821615908635523253462310727587407234061075819764568034050814790997036680775385103876151309649829273220200285186585381970000888191120714267571436247954532913999532233402710645069066960559502249252691036629971970747147152135066844835780467475157338629074385073274559995009739262317657363431034782871253725056448165670339583066045245809347447468923246200195856953341153272865008664722387222223925996645776404538523066014982400008336623003275574650438101588234543189723768651496102467300930598495148857235871731445960576510765839087581296960064752633188578222144931096114824568137170055824442734681442932643674507672129157762895454167645164877042194029618957998095350914123302594502260880329535834954394885527679139630723726590293197965509664033997956738051487599530500898552659243779691000911024916691812810800576536979767137943474598137191807823532089731607954923497081637517188344307059316714257226478080908840814851168565404106526295614284173270335202011241730570840934200394790676552419349086380536185578092169829805807708208648328001236182822778189962540459132016077209412972815001638370327928031048756401656290915940774674309436423901566991471631809653000685160950275560948701017199197158251035774835141279754240791340488375518928042245844671402585665139620209192417881967894823129223220901240951012903318121142272143540114277107924458685134252331282687399700076448260872971141017318678347464471294487737319297367871833789171230973078911707400212989147108638303857437227328688935600332590427987521005996724948805682263141103348835793777916923102342848109832550063854113024529905682060537746216540746325974190781741417804425104679783970718162048362368882081534596476862529954637452533292665040291214869113832105181062318964626173823447690397539062700411868468638604976218848528849411791594754732083869233836715330225319415855822253272988502476927383161894022024871590338045190873319251093861341794454223508176810393302358614208510197420949411532348282317737552773120
/-- pair-class table (5 bits) -/
def CL : Nat := 96831819418940860255910423236477418088246088984106719633118187255924242397967975827036988157371346687052667429108069429834659828840363941882909816297801279051666025052747282665533780622048477218294245468110023508476280186957946567325331468290092558544334513264373796565341444787215858951724361352945046764410854212446433119193208833621412799418395223530217338580937797410141229793348890570223505809105667669147589010900591253137217666067526553526805421660515264436583865157100897576997754942862902806599487783937039591632264823273535779857774904068380622942208277062691066160110248783016611485779690115836658944376182180425003872847501085557078856817925576674976141803054194692593954296676359898641831695209936574518761342488536772484035271490260023323376543277599379700335293498132027859644893760637870257772056177491946238695322907553779702101885759853684089861060627092950156052377468373450775020839066663690670577563064507750373493160317702723886705687478560896398439538666804282988691794440343033514140957851107994704651626929683804562525869810735916919889924007100100226180694894032030282516230531054036338954360490552391934935758990712139953760443603006867502125805998315817970170887024414085280942322106793340349795146170696871019635117287671914337135733397220223126339522957371284939370374656638745543610981420835118491257978388970732609231558385849298361292886569042102187435828204321728574118988553776144360613090391455794512265008264956869424924431372337452917413647323953181948484164597915426364779647577440448574881883590070271
/-- class representatives -/
def RP : Nat := 15531708242189494496692981313086566486954171014746081302
/-- normalization scalars and Frobenius exponents -/
def NC : Nat := 5340861076807776882234848999334781937610658800117902721829956052996850356574575436377241958591109336676640205322487921410869334509532747424558389768883334292655673775408824424577401056178301621503654123625964059602792256850736923071918440846334230155458190035580567242237923654137455977060706946881376399431204420625384116281513095319337902577491966868397354171636088834561103743100026540179486430435036634026327491676406934706520599448248229637700777225769230086838104272199527404749580639611479173632806756885378215994805855171968082320914853625297208718078667384359992430393644192769068567830973244659752066357555081107844062689701356621498538595033147117678305787232903407159055553957019269206087852663459125806151766733545066346262289407414807581588556944965727931029006756909291255201329672785558828119725929191152532351074542127013928728414971175563847890665856836263277141972809433900384158434999801581237221533889428095053955528224957193464581252728667742882191702738862358301986749407412897932260749624159401416621248953412478070165348507193780170089093880584260604947941684062762133522665982742042674816707468512343274809694531623198141921976177123633836775180881746098206340346639321833814508884187218951772230478744153354442877048585344824365671850292860674958951813755617449200115562439934786726141000171484568373150684376916497282878841939813356427744276999530237579262569078293767150172504973029685250527428519461509981963622737722240702034197821619106668468834393944286414479485485937452623470874118133843835539358729218335362115836007458671736171781076702750542219864239972663430297668960699407679638958788469452227247244178969587312384489606030872255495890026222674774479975448007054320673083546775565932746317717806983226249255348753306820032859214219266842439001951625648740257809141822116177486228007150436810723205521246020363020455149535529327254911923214742280801754035675806094734355000195983673486581453832710505118398079216010743225292819661065218809718576274138825926704849672719386691686454206955684983607102309279831216843358556286328604337668986213297767196965425455448018218254492652206679243934823528180732341874733095933644228395525711156346971972202691207033883911697565027736212954654017715501307742115035305108966952850976318578062997179468397539793726335004389022815321795012281779882831900554382030673564056029711704334684135164488829392971139355013979848586262369490265138647898338960571009235911028524259467954372363472506443877631538395996531307771766562304891289229475608711393760138519973083017261664483860916581891974273340348698060122670451414097691023885617480272433443254662331063807934082250975297714528089195375965986120289378934908745586157665319844049100281199650037193010095302280447496824840675806116923041140005155613637691806475029264819316953829309521901882123551336430452248241497995540202353527789811275994817440346491516218415497284359413524106197277727324270417015915670425032487777497799974267871549667846236456809288372725433997873328493721327553873635158903692189229067105890533913526290072223925415165262324957184000
def NI : Nat := 140066700726363198272693886747484271885339073323265109758696837806730535453771843652403133471617888154371583268381073237722689215729065653821624358174616134733692727718612470253715016183696407298448539955015829619661165402436096976797137271274029817925789763637675229744708921570508432648601163185487267069601529284013838770341360956088262391796858138899434587148907364919020826475398054653822207122324717278492570883331190945024079581222566950482576635137844204678309580699109319503882653061636510242864275934669578727940085053828717765192596439026924775792188033848742496396215607413392938912265199834440994287341046539224315955174467540062576483480133189696032459180319421986682229900529298954630625717158442814912006257542435751654817631247000911700548641090268251025806991247167516959815746293740519774836096137686645734801201255063193206054417214007996451885952835147070896177916109664274752776730629034231903171257343977998737112709108676566493830226531328773015646215668043518454673213052251582467526072537884408684117972696994462003513214802562886124516560599067681627070927914473509137926431888944195732279827846883625915502111706595968455514443131562006228786633634565754638042321718090084722904448543469136148872551792640

def ex (i : Nat) : Nat := (EX >>> (i*10)) &&& 1023
def lg (a : Nat) : Nat := (LG >>> (a*10)) &&& 1023
def cl (a : Nat) : Nat := (CL >>> (a*5)) &&& 31
def rp (j : Nat) : Nat := (RP >>> (j*10)) &&& 1023
def nc (t : Nat) : Nat := (NC >>> (t*10)) &&& 1023
def ni (t : Nat) : Nat := (NI >>> (t*4)) &&& 15

def xt (n : Nat) : Nat := if n < 512 then 2 * n else (2 * n) ^^^ 1033
def mulC (a b : Nat) : Nat := if a = 0 then 0 else if b = 0 then 0 else ex (lg a + lg b)
def divC (b a : Nat) : Nat := ex (lg b + (1023 - lg a))
def sqi : Nat → Nat → Nat
  | 0, t => t
  | i+1, t => sqi i (mulC t t)


def ext (L : List Nat) (v : Nat) : List Nat := L.map (· ^^^ v) ++ L
def canon (L : List Nat) (v : Nat) : Bool := L.all (fun w => decide (v ≤ v ^^^ w))
def slot (M p : Nat) : Nat := (M >>> (p * 21)) &&& 2097151
def searchA (a : Nat) : List Nat → Nat → Sum Nat (Nat × Nat × Nat × Nat)
  | [], M => Sum.inl M
  | b :: bs, M =>
    if b = 0 then searchA a bs M else
    if slot M (mulC a b) = 0 then searchA a bs (M ||| ((a * 1024 + b + 1) <<< (mulC a b * 21)))
    else Sum.inr (a, b, (slot M (mulC a b) - 1) / 1024, (slot M (mulC a b) - 1) % 1024)
def search : List Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | [], _ => none
  | a :: rest, M =>
    if a = 0 then search rest M else
    match searchA a (a :: rest) M with
    | Sum.inl M' => search rest M'
    | Sum.inr q => some q
def verifyQ (L : List Nat) (a b c d : Nat) : Bool :=
  decide (a ∈ L) && decide (b ∈ L) && decide (c ∈ L) && decide (d ∈ L) && a != 0 && b != 0 && c != 0 &&
    d != 0 && mulC a b == mulC c d && !((a == c && b == d) || (a == d && b == c))
def buildA (a : Nat) : List Nat → Nat → Nat
  | [], M => M
  | b :: bs, M => if b = 0 then buildA a bs M else buildA a bs (M ||| ((a * 1024 + b + 1) <<< (mulC a b * 21)))
def buildMap : List Nat → Nat → Nat
  | [], M => M
  | a :: rest, M => if a = 0 then buildMap rest M else buildMap rest (buildA a (a :: rest) M)
def search2 : List Nat → List Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | [], _, _ => none
  | a :: rest, O, M =>
    if a = 0 then search2 rest O M else
    match searchA a (a :: (rest ++ O)) M with
    | Sum.inl M' => search2 rest O M'
    | Sum.inr q => some q
def bits : List Nat → Nat
  | [] => 0
  | z :: zs => bits zs ||| 2 ^ z
def inL (Lb v z : Nat) : Bool := Lb.testBit z || Lb.testBit (z ^^^ v)
def verifyQ2 (Lb v a b c d : Nat) : Bool :=
  inL Lb v a && inL Lb v b && inL Lb v c && inL Lb v d && a != 0 && b != 0 && c != 0 &&
    d != 0 && mulC a b == mulC c d && !((a == c && b == d) || (a == d && b == c))
def sidV2 (L : List Nat) (v M Lb : Nat) : Bool :=
  match search2 (L.map (· ^^^ v)) L M with
  | some (a, b, c, d) => verifyQ2 Lb v a b c d
  | none => false
def clsV (L : List Nat) (J n : Nat) : Bool :=
  (L.take n).any (fun x => L.any (fun y => x != 0 && y != 0 && x != y && decide (cl (divC y x) < J)))
def badB2 (J : Nat) (L : List Nat) (v M Lb : Nat) : Bool :=
  if J = 0 then sidV2 L v M Lb else clsV (ext L v) J L.length || sidV2 L v M Lb
def canonB (B : List Nat) (v : Nat) : Bool := B.all (fun w => decide (v ≤ v ^^^ w))
def upd (B : List Nat) (v : Nat) : List Nat := B.map (fun b => if b ^^^ v < b then b ^^^ v else b) ++ [v]
def hb : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, w => if w.testBit k then k else hb k w
def mask : List Nat → Nat
  | [] => 0
  | w :: ws => if w = 0 then mask ws else mask ws ||| 2 ^ hb 10 w
def gen (m : Nat) : Nat → List Nat
  | 0 => [0]
  | k+1 => gen m k ++ (if m.testBit k then [] else (gen m k).map (· + 2 ^ k))
def cand (B : List Nat) (lo hi : Nat) : List Nat :=
  (gen (mask B) 10).filter (fun v => decide (lo ≤ v) && decide (v < hi))
def lev5A (J : Nat) (L B : List Nat) (M Lb lo hi : Nat) : Bool :=
  (cand B lo hi).all fun v => badB2 J L v M Lb
def lev5B (J : Nat) (L B : List Nat) (lo hi : Nat) : Bool := lev5A J L B (buildMap L 0) (bits L) lo hi
def lev4A (J : Nat) (L B : List Nat) (M Lb lo hi : Nat) : Bool :=
  (cand B lo hi).all fun v => badB2 J L v M Lb || lev5B J (ext L v) (upd B v) (v+1) 1024
def lev4B (J : Nat) (L B : List Nat) (lo hi : Nat) : Bool := lev4A J L B (buildMap L 0) (bits L) lo hi
def lev3A (J : Nat) (L B : List Nat) (M Lb lo hi : Nat) : Bool :=
  (cand B lo hi).all fun v => badB2 J L v M Lb || lev4B J (ext L v) (upd B v) (v+1) 1024
def lev3B (J : Nat) (L B : List Nat) (lo hi : Nat) : Bool := lev3A J L B (buildMap L 0) (bits L) lo hi
def W2 (J : Nat) : List Nat := ext [0, 1] (rp J)
def B2 (J : Nat) : List Nat := [rp J, 1]

theorem w2_all : (List.range 19).all (fun J => decide (W2 J).Nodup &&
    (W2 J).all (fun a => (W2 J).all (fun b => decide ((a ^^^ b) ∈ W2 J))) && decide (2 ≤ rp J) &&
    decide (rp J < 1024)) = true := by decide +kernel

theorem ex_zero : ex 0 = 1 := by decide +kernel
theorem ex_1023 : ex 1023 = 1 := by decide +kernel
theorem ex_succ_all : (List.range 2045).all (fun i => ex (i+1) == xt (ex i)) = true := by decide +kernel
theorem ex_lt_all : (List.range 2046).all (fun i => decide (ex i < 1024)) = true := by decide +kernel
theorem ex_lg_all : (List.range' 1 1023).all (fun a => ex (lg a) == a && decide (lg a < 1023)) = true := by
  decide +kernel
theorem cl_sq_all : (List.range 1024).all (fun t => cl (mulC t t) == cl t) = true := by decide +kernel
theorem norm_all : (List.range' 2 1022).all (fun t => !decide (cl t < 19) ||
    (let a := nc t; let b := mulC (nc t) (sqi (ni t) t); let r := rp (cl t);
      a != 0 && (a == 1 || b == 1 || (a ^^^ b) == 1) && (a == r || b == r || (a ^^^ b) == r))) = true := by
  decide +kernel
theorem xt_lt_all : (List.range 1024).all (fun n => decide (xt n < 1024)) = true := by decide +kernel
theorem omega_all : (List.range' 2 1022).all (fun t => decide (cl t < 19) || (mulC t t ^^^ t) == 1) = true := by
  decide +kernel

end BRSidon

namespace BRSidon

theorem ex_succ (i : Nat) (h : i < 2045) : ex (i+1) = xt (ex i) := by
  have := List.all_eq_true.mp ex_succ_all i (List.mem_range.mpr h)
  simpa using this
theorem ex_lt (i : Nat) : ex i < 1024 := by
  unfold ex; have := Nat.and_le_right (n := EX >>> (i*10)) (m := 1023); omega
theorem ex_lg (a : Nat) (h1 : 1 ≤ a) (h2 : a < 1024) : ex (lg a) = a ∧ lg a < 1023 := by
  have := List.all_eq_true.mp ex_lg_all a (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simpa using this
theorem xt_lt (n : Nat) (h : n < 1024) : xt n < 1024 := by
  have := List.all_eq_true.mp xt_lt_all n (List.mem_range.mpr h)
  simpa using this
theorem mulC_lt (a b : Nat) : mulC a b < 1024 := by
  unfold mulC
  split
  · omega
  split
  · omega
  exact ex_lt _
theorem sqi_lt (i t : Nat) (h : t < 1024) : sqi i t < 1024 := by
  induction i generalizing t with
  | zero => simpa [sqi] using h
  | succ i ih => simp only [sqi]; exact ih _ (mulC_lt _ _)

section generic
variable {A : Type*} [CommRing A] (α : A)

/-- the code map: bit `i` of `n` contributes `α ^ i` -/
noncomputable def psi (n : Nat) : A := ∑ i ∈ Finset.range 10, if n.testBit i then α ^ i else 0

variable (h2 : (1 : A) + 1 = 0) (hα : α ^ 10 = α ^ 3 + 1)
include h2

theorem add_self' (x : A) : x + x = 0 := by
  calc x + x = x * (1 + 1) := by ring
    _ = 0 := by rw [h2, mul_zero]

theorem neg_eq' (x : A) : -x = x := by
  have := add_self' h2 x
  linear_combination -this

theorem psi_xor (a b : Nat) : psi α (a ^^^ b) = psi α a + psi α b := by
  unfold psi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [add_self' h2]
omit h2 in
theorem psi_zero : psi α 0 = 0 := by simp [psi]
omit h2 in
theorem psi_one : psi α 1 = 1 := by
  simp only [psi, Finset.sum_range_succ, Finset.sum_range_zero]
  simp (config := {decide := true})

omit h2 in
theorem psi_two_mul (n : Nat) :
    psi α (2 * n) + (if n.testBit 9 then α ^ 10 else 0) = α * psi α n := by
  unfold psi
  rw [Finset.sum_range_succ' _ 9, Finset.mul_sum, Finset.sum_range_succ _ 9]
  have h0 : (2 * n).testBit 0 = false := by
    rw [Nat.testBit_zero]; simp
  have hs : ∀ i, (2 * n).testBit (i + 1) = n.testBit i := by
    intro i; rw [Nat.testBit_succ, Nat.mul_div_cancel_left n (by norm_num)]
  simp only [h0, hs, Bool.false_eq_true, ↓reduceIte, add_zero, mul_ite, mul_zero, ← pow_succ']

include hα in
theorem psi_xt (n : Nat) (hn : n < 1024) : psi α (xt n) = α * psi α n := by
  rw [← psi_two_mul]
  unfold xt
  split
  · have : n.testBit 9 = false := Nat.testBit_lt_two_pow (by norm_num; omega)
    simp [this]
  · have : n.testBit 9 = true := by
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 ^ 9 + m := ⟨n - 512, by omega⟩
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]; rfl
    rw [psi_xor α h2]
    have h1033 : psi α 1033 = 1 + α ^ 3 := by
      simp only [psi, Finset.sum_range_succ, Finset.sum_range_zero]
      simp (config := {decide := true})
    rw [h1033, this]
    simp only [↓reduceIte]
    rw [hα]
    ring

include hα in
theorem psi_ex (i : Nat) (hi : i < 2046) : psi α (ex i) = α ^ i := by
  induction i with
  | zero => rw [ex_zero, psi_one, pow_zero]
  | succ i ih =>
    rw [ex_succ i (by omega), psi_xt α h2 hα _ (ex_lt i), ih (by omega), pow_succ, mul_comm]

include hα in
theorem alpha_1023 : α ^ 1023 = 1 := by
  rw [← psi_ex α h2 hα 1023 (by norm_num), ex_1023, psi_one]

include hα in
theorem psi_pos (a : Nat) (h1 : 1 ≤ a) (h2' : a < 1024) : psi α a = α ^ lg a := by
  obtain ⟨he, hl⟩ := ex_lg a h1 h2'
  conv_lhs => rw [← he]
  exact psi_ex α h2 hα _ (by omega)

include hα in
theorem psi_mul (a b : Nat) (ha : a < 1024) (hb : b < 1024) :
    psi α (mulC a b) = psi α a * psi α b := by
  unfold mulC
  by_cases h0 : a = 0
  · subst h0; simp [psi_zero]
  by_cases h1 : b = 0
  · subst h1; simp [psi_zero]
  simp only [h0, h1, ↓reduceIte]
  rw [psi_pos α h2 hα a (by omega) ha, psi_pos α h2 hα b (by omega) hb]
  have la := (ex_lg a (by omega) ha).2
  have lb := (ex_lg b (by omega) hb).2
  rw [psi_ex α h2 hα _ (by omega), pow_add]

include hα in
theorem psi_div (a b : Nat) (ha1 : a ≠ 0) (ha : a < 1024) (hb1 : b ≠ 0) (hb : b < 1024) :
    psi α (divC b a) * psi α a = psi α b := by
  unfold divC
  have la := (ex_lg a (by omega) ha).2
  have lb := (ex_lg b (by omega) hb).2
  rw [psi_ex α h2 hα _ (by omega), psi_pos α h2 hα a (by omega) ha, psi_pos α h2 hα b (by omega) hb,
    ← pow_add]
  rw [show lg b + (1023 - lg a) + lg a = lg b + 1023 by omega, pow_add, alpha_1023 α h2 hα, mul_one]

omit h2 in
theorem divC_lt (a b : Nat) : divC b a < 1024 := by
  unfold divC
  exact ex_lt _

include hα in
theorem psi_sqi (i t : Nat) (ht : t < 1024) : psi α (sqi i t) = psi α t ^ (2 ^ i) := by
  induction i generalizing t with
  | zero => simp [sqi]
  | succ i ih =>
    simp only [sqi]
    rw [ih _ (mulC_lt _ _), psi_mul α h2 hα _ _ ht ht, ← sq, ← pow_mul, ← pow_succ']

include hα in
theorem alpha_unit : IsUnit α := by
  refine isUnit_iff_exists_inv.mpr ⟨α ^ 1022, ?_⟩
  rw [← pow_succ', alpha_1023 α h2 hα]

include hα in
theorem psi_ne_zero [Nontrivial A] (a : Nat) (h1 : a ≠ 0) (h2' : a < 1024) : psi α a ≠ 0 := by
  rw [psi_pos α h2 hα a (by omega) h2']
  exact ((alpha_unit α h2 hα).pow _).ne_zero

include hα in
theorem psi_inj [Nontrivial A] (a b : Nat) (ha : a < 1024) (hb : b < 1024) (h : psi α a = psi α b) :
    a = b := by
  by_contra hne
  have hx : a ^^^ b ≠ 0 := by
    intro h0
    apply hne
    have := congrArg (· ^^^ b) h0
    simpa [Nat.xor_assoc] using this
  have hlt : a ^^^ b < 1024 := Nat.xor_lt_two_pow (n := 10) ha hb
  apply psi_ne_zero α h2 hα _ hx hlt
  rw [psi_xor α h2, h, add_self' h2]

end generic
end BRSidon
namespace BRSidon
open Polynomial

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem exists_root (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hF : Fintype.card F = 2 ^ 10) : ∃ β : F, β ^ 10 = β ^ 3 + 1 := by
  classical
  set f : (ZMod 2)[X] := X ^ 10 + X ^ 3 + 1 with hf
  set α : AdjoinRoot f := AdjoinRoot.root f
  have h2A : (1 : AdjoinRoot f) + 1 = 0 := by
    have : ((1 : ZMod 2) + 1) = 0 := by decide
    have h := congrArg (algebraMap (ZMod 2) (AdjoinRoot f)) this
    simpa using h
  have hαA : α ^ 10 = α ^ 3 + 1 := by
    have h := AdjoinRoot.mk_self (f := f)
    rw [← AdjoinRoot.aeval_eq] at h
    simp only [hf, map_add, map_pow, aeval_X, map_one] at h
    have := neg_eq' h2A (α ^ 3 + 1)
    linear_combination h + this
  have hdeg : f.degree ≠ 0 := by
    have : f.degree = 10 := by rw [hf]; compute_degree!
    rw [this]; decide
  have : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f hdeg
  have surj : ∀ x : AdjoinRoot f, ∃ n, n < 1024 ∧ psi α n = x := by
    intro x
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on with
      | C a =>
        rcases zmod2_cases a with rfl | rfl
        · exact ⟨0, by norm_num, by simp [psi_zero]⟩
        · exact ⟨1, by norm_num, by simp [psi_one]⟩
      | add p q hp hq =>
        obtain ⟨n, hn, hn'⟩ := hp
        obtain ⟨m, hm, hm'⟩ := hq
        refine ⟨n ^^^ m, Nat.xor_lt_two_pow (n := 10) hn hm, ?_⟩
        rw [psi_xor α h2A, hn', hm', map_add]
      | monomial k a h =>
        obtain ⟨n, hn, hn'⟩ := h
        refine ⟨xt n, xt_lt n hn, ?_⟩
        have hm : AdjoinRoot.mk f (C a * X ^ (k + 1)) = AdjoinRoot.mk f (C a * X ^ k) * α := by
          rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
        rw [hm, ← hn', psi_xt α h2A hαA n hn, mul_comm]
  have inj : ∀ a b, a < 1024 → b < 1024 → psi α a = psi α b → a = b :=
    fun a b ha hb h => psi_inj α h2A hαA a b ha hb h
  have hfield : IsField (AdjoinRoot f) := by
    refine ⟨exists_pair_ne _, mul_comm, ?_⟩
    intro x hx
    obtain ⟨n, hn, rfl⟩ := surj x
    have hn0 : n ≠ 0 := by rintro rfl; exact hx (psi_zero α)
    rw [psi_pos α h2A hαA n (by omega) hn]
    obtain ⟨u, hu⟩ := (alpha_unit α h2A hαA).pow (lg n)
    exact ⟨↑u⁻¹, by rw [← hu]; simp⟩
  let _ : Field (AdjoinRoot f) := hfield.toField
  let g : Fin 1024 → AdjoinRoot f := fun n => psi α n.val
  have gbij : Function.Bijective g := by
    refine ⟨fun a b h => Fin.ext (inj a b a.2 b.2 h), fun x => ?_⟩
    obtain ⟨n, hn, h⟩ := surj x
    exact ⟨⟨n, hn⟩, h⟩
  let _ : Fintype (AdjoinRoot f) := Fintype.ofBijective g gbij
  have hcard : Fintype.card (AdjoinRoot f) = Fintype.card F := by
    rw [hF, ← Fintype.card_of_bijective gbij]; simp
  let e := FiniteField.ringEquivOfCardEq hcard
  refine ⟨e α, ?_⟩
  have := congrArg e hαA
  simpa [map_pow, map_add, map_one] using this

end BRSidon
namespace BRSidon

theorem testBit_pow_of_lt {w k : Nat} (h1 : w < 2 ^ (k + 1)) (h2 : w.testBit k = false) : w < 2 ^ k := by
  by_contra h
  obtain ⟨u, rfl⟩ : ∃ u, w = 2 ^ k + u := ⟨w - 2 ^ k, by omega⟩
  have hu : u < 2 ^ k := by rw [Nat.pow_succ] at h1; omega
  rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hu] at h2
  exact absurd h2 (by decide)

theorem hb_spec (k w : Nat) (hw : w ≠ 0) (hk : w < 2 ^ k) :
    w.testBit (hb k w) = true ∧ ∀ j, hb k w < j → w.testBit j = false := by
  induction k with
  | zero => simp at hk; omega
  | succ k ih =>
    simp only [hb]
    split
    · rename_i h
      refine ⟨h, fun j hj => Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) hj))⟩
    · rename_i h
      have h' : w.testBit k = false := by simpa using h
      have hk' := testBit_pow_of_lt hk h'
      obtain ⟨ih1, ih2⟩ := ih hk'
      refine ⟨ih1, fun j hj => ih2 j hj⟩

theorem bit_of_le {v w : Nat} (hw : w ≠ 0) (hw' : w < 1024) (h : v ≤ v ^^^ w) :
    v.testBit (hb 10 w) = false := by
  obtain ⟨h1, h2⟩ := hb_spec 10 w hw (by norm_num; exact hw')
  by_contra hc
  have hc' : v.testBit (hb 10 w) = true := by simpa using hc
  have : v ^^^ w < v := by
    refine Nat.lt_of_testBit (hb 10 w) ?_ hc' ?_
    · rw [Nat.testBit_xor, hc', h1]; rfl
    · intro j hj
      rw [Nat.testBit_xor, h2 j hj]; simp
  omega

theorem mask_spec (B : List Nat) (i : Nat) (h : (mask B).testBit i = true) :
    ∃ w ∈ B, w ≠ 0 ∧ i = hb 10 w := by
  induction B with
  | nil => simp [mask] at h
  | cons w ws ih =>
    simp only [mask] at h
    split at h
    · obtain ⟨u, hu, h1, h2⟩ := ih h
      exact ⟨u, List.mem_cons_of_mem _ hu, h1, h2⟩
    · rename_i hw
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨u, hu, h1, h2⟩ := ih h
        exact ⟨u, List.mem_cons_of_mem _ hu, h1, h2⟩
      · rw [Nat.testBit_two_pow] at h
        exact ⟨w, List.mem_cons_self .., hw, (of_decide_eq_true h).symm⟩

theorem gen_spec (m k v : Nat) (hv : v < 2 ^ k) (hm : ∀ i, m.testBit i = true → v.testBit i = false) :
    v ∈ gen m k := by
  induction k generalizing v with
  | zero =>
    simp at hv; subst hv; simp [gen]
  | succ k ih =>
    simp only [gen, List.mem_append]
    by_cases hlt : v < 2 ^ k
    · exact Or.inl (ih v hlt hm)
    · right
      obtain ⟨u, rfl⟩ : ∃ u, v = 2 ^ k + u := ⟨v - 2 ^ k, by omega⟩
      have hu : u < 2 ^ k := by rw [Nat.pow_succ] at hv; omega
      have hbit : (2 ^ k + u).testBit k = true := by
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hu]; rfl
      have hmk : m.testBit k = false := by
        by_contra hc
        have := hm k (by simpa using hc)
        rw [hbit] at this; exact absurd this (by decide)
      rw [hmk]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map]
      refine ⟨u, ih u hu (fun i hi => ?_), by omega⟩
      have := hm i hi
      by_cases hik : i = k
      · subst hik; rw [hmk] at hi; exact absurd hi (by decide)
      rcases Nat.lt_or_gt_of_ne hik with hik | hik
      · rwa [Nat.testBit_two_pow_add_gt hik] at this
      · exact Nat.testBit_lt_two_pow (lt_trans hu (Nat.pow_lt_pow_right (by norm_num) hik))

theorem cand_mem {L B : List Nat} {v lo hi : Nat} (h : canon L v = true) (hB : ∀ w ∈ B, w ∈ L)
    (hL : ∀ w ∈ L, w < 1024) (hv : v < 1024) (h1 : lo ≤ v) (h2 : v < hi) : v ∈ cand B lo hi := by
  unfold cand
  rw [List.mem_filter]
  refine ⟨gen_spec _ 10 v (by norm_num; exact hv) (fun i hi => ?_), by simp [h1, h2]⟩
  obtain ⟨w, hw, hw0, rfl⟩ := mask_spec B i hi
  apply bit_of_le hw0 (hL w (hB w hw))
  unfold canon at h
  exact of_decide_eq_true (List.all_eq_true.mp h w (hB w hw))

end BRSidon
namespace BRSidon

structure Good (J : Nat) (S : Finset Nat) : Prop where
  lt : ∀ x ∈ S, x < 1024
  xor : ∀ x ∈ S, ∀ y ∈ S, x ^^^ y ∈ S
  zero : 0 ∈ S
  card : S.card = 32
  sid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    mulC a b = mulC c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)
  cls : ∀ x ∈ S, ∀ y ∈ S, x ≠ 0 → y ≠ 0 → x ≠ y → J ≤ cl (divC y x)

theorem mem_ext {L : List Nat} {v z : Nat} : z ∈ ext L v ↔ (∃ w ∈ L, z = w ^^^ v) ∨ z ∈ L := by
  simp only [ext, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨w, hw, rfl⟩ | h)
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr h
  · rintro (⟨w, hw, rfl⟩ | h)
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr h

theorem bits_spec {L : List Nat} {z : Nat} (h : (bits L).testBit z = true) : z ∈ L := by
  induction L with
  | nil => simp [bits] at h
  | cons w ws ih =>
    simp only [bits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · rw [of_decide_eq_true h]; exact List.mem_cons_self ..

theorem inL_spec {L : List Nat} {v z : Nat} (h : inL (bits L) v z = true) : z ∈ ext L v := by
  unfold inL at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact mem_ext.mpr (Or.inr (bits_spec h))
  · exact mem_ext.mpr (Or.inl ⟨z ^^^ v, bits_spec h, by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩)

theorem sidV2_sound {L : List Nat} {v M Lb : Nat} (h : sidV2 L v M Lb = true) :
    ∃ a b c d, verifyQ2 Lb v a b c d = true := by
  unfold sidV2 at h
  split at h
  · exact ⟨_, _, _, _, h⟩
  · exact absurd h (by simp)

theorem sidV2_false {J : Nat} {S : Finset Nat} {L : List Nat} {v : Nat} (M : Nat) (hS : Good J S)
    (hL : ∀ z ∈ ext L v, z ∈ S) : sidV2 L v M (bits L) = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  obtain ⟨a, b, c, d, hv⟩ := sidV2_sound h
  simp only [verifyQ2, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, and_assoc] at hv
  obtain ⟨ha, hb, hc, hd, ha0, hb0, hc0, hd0, hm, hlast⟩ := hv
  rcases hS.sid a (hL a (inL_spec ha)) b (hL b (inL_spec hb)) c (hL c (inL_spec hc))
    d (hL d (inL_spec hd)) ha0 hb0 hc0 hd0 hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hlast

theorem clsV_false {J : Nat} {S : Finset Nat} {L : List Nat} (n : Nat) (hS : Good J S)
    (hL : ∀ z ∈ L, z ∈ S) : clsV L J n = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  unfold clsV at h
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨x, hx, y, hy, ⟨⟨hx0, hy0⟩, hxy⟩, hlt⟩ := h
  have := hS.cls x (hL x (List.mem_of_mem_take hx)) y (hL y hy) hx0 hy0 hxy
  omega

theorem badB2_false {J : Nat} {S : Finset Nat} {L : List Nat} {v : Nat} (M : Nat) (hS : Good J S)
    (hL : ∀ z ∈ ext L v, z ∈ S) : badB2 J L v M (bits L) = false := by
  unfold badB2
  split
  · exact sidV2_false M hS hL
  · rw [clsV_false _ hS hL, sidV2_false M hS hL]; rfl

theorem xor_cancel_right (a v : Nat) : a ^^^ v ^^^ v = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem next {J : Nat} {S : Finset Nat} (hS : Good J S) (L : List Nat) (hLS : ∀ z ∈ L, z ∈ S)
    (hLx : ∀ a ∈ L, ∀ b ∈ L, a ^^^ b ∈ L) (hL0 : 0 ∈ L) (hnd : L.Nodup) (hlen : L.length < 32)
    (lo : Nat) (hlo : ∀ m ∈ S, m ∉ L → lo ≤ m) :
    ∃ v, lo ≤ v ∧ v < 1024 ∧ canon L v = true ∧ (∀ z ∈ ext L v, z ∈ S) ∧
      (∀ a ∈ ext L v, ∀ b ∈ ext L v, a ^^^ b ∈ ext L v) ∧ 0 ∈ ext L v ∧ (ext L v).Nodup ∧
      (ext L v).length = 2 * L.length ∧ (∀ m ∈ S, m ∉ ext L v → v + 1 ≤ m) := by
  classical
  have hex : ∃ m, m ∈ S ∧ m ∉ L := by
    have hc : L.toFinset.card < S.card := by
      rw [List.toFinset_card_of_nodup hnd, hS.card]; exact hlen
    obtain ⟨m, hm, hm'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨m, hm, fun h => hm' (List.mem_toFinset.mpr h)⟩
  have hv : Nat.find hex ∈ S ∧ Nat.find hex ∉ L := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ (m ∈ S ∧ m ∉ L) := fun m hm => Nat.find_min hex hm
  set v := Nat.find hex
  have hvL : v ∈ ext L v := mem_ext.mpr (Or.inl ⟨0, hL0, by simp⟩)
  refine ⟨v, hlo v hv.1 hv.2, hS.lt v hv.1, ?_, ?_, ?_, mem_ext.mpr (Or.inr hL0), ?_, ?_, ?_⟩
  · unfold canon
    rw [List.all_eq_true]
    intro w hw
    rw [decide_eq_true_eq]
    by_contra hlt
    apply hmin _ (Nat.lt_of_not_le hlt)
    refine ⟨hS.xor v hv.1 w (hLS w hw), fun hm => hv.2 ?_⟩
    have := hLx _ hm w hw
    rwa [xor_cancel_right] at this
  · intro z hz
    rcases mem_ext.mp hz with ⟨w, hw, rfl⟩ | hz
    · exact hS.xor _ (hLS w hw) _ hv.1
    · exact hLS z hz
  · intro a ha b hb
    rcases mem_ext.mp ha with ⟨w, hw, rfl⟩ | ha <;> rcases mem_ext.mp hb with ⟨w', hw', rfl⟩ | hb
    · apply mem_ext.mpr; right
      have : w ^^^ v ^^^ (w' ^^^ v) = w ^^^ w' := by
        rw [Nat.xor_comm w' v, ← Nat.xor_assoc, xor_cancel_right]
      rw [this]; exact hLx w hw w' hw'
    · apply mem_ext.mpr; left
      refine ⟨w ^^^ b, hLx w hw b hb, ?_⟩
      rw [Nat.xor_assoc, Nat.xor_comm v b, ← Nat.xor_assoc]
    · apply mem_ext.mpr; left
      refine ⟨a ^^^ w', hLx a ha w' hw', ?_⟩
      rw [Nat.xor_assoc]
    · exact mem_ext.mpr (Or.inr (hLx a ha b hb))
  · unfold ext
    rw [List.nodup_append]
    refine ⟨hnd.map (fun a b h => by simpa [xor_cancel_right] using congrArg (· ^^^ v) h), hnd, ?_⟩
    intro z hz z' hz' hzz
    subst hzz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    apply hv.2
    have := hLx w hw _ hz'
    rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
  · simp [ext]; omega
  · intro m hm hm'
    have h1 : m ∉ L := fun h => hm' (mem_ext.mpr (Or.inr h))
    have h2 : m ≠ v := fun h => hm' (h ▸ hvL)
    have h3 : ¬ m < v := fun h => hmin m h ⟨hm, h1⟩
    omega

theorem upd_sub {L B : List Nat} {v : Nat} (hB : ∀ w ∈ B, w ∈ L) (h0 : 0 ∈ L) :
    ∀ w ∈ upd B v, w ∈ ext L v := by
  intro w hw
  simp only [upd, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with ⟨b, hb, rfl⟩ | rfl
  · split
    · exact mem_ext.mpr (Or.inl ⟨b, hB b hb, rfl⟩)
    · exact mem_ext.mpr (Or.inr (hB b hb))
  · exact mem_ext.mpr (Or.inl ⟨0, h0, by simp⟩)

theorem lev3B_at {J : Nat} {L B : List Nat} {lo hi v : Nat} (h : lev3B J L B lo hi = true)
    (hv : v ∈ cand B lo hi) :
    (badB2 J L v (buildMap L 0) (bits L) || lev4B J (ext L v) (upd B v) (v+1) 1024) = true :=
  List.all_eq_true.mp h v hv
theorem lev4B_at {J : Nat} {L B : List Nat} {lo hi v : Nat} (h : lev4B J L B lo hi = true)
    (hv : v ∈ cand B lo hi) :
    (badB2 J L v (buildMap L 0) (bits L) || lev5B J (ext L v) (upd B v) (v+1) 1024) = true :=
  List.all_eq_true.mp h v hv
theorem lev5B_at {J : Nat} {L B : List Nat} {lo hi v : Nat} (h : lev5B J L B lo hi = true)
    (hv : v ∈ cand B lo hi) : badB2 J L v (buildMap L 0) (bits L) = true :=
  List.all_eq_true.mp h v hv

theorem no_good (J : Nat) (hJ : J < 19) (hcert : lev3B J (W2 J) (B2 J) 2 1024 = true) (S : Finset Nat)
    (hS : Good J S) (h1 : 1 ∈ S) (hr : rp J ∈ S) : False := by
  have hw := List.all_eq_true.mp w2_all J (List.mem_range.mpr hJ)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨hnd, hx⟩, hr2⟩, hr3⟩ := hw
  have hW : ∀ z ∈ W2 J, z ∈ S := by
    intro z hz
    simp only [W2, ext, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [Nat.zero_xor]; exact hr
    · exact hS.xor _ h1 _ hr
    · exact hS.zero
    · exact h1
  have h0W : 0 ∈ W2 J := by simp [W2, ext]
  have h1W : 1 ∈ W2 J := by simp [W2, ext]
  have hlenW : (W2 J).length = 4 := by simp [W2, ext]
  have hB2 : ∀ w ∈ B2 J, w ∈ W2 J := by
    intro w hw
    simp only [B2, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp [W2, ext]
    · exact h1W
  obtain ⟨v3, hv3lo, hv3, hc3, hS3, hx3, h03, hnd3, hl3, hlo3⟩ := next hS (W2 J) hW hx h0W hnd
    (by omega) 2 (fun m hm hm' => by
      have : m ≠ 0 := fun h => hm' (h ▸ h0W)
      have : m ≠ 1 := fun h => hm' (h ▸ h1W)
      omega)
  have hLt : ∀ L : List Nat, (∀ z ∈ L, z ∈ S) → ∀ z ∈ L, z < 1024 := fun L hL z hz => hS.lt z (hL z hz)
  have e3 := lev3B_at hcert (cand_mem hc3 hB2 (hLt _ hW) hv3 hv3lo hv3)
  rw [badB2_false _ hS hS3] at e3
  simp only [Bool.false_or] at e3
  obtain ⟨v4, hv4lo, hv4, hc4, hS4, hx4, h04, hnd4, hl4, hlo4⟩ := next hS _ hS3 hx3 h03 hnd3
    (by omega) (v3 + 1) hlo3
  have e4 := lev4B_at e3 (cand_mem hc4 (upd_sub hB2 h0W) (hLt _ hS3) hv4 hv4lo hv4)
  rw [badB2_false _ hS hS4] at e4
  simp only [Bool.false_or] at e4
  obtain ⟨v5, hv5lo, hv5, hc5, hS5, -, -, -, -, -⟩ := next hS _ hS4 hx4 h04 hnd4
    (by omega) (v4 + 1) hlo4
  have e5 := lev5B_at e4 (cand_mem hc5 (upd_sub (upd_sub hB2 h0W) h03) (hLt _ hS4) hv5 hv5lo hv5)
  rw [badB2_false _ hS hS5] at e5
  simp at e5

end BRSidon
namespace BRSidon
open Boundless.Problems.Curated.BinarySidonSpaceHalfDimension

theorem nc_lt (t : Nat) : nc t < 1024 := by
  unfold nc; have := Nat.and_le_right (n := NC >>> (t*10)) (m := 1023); omega

theorem cl_sqi (i s : Nat) (hs : s < 1024) : cl (sqi i s) = cl s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    simp only [sqi]
    rw [ih _ (mulC_lt _ _)]
    have := List.all_eq_true.mp cl_sq_all s (List.mem_range.mpr hs)
    simpa using this

theorem frob_inj {F : Type} [Field F] [CharP F 2] (i : Nat) (a b : F) (h : a ^ (2 ^ i) = b ^ (2 ^ i)) :
    a = b := by
  have := sub_pow_char_pow (p := 2) a b (n := i)
  rw [h, sub_self] at this
  exact sub_eq_zero.mp (pow_eq_zero_iff (by positivity) |>.mp this)

theorem main_contra (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hF : Fintype.card F = 2 ^ 10) (U : Submodule (ZMod 2) F) (hU : Module.finrank (ZMod 2) U = 5)
    (hSid : IsBinarySidonSpace U) (cert : ∀ J, J < 19 → lev3B J (W2 J) (B2 J) 2 1024 = true) : False := by
  classical
  obtain ⟨β, hβ⟩ := exists_root F hF
  have h2 : (1 : F) + 1 = 0 := by
    have : ((1 : ZMod 2) + 1) = 0 := by decide
    have h := congrArg (algebraMap (ZMod 2) F) this
    simpa using h
  have hchar : CharP F 2 := by
    rw [← Algebra.charP_iff (ZMod 2) F 2]; exact ZMod.charP 2
  have inj := psi_inj β h2 hβ
  have surj : ∀ z : F, ∃ n, n < 1024 ∧ psi β n = z := by
    have himg : (Finset.range 1024).image (psi β) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn, Finset.card_range, hF]
      · norm_num
      · intro a ha b hb h
        exact inj a b (by simpa using ha) (by simpa using hb) h
    intro z
    have : z ∈ (Finset.range 1024).image (psi β) := himg ▸ Finset.mem_univ z
    obtain ⟨n, hn, h⟩ := Finset.mem_image.mp this
    exact ⟨n, Finset.mem_range.mp hn, h⟩
  choose code hcode_lt hcode using surj
  have code_psi : ∀ n, n < 1024 → code (psi β n) = n := fun n hn =>
    inj _ _ (hcode_lt _) hn (hcode _)
  -- the 32 elements of U
  set UF : Finset F := Finset.univ.filter (fun z => z ∈ U) with hUF
  have hUFcard : UF.card = 32 := by
    have h1 : Fintype.card U = 32 := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hU]; norm_num
    rw [← h1, hUF, Fintype.card_subtype]
  have memUF : ∀ z, z ∈ UF ↔ z ∈ U := by intro z; simp [hUF]
  -- a pair of distinct nonzero elements
  have hpair : ∃ x ∈ U, ∃ y ∈ U, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y := by
    have hc : 1 < (UF.erase 0).card := by
      rw [Finset.card_erase_of_mem ((memUF 0).mpr U.zero_mem), hUFcard]; norm_num
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (UF.erase 0).card)
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne hc x
    exact ⟨x, (memUF x).mp (Finset.mem_of_mem_erase hx), y, (memUF y).mp (Finset.mem_of_mem_erase hy),
      Finset.ne_of_mem_erase hx, Finset.ne_of_mem_erase hy, fun h => hyx h.symm⟩
  have hQ : ∃ j, ∃ x ∈ U, ∃ y ∈ U, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ cl (code (y / x)) = j := by
    obtain ⟨x, hx, y, hy, h1, h2, h3⟩ := hpair
    exact ⟨_, x, hx, y, hy, h1, h2, h3, rfl⟩
  obtain ⟨x0, hx0, y0, hy0, hx00, hy00, hxy0, hJ0⟩ := Nat.find_spec hQ
  have hmin : ∀ x ∈ U, ∀ y ∈ U, x ≠ 0 → y ≠ 0 → x ≠ y → Nat.find hQ ≤ cl (code (y / x)) :=
    fun x hx y hy h1 h2' h3 => Nat.find_min' hQ ⟨x, hx, y, hy, h1, h2', h3, rfl⟩
  set J0 := Nat.find hQ
  set t := code (y0 / x0) with ht_def
  have ht : psi β t = y0 / x0 := hcode _
  have htlt : t < 1024 := hcode_lt _
  have ht0 : t ≠ 0 := by
    intro h; rw [h, psi_zero] at ht
    rcases div_eq_zero_iff.mp ht.symm with h | h
    · exact hy00 h
    · exact hx00 h
  have ht1 : t ≠ 1 := by
    intro h; rw [h, psi_one] at ht
    exact hxy0 (by field_simp at ht; exact ht)
  by_cases hJ : J0 < 19
  swap
  · -- the class of `omega`: impossible in a Sidon space
    have hom := List.all_eq_true.mp omega_all t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    have hcl : ¬ cl t < 19 := by rw [← hJ0] at hJ; exact hJ
    simp only [hcl, decide_false, Bool.false_or, beq_iff_eq] at hom
    have hτ : (y0 / x0) ^ 2 + y0 / x0 = 1 := by
      have := congrArg (psi β) hom
      rw [psi_xor β h2, psi_mul β h2 hβ _ _ htlt htlt, psi_one, ht] at this
      rw [← this]; ring
    have hy : y0 = (y0 / x0) * x0 := by field_simp
    have hsum0 : x0 + y0 ≠ 0 := by
      intro h
      apply hxy0
      have := add_self' h2 y0
      linear_combination h - this
    have hprod : x0 * y0 = (x0 + y0) * (x0 + y0) := by
      have h2' : (2 : F) = 0 := by rw [← h2]; norm_num
      rw [hy]
      linear_combination (-(x0 ^ 2)) * hτ + (-(x0 ^ 2)) * h2'
    rcases hSid x0 y0 (x0 + y0) (x0 + y0) hx0 hy0 (U.add_mem hx0 hy0) (U.add_mem hx0 hy0)
      hx00 hy00 hsum0 hsum0 hprod with h | h
    · exact hy00 (by linear_combination -h.1)
    · exact hy00 (by linear_combination -h.1)
  -- normalization
  have hnorm := List.all_eq_true.mp norm_all t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have hclt : cl t < 19 := by rw [← hJ0] at hJ; exact hJ
  simp only [hclt, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.or_eq_true, beq_iff_eq] at hnorm
  obtain ⟨⟨hnc0, hone⟩, hrep⟩ := hnorm
  set c := psi β (nc t) with hc_def
  set i := ni t
  have hc0 : c ≠ 0 := psi_ne_zero β h2 hβ _ hnc0 (nc_lt t)
  let σ : F → F := fun z => c * (z / x0) ^ (2 ^ i)
  have σ_add : ∀ u v, σ (u + v) = σ u + σ v := by
    intro u v
    simp only [σ]
    rw [add_div, add_pow_char_pow, mul_add]
  have σ_zero : σ 0 = 0 := by
    simp only [σ, zero_div]; rw [zero_pow (by positivity), mul_zero]
  have σ_inj : ∀ u v, σ u = σ v → u = v := by
    intro u v h
    simp only [σ] at h
    have h' := frob_inj i _ _ (mul_left_cancel₀ hc0 h)
    field_simp at h'
    exact h'
  have σ_mul : ∀ u v, σ u * σ v = c ^ 2 * (u * v / x0 ^ 2) ^ (2 ^ i) := by
    intro u v
    simp only [σ]
    rw [show u * v / x0 ^ 2 = (u / x0) * (v / x0) by field_simp, mul_pow]
    ring
  have σ_div : ∀ u v, u ≠ 0 → σ v / σ u = (v / u) ^ (2 ^ i) := by
    intro u v hu
    calc σ v / σ u = (v / x0) ^ (2 ^ i) / (u / x0) ^ (2 ^ i) := by
          simp only [σ]; rw [mul_div_mul_left _ _ hc0]
      _ = ((v / x0) / (u / x0)) ^ (2 ^ i) := (div_pow _ _ _).symm
      _ = (v / u) ^ (2 ^ i) := by congr 1; field_simp
  set S : Finset Nat := UF.image (fun u => code (σ u)) with hS_def
  have memS : ∀ n, n ∈ S ↔ ∃ u ∈ U, code (σ u) = n := by
    intro n
    simp only [hS_def, Finset.mem_image, memUF]
  have psiS : ∀ u, psi β (code (σ u)) = σ u := fun u => hcode _
  have hGood : Good J0 S := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, -, rfl⟩ := (memS x).mp hx
      exact hcode_lt _
    · intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := (memS x).mp hx
      obtain ⟨v, hv, rfl⟩ := (memS y).mp hy
      refine (memS _).mpr ⟨u + v, U.add_mem hu hv, ?_⟩
      apply inj _ _ (hcode_lt _) (Nat.xor_lt_two_pow (n := 10) (hcode_lt _) (hcode_lt _))
      rw [psi_xor β h2, psiS, psiS, psiS, σ_add]
    · refine (memS 0).mpr ⟨0, U.zero_mem, ?_⟩
      apply inj _ _ (hcode_lt _) (by norm_num)
      rw [psiS, σ_zero, psi_zero]
    · rw [hS_def, Finset.card_image_of_injOn, hUFcard]
      intro u _ v _ h
      apply σ_inj
      have := congrArg (psi β) h
      simpa [psiS] using this
    · intro a ha b hb c' hc' d hd ha0 hb0 hc0' hd0 hm
      obtain ⟨ua, hua, rfl⟩ := (memS a).mp ha
      obtain ⟨ub, hub, rfl⟩ := (memS b).mp hb
      obtain ⟨uc, huc, rfl⟩ := (memS c').mp hc'
      obtain ⟨ud, hud, rfl⟩ := (memS d).mp hd
      have hnz : ∀ u, code (σ u) ≠ 0 → u ≠ 0 := by
        intro u hu h; apply hu; rw [h, σ_zero]
        apply inj _ _ (hcode_lt _) (by norm_num); rw [hcode, psi_zero]
      have hm' := congrArg (psi β) hm
      rw [psi_mul β h2 hβ _ _ (hcode_lt _) (hcode_lt _), psi_mul β h2 hβ _ _ (hcode_lt _) (hcode_lt _),
        psiS, psiS, psiS, psiS, σ_mul, σ_mul] at hm'
      have hm2 := frob_inj i _ _ (mul_left_cancel₀ (pow_ne_zero 2 hc0) hm')
      have hx2 : x0 ^ 2 ≠ 0 := pow_ne_zero 2 hx00
      rw [div_left_inj₀ hx2] at hm2
      rcases hSid ua ub uc ud hua hub huc hud (hnz _ ha0) (hnz _ hb0) (hnz _ hc0') (hnz _ hd0) hm2 with
        ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · left; rw [h1, h2']; exact ⟨rfl, rfl⟩
      · right; rw [h1, h2']; exact ⟨rfl, rfl⟩
    · intro x hx y hy hx0' hy0' hxy
      obtain ⟨u, hu, rfl⟩ := (memS x).mp hx
      obtain ⟨v, hv, rfl⟩ := (memS y).mp hy
      have hnz : ∀ u, code (σ u) ≠ 0 → u ≠ 0 := by
        intro u hu h; apply hu; rw [h, σ_zero]
        apply inj _ _ (hcode_lt _) (by norm_num); rw [hcode, psi_zero]
      have hu0 := hnz u hx0'
      have hv0 := hnz v hy0'
      have huv : u ≠ v := by rintro rfl; exact hxy rfl
      have key : divC (code (σ v)) (code (σ u)) = sqi i (code (v / u)) := by
        apply inj _ _ (divC_lt _ _) (sqi_lt _ _ (hcode_lt _))
        rw [psi_sqi β h2 hβ _ _ (hcode_lt _), hcode, ← σ_div u v hu0]
        have hd := psi_div β h2 hβ _ _ hx0' (hcode_lt _) hy0' (hcode_lt _)
        rw [psiS, psiS] at hd
        have hσu : σ u ≠ 0 := by
          intro h; apply hx0'; rw [h]; apply inj _ _ (hcode_lt _) (by norm_num); rw [hcode, psi_zero]
        field_simp
        exact hd
      rw [key, cl_sqi _ _ (hcode_lt _)]
      exact hmin u hu v hv hu0 hv0 huv
  -- 1 and the representative lie in S
  have haS : nc t ∈ S := by
    refine (memS _).mpr ⟨x0, hx0, ?_⟩
    apply inj _ _ (hcode_lt _) (nc_lt t)
    rw [psiS]; simp only [σ]; rw [div_self hx00, one_pow, mul_one]
  have hbS : mulC (nc t) (sqi i t) ∈ S := by
    refine (memS _).mpr ⟨y0, hy0, ?_⟩
    apply inj _ _ (hcode_lt _) (mulC_lt _ _)
    rw [psiS, psi_mul β h2 hβ _ _ (nc_lt t) (sqi_lt _ _ htlt), psi_sqi β h2 hβ _ _ htlt, ht]
  have habS := hGood.xor _ haS _ hbS
  have h1S : 1 ∈ S := by
    rcases hone with (h | h) | h
    · rw [← h]; exact haS
    · rw [← h]; exact hbS
    · rw [← h]; exact habS
  have hrS : rp J0 ∈ S := by
    rw [← hJ0]
    rcases hrep with (h | h) | h
    · rw [← h]; exact haS
    · rw [← h]; exact hbS
    · rw [← h]; exact habS
  exact no_good J0 hJ (cert J0 hJ) S hGood h1S hrS

end BRSidon
namespace BRSidon

theorem all_cand_combine {B : List Nat} {p : Nat → Bool} {a b c : Nat} (h1 : (cand B a b).all p = true)
    (h2 : (cand B b c).all p = true) : (cand B a c).all p = true := by
  rw [List.all_eq_true] at *
  intro v hv
  simp only [cand, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hv
  by_cases hvb : v < b
  · exact h1 v (by simp only [cand, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hv.1, hv.2.1, hvb⟩)
  · exact h2 v (by simp only [cand, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hv.1, by omega, hv.2.2⟩)
theorem comb3 {J : Nat} {L B : List Nat} {a b c : Nat} (h1 : lev3B J L B a b = true)
    (h2 : lev3B J L B b c = true) : lev3B J L B a c = true := by
  unfold lev3B lev3A at *; exact all_cand_combine h1 h2
theorem comb4 {J : Nat} {L B : List Nat} {a b c : Nat} (h1 : lev4B J L B a b = true)
    (h2 : lev4B J L B b c = true) : lev4B J L B a c = true := by
  unfold lev4B lev4A at *; exact all_cand_combine h1 h2
theorem single3 {J : Nat} {L B : List Nat} {v : Nat}
    (h : lev4B J (ext L v) (upd B v) (v + 1) 1024 = true) : lev3B J L B v (v + 1) = true := by
  unfold lev3B lev3A
  rw [List.all_eq_true]
  intro x hx
  simp only [cand, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
  have : x = v := by omega
  subst this
  rw [h]; simp

theorem h_0_2_3 : lev4B 0 (ext (W2 0) 2) (upd (B2 0) 2) 3 320 = true := by decide +kernel
theorem h_0_2_320 : lev4B 0 (ext (W2 0) 2) (upd (B2 0) 2) 320 576 = true := by decide +kernel
theorem h_0_2_576 : lev4B 0 (ext (W2 0) 2) (upd (B2 0) 2) 576 904 = true := by decide +kernel
theorem h_0_2_904 : lev4B 0 (ext (W2 0) 2) (upd (B2 0) 2) 904 1024 = true := by decide +kernel
theorem n_0_2 : lev3B 0 (W2 0) (B2 0) 2 3 = true := single3 (comb4 (comb4 (comb4 h_0_2_3 h_0_2_320) h_0_2_576) h_0_2_904)
theorem k_0_3 : lev3B 0 (W2 0) (B2 0) 3 4 = true := by decide +kernel
theorem h_0_4_5 : lev4B 0 (ext (W2 0) 4) (upd (B2 0) 4) 5 264 = true := by decide +kernel
theorem h_0_4_264 : lev4B 0 (ext (W2 0) 4) (upd (B2 0) 4) 264 490 = true := by decide +kernel
theorem h_0_4_490 : lev4B 0 (ext (W2 0) 4) (upd (B2 0) 4) 490 840 = true := by decide +kernel
theorem h_0_4_840 : lev4B 0 (ext (W2 0) 4) (upd (B2 0) 4) 840 1024 = true := by decide +kernel
theorem n_0_4 : lev3B 0 (W2 0) (B2 0) 4 5 = true := single3 (comb4 (comb4 (comb4 h_0_4_5 h_0_4_264) h_0_4_490) h_0_4_840)
theorem k_0_5 : lev3B 0 (W2 0) (B2 0) 5 6 = true := by decide +kernel
theorem h_0_6_7 : lev4B 0 (ext (W2 0) 6) (upd (B2 0) 6) 7 264 = true := by decide +kernel
theorem h_0_6_264 : lev4B 0 (ext (W2 0) 6) (upd (B2 0) 6) 264 384 = true := by decide +kernel
theorem h_0_6_384 : lev4B 0 (ext (W2 0) 6) (upd (B2 0) 6) 384 618 = true := by decide +kernel
theorem h_0_6_618 : lev4B 0 (ext (W2 0) 6) (upd (B2 0) 6) 618 1002 = true := by decide +kernel
theorem h_0_6_1002 : lev4B 0 (ext (W2 0) 6) (upd (B2 0) 6) 1002 1024 = true := by decide +kernel
theorem n_0_6 : lev3B 0 (W2 0) (B2 0) 6 7 = true := single3 (comb4 (comb4 (comb4 (comb4 h_0_6_7 h_0_6_264) h_0_6_384) h_0_6_618) h_0_6_1002)
theorem k_0_7 : lev3B 0 (W2 0) (B2 0) 7 8 = true := by decide +kernel
theorem h_0_8_9 : lev4B 0 (ext (W2 0) 8) (upd (B2 0) 8) 9 256 = true := by decide +kernel
theorem h_0_8_256 : lev4B 0 (ext (W2 0) 8) (upd (B2 0) 8) 256 448 = true := by decide +kernel
theorem h_0_8_448 : lev4B 0 (ext (W2 0) 8) (upd (B2 0) 8) 448 740 = true := by decide +kernel
theorem h_0_8_740 : lev4B 0 (ext (W2 0) 8) (upd (B2 0) 8) 740 1024 = true := by decide +kernel
theorem n_0_8 : lev3B 0 (W2 0) (B2 0) 8 9 = true := single3 (comb4 (comb4 (comb4 h_0_8_9 h_0_8_256) h_0_8_448) h_0_8_740)
theorem k_0_9 : lev3B 0 (W2 0) (B2 0) 9 10 = true := by decide +kernel
theorem h_0_10_11 : lev4B 0 (ext (W2 0) 10) (upd (B2 0) 10) 11 260 = true := by decide +kernel
theorem h_0_10_260 : lev4B 0 (ext (W2 0) 10) (upd (B2 0) 10) 260 390 = true := by decide +kernel
theorem h_0_10_390 : lev4B 0 (ext (W2 0) 10) (upd (B2 0) 10) 390 674 = true := by decide +kernel
theorem h_0_10_674 : lev4B 0 (ext (W2 0) 10) (upd (B2 0) 10) 674 1024 = true := by decide +kernel
theorem n_0_10 : lev3B 0 (W2 0) (B2 0) 10 11 = true := single3 (comb4 (comb4 (comb4 h_0_10_11 h_0_10_260) h_0_10_390) h_0_10_674)
theorem k_0_11 : lev3B 0 (W2 0) (B2 0) 11 12 = true := by decide +kernel
theorem h_0_12_13 : lev4B 0 (ext (W2 0) 12) (upd (B2 0) 12) 13 196 = true := by decide +kernel
theorem h_0_12_196 : lev4B 0 (ext (W2 0) 12) (upd (B2 0) 12) 196 418 = true := by decide +kernel
theorem h_0_12_418 : lev4B 0 (ext (W2 0) 12) (upd (B2 0) 12) 418 704 = true := by decide +kernel
theorem h_0_12_704 : lev4B 0 (ext (W2 0) 12) (upd (B2 0) 12) 704 1024 = true := by decide +kernel
theorem n_0_12 : lev3B 0 (W2 0) (B2 0) 12 13 = true := single3 (comb4 (comb4 (comb4 h_0_12_13 h_0_12_196) h_0_12_418) h_0_12_704)
theorem k_0_13 : lev3B 0 (W2 0) (B2 0) 13 14 = true := by decide +kernel
theorem h_0_14_15 : lev4B 0 (ext (W2 0) 14) (upd (B2 0) 14) 15 288 = true := by decide +kernel
theorem h_0_14_288 : lev4B 0 (ext (W2 0) 14) (upd (B2 0) 14) 288 452 = true := by decide +kernel
theorem h_0_14_452 : lev4B 0 (ext (W2 0) 14) (upd (B2 0) 14) 452 834 = true := by decide +kernel
theorem h_0_14_834 : lev4B 0 (ext (W2 0) 14) (upd (B2 0) 14) 834 1024 = true := by decide +kernel
theorem n_0_14 : lev3B 0 (W2 0) (B2 0) 14 15 = true := single3 (comb4 (comb4 (comb4 h_0_14_15 h_0_14_288) h_0_14_452) h_0_14_834)
theorem k_0_15 : lev3B 0 (W2 0) (B2 0) 15 32 = true := by decide +kernel
theorem h_0_32_33 : lev4B 0 (ext (W2 0) 32) (upd (B2 0) 32) 33 260 = true := by decide +kernel
theorem h_0_32_260 : lev4B 0 (ext (W2 0) 32) (upd (B2 0) 32) 260 460 = true := by decide +kernel
theorem h_0_32_460 : lev4B 0 (ext (W2 0) 32) (upd (B2 0) 32) 460 846 = true := by decide +kernel
theorem h_0_32_846 : lev4B 0 (ext (W2 0) 32) (upd (B2 0) 32) 846 1024 = true := by decide +kernel
theorem n_0_32 : lev3B 0 (W2 0) (B2 0) 32 33 = true := single3 (comb4 (comb4 (comb4 h_0_32_33 h_0_32_260) h_0_32_460) h_0_32_846)
theorem k_0_33 : lev3B 0 (W2 0) (B2 0) 33 34 = true := by decide +kernel
theorem h_0_34_35 : lev4B 0 (ext (W2 0) 34) (upd (B2 0) 34) 35 200 = true := by decide +kernel
theorem h_0_34_200 : lev4B 0 (ext (W2 0) 34) (upd (B2 0) 34) 200 452 = true := by decide +kernel
theorem h_0_34_452 : lev4B 0 (ext (W2 0) 34) (upd (B2 0) 34) 452 770 = true := by decide +kernel
theorem h_0_34_770 : lev4B 0 (ext (W2 0) 34) (upd (B2 0) 34) 770 1024 = true := by decide +kernel
theorem n_0_34 : lev3B 0 (W2 0) (B2 0) 34 35 = true := single3 (comb4 (comb4 (comb4 h_0_34_35 h_0_34_200) h_0_34_452) h_0_34_770)
theorem k_0_35 : lev3B 0 (W2 0) (B2 0) 35 36 = true := by decide +kernel
theorem h_0_36_37 : lev4B 0 (ext (W2 0) 36) (upd (B2 0) 36) 37 198 = true := by decide +kernel
theorem h_0_36_198 : lev4B 0 (ext (W2 0) 36) (upd (B2 0) 36) 198 334 = true := by decide +kernel
theorem h_0_36_334 : lev4B 0 (ext (W2 0) 36) (upd (B2 0) 36) 334 704 = true := by decide +kernel
theorem h_0_36_704 : lev4B 0 (ext (W2 0) 36) (upd (B2 0) 36) 704 1024 = true := by decide +kernel
theorem n_0_36 : lev3B 0 (W2 0) (B2 0) 36 37 = true := single3 (comb4 (comb4 (comb4 h_0_36_37 h_0_36_198) h_0_36_334) h_0_36_704)
theorem k_0_37 : lev3B 0 (W2 0) (B2 0) 37 38 = true := by decide +kernel
theorem h_0_38_39 : lev4B 0 (ext (W2 0) 38) (upd (B2 0) 38) 39 204 = true := by decide +kernel
theorem h_0_38_204 : lev4B 0 (ext (W2 0) 38) (upd (B2 0) 38) 204 396 = true := by decide +kernel
theorem h_0_38_396 : lev4B 0 (ext (W2 0) 38) (upd (B2 0) 38) 396 774 = true := by decide +kernel
theorem h_0_38_774 : lev4B 0 (ext (W2 0) 38) (upd (B2 0) 38) 774 1024 = true := by decide +kernel
theorem n_0_38 : lev3B 0 (W2 0) (B2 0) 38 39 = true := single3 (comb4 (comb4 (comb4 h_0_38_39 h_0_38_204) h_0_38_396) h_0_38_774)
theorem k_0_39 : lev3B 0 (W2 0) (B2 0) 39 40 = true := by decide +kernel
theorem h_0_40_41 : lev4B 0 (ext (W2 0) 40) (upd (B2 0) 40) 41 256 = true := by decide +kernel
theorem h_0_40_256 : lev4B 0 (ext (W2 0) 40) (upd (B2 0) 40) 256 512 = true := by decide +kernel
theorem h_0_40_512 : lev4B 0 (ext (W2 0) 40) (upd (B2 0) 40) 512 908 = true := by decide +kernel
theorem h_0_40_908 : lev4B 0 (ext (W2 0) 40) (upd (B2 0) 40) 908 1024 = true := by decide +kernel
theorem n_0_40 : lev3B 0 (W2 0) (B2 0) 40 41 = true := single3 (comb4 (comb4 (comb4 h_0_40_41 h_0_40_256) h_0_40_512) h_0_40_908)
theorem k_0_41 : lev3B 0 (W2 0) (B2 0) 41 42 = true := by decide +kernel
theorem h_0_42_43 : lev4B 0 (ext (W2 0) 42) (upd (B2 0) 42) 43 264 = true := by decide +kernel
theorem h_0_42_264 : lev4B 0 (ext (W2 0) 42) (upd (B2 0) 42) 264 512 = true := by decide +kernel
theorem h_0_42_512 : lev4B 0 (ext (W2 0) 42) (upd (B2 0) 42) 512 968 = true := by decide +kernel
theorem h_0_42_968 : lev4B 0 (ext (W2 0) 42) (upd (B2 0) 42) 968 1024 = true := by decide +kernel
theorem n_0_42 : lev3B 0 (W2 0) (B2 0) 42 43 = true := single3 (comb4 (comb4 (comb4 h_0_42_43 h_0_42_264) h_0_42_512) h_0_42_968)
theorem k_0_43 : lev3B 0 (W2 0) (B2 0) 43 44 = true := by decide +kernel
theorem h_0_44_45 : lev4B 0 (ext (W2 0) 44) (upd (B2 0) 44) 45 320 = true := by decide +kernel
theorem h_0_44_320 : lev4B 0 (ext (W2 0) 44) (upd (B2 0) 44) 320 524 = true := by decide +kernel
theorem h_0_44_524 : lev4B 0 (ext (W2 0) 44) (upd (B2 0) 44) 524 908 = true := by decide +kernel
theorem h_0_44_908 : lev4B 0 (ext (W2 0) 44) (upd (B2 0) 44) 908 1024 = true := by decide +kernel
theorem n_0_44 : lev3B 0 (W2 0) (B2 0) 44 45 = true := single3 (comb4 (comb4 (comb4 h_0_44_45 h_0_44_320) h_0_44_524) h_0_44_908)
theorem k_0_45 : lev3B 0 (W2 0) (B2 0) 45 46 = true := by decide +kernel
theorem h_0_46_47 : lev4B 0 (ext (W2 0) 46) (upd (B2 0) 46) 47 330 = true := by decide +kernel
theorem h_0_46_330 : lev4B 0 (ext (W2 0) 46) (upd (B2 0) 46) 330 460 = true := by decide +kernel
theorem h_0_46_460 : lev4B 0 (ext (W2 0) 46) (upd (B2 0) 46) 460 896 = true := by decide +kernel
theorem h_0_46_896 : lev4B 0 (ext (W2 0) 46) (upd (B2 0) 46) 896 1024 = true := by decide +kernel
theorem n_0_46 : lev3B 0 (W2 0) (B2 0) 46 47 = true := single3 (comb4 (comb4 (comb4 h_0_46_47 h_0_46_330) h_0_46_460) h_0_46_896)
theorem k_0_47 : lev3B 0 (W2 0) (B2 0) 47 64 = true := by decide +kernel
theorem h_0_64_65 : lev4B 0 (ext (W2 0) 64) (upd (B2 0) 64) 65 292 = true := by decide +kernel
theorem h_0_64_292 : lev4B 0 (ext (W2 0) 64) (upd (B2 0) 64) 292 430 = true := by decide +kernel
theorem h_0_64_430 : lev4B 0 (ext (W2 0) 64) (upd (B2 0) 64) 430 910 = true := by decide +kernel
theorem h_0_64_910 : lev4B 0 (ext (W2 0) 64) (upd (B2 0) 64) 910 1024 = true := by decide +kernel
theorem n_0_64 : lev3B 0 (W2 0) (B2 0) 64 65 = true := single3 (comb4 (comb4 (comb4 h_0_64_65 h_0_64_292) h_0_64_430) h_0_64_910)
theorem k_0_65 : lev3B 0 (W2 0) (B2 0) 65 66 = true := by decide +kernel
theorem h_0_66_67 : lev4B 0 (ext (W2 0) 66) (upd (B2 0) 66) 67 292 = true := by decide +kernel
theorem h_0_66_292 : lev4B 0 (ext (W2 0) 66) (upd (B2 0) 66) 292 520 = true := by decide +kernel
theorem h_0_66_520 : lev4B 0 (ext (W2 0) 66) (upd (B2 0) 66) 520 1024 = true := by decide +kernel
theorem n_0_66 : lev3B 0 (W2 0) (B2 0) 66 67 = true := single3 (comb4 (comb4 h_0_66_67 h_0_66_292) h_0_66_520)
theorem k_0_67 : lev3B 0 (W2 0) (B2 0) 67 68 = true := by decide +kernel
theorem h_0_68_69 : lev4B 0 (ext (W2 0) 68) (upd (B2 0) 68) 69 298 = true := by decide +kernel
theorem h_0_68_298 : lev4B 0 (ext (W2 0) 68) (upd (B2 0) 68) 298 652 = true := by decide +kernel
theorem h_0_68_652 : lev4B 0 (ext (W2 0) 68) (upd (B2 0) 68) 652 1024 = true := by decide +kernel
theorem n_0_68 : lev3B 0 (W2 0) (B2 0) 68 69 = true := single3 (comb4 (comb4 h_0_68_69 h_0_68_298) h_0_68_652)
theorem k_0_69 : lev3B 0 (W2 0) (B2 0) 69 70 = true := by decide +kernel
theorem h_0_70_71 : lev4B 0 (ext (W2 0) 70) (upd (B2 0) 70) 71 264 = true := by decide +kernel
theorem h_0_70_264 : lev4B 0 (ext (W2 0) 70) (upd (B2 0) 70) 264 422 = true := by decide +kernel
theorem h_0_70_422 : lev4B 0 (ext (W2 0) 70) (upd (B2 0) 70) 422 776 = true := by decide +kernel
theorem h_0_70_776 : lev4B 0 (ext (W2 0) 70) (upd (B2 0) 70) 776 1024 = true := by decide +kernel
theorem n_0_70 : lev3B 0 (W2 0) (B2 0) 70 71 = true := single3 (comb4 (comb4 (comb4 h_0_70_71 h_0_70_264) h_0_70_422) h_0_70_776)
theorem k_0_71 : lev3B 0 (W2 0) (B2 0) 71 96 = true := by decide +kernel
theorem h_0_96_97 : lev4B 0 (ext (W2 0) 96) (upd (B2 0) 96) 97 384 = true := by decide +kernel
theorem h_0_96_384 : lev4B 0 (ext (W2 0) 96) (upd (B2 0) 96) 384 644 = true := by decide +kernel
theorem h_0_96_644 : lev4B 0 (ext (W2 0) 96) (upd (B2 0) 96) 644 1024 = true := by decide +kernel
theorem n_0_96 : lev3B 0 (W2 0) (B2 0) 96 97 = true := single3 (comb4 (comb4 h_0_96_97 h_0_96_384) h_0_96_644)
theorem k_0_97 : lev3B 0 (W2 0) (B2 0) 97 98 = true := by decide +kernel
theorem h_0_98_99 : lev4B 0 (ext (W2 0) 98) (upd (B2 0) 98) 99 384 = true := by decide +kernel
theorem h_0_98_384 : lev4B 0 (ext (W2 0) 98) (upd (B2 0) 98) 384 678 = true := by decide +kernel
theorem h_0_98_678 : lev4B 0 (ext (W2 0) 98) (upd (B2 0) 98) 678 1024 = true := by decide +kernel
theorem n_0_98 : lev3B 0 (W2 0) (B2 0) 98 99 = true := single3 (comb4 (comb4 h_0_98_99 h_0_98_384) h_0_98_678)
theorem k_0_99 : lev3B 0 (W2 0) (B2 0) 99 100 = true := by decide +kernel
theorem h_0_100_101 : lev4B 0 (ext (W2 0) 100) (upd (B2 0) 100) 101 174 = true := by decide +kernel
theorem h_0_100_174 : lev4B 0 (ext (W2 0) 100) (upd (B2 0) 100) 174 428 = true := by decide +kernel
theorem h_0_100_428 : lev4B 0 (ext (W2 0) 100) (upd (B2 0) 100) 428 928 = true := by decide +kernel
theorem h_0_100_928 : lev4B 0 (ext (W2 0) 100) (upd (B2 0) 100) 928 1024 = true := by decide +kernel
theorem n_0_100 : lev3B 0 (W2 0) (B2 0) 100 101 = true := single3 (comb4 (comb4 (comb4 h_0_100_101 h_0_100_174) h_0_100_428) h_0_100_928)
theorem k_0_101 : lev3B 0 (W2 0) (B2 0) 101 102 = true := by decide +kernel
theorem h_0_102_103 : lev4B 0 (ext (W2 0) 102) (upd (B2 0) 102) 103 394 = true := by decide +kernel
theorem h_0_102_394 : lev4B 0 (ext (W2 0) 102) (upd (B2 0) 102) 394 550 = true := by decide +kernel
theorem h_0_102_550 : lev4B 0 (ext (W2 0) 102) (upd (B2 0) 102) 550 1024 = true := by decide +kernel
theorem n_0_102 : lev3B 0 (W2 0) (B2 0) 102 103 = true := single3 (comb4 (comb4 h_0_102_103 h_0_102_394) h_0_102_550)
theorem k_0_103 : lev3B 0 (W2 0) (B2 0) 103 104 = true := by decide +kernel
theorem h_0_104_105 : lev4B 0 (ext (W2 0) 104) (upd (B2 0) 104) 105 290 = true := by decide +kernel
theorem h_0_104_290 : lev4B 0 (ext (W2 0) 104) (upd (B2 0) 104) 290 556 = true := by decide +kernel
theorem h_0_104_556 : lev4B 0 (ext (W2 0) 104) (upd (B2 0) 104) 556 1024 = true := by decide +kernel
theorem n_0_104 : lev3B 0 (W2 0) (B2 0) 104 105 = true := single3 (comb4 (comb4 h_0_104_105 h_0_104_290) h_0_104_556)
theorem k_0_105 : lev3B 0 (W2 0) (B2 0) 105 106 = true := by decide +kernel
theorem h_0_106_107 : lev4B 0 (ext (W2 0) 106) (upd (B2 0) 106) 107 270 = true := by decide +kernel
theorem h_0_106_270 : lev4B 0 (ext (W2 0) 106) (upd (B2 0) 106) 270 428 = true := by decide +kernel
theorem h_0_106_428 : lev4B 0 (ext (W2 0) 106) (upd (B2 0) 106) 428 804 = true := by decide +kernel
theorem h_0_106_804 : lev4B 0 (ext (W2 0) 106) (upd (B2 0) 106) 804 1024 = true := by decide +kernel
theorem n_0_106 : lev3B 0 (W2 0) (B2 0) 106 107 = true := single3 (comb4 (comb4 (comb4 h_0_106_107 h_0_106_270) h_0_106_428) h_0_106_804)
theorem k_0_107 : lev3B 0 (W2 0) (B2 0) 107 108 = true := by decide +kernel
theorem h_0_108_109 : lev4B 0 (ext (W2 0) 108) (upd (B2 0) 108) 109 288 = true := by decide +kernel
theorem h_0_108_288 : lev4B 0 (ext (W2 0) 108) (upd (B2 0) 108) 288 430 = true := by decide +kernel
theorem h_0_108_430 : lev4B 0 (ext (W2 0) 108) (upd (B2 0) 108) 430 1024 = true := by decide +kernel
theorem n_0_108 : lev3B 0 (W2 0) (B2 0) 108 109 = true := single3 (comb4 (comb4 h_0_108_109 h_0_108_288) h_0_108_430)
theorem k_0_109 : lev3B 0 (W2 0) (B2 0) 109 128 = true := by decide +kernel
theorem h_0_128_129 : lev4B 0 (ext (W2 0) 128) (upd (B2 0) 128) 129 352 = true := by decide +kernel
theorem h_0_128_352 : lev4B 0 (ext (W2 0) 128) (upd (B2 0) 128) 352 800 = true := by decide +kernel
theorem h_0_128_800 : lev4B 0 (ext (W2 0) 128) (upd (B2 0) 128) 800 1024 = true := by decide +kernel
theorem n_0_128 : lev3B 0 (W2 0) (B2 0) 128 129 = true := single3 (comb4 (comb4 h_0_128_129 h_0_128_352) h_0_128_800)
theorem k_0_129 : lev3B 0 (W2 0) (B2 0) 129 132 = true := by decide +kernel
theorem h_0_132_133 : lev4B 0 (ext (W2 0) 132) (upd (B2 0) 132) 133 366 = true := by decide +kernel
theorem h_0_132_366 : lev4B 0 (ext (W2 0) 132) (upd (B2 0) 132) 366 844 = true := by decide +kernel
theorem h_0_132_844 : lev4B 0 (ext (W2 0) 132) (upd (B2 0) 132) 844 1024 = true := by decide +kernel
theorem n_0_132 : lev3B 0 (W2 0) (B2 0) 132 133 = true := single3 (comb4 (comb4 h_0_132_133 h_0_132_366) h_0_132_844)
theorem k_0_133 : lev3B 0 (W2 0) (B2 0) 133 134 = true := by decide +kernel
theorem h_0_134_135 : lev4B 0 (ext (W2 0) 134) (upd (B2 0) 134) 135 518 = true := by decide +kernel
theorem h_0_134_518 : lev4B 0 (ext (W2 0) 134) (upd (B2 0) 134) 518 838 = true := by decide +kernel
theorem h_0_134_838 : lev4B 0 (ext (W2 0) 134) (upd (B2 0) 134) 838 1024 = true := by decide +kernel
theorem n_0_134 : lev3B 0 (W2 0) (B2 0) 134 135 = true := single3 (comb4 (comb4 h_0_134_135 h_0_134_518) h_0_134_838)
theorem k_0_135 : lev3B 0 (W2 0) (B2 0) 135 136 = true := by decide +kernel
theorem h_0_136_137 : lev4B 0 (ext (W2 0) 136) (upd (B2 0) 136) 137 352 = true := by decide +kernel
theorem h_0_136_352 : lev4B 0 (ext (W2 0) 136) (upd (B2 0) 136) 352 774 = true := by decide +kernel
theorem h_0_136_774 : lev4B 0 (ext (W2 0) 136) (upd (B2 0) 136) 774 1024 = true := by decide +kernel
theorem n_0_136 : lev3B 0 (W2 0) (B2 0) 136 137 = true := single3 (comb4 (comb4 h_0_136_137 h_0_136_352) h_0_136_774)
theorem k_0_137 : lev3B 0 (W2 0) (B2 0) 137 138 = true := by decide +kernel
theorem h_0_138_139 : lev4B 0 (ext (W2 0) 138) (upd (B2 0) 138) 139 352 = true := by decide +kernel
theorem h_0_138_352 : lev4B 0 (ext (W2 0) 138) (upd (B2 0) 138) 352 780 = true := by decide +kernel
theorem h_0_138_780 : lev4B 0 (ext (W2 0) 138) (upd (B2 0) 138) 780 1024 = true := by decide +kernel
theorem n_0_138 : lev3B 0 (W2 0) (B2 0) 138 139 = true := single3 (comb4 (comb4 h_0_138_139 h_0_138_352) h_0_138_780)
theorem k_0_139 : lev3B 0 (W2 0) (B2 0) 139 140 = true := by decide +kernel
theorem h_0_140_141 : lev4B 0 (ext (W2 0) 140) (upd (B2 0) 140) 141 330 = true := by decide +kernel
theorem h_0_140_330 : lev4B 0 (ext (W2 0) 140) (upd (B2 0) 140) 330 774 = true := by decide +kernel
theorem h_0_140_774 : lev4B 0 (ext (W2 0) 140) (upd (B2 0) 140) 774 1024 = true := by decide +kernel
theorem n_0_140 : lev3B 0 (W2 0) (B2 0) 140 141 = true := single3 (comb4 (comb4 h_0_140_141 h_0_140_330) h_0_140_774)
theorem k_0_141 : lev3B 0 (W2 0) (B2 0) 141 142 = true := by decide +kernel
theorem h_0_142_143 : lev4B 0 (ext (W2 0) 142) (upd (B2 0) 142) 143 332 = true := by decide +kernel
theorem h_0_142_332 : lev4B 0 (ext (W2 0) 142) (upd (B2 0) 142) 332 618 = true := by decide +kernel
theorem h_0_142_618 : lev4B 0 (ext (W2 0) 142) (upd (B2 0) 142) 618 1024 = true := by decide +kernel
theorem n_0_142 : lev3B 0 (W2 0) (B2 0) 142 143 = true := single3 (comb4 (comb4 h_0_142_143 h_0_142_332) h_0_142_618)
theorem k_0_143 : lev3B 0 (W2 0) (B2 0) 143 160 = true := by decide +kernel
theorem h_0_160_161 : lev4B 0 (ext (W2 0) 160) (upd (B2 0) 160) 161 332 = true := by decide +kernel
theorem h_0_160_332 : lev4B 0 (ext (W2 0) 160) (upd (B2 0) 160) 332 802 = true := by decide +kernel
theorem h_0_160_802 : lev4B 0 (ext (W2 0) 160) (upd (B2 0) 160) 802 1024 = true := by decide +kernel
theorem n_0_160 : lev3B 0 (W2 0) (B2 0) 160 161 = true := single3 (comb4 (comb4 h_0_160_161 h_0_160_332) h_0_160_802)
theorem k_0_161 : lev3B 0 (W2 0) (B2 0) 161 162 = true := by decide +kernel
theorem h_0_162_163 : lev4B 0 (ext (W2 0) 162) (upd (B2 0) 162) 163 364 = true := by decide +kernel
theorem h_0_162_364 : lev4B 0 (ext (W2 0) 162) (upd (B2 0) 162) 364 834 = true := by decide +kernel
theorem h_0_162_834 : lev4B 0 (ext (W2 0) 162) (upd (B2 0) 162) 834 1024 = true := by decide +kernel
theorem n_0_162 : lev3B 0 (W2 0) (B2 0) 162 163 = true := single3 (comb4 (comb4 h_0_162_163 h_0_162_364) h_0_162_834)
theorem k_0_163 : lev3B 0 (W2 0) (B2 0) 163 166 = true := by decide +kernel
theorem h_0_166_167 : lev4B 0 (ext (W2 0) 166) (upd (B2 0) 166) 167 524 = true := by decide +kernel
theorem h_0_166_524 : lev4B 0 (ext (W2 0) 166) (upd (B2 0) 166) 524 868 = true := by decide +kernel
theorem h_0_166_868 : lev4B 0 (ext (W2 0) 166) (upd (B2 0) 166) 868 1024 = true := by decide +kernel
theorem n_0_166 : lev3B 0 (W2 0) (B2 0) 166 167 = true := single3 (comb4 (comb4 h_0_166_167 h_0_166_524) h_0_166_868)
theorem k_0_167 : lev3B 0 (W2 0) (B2 0) 167 168 = true := by decide +kernel
theorem h_0_168_169 : lev4B 0 (ext (W2 0) 168) (upd (B2 0) 168) 169 544 = true := by decide +kernel
theorem h_0_168_544 : lev4B 0 (ext (W2 0) 168) (upd (B2 0) 168) 544 832 = true := by decide +kernel
theorem h_0_168_832 : lev4B 0 (ext (W2 0) 168) (upd (B2 0) 168) 832 1024 = true := by decide +kernel
theorem n_0_168 : lev3B 0 (W2 0) (B2 0) 168 169 = true := single3 (comb4 (comb4 h_0_168_169 h_0_168_544) h_0_168_832)
theorem k_0_169 : lev3B 0 (W2 0) (B2 0) 169 170 = true := by decide +kernel
theorem h_0_170_171 : lev4B 0 (ext (W2 0) 170) (upd (B2 0) 170) 171 366 = true := by decide +kernel
theorem h_0_170_366 : lev4B 0 (ext (W2 0) 170) (upd (B2 0) 170) 366 814 = true := by decide +kernel
theorem h_0_170_814 : lev4B 0 (ext (W2 0) 170) (upd (B2 0) 170) 814 1024 = true := by decide +kernel
theorem n_0_170 : lev3B 0 (W2 0) (B2 0) 170 171 = true := single3 (comb4 (comb4 h_0_170_171 h_0_170_366) h_0_170_814)
theorem k_0_171 : lev3B 0 (W2 0) (B2 0) 171 172 = true := by decide +kernel
theorem h_0_172_173 : lev4B 0 (ext (W2 0) 172) (upd (B2 0) 172) 173 334 = true := by decide +kernel
theorem h_0_172_334 : lev4B 0 (ext (W2 0) 172) (upd (B2 0) 172) 334 620 = true := by decide +kernel
theorem h_0_172_620 : lev4B 0 (ext (W2 0) 172) (upd (B2 0) 172) 620 1024 = true := by decide +kernel
theorem n_0_172 : lev3B 0 (W2 0) (B2 0) 172 173 = true := single3 (comb4 (comb4 h_0_172_173 h_0_172_334) h_0_172_620)
theorem k_0_173 : lev3B 0 (W2 0) (B2 0) 173 174 = true := by decide +kernel
theorem h_0_174_175 : lev4B 0 (ext (W2 0) 174) (upd (B2 0) 174) 175 330 = true := by decide +kernel
theorem h_0_174_330 : lev4B 0 (ext (W2 0) 174) (upd (B2 0) 174) 330 774 = true := by decide +kernel
theorem h_0_174_774 : lev4B 0 (ext (W2 0) 174) (upd (B2 0) 174) 774 1024 = true := by decide +kernel
theorem n_0_174 : lev3B 0 (W2 0) (B2 0) 174 175 = true := single3 (comb4 (comb4 h_0_174_175 h_0_174_330) h_0_174_774)
theorem k_0_175 : lev3B 0 (W2 0) (B2 0) 175 192 = true := by decide +kernel
theorem h_0_192_193 : lev4B 0 (ext (W2 0) 192) (upd (B2 0) 192) 193 362 = true := by decide +kernel
theorem h_0_192_362 : lev4B 0 (ext (W2 0) 192) (upd (B2 0) 192) 362 832 = true := by decide +kernel
theorem h_0_192_832 : lev4B 0 (ext (W2 0) 192) (upd (B2 0) 192) 832 1024 = true := by decide +kernel
theorem n_0_192 : lev3B 0 (W2 0) (B2 0) 192 193 = true := single3 (comb4 (comb4 h_0_192_193 h_0_192_362) h_0_192_832)
theorem k_0_193 : lev3B 0 (W2 0) (B2 0) 193 194 = true := by decide +kernel
theorem h_0_194_195 : lev4B 0 (ext (W2 0) 194) (upd (B2 0) 194) 195 326 = true := by decide +kernel
theorem h_0_194_326 : lev4B 0 (ext (W2 0) 194) (upd (B2 0) 194) 326 586 = true := by decide +kernel
theorem h_0_194_586 : lev4B 0 (ext (W2 0) 194) (upd (B2 0) 194) 586 1024 = true := by decide +kernel
theorem n_0_194 : lev3B 0 (W2 0) (B2 0) 194 195 = true := single3 (comb4 (comb4 h_0_194_195 h_0_194_326) h_0_194_586)
theorem k_0_195 : lev3B 0 (W2 0) (B2 0) 195 196 = true := by decide +kernel
theorem h_0_196_197 : lev4B 0 (ext (W2 0) 196) (upd (B2 0) 196) 197 330 = true := by decide +kernel
theorem h_0_196_330 : lev4B 0 (ext (W2 0) 196) (upd (B2 0) 196) 330 588 = true := by decide +kernel
theorem h_0_196_588 : lev4B 0 (ext (W2 0) 196) (upd (B2 0) 196) 588 1024 = true := by decide +kernel
theorem n_0_196 : lev3B 0 (W2 0) (B2 0) 196 197 = true := single3 (comb4 (comb4 h_0_196_197 h_0_196_330) h_0_196_588)
theorem k_0_197 : lev3B 0 (W2 0) (B2 0) 197 198 = true := by decide +kernel
theorem h_0_198_199 : lev4B 0 (ext (W2 0) 198) (upd (B2 0) 198) 199 322 = true := by decide +kernel
theorem h_0_198_322 : lev4B 0 (ext (W2 0) 198) (upd (B2 0) 198) 322 582 = true := by decide +kernel
theorem h_0_198_582 : lev4B 0 (ext (W2 0) 198) (upd (B2 0) 198) 582 1024 = true := by decide +kernel
theorem n_0_198 : lev3B 0 (W2 0) (B2 0) 198 199 = true := single3 (comb4 (comb4 h_0_198_199 h_0_198_322) h_0_198_582)
theorem k_0_199 : lev3B 0 (W2 0) (B2 0) 199 200 = true := by decide +kernel
theorem h_0_200_201 : lev4B 0 (ext (W2 0) 200) (upd (B2 0) 200) 201 328 = true := by decide +kernel
theorem h_0_200_328 : lev4B 0 (ext (W2 0) 200) (upd (B2 0) 200) 328 614 = true := by decide +kernel
theorem h_0_200_614 : lev4B 0 (ext (W2 0) 200) (upd (B2 0) 200) 614 1024 = true := by decide +kernel
theorem n_0_200 : lev3B 0 (W2 0) (B2 0) 200 201 = true := single3 (comb4 (comb4 h_0_200_201 h_0_200_328) h_0_200_614)
theorem k_0_201 : lev3B 0 (W2 0) (B2 0) 201 202 = true := by decide +kernel
theorem h_0_202_203 : lev4B 0 (ext (W2 0) 202) (upd (B2 0) 202) 203 332 = true := by decide +kernel
theorem h_0_202_332 : lev4B 0 (ext (W2 0) 202) (upd (B2 0) 202) 332 780 = true := by decide +kernel
theorem h_0_202_780 : lev4B 0 (ext (W2 0) 202) (upd (B2 0) 202) 780 1024 = true := by decide +kernel
theorem n_0_202 : lev3B 0 (W2 0) (B2 0) 202 203 = true := single3 (comb4 (comb4 h_0_202_203 h_0_202_332) h_0_202_780)
theorem k_0_203 : lev3B 0 (W2 0) (B2 0) 203 204 = true := by decide +kernel
theorem h_0_204_205 : lev4B 0 (ext (W2 0) 204) (upd (B2 0) 204) 205 524 = true := by decide +kernel
theorem h_0_204_524 : lev4B 0 (ext (W2 0) 204) (upd (B2 0) 204) 524 872 = true := by decide +kernel
theorem h_0_204_872 : lev4B 0 (ext (W2 0) 204) (upd (B2 0) 204) 872 1024 = true := by decide +kernel
theorem n_0_204 : lev3B 0 (W2 0) (B2 0) 204 205 = true := single3 (comb4 (comb4 h_0_204_205 h_0_204_524) h_0_204_872)
theorem k_0_205 : lev3B 0 (W2 0) (B2 0) 205 206 = true := by decide +kernel
theorem h_0_206_207 : lev4B 0 (ext (W2 0) 206) (upd (B2 0) 206) 207 330 = true := by decide +kernel
theorem h_0_206_330 : lev4B 0 (ext (W2 0) 206) (upd (B2 0) 206) 330 586 = true := by decide +kernel
theorem h_0_206_586 : lev4B 0 (ext (W2 0) 206) (upd (B2 0) 206) 586 1024 = true := by decide +kernel
theorem n_0_206 : lev3B 0 (W2 0) (B2 0) 206 207 = true := single3 (comb4 (comb4 h_0_206_207 h_0_206_330) h_0_206_586)
theorem k_0_207 : lev3B 0 (W2 0) (B2 0) 207 224 = true := by decide +kernel
theorem h_0_224_225 : lev4B 0 (ext (W2 0) 224) (upd (B2 0) 224) 225 354 = true := by decide +kernel
theorem h_0_224_354 : lev4B 0 (ext (W2 0) 224) (upd (B2 0) 224) 354 778 = true := by decide +kernel
theorem h_0_224_778 : lev4B 0 (ext (W2 0) 224) (upd (B2 0) 224) 778 1024 = true := by decide +kernel
theorem n_0_224 : lev3B 0 (W2 0) (B2 0) 224 225 = true := single3 (comb4 (comb4 h_0_224_225 h_0_224_354) h_0_224_778)
theorem k_0_225 : lev3B 0 (W2 0) (B2 0) 225 226 = true := by decide +kernel
theorem h_0_226_227 : lev4B 0 (ext (W2 0) 226) (upd (B2 0) 226) 227 550 = true := by decide +kernel
theorem h_0_226_550 : lev4B 0 (ext (W2 0) 226) (upd (B2 0) 226) 550 864 = true := by decide +kernel
theorem h_0_226_864 : lev4B 0 (ext (W2 0) 226) (upd (B2 0) 226) 864 1024 = true := by decide +kernel
theorem n_0_226 : lev3B 0 (W2 0) (B2 0) 226 227 = true := single3 (comb4 (comb4 h_0_226_227 h_0_226_550) h_0_226_864)
theorem k_0_227 : lev3B 0 (W2 0) (B2 0) 227 228 = true := by decide +kernel
theorem h_0_228_229 : lev4B 0 (ext (W2 0) 228) (upd (B2 0) 228) 229 352 = true := by decide +kernel
theorem h_0_228_352 : lev4B 0 (ext (W2 0) 228) (upd (B2 0) 228) 352 770 = true := by decide +kernel
theorem h_0_228_770 : lev4B 0 (ext (W2 0) 228) (upd (B2 0) 228) 770 1024 = true := by decide +kernel
theorem n_0_228 : lev3B 0 (W2 0) (B2 0) 228 229 = true := single3 (comb4 (comb4 h_0_228_229 h_0_228_352) h_0_228_770)
theorem k_0_229 : lev3B 0 (W2 0) (B2 0) 229 230 = true := by decide +kernel
theorem h_0_230_231 : lev4B 0 (ext (W2 0) 230) (upd (B2 0) 230) 231 324 = true := by decide +kernel
theorem h_0_230_324 : lev4B 0 (ext (W2 0) 230) (upd (B2 0) 230) 324 584 = true := by decide +kernel
theorem h_0_230_584 : lev4B 0 (ext (W2 0) 230) (upd (B2 0) 230) 584 1024 = true := by decide +kernel
theorem n_0_230 : lev3B 0 (W2 0) (B2 0) 230 231 = true := single3 (comb4 (comb4 h_0_230_231 h_0_230_324) h_0_230_584)
theorem k_0_231 : lev3B 0 (W2 0) (B2 0) 231 234 = true := by decide +kernel
theorem h_0_234_235 : lev4B 0 (ext (W2 0) 234) (upd (B2 0) 234) 235 332 = true := by decide +kernel
theorem h_0_234_332 : lev4B 0 (ext (W2 0) 234) (upd (B2 0) 234) 332 558 = true := by decide +kernel
theorem h_0_234_558 : lev4B 0 (ext (W2 0) 234) (upd (B2 0) 234) 558 876 = true := by decide +kernel
theorem h_0_234_876 : lev4B 0 (ext (W2 0) 234) (upd (B2 0) 234) 876 1024 = true := by decide +kernel
theorem n_0_234 : lev3B 0 (W2 0) (B2 0) 234 235 = true := single3 (comb4 (comb4 (comb4 h_0_234_235 h_0_234_332) h_0_234_558) h_0_234_876)
theorem k_0_235 : lev3B 0 (W2 0) (B2 0) 235 238 = true := by decide +kernel
theorem h_0_238_239 : lev4B 0 (ext (W2 0) 238) (upd (B2 0) 238) 239 520 = true := by decide +kernel
theorem h_0_238_520 : lev4B 0 (ext (W2 0) 238) (upd (B2 0) 238) 520 864 = true := by decide +kernel
theorem h_0_238_864 : lev4B 0 (ext (W2 0) 238) (upd (B2 0) 238) 864 1024 = true := by decide +kernel
theorem n_0_238 : lev3B 0 (W2 0) (B2 0) 238 239 = true := single3 (comb4 (comb4 h_0_238_239 h_0_238_520) h_0_238_864)
theorem k_0_239 : lev3B 0 (W2 0) (B2 0) 239 256 = true := by decide +kernel
theorem h_0_256_257 : lev4B 0 (ext (W2 0) 256) (upd (B2 0) 256) 257 718 = true := by decide +kernel
theorem h_0_256_718 : lev4B 0 (ext (W2 0) 256) (upd (B2 0) 256) 718 1024 = true := by decide +kernel
theorem n_0_256 : lev3B 0 (W2 0) (B2 0) 256 257 = true := single3 (comb4 h_0_256_257 h_0_256_718)
theorem k_0_257 : lev3B 0 (W2 0) (B2 0) 257 262 = true := by decide +kernel
theorem k_0_262 : lev3B 0 (W2 0) (B2 0) 262 264 = true := by decide +kernel
theorem h_0_264_265 : lev4B 0 (ext (W2 0) 264) (upd (B2 0) 264) 265 740 = true := by decide +kernel
theorem h_0_264_740 : lev4B 0 (ext (W2 0) 264) (upd (B2 0) 264) 740 1024 = true := by decide +kernel
theorem n_0_264 : lev3B 0 (W2 0) (B2 0) 264 265 = true := single3 (comb4 h_0_264_265 h_0_264_740)
theorem k_0_265 : lev3B 0 (W2 0) (B2 0) 265 268 = true := by decide +kernel
theorem h_0_268_269 : lev4B 0 (ext (W2 0) 268) (upd (B2 0) 268) 269 712 = true := by decide +kernel
theorem h_0_268_712 : lev4B 0 (ext (W2 0) 268) (upd (B2 0) 268) 712 1024 = true := by decide +kernel
theorem n_0_268 : lev3B 0 (W2 0) (B2 0) 268 269 = true := single3 (comb4 h_0_268_269 h_0_268_712)
theorem k_0_269 : lev3B 0 (W2 0) (B2 0) 269 270 = true := by decide +kernel
theorem h_0_270_271 : lev4B 0 (ext (W2 0) 270) (upd (B2 0) 270) 271 738 = true := by decide +kernel
theorem h_0_270_738 : lev4B 0 (ext (W2 0) 270) (upd (B2 0) 270) 738 1024 = true := by decide +kernel
theorem n_0_270 : lev3B 0 (W2 0) (B2 0) 270 271 = true := single3 (comb4 h_0_270_271 h_0_270_738)
theorem k_0_271 : lev3B 0 (W2 0) (B2 0) 271 288 = true := by decide +kernel
theorem h_0_288_289 : lev4B 0 (ext (W2 0) 288) (upd (B2 0) 288) 289 736 = true := by decide +kernel
theorem h_0_288_736 : lev4B 0 (ext (W2 0) 288) (upd (B2 0) 288) 736 1024 = true := by decide +kernel
theorem n_0_288 : lev3B 0 (W2 0) (B2 0) 288 289 = true := single3 (comb4 h_0_288_289 h_0_288_736)
theorem k_0_289 : lev3B 0 (W2 0) (B2 0) 289 292 = true := by decide +kernel
theorem k_0_292 : lev3B 0 (W2 0) (B2 0) 292 294 = true := by decide +kernel
theorem h_0_294_295 : lev4B 0 (ext (W2 0) 294) (upd (B2 0) 294) 295 748 = true := by decide +kernel
theorem h_0_294_748 : lev4B 0 (ext (W2 0) 294) (upd (B2 0) 294) 748 1024 = true := by decide +kernel
theorem n_0_294 : lev3B 0 (W2 0) (B2 0) 294 295 = true := single3 (comb4 h_0_294_295 h_0_294_748)
theorem k_0_295 : lev3B 0 (W2 0) (B2 0) 295 296 = true := by decide +kernel
theorem h_0_296_297 : lev4B 0 (ext (W2 0) 296) (upd (B2 0) 296) 297 710 = true := by decide +kernel
theorem h_0_296_710 : lev4B 0 (ext (W2 0) 296) (upd (B2 0) 296) 710 1024 = true := by decide +kernel
theorem n_0_296 : lev3B 0 (W2 0) (B2 0) 296 297 = true := single3 (comb4 h_0_296_297 h_0_296_710)
theorem k_0_297 : lev3B 0 (W2 0) (B2 0) 297 298 = true := by decide +kernel
theorem h_0_298_299 : lev4B 0 (ext (W2 0) 298) (upd (B2 0) 298) 299 736 = true := by decide +kernel
theorem h_0_298_736 : lev4B 0 (ext (W2 0) 298) (upd (B2 0) 298) 736 1024 = true := by decide +kernel
theorem n_0_298 : lev3B 0 (W2 0) (B2 0) 298 299 = true := single3 (comb4 h_0_298_299 h_0_298_736)
theorem k_0_299 : lev3B 0 (W2 0) (B2 0) 299 300 = true := by decide +kernel
theorem h_0_300_301 : lev4B 0 (ext (W2 0) 300) (upd (B2 0) 300) 301 710 = true := by decide +kernel
theorem h_0_300_710 : lev4B 0 (ext (W2 0) 300) (upd (B2 0) 300) 710 1024 = true := by decide +kernel
theorem n_0_300 : lev3B 0 (W2 0) (B2 0) 300 301 = true := single3 (comb4 h_0_300_301 h_0_300_710)
theorem k_0_301 : lev3B 0 (W2 0) (B2 0) 301 302 = true := by decide +kernel
theorem h_0_302_303 : lev4B 0 (ext (W2 0) 302) (upd (B2 0) 302) 303 714 = true := by decide +kernel
theorem h_0_302_714 : lev4B 0 (ext (W2 0) 302) (upd (B2 0) 302) 714 1024 = true := by decide +kernel
theorem n_0_302 : lev3B 0 (W2 0) (B2 0) 302 303 = true := single3 (comb4 h_0_302_303 h_0_302_714)
theorem k_0_303 : lev3B 0 (W2 0) (B2 0) 303 322 = true := by decide +kernel
theorem k_0_322 : lev3B 0 (W2 0) (B2 0) 322 324 = true := by decide +kernel
theorem h_0_324_325 : lev4B 0 (ext (W2 0) 324) (upd (B2 0) 324) 325 746 = true := by decide +kernel
theorem h_0_324_746 : lev4B 0 (ext (W2 0) 324) (upd (B2 0) 324) 746 1024 = true := by decide +kernel
theorem n_0_324 : lev3B 0 (W2 0) (B2 0) 324 325 = true := single3 (comb4 h_0_324_325 h_0_324_746)
theorem k_0_325 : lev3B 0 (W2 0) (B2 0) 325 326 = true := by decide +kernel
theorem h_0_326_327 : lev4B 0 (ext (W2 0) 326) (upd (B2 0) 326) 327 712 = true := by decide +kernel
theorem h_0_326_712 : lev4B 0 (ext (W2 0) 326) (upd (B2 0) 326) 712 1024 = true := by decide +kernel
theorem n_0_326 : lev3B 0 (W2 0) (B2 0) 326 327 = true := single3 (comb4 h_0_326_327 h_0_326_712)
theorem k_0_327 : lev3B 0 (W2 0) (B2 0) 327 328 = true := by decide +kernel
theorem h_0_328_329 : lev4B 0 (ext (W2 0) 328) (upd (B2 0) 328) 329 748 = true := by decide +kernel
theorem h_0_328_748 : lev4B 0 (ext (W2 0) 328) (upd (B2 0) 328) 748 1024 = true := by decide +kernel
theorem n_0_328 : lev3B 0 (W2 0) (B2 0) 328 329 = true := single3 (comb4 h_0_328_329 h_0_328_748)
theorem k_0_329 : lev3B 0 (W2 0) (B2 0) 329 330 = true := by decide +kernel
theorem h_0_330_331 : lev4B 0 (ext (W2 0) 330) (upd (B2 0) 330) 331 708 = true := by decide +kernel
theorem h_0_330_708 : lev4B 0 (ext (W2 0) 330) (upd (B2 0) 330) 708 1024 = true := by decide +kernel
theorem n_0_330 : lev3B 0 (W2 0) (B2 0) 330 331 = true := single3 (comb4 h_0_330_331 h_0_330_708)
theorem k_0_331 : lev3B 0 (W2 0) (B2 0) 331 332 = true := by decide +kernel
theorem h_0_332_333 : lev4B 0 (ext (W2 0) 332) (upd (B2 0) 332) 333 1024 = true := by decide +kernel
theorem n_0_332 : lev3B 0 (W2 0) (B2 0) 332 333 = true := single3 h_0_332_333
theorem k_0_333 : lev3B 0 (W2 0) (B2 0) 333 334 = true := by decide +kernel
theorem h_0_334_335 : lev4B 0 (ext (W2 0) 334) (upd (B2 0) 334) 335 718 = true := by decide +kernel
theorem h_0_334_718 : lev4B 0 (ext (W2 0) 334) (upd (B2 0) 334) 718 1024 = true := by decide +kernel
theorem n_0_334 : lev3B 0 (W2 0) (B2 0) 334 335 = true := single3 (comb4 h_0_334_335 h_0_334_718)
theorem k_0_335 : lev3B 0 (W2 0) (B2 0) 335 354 = true := by decide +kernel
theorem h_0_354_355 : lev4B 0 (ext (W2 0) 354) (upd (B2 0) 354) 355 706 = true := by decide +kernel
theorem h_0_354_706 : lev4B 0 (ext (W2 0) 354) (upd (B2 0) 354) 706 1024 = true := by decide +kernel
theorem n_0_354 : lev3B 0 (W2 0) (B2 0) 354 355 = true := single3 (comb4 h_0_354_355 h_0_354_706)
theorem k_0_355 : lev3B 0 (W2 0) (B2 0) 355 356 = true := by decide +kernel
theorem h_0_356_357 : lev4B 0 (ext (W2 0) 356) (upd (B2 0) 356) 357 704 = true := by decide +kernel
theorem h_0_356_704 : lev4B 0 (ext (W2 0) 356) (upd (B2 0) 356) 704 1024 = true := by decide +kernel
theorem n_0_356 : lev3B 0 (W2 0) (B2 0) 356 357 = true := single3 (comb4 h_0_356_357 h_0_356_704)
theorem k_0_357 : lev3B 0 (W2 0) (B2 0) 357 358 = true := by decide +kernel
theorem h_0_358_359 : lev4B 0 (ext (W2 0) 358) (upd (B2 0) 358) 359 704 = true := by decide +kernel
theorem h_0_358_704 : lev4B 0 (ext (W2 0) 358) (upd (B2 0) 358) 704 1024 = true := by decide +kernel
theorem n_0_358 : lev3B 0 (W2 0) (B2 0) 358 359 = true := single3 (comb4 h_0_358_359 h_0_358_704)
theorem k_0_359 : lev3B 0 (W2 0) (B2 0) 359 360 = true := by decide +kernel
theorem h_0_360_361 : lev4B 0 (ext (W2 0) 360) (upd (B2 0) 360) 361 714 = true := by decide +kernel
theorem h_0_360_714 : lev4B 0 (ext (W2 0) 360) (upd (B2 0) 360) 714 1024 = true := by decide +kernel
theorem n_0_360 : lev3B 0 (W2 0) (B2 0) 360 361 = true := single3 (comb4 h_0_360_361 h_0_360_714)
theorem k_0_361 : lev3B 0 (W2 0) (B2 0) 361 362 = true := by decide +kernel
theorem h_0_362_363 : lev4B 0 (ext (W2 0) 362) (upd (B2 0) 362) 363 742 = true := by decide +kernel
theorem h_0_362_742 : lev4B 0 (ext (W2 0) 362) (upd (B2 0) 362) 742 1024 = true := by decide +kernel
theorem n_0_362 : lev3B 0 (W2 0) (B2 0) 362 363 = true := single3 (comb4 h_0_362_363 h_0_362_742)
theorem k_0_363 : lev3B 0 (W2 0) (B2 0) 363 364 = true := by decide +kernel
theorem h_0_364_365 : lev4B 0 (ext (W2 0) 364) (upd (B2 0) 364) 365 738 = true := by decide +kernel
theorem h_0_364_738 : lev4B 0 (ext (W2 0) 364) (upd (B2 0) 364) 738 1024 = true := by decide +kernel
theorem n_0_364 : lev3B 0 (W2 0) (B2 0) 364 365 = true := single3 (comb4 h_0_364_365 h_0_364_738)
theorem k_0_365 : lev3B 0 (W2 0) (B2 0) 365 384 = true := by decide +kernel
theorem h_0_384_385 : lev4B 0 (ext (W2 0) 384) (upd (B2 0) 384) 385 678 = true := by decide +kernel
theorem h_0_384_678 : lev4B 0 (ext (W2 0) 384) (upd (B2 0) 384) 678 1024 = true := by decide +kernel
theorem n_0_384 : lev3B 0 (W2 0) (B2 0) 384 385 = true := single3 (comb4 h_0_384_385 h_0_384_678)
theorem k_0_385 : lev3B 0 (W2 0) (B2 0) 385 386 = true := by decide +kernel
theorem h_0_386_387 : lev4B 0 (ext (W2 0) 386) (upd (B2 0) 386) 387 744 = true := by decide +kernel
theorem h_0_386_744 : lev4B 0 (ext (W2 0) 386) (upd (B2 0) 386) 744 1024 = true := by decide +kernel
theorem n_0_386 : lev3B 0 (W2 0) (B2 0) 386 387 = true := single3 (comb4 h_0_386_387 h_0_386_744)
theorem k_0_387 : lev3B 0 (W2 0) (B2 0) 387 388 = true := by decide +kernel
theorem h_0_388_389 : lev4B 0 (ext (W2 0) 388) (upd (B2 0) 388) 389 684 = true := by decide +kernel
theorem h_0_388_684 : lev4B 0 (ext (W2 0) 388) (upd (B2 0) 388) 684 1024 = true := by decide +kernel
theorem n_0_388 : lev3B 0 (W2 0) (B2 0) 388 389 = true := single3 (comb4 h_0_388_389 h_0_388_684)
theorem k_0_389 : lev3B 0 (W2 0) (B2 0) 389 390 = true := by decide +kernel
theorem h_0_390_391 : lev4B 0 (ext (W2 0) 390) (upd (B2 0) 390) 391 710 = true := by decide +kernel
theorem h_0_390_710 : lev4B 0 (ext (W2 0) 390) (upd (B2 0) 390) 710 1024 = true := by decide +kernel
theorem n_0_390 : lev3B 0 (W2 0) (B2 0) 390 391 = true := single3 (comb4 h_0_390_391 h_0_390_710)
theorem k_0_391 : lev3B 0 (W2 0) (B2 0) 391 392 = true := by decide +kernel
theorem h_0_392_393 : lev4B 0 (ext (W2 0) 392) (upd (B2 0) 392) 393 736 = true := by decide +kernel
theorem h_0_392_736 : lev4B 0 (ext (W2 0) 392) (upd (B2 0) 392) 736 1024 = true := by decide +kernel
theorem n_0_392 : lev3B 0 (W2 0) (B2 0) 392 393 = true := single3 (comb4 h_0_392_393 h_0_392_736)
theorem k_0_393 : lev3B 0 (W2 0) (B2 0) 393 396 = true := by decide +kernel
theorem h_0_396_397 : lev4B 0 (ext (W2 0) 396) (upd (B2 0) 396) 397 684 = true := by decide +kernel
theorem h_0_396_684 : lev4B 0 (ext (W2 0) 396) (upd (B2 0) 396) 684 1024 = true := by decide +kernel
theorem n_0_396 : lev3B 0 (W2 0) (B2 0) 396 397 = true := single3 (comb4 h_0_396_397 h_0_396_684)
theorem k_0_397 : lev3B 0 (W2 0) (B2 0) 397 398 = true := by decide +kernel
theorem h_0_398_399 : lev4B 0 (ext (W2 0) 398) (upd (B2 0) 398) 399 680 = true := by decide +kernel
theorem h_0_398_680 : lev4B 0 (ext (W2 0) 398) (upd (B2 0) 398) 680 1024 = true := by decide +kernel
theorem n_0_398 : lev3B 0 (W2 0) (B2 0) 398 399 = true := single3 (comb4 h_0_398_399 h_0_398_680)
theorem k_0_399 : lev3B 0 (W2 0) (B2 0) 399 418 = true := by decide +kernel
theorem h_0_418_419 : lev4B 0 (ext (W2 0) 418) (upd (B2 0) 418) 419 740 = true := by decide +kernel
theorem h_0_418_740 : lev4B 0 (ext (W2 0) 418) (upd (B2 0) 418) 740 1024 = true := by decide +kernel
theorem n_0_418 : lev3B 0 (W2 0) (B2 0) 418 419 = true := single3 (comb4 h_0_418_419 h_0_418_740)
theorem k_0_419 : lev3B 0 (W2 0) (B2 0) 419 420 = true := by decide +kernel
theorem h_0_420_421 : lev4B 0 (ext (W2 0) 420) (upd (B2 0) 420) 421 684 = true := by decide +kernel
theorem h_0_420_684 : lev4B 0 (ext (W2 0) 420) (upd (B2 0) 420) 684 1024 = true := by decide +kernel
theorem n_0_420 : lev3B 0 (W2 0) (B2 0) 420 421 = true := single3 (comb4 h_0_420_421 h_0_420_684)
theorem k_0_421 : lev3B 0 (W2 0) (B2 0) 421 424 = true := by decide +kernel
theorem h_0_424_425 : lev4B 0 (ext (W2 0) 424) (upd (B2 0) 424) 425 718 = true := by decide +kernel
theorem h_0_424_718 : lev4B 0 (ext (W2 0) 424) (upd (B2 0) 424) 718 1024 = true := by decide +kernel
theorem n_0_424 : lev3B 0 (W2 0) (B2 0) 424 425 = true := single3 (comb4 h_0_424_425 h_0_424_718)
theorem k_0_425 : lev3B 0 (W2 0) (B2 0) 425 426 = true := by decide +kernel
theorem h_0_426_427 : lev4B 0 (ext (W2 0) 426) (upd (B2 0) 426) 427 746 = true := by decide +kernel
theorem h_0_426_746 : lev4B 0 (ext (W2 0) 426) (upd (B2 0) 426) 746 1024 = true := by decide +kernel
theorem n_0_426 : lev3B 0 (W2 0) (B2 0) 426 427 = true := single3 (comb4 h_0_426_427 h_0_426_746)
theorem k_0_427 : lev3B 0 (W2 0) (B2 0) 427 430 = true := by decide +kernel
theorem h_0_430_431 : lev4B 0 (ext (W2 0) 430) (upd (B2 0) 430) 431 740 = true := by decide +kernel
theorem h_0_430_740 : lev4B 0 (ext (W2 0) 430) (upd (B2 0) 430) 740 1024 = true := by decide +kernel
theorem n_0_430 : lev3B 0 (W2 0) (B2 0) 430 431 = true := single3 (comb4 h_0_430_431 h_0_430_740)
theorem k_0_431 : lev3B 0 (W2 0) (B2 0) 431 448 = true := by decide +kernel
theorem h_0_448_449 : lev4B 0 (ext (W2 0) 448) (upd (B2 0) 448) 449 684 = true := by decide +kernel
theorem h_0_448_684 : lev4B 0 (ext (W2 0) 448) (upd (B2 0) 448) 684 1024 = true := by decide +kernel
theorem n_0_448 : lev3B 0 (W2 0) (B2 0) 448 449 = true := single3 (comb4 h_0_448_449 h_0_448_684)
theorem k_0_449 : lev3B 0 (W2 0) (B2 0) 449 450 = true := by decide +kernel
theorem h_0_450_451 : lev4B 0 (ext (W2 0) 450) (upd (B2 0) 450) 451 736 = true := by decide +kernel
theorem h_0_450_736 : lev4B 0 (ext (W2 0) 450) (upd (B2 0) 450) 736 1024 = true := by decide +kernel
theorem n_0_450 : lev3B 0 (W2 0) (B2 0) 450 451 = true := single3 (comb4 h_0_450_451 h_0_450_736)
theorem k_0_451 : lev3B 0 (W2 0) (B2 0) 451 452 = true := by decide +kernel
theorem h_0_452_453 : lev4B 0 (ext (W2 0) 452) (upd (B2 0) 452) 453 684 = true := by decide +kernel
theorem h_0_452_684 : lev4B 0 (ext (W2 0) 452) (upd (B2 0) 452) 684 1024 = true := by decide +kernel
theorem n_0_452 : lev3B 0 (W2 0) (B2 0) 452 453 = true := single3 (comb4 h_0_452_453 h_0_452_684)
theorem k_0_453 : lev3B 0 (W2 0) (B2 0) 453 456 = true := by decide +kernel
theorem h_0_456_457 : lev4B 0 (ext (W2 0) 456) (upd (B2 0) 456) 457 742 = true := by decide +kernel
theorem h_0_456_742 : lev4B 0 (ext (W2 0) 456) (upd (B2 0) 456) 742 1024 = true := by decide +kernel
theorem n_0_456 : lev3B 0 (W2 0) (B2 0) 456 457 = true := single3 (comb4 h_0_456_457 h_0_456_742)
theorem k_0_457 : lev3B 0 (W2 0) (B2 0) 457 458 = true := by decide +kernel
theorem h_0_458_459 : lev4B 0 (ext (W2 0) 458) (upd (B2 0) 458) 459 738 = true := by decide +kernel
theorem h_0_458_738 : lev4B 0 (ext (W2 0) 458) (upd (B2 0) 458) 738 1024 = true := by decide +kernel
theorem n_0_458 : lev3B 0 (W2 0) (B2 0) 458 459 = true := single3 (comb4 h_0_458_459 h_0_458_738)
theorem k_0_459 : lev3B 0 (W2 0) (B2 0) 459 460 = true := by decide +kernel
theorem h_0_460_461 : lev4B 0 (ext (W2 0) 460) (upd (B2 0) 460) 461 714 = true := by decide +kernel
theorem h_0_460_714 : lev4B 0 (ext (W2 0) 460) (upd (B2 0) 460) 714 1024 = true := by decide +kernel
theorem n_0_460 : lev3B 0 (W2 0) (B2 0) 460 461 = true := single3 (comb4 h_0_460_461 h_0_460_714)
theorem k_0_461 : lev3B 0 (W2 0) (B2 0) 461 462 = true := by decide +kernel
theorem h_0_462_463 : lev4B 0 (ext (W2 0) 462) (upd (B2 0) 462) 463 710 = true := by decide +kernel
theorem h_0_462_710 : lev4B 0 (ext (W2 0) 462) (upd (B2 0) 462) 710 1024 = true := by decide +kernel
theorem n_0_462 : lev3B 0 (W2 0) (B2 0) 462 463 = true := single3 (comb4 h_0_462_463 h_0_462_710)
theorem k_0_463 : lev3B 0 (W2 0) (B2 0) 463 480 = true := by decide +kernel
theorem h_0_480_481 : lev4B 0 (ext (W2 0) 480) (upd (B2 0) 480) 481 706 = true := by decide +kernel
theorem h_0_480_706 : lev4B 0 (ext (W2 0) 480) (upd (B2 0) 480) 706 1024 = true := by decide +kernel
theorem n_0_480 : lev3B 0 (W2 0) (B2 0) 480 481 = true := single3 (comb4 h_0_480_481 h_0_480_706)
theorem k_0_481 : lev3B 0 (W2 0) (B2 0) 481 482 = true := by decide +kernel
theorem h_0_482_483 : lev4B 0 (ext (W2 0) 482) (upd (B2 0) 482) 483 716 = true := by decide +kernel
theorem h_0_482_716 : lev4B 0 (ext (W2 0) 482) (upd (B2 0) 482) 716 1024 = true := by decide +kernel
theorem n_0_482 : lev3B 0 (W2 0) (B2 0) 482 483 = true := single3 (comb4 h_0_482_483 h_0_482_716)
theorem k_0_483 : lev3B 0 (W2 0) (B2 0) 483 484 = true := by decide +kernel
theorem h_0_484_485 : lev4B 0 (ext (W2 0) 484) (upd (B2 0) 484) 485 714 = true := by decide +kernel
theorem h_0_484_714 : lev4B 0 (ext (W2 0) 484) (upd (B2 0) 484) 714 1024 = true := by decide +kernel
theorem n_0_484 : lev3B 0 (W2 0) (B2 0) 484 485 = true := single3 (comb4 h_0_484_485 h_0_484_714)
theorem k_0_485 : lev3B 0 (W2 0) (B2 0) 485 486 = true := by decide +kernel
theorem h_0_486_487 : lev4B 0 (ext (W2 0) 486) (upd (B2 0) 486) 487 714 = true := by decide +kernel
theorem h_0_486_714 : lev4B 0 (ext (W2 0) 486) (upd (B2 0) 486) 714 1024 = true := by decide +kernel
theorem n_0_486 : lev3B 0 (W2 0) (B2 0) 486 487 = true := single3 (comb4 h_0_486_487 h_0_486_714)
theorem k_0_487 : lev3B 0 (W2 0) (B2 0) 487 488 = true := by decide +kernel
theorem h_0_488_489 : lev4B 0 (ext (W2 0) 488) (upd (B2 0) 488) 489 676 = true := by decide +kernel
theorem h_0_488_676 : lev4B 0 (ext (W2 0) 488) (upd (B2 0) 488) 676 1024 = true := by decide +kernel
theorem n_0_488 : lev3B 0 (W2 0) (B2 0) 488 489 = true := single3 (comb4 h_0_488_489 h_0_488_676)
theorem k_0_489 : lev3B 0 (W2 0) (B2 0) 489 492 = true := by decide +kernel
theorem h_0_492_493 : lev4B 0 (ext (W2 0) 492) (upd (B2 0) 492) 493 716 = true := by decide +kernel
theorem h_0_492_716 : lev4B 0 (ext (W2 0) 492) (upd (B2 0) 492) 716 1024 = true := by decide +kernel
theorem n_0_492 : lev3B 0 (W2 0) (B2 0) 492 493 = true := single3 (comb4 h_0_492_493 h_0_492_716)
theorem k_0_493 : lev3B 0 (W2 0) (B2 0) 493 494 = true := by decide +kernel
theorem h_0_494_495 : lev4B 0 (ext (W2 0) 494) (upd (B2 0) 494) 495 718 = true := by decide +kernel
theorem h_0_494_718 : lev4B 0 (ext (W2 0) 494) (upd (B2 0) 494) 718 1024 = true := by decide +kernel
theorem n_0_494 : lev3B 0 (W2 0) (B2 0) 494 495 = true := single3 (comb4 h_0_494_495 h_0_494_718)
theorem k_0_495 : lev3B 0 (W2 0) (B2 0) 495 736 = true := by decide +kernel
theorem k_0_736 : lev3B 0 (W2 0) (B2 0) 736 962 = true := by decide +kernel
theorem k_0_962 : lev3B 0 (W2 0) (B2 0) 962 1024 = true := by decide +kernel
theorem certJ_0 : lev3B 0 (W2 0) (B2 0) 2 1024 = true := (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 n_0_2 k_0_3) n_0_4) k_0_5) n_0_6) k_0_7) n_0_8) k_0_9) n_0_10) k_0_11) n_0_12) k_0_13) n_0_14) k_0_15) n_0_32) k_0_33) n_0_34) k_0_35) n_0_36) k_0_37) n_0_38) k_0_39) n_0_40) k_0_41) n_0_42) k_0_43) n_0_44) k_0_45) n_0_46) k_0_47) n_0_64) k_0_65) n_0_66) k_0_67) n_0_68) k_0_69) n_0_70) k_0_71) n_0_96) k_0_97) n_0_98) k_0_99) n_0_100) k_0_101) n_0_102) k_0_103) n_0_104) k_0_105) n_0_106) k_0_107) n_0_108) k_0_109) n_0_128) k_0_129) n_0_132) k_0_133) n_0_134) k_0_135) n_0_136) k_0_137) n_0_138) k_0_139) n_0_140) k_0_141) n_0_142) k_0_143) n_0_160) k_0_161) n_0_162) k_0_163) n_0_166) k_0_167) n_0_168) k_0_169) n_0_170) k_0_171) n_0_172) k_0_173) n_0_174) k_0_175) n_0_192) k_0_193) n_0_194) k_0_195) n_0_196) k_0_197) n_0_198) k_0_199) n_0_200) k_0_201) n_0_202) k_0_203) n_0_204) k_0_205) n_0_206) k_0_207) n_0_224) k_0_225) n_0_226) k_0_227) n_0_228) k_0_229) n_0_230) k_0_231) n_0_234) k_0_235) n_0_238) k_0_239) n_0_256) k_0_257) k_0_262) n_0_264) k_0_265) n_0_268) k_0_269) n_0_270) k_0_271) n_0_288) k_0_289) k_0_292) n_0_294) k_0_295) n_0_296) k_0_297) n_0_298) k_0_299) n_0_300) k_0_301) n_0_302) k_0_303) k_0_322) n_0_324) k_0_325) n_0_326) k_0_327) n_0_328) k_0_329) n_0_330) k_0_331) n_0_332) k_0_333) n_0_334) k_0_335) n_0_354) k_0_355) n_0_356) k_0_357) n_0_358) k_0_359) n_0_360) k_0_361) n_0_362) k_0_363) n_0_364) k_0_365) n_0_384) k_0_385) n_0_386) k_0_387) n_0_388) k_0_389) n_0_390) k_0_391) n_0_392) k_0_393) n_0_396) k_0_397) n_0_398) k_0_399) n_0_418) k_0_419) n_0_420) k_0_421) n_0_424) k_0_425) n_0_426) k_0_427) n_0_430) k_0_431) n_0_448) k_0_449) n_0_450) k_0_451) n_0_452) k_0_453) n_0_456) k_0_457) n_0_458) k_0_459) n_0_460) k_0_461) n_0_462) k_0_463) n_0_480) k_0_481) n_0_482) k_0_483) n_0_484) k_0_485) n_0_486) k_0_487) n_0_488) k_0_489) n_0_492) k_0_493) n_0_494) k_0_495) k_0_736) k_0_962)
theorem h_1_2_3 : lev4B 1 (ext (W2 1) 2) (upd (B2 1) 2) 3 352 = true := by decide +kernel
theorem h_1_2_352 : lev4B 1 (ext (W2 1) 2) (upd (B2 1) 2) 352 864 = true := by decide +kernel
theorem h_1_2_864 : lev4B 1 (ext (W2 1) 2) (upd (B2 1) 2) 864 1024 = true := by decide +kernel
theorem n_1_2 : lev3B 1 (W2 1) (B2 1) 2 3 = true := single3 (comb4 (comb4 h_1_2_3 h_1_2_352) h_1_2_864)
theorem k_1_3 : lev3B 1 (W2 1) (B2 1) 3 6 = true := by decide +kernel
theorem h_1_6_7 : lev4B 1 (ext (W2 1) 6) (upd (B2 1) 6) 7 258 = true := by decide +kernel
theorem h_1_6_258 : lev4B 1 (ext (W2 1) 6) (upd (B2 1) 6) 258 586 = true := by decide +kernel
theorem h_1_6_586 : lev4B 1 (ext (W2 1) 6) (upd (B2 1) 6) 586 1024 = true := by decide +kernel
theorem n_1_6 : lev3B 1 (W2 1) (B2 1) 6 7 = true := single3 (comb4 (comb4 h_1_6_7 h_1_6_258) h_1_6_586)
theorem k_1_7 : lev3B 1 (W2 1) (B2 1) 7 8 = true := by decide +kernel
theorem h_1_8_9 : lev4B 1 (ext (W2 1) 8) (upd (B2 1) 8) 9 614 = true := by decide +kernel
theorem h_1_8_614 : lev4B 1 (ext (W2 1) 8) (upd (B2 1) 8) 614 1024 = true := by decide +kernel
theorem n_1_8 : lev3B 1 (W2 1) (B2 1) 8 9 = true := single3 (comb4 h_1_8_9 h_1_8_614)
theorem k_1_9 : lev3B 1 (W2 1) (B2 1) 9 10 = true := by decide +kernel
theorem h_1_10_11 : lev4B 1 (ext (W2 1) 10) (upd (B2 1) 10) 11 884 = true := by decide +kernel
theorem h_1_10_884 : lev4B 1 (ext (W2 1) 10) (upd (B2 1) 10) 884 1024 = true := by decide +kernel
theorem n_1_10 : lev3B 1 (W2 1) (B2 1) 10 11 = true := single3 (comb4 h_1_10_11 h_1_10_884)
theorem k_1_11 : lev3B 1 (W2 1) (B2 1) 11 12 = true := by decide +kernel
theorem h_1_12_13 : lev4B 1 (ext (W2 1) 12) (upd (B2 1) 12) 13 260 = true := by decide +kernel
theorem h_1_12_260 : lev4B 1 (ext (W2 1) 12) (upd (B2 1) 12) 260 1024 = true := by decide +kernel
theorem n_1_12 : lev3B 1 (W2 1) (B2 1) 12 13 = true := single3 (comb4 h_1_12_13 h_1_12_260)
theorem k_1_13 : lev3B 1 (W2 1) (B2 1) 13 16 = true := by decide +kernel
theorem h_1_16_17 : lev4B 1 (ext (W2 1) 16) (upd (B2 1) 16) 17 780 = true := by decide +kernel
theorem h_1_16_780 : lev4B 1 (ext (W2 1) 16) (upd (B2 1) 16) 780 1024 = true := by decide +kernel
theorem n_1_16 : lev3B 1 (W2 1) (B2 1) 16 17 = true := single3 (comb4 h_1_16_17 h_1_16_780)
theorem k_1_17 : lev3B 1 (W2 1) (B2 1) 17 18 = true := by decide +kernel
theorem h_1_18_19 : lev4B 1 (ext (W2 1) 18) (upd (B2 1) 18) 19 526 = true := by decide +kernel
theorem h_1_18_526 : lev4B 1 (ext (W2 1) 18) (upd (B2 1) 18) 526 1024 = true := by decide +kernel
theorem n_1_18 : lev3B 1 (W2 1) (B2 1) 18 19 = true := single3 (comb4 h_1_18_19 h_1_18_526)
theorem k_1_19 : lev3B 1 (W2 1) (B2 1) 19 20 = true := by decide +kernel
theorem h_1_20_21 : lev4B 1 (ext (W2 1) 20) (upd (B2 1) 20) 21 554 = true := by decide +kernel
theorem h_1_20_554 : lev4B 1 (ext (W2 1) 20) (upd (B2 1) 20) 554 1024 = true := by decide +kernel
theorem n_1_20 : lev3B 1 (W2 1) (B2 1) 20 21 = true := single3 (comb4 h_1_20_21 h_1_20_554)
theorem k_1_21 : lev3B 1 (W2 1) (B2 1) 21 28 = true := by decide +kernel
theorem h_1_28_29 : lev4B 1 (ext (W2 1) 28) (upd (B2 1) 28) 29 804 = true := by decide +kernel
theorem h_1_28_804 : lev4B 1 (ext (W2 1) 28) (upd (B2 1) 28) 804 1024 = true := by decide +kernel
theorem n_1_28 : lev3B 1 (W2 1) (B2 1) 28 29 = true := single3 (comb4 h_1_28_29 h_1_28_804)
theorem k_1_29 : lev3B 1 (W2 1) (B2 1) 29 30 = true := by decide +kernel
theorem h_1_30_31 : lev4B 1 (ext (W2 1) 30) (upd (B2 1) 30) 31 586 = true := by decide +kernel
theorem h_1_30_586 : lev4B 1 (ext (W2 1) 30) (upd (B2 1) 30) 586 1024 = true := by decide +kernel
theorem n_1_30 : lev3B 1 (W2 1) (B2 1) 30 31 = true := single3 (comb4 h_1_30_31 h_1_30_586)
theorem k_1_31 : lev3B 1 (W2 1) (B2 1) 31 32 = true := by decide +kernel
theorem h_1_32_33 : lev4B 1 (ext (W2 1) 32) (upd (B2 1) 32) 33 780 = true := by decide +kernel
theorem h_1_32_780 : lev4B 1 (ext (W2 1) 32) (upd (B2 1) 32) 780 1024 = true := by decide +kernel
theorem n_1_32 : lev3B 1 (W2 1) (B2 1) 32 33 = true := single3 (comb4 h_1_32_33 h_1_32_780)
theorem k_1_33 : lev3B 1 (W2 1) (B2 1) 33 34 = true := by decide +kernel
theorem h_1_34_35 : lev4B 1 (ext (W2 1) 34) (upd (B2 1) 34) 35 582 = true := by decide +kernel
theorem h_1_34_582 : lev4B 1 (ext (W2 1) 34) (upd (B2 1) 34) 582 1024 = true := by decide +kernel
theorem n_1_34 : lev3B 1 (W2 1) (B2 1) 34 35 = true := single3 (comb4 h_1_34_35 h_1_34_582)
theorem k_1_35 : lev3B 1 (W2 1) (B2 1) 35 40 = true := by decide +kernel
theorem h_1_40_41 : lev4B 1 (ext (W2 1) 40) (upd (B2 1) 40) 41 784 = true := by decide +kernel
theorem h_1_40_784 : lev4B 1 (ext (W2 1) 40) (upd (B2 1) 40) 784 1024 = true := by decide +kernel
theorem n_1_40 : lev3B 1 (W2 1) (B2 1) 40 41 = true := single3 (comb4 h_1_40_41 h_1_40_784)
theorem k_1_41 : lev3B 1 (W2 1) (B2 1) 41 50 = true := by decide +kernel
theorem k_1_50 : lev3B 1 (W2 1) (B2 1) 50 52 = true := by decide +kernel
theorem h_1_52_53 : lev4B 1 (ext (W2 1) 52) (upd (B2 1) 52) 53 840 = true := by decide +kernel
theorem h_1_52_840 : lev4B 1 (ext (W2 1) 52) (upd (B2 1) 52) 840 1024 = true := by decide +kernel
theorem n_1_52 : lev3B 1 (W2 1) (B2 1) 52 53 = true := single3 (comb4 h_1_52_53 h_1_52_840)
theorem k_1_53 : lev3B 1 (W2 1) (B2 1) 53 58 = true := by decide +kernel
theorem h_1_58_59 : lev4B 1 (ext (W2 1) 58) (upd (B2 1) 58) 59 846 = true := by decide +kernel
theorem h_1_58_846 : lev4B 1 (ext (W2 1) 58) (upd (B2 1) 58) 846 1024 = true := by decide +kernel
theorem n_1_58 : lev3B 1 (W2 1) (B2 1) 58 59 = true := single3 (comb4 h_1_58_59 h_1_58_846)
theorem k_1_59 : lev3B 1 (W2 1) (B2 1) 59 60 = true := by decide +kernel
theorem h_1_60_61 : lev4B 1 (ext (W2 1) 60) (upd (B2 1) 60) 61 326 = true := by decide +kernel
theorem h_1_60_326 : lev4B 1 (ext (W2 1) 60) (upd (B2 1) 60) 326 834 = true := by decide +kernel
theorem h_1_60_834 : lev4B 1 (ext (W2 1) 60) (upd (B2 1) 60) 834 1024 = true := by decide +kernel
theorem n_1_60 : lev3B 1 (W2 1) (B2 1) 60 61 = true := single3 (comb4 (comb4 h_1_60_61 h_1_60_326) h_1_60_834)
theorem k_1_61 : lev3B 1 (W2 1) (B2 1) 61 62 = true := by decide +kernel
theorem h_1_62_63 : lev4B 1 (ext (W2 1) 62) (upd (B2 1) 62) 63 776 = true := by decide +kernel
theorem h_1_62_776 : lev4B 1 (ext (W2 1) 62) (upd (B2 1) 62) 776 1024 = true := by decide +kernel
theorem n_1_62 : lev3B 1 (W2 1) (B2 1) 62 63 = true := single3 (comb4 h_1_62_63 h_1_62_776)
theorem k_1_63 : lev3B 1 (W2 1) (B2 1) 63 66 = true := by decide +kernel
theorem h_1_66_67 : lev4B 1 (ext (W2 1) 66) (upd (B2 1) 66) 67 802 = true := by decide +kernel
theorem h_1_66_802 : lev4B 1 (ext (W2 1) 66) (upd (B2 1) 66) 802 1024 = true := by decide +kernel
theorem n_1_66 : lev3B 1 (W2 1) (B2 1) 66 67 = true := single3 (comb4 h_1_66_67 h_1_66_802)
theorem k_1_67 : lev3B 1 (W2 1) (B2 1) 67 72 = true := by decide +kernel
theorem h_1_72_73 : lev4B 1 (ext (W2 1) 72) (upd (B2 1) 72) 73 568 = true := by decide +kernel
theorem h_1_72_568 : lev4B 1 (ext (W2 1) 72) (upd (B2 1) 72) 568 1024 = true := by decide +kernel
theorem n_1_72 : lev3B 1 (W2 1) (B2 1) 72 73 = true := single3 (comb4 h_1_72_73 h_1_72_568)
theorem k_1_73 : lev3B 1 (W2 1) (B2 1) 73 82 = true := by decide +kernel
theorem h_1_82_83 : lev4B 1 (ext (W2 1) 82) (upd (B2 1) 82) 83 574 = true := by decide +kernel
theorem h_1_82_574 : lev4B 1 (ext (W2 1) 82) (upd (B2 1) 82) 574 1024 = true := by decide +kernel
theorem n_1_82 : lev3B 1 (W2 1) (B2 1) 82 83 = true := single3 (comb4 h_1_82_83 h_1_82_574)
theorem k_1_83 : lev3B 1 (W2 1) (B2 1) 83 84 = true := by decide +kernel
theorem h_1_84_85 : lev4B 1 (ext (W2 1) 84) (upd (B2 1) 84) 85 774 = true := by decide +kernel
theorem h_1_84_774 : lev4B 1 (ext (W2 1) 84) (upd (B2 1) 84) 774 1024 = true := by decide +kernel
theorem n_1_84 : lev3B 1 (W2 1) (B2 1) 84 85 = true := single3 (comb4 h_1_84_85 h_1_84_774)
theorem k_1_85 : lev3B 1 (W2 1) (B2 1) 85 86 = true := by decide +kernel
theorem h_1_86_87 : lev4B 1 (ext (W2 1) 86) (upd (B2 1) 86) 87 522 = true := by decide +kernel
theorem h_1_86_522 : lev4B 1 (ext (W2 1) 86) (upd (B2 1) 86) 522 1024 = true := by decide +kernel
theorem n_1_86 : lev3B 1 (W2 1) (B2 1) 86 87 = true := single3 (comb4 h_1_86_87 h_1_86_522)
theorem k_1_87 : lev3B 1 (W2 1) (B2 1) 87 94 = true := by decide +kernel
theorem h_1_94_95 : lev4B 1 (ext (W2 1) 94) (upd (B2 1) 94) 95 526 = true := by decide +kernel
theorem h_1_94_526 : lev4B 1 (ext (W2 1) 94) (upd (B2 1) 94) 526 1024 = true := by decide +kernel
theorem n_1_94 : lev3B 1 (W2 1) (B2 1) 94 95 = true := single3 (comb4 h_1_94_95 h_1_94_526)
theorem k_1_95 : lev3B 1 (W2 1) (B2 1) 95 100 = true := by decide +kernel
theorem h_1_100_101 : lev4B 1 (ext (W2 1) 100) (upd (B2 1) 100) 101 804 = true := by decide +kernel
theorem h_1_100_804 : lev4B 1 (ext (W2 1) 100) (upd (B2 1) 100) 804 1024 = true := by decide +kernel
theorem n_1_100 : lev3B 1 (W2 1) (B2 1) 100 101 = true := single3 (comb4 h_1_100_101 h_1_100_804)
theorem k_1_101 : lev3B 1 (W2 1) (B2 1) 101 102 = true := by decide +kernel
theorem h_1_102_103 : lev4B 1 (ext (W2 1) 102) (upd (B2 1) 102) 103 780 = true := by decide +kernel
theorem h_1_102_780 : lev4B 1 (ext (W2 1) 102) (upd (B2 1) 102) 780 1024 = true := by decide +kernel
theorem n_1_102 : lev3B 1 (W2 1) (B2 1) 102 103 = true := single3 (comb4 h_1_102_103 h_1_102_780)
theorem k_1_103 : lev3B 1 (W2 1) (B2 1) 103 104 = true := by decide +kernel
theorem h_1_104_105 : lev4B 1 (ext (W2 1) 104) (upd (B2 1) 104) 105 816 = true := by decide +kernel
theorem h_1_104_816 : lev4B 1 (ext (W2 1) 104) (upd (B2 1) 104) 816 1024 = true := by decide +kernel
theorem n_1_104 : lev3B 1 (W2 1) (B2 1) 104 105 = true := single3 (comb4 h_1_104_105 h_1_104_816)
theorem k_1_105 : lev3B 1 (W2 1) (B2 1) 105 106 = true := by decide +kernel
theorem h_1_106_107 : lev4B 1 (ext (W2 1) 106) (upd (B2 1) 106) 107 572 = true := by decide +kernel
theorem h_1_106_572 : lev4B 1 (ext (W2 1) 106) (upd (B2 1) 106) 572 1024 = true := by decide +kernel
theorem n_1_106 : lev3B 1 (W2 1) (B2 1) 106 107 = true := single3 (comb4 h_1_106_107 h_1_106_572)
theorem k_1_107 : lev3B 1 (W2 1) (B2 1) 107 108 = true := by decide +kernel
theorem h_1_108_109 : lev4B 1 (ext (W2 1) 108) (upd (B2 1) 108) 109 530 = true := by decide +kernel
theorem h_1_108_530 : lev4B 1 (ext (W2 1) 108) (upd (B2 1) 108) 530 1024 = true := by decide +kernel
theorem n_1_108 : lev3B 1 (W2 1) (B2 1) 108 109 = true := single3 (comb4 h_1_108_109 h_1_108_530)
theorem k_1_109 : lev3B 1 (W2 1) (B2 1) 109 118 = true := by decide +kernel
theorem h_1_118_119 : lev4B 1 (ext (W2 1) 118) (upd (B2 1) 118) 119 804 = true := by decide +kernel
theorem h_1_118_804 : lev4B 1 (ext (W2 1) 118) (upd (B2 1) 118) 804 1024 = true := by decide +kernel
theorem n_1_118 : lev3B 1 (W2 1) (B2 1) 118 119 = true := single3 (comb4 h_1_118_119 h_1_118_804)
theorem k_1_119 : lev3B 1 (W2 1) (B2 1) 119 122 = true := by decide +kernel
theorem h_1_122_123 : lev4B 1 (ext (W2 1) 122) (upd (B2 1) 122) 123 800 = true := by decide +kernel
theorem h_1_122_800 : lev4B 1 (ext (W2 1) 122) (upd (B2 1) 122) 800 1024 = true := by decide +kernel
theorem n_1_122 : lev3B 1 (W2 1) (B2 1) 122 123 = true := single3 (comb4 h_1_122_123 h_1_122_800)
theorem k_1_123 : lev3B 1 (W2 1) (B2 1) 123 258 = true := by decide +kernel
theorem k_1_258 : lev3B 1 (W2 1) (B2 1) 258 260 = true := by decide +kernel
theorem k_1_260 : lev3B 1 (W2 1) (B2 1) 260 264 = true := by decide +kernel
theorem k_1_264 : lev3B 1 (W2 1) (B2 1) 264 266 = true := by decide +kernel
theorem k_1_266 : lev3B 1 (W2 1) (B2 1) 266 268 = true := by decide +kernel
theorem k_1_268 : lev3B 1 (W2 1) (B2 1) 268 270 = true := by decide +kernel
theorem k_1_270 : lev3B 1 (W2 1) (B2 1) 270 278 = true := by decide +kernel
theorem k_1_278 : lev3B 1 (W2 1) (B2 1) 278 280 = true := by decide +kernel
theorem k_1_280 : lev3B 1 (W2 1) (B2 1) 280 288 = true := by decide +kernel
theorem k_1_288 : lev3B 1 (W2 1) (B2 1) 288 290 = true := by decide +kernel
theorem k_1_290 : lev3B 1 (W2 1) (B2 1) 290 292 = true := by decide +kernel
theorem k_1_292 : lev3B 1 (W2 1) (B2 1) 292 294 = true := by decide +kernel
theorem k_1_294 : lev3B 1 (W2 1) (B2 1) 294 296 = true := by decide +kernel
theorem k_1_296 : lev3B 1 (W2 1) (B2 1) 296 298 = true := by decide +kernel
theorem k_1_298 : lev3B 1 (W2 1) (B2 1) 298 300 = true := by decide +kernel
theorem k_1_300 : lev3B 1 (W2 1) (B2 1) 300 306 = true := by decide +kernel
theorem k_1_306 : lev3B 1 (W2 1) (B2 1) 306 310 = true := by decide +kernel
theorem k_1_310 : lev3B 1 (W2 1) (B2 1) 310 314 = true := by decide +kernel
theorem k_1_314 : lev3B 1 (W2 1) (B2 1) 314 318 = true := by decide +kernel
theorem k_1_318 : lev3B 1 (W2 1) (B2 1) 318 320 = true := by decide +kernel
theorem k_1_320 : lev3B 1 (W2 1) (B2 1) 320 326 = true := by decide +kernel
theorem k_1_326 : lev3B 1 (W2 1) (B2 1) 326 328 = true := by decide +kernel
theorem k_1_328 : lev3B 1 (W2 1) (B2 1) 328 330 = true := by decide +kernel
theorem k_1_330 : lev3B 1 (W2 1) (B2 1) 330 332 = true := by decide +kernel
theorem k_1_332 : lev3B 1 (W2 1) (B2 1) 332 336 = true := by decide +kernel
theorem k_1_336 : lev3B 1 (W2 1) (B2 1) 336 340 = true := by decide +kernel
theorem k_1_340 : lev3B 1 (W2 1) (B2 1) 340 346 = true := by decide +kernel
theorem k_1_346 : lev3B 1 (W2 1) (B2 1) 346 348 = true := by decide +kernel
theorem k_1_348 : lev3B 1 (W2 1) (B2 1) 348 350 = true := by decide +kernel
theorem k_1_350 : lev3B 1 (W2 1) (B2 1) 350 352 = true := by decide +kernel
theorem k_1_352 : lev3B 1 (W2 1) (B2 1) 352 360 = true := by decide +kernel
theorem k_1_360 : lev3B 1 (W2 1) (B2 1) 360 362 = true := by decide +kernel
theorem k_1_362 : lev3B 1 (W2 1) (B2 1) 362 366 = true := by decide +kernel
theorem k_1_366 : lev3B 1 (W2 1) (B2 1) 366 368 = true := by decide +kernel
theorem k_1_368 : lev3B 1 (W2 1) (B2 1) 368 370 = true := by decide +kernel
theorem k_1_370 : lev3B 1 (W2 1) (B2 1) 370 374 = true := by decide +kernel
theorem k_1_374 : lev3B 1 (W2 1) (B2 1) 374 378 = true := by decide +kernel
theorem k_1_378 : lev3B 1 (W2 1) (B2 1) 378 380 = true := by decide +kernel
theorem k_1_380 : lev3B 1 (W2 1) (B2 1) 380 382 = true := by decide +kernel
theorem k_1_382 : lev3B 1 (W2 1) (B2 1) 382 556 = true := by decide +kernel
theorem k_1_556 : lev3B 1 (W2 1) (B2 1) 556 802 = true := by decide +kernel
theorem k_1_802 : lev3B 1 (W2 1) (B2 1) 802 1024 = true := by decide +kernel
theorem certJ_1 : lev3B 1 (W2 1) (B2 1) 2 1024 = true := (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 n_1_2 k_1_3) n_1_6) k_1_7) n_1_8) k_1_9) n_1_10) k_1_11) n_1_12) k_1_13) n_1_16) k_1_17) n_1_18) k_1_19) n_1_20) k_1_21) n_1_28) k_1_29) n_1_30) k_1_31) n_1_32) k_1_33) n_1_34) k_1_35) n_1_40) k_1_41) k_1_50) n_1_52) k_1_53) n_1_58) k_1_59) n_1_60) k_1_61) n_1_62) k_1_63) n_1_66) k_1_67) n_1_72) k_1_73) n_1_82) k_1_83) n_1_84) k_1_85) n_1_86) k_1_87) n_1_94) k_1_95) n_1_100) k_1_101) n_1_102) k_1_103) n_1_104) k_1_105) n_1_106) k_1_107) n_1_108) k_1_109) n_1_118) k_1_119) n_1_122) k_1_123) k_1_258) k_1_260) k_1_264) k_1_266) k_1_268) k_1_270) k_1_278) k_1_280) k_1_288) k_1_290) k_1_292) k_1_294) k_1_296) k_1_298) k_1_300) k_1_306) k_1_310) k_1_314) k_1_318) k_1_320) k_1_326) k_1_328) k_1_330) k_1_332) k_1_336) k_1_340) k_1_346) k_1_348) k_1_350) k_1_352) k_1_360) k_1_362) k_1_366) k_1_368) k_1_370) k_1_374) k_1_378) k_1_380) k_1_382) k_1_556) k_1_802)
theorem k_2_2 : lev3B 2 (W2 2) (B2 2) 2 6 = true := by decide +kernel
theorem k_2_6 : lev3B 2 (W2 2) (B2 2) 6 54 = true := by decide +kernel
theorem k_2_54 : lev3B 2 (W2 2) (B2 2) 54 100 = true := by decide +kernel
theorem k_2_100 : lev3B 2 (W2 2) (B2 2) 100 134 = true := by decide +kernel
theorem k_2_134 : lev3B 2 (W2 2) (B2 2) 134 196 = true := by decide +kernel
theorem k_2_196 : lev3B 2 (W2 2) (B2 2) 196 224 = true := by decide +kernel
theorem k_2_224 : lev3B 2 (W2 2) (B2 2) 224 242 = true := by decide +kernel
theorem k_2_242 : lev3B 2 (W2 2) (B2 2) 242 262 = true := by decide +kernel
theorem k_2_262 : lev3B 2 (W2 2) (B2 2) 262 288 = true := by decide +kernel
theorem k_2_288 : lev3B 2 (W2 2) (B2 2) 288 310 = true := by decide +kernel
theorem k_2_310 : lev3B 2 (W2 2) (B2 2) 310 358 = true := by decide +kernel
theorem k_2_358 : lev3B 2 (W2 2) (B2 2) 358 400 = true := by decide +kernel
theorem k_2_400 : lev3B 2 (W2 2) (B2 2) 400 468 = true := by decide +kernel
theorem k_2_468 : lev3B 2 (W2 2) (B2 2) 468 612 = true := by decide +kernel
theorem k_2_612 : lev3B 2 (W2 2) (B2 2) 612 976 = true := by decide +kernel
theorem k_2_976 : lev3B 2 (W2 2) (B2 2) 976 1024 = true := by decide +kernel
theorem certJ_2 : lev3B 2 (W2 2) (B2 2) 2 1024 = true := (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 k_2_2 k_2_6) k_2_54) k_2_100) k_2_134) k_2_196) k_2_224) k_2_242) k_2_262) k_2_288) k_2_310) k_2_358) k_2_400) k_2_468) k_2_612) k_2_976)
theorem k_3_2 : lev3B 3 (W2 3) (B2 3) 2 100 = true := by decide +kernel
theorem k_3_100 : lev3B 3 (W2 3) (B2 3) 100 244 = true := by decide +kernel
theorem k_3_244 : lev3B 3 (W2 3) (B2 3) 244 340 = true := by decide +kernel
theorem k_3_340 : lev3B 3 (W2 3) (B2 3) 340 428 = true := by decide +kernel
theorem k_3_428 : lev3B 3 (W2 3) (B2 3) 428 492 = true := by decide +kernel
theorem k_3_492 : lev3B 3 (W2 3) (B2 3) 492 780 = true := by decide +kernel
theorem k_3_780 : lev3B 3 (W2 3) (B2 3) 780 1024 = true := by decide +kernel
theorem certJ_3 : lev3B 3 (W2 3) (B2 3) 2 1024 = true := (comb3 (comb3 (comb3 (comb3 (comb3 (comb3 k_3_2 k_3_100) k_3_244) k_3_340) k_3_428) k_3_492) k_3_780)
theorem k_4_2 : lev3B 4 (W2 4) (B2 4) 2 272 = true := by decide +kernel
theorem k_4_272 : lev3B 4 (W2 4) (B2 4) 272 454 = true := by decide +kernel
theorem k_4_454 : lev3B 4 (W2 4) (B2 4) 454 996 = true := by decide +kernel
theorem k_4_996 : lev3B 4 (W2 4) (B2 4) 996 1024 = true := by decide +kernel
theorem certJ_4 : lev3B 4 (W2 4) (B2 4) 2 1024 = true := (comb3 (comb3 (comb3 k_4_2 k_4_272) k_4_454) k_4_996)
theorem k_5_2 : lev3B 5 (W2 5) (B2 5) 2 652 = true := by decide +kernel
theorem k_5_652 : lev3B 5 (W2 5) (B2 5) 652 1024 = true := by decide +kernel
theorem certJ_5 : lev3B 5 (W2 5) (B2 5) 2 1024 = true := (comb3 k_5_2 k_5_652)
theorem k_6_2 : lev3B 6 (W2 6) (B2 6) 2 1024 = true := by decide +kernel
theorem certJ_6 : lev3B 6 (W2 6) (B2 6) 2 1024 = true := k_6_2
theorem k_7_2 : lev3B 7 (W2 7) (B2 7) 2 1024 = true := by decide +kernel
theorem certJ_7 : lev3B 7 (W2 7) (B2 7) 2 1024 = true := k_7_2
theorem k_8_2 : lev3B 8 (W2 8) (B2 8) 2 1024 = true := by decide +kernel
theorem certJ_8 : lev3B 8 (W2 8) (B2 8) 2 1024 = true := k_8_2
theorem k_9_2 : lev3B 9 (W2 9) (B2 9) 2 1024 = true := by decide +kernel
theorem certJ_9 : lev3B 9 (W2 9) (B2 9) 2 1024 = true := k_9_2
theorem k_10_2 : lev3B 10 (W2 10) (B2 10) 2 1024 = true := by decide +kernel
theorem certJ_10 : lev3B 10 (W2 10) (B2 10) 2 1024 = true := k_10_2
theorem k_11_2 : lev3B 11 (W2 11) (B2 11) 2 1024 = true := by decide +kernel
theorem certJ_11 : lev3B 11 (W2 11) (B2 11) 2 1024 = true := k_11_2
theorem k_12_2 : lev3B 12 (W2 12) (B2 12) 2 1024 = true := by decide +kernel
theorem certJ_12 : lev3B 12 (W2 12) (B2 12) 2 1024 = true := k_12_2
theorem k_13_2 : lev3B 13 (W2 13) (B2 13) 2 1024 = true := by decide +kernel
theorem certJ_13 : lev3B 13 (W2 13) (B2 13) 2 1024 = true := k_13_2
theorem k_14_2 : lev3B 14 (W2 14) (B2 14) 2 1024 = true := by decide +kernel
theorem certJ_14 : lev3B 14 (W2 14) (B2 14) 2 1024 = true := k_14_2
theorem k_15_2 : lev3B 15 (W2 15) (B2 15) 2 1024 = true := by decide +kernel
theorem certJ_15 : lev3B 15 (W2 15) (B2 15) 2 1024 = true := k_15_2
theorem k_16_2 : lev3B 16 (W2 16) (B2 16) 2 1024 = true := by decide +kernel
theorem certJ_16 : lev3B 16 (W2 16) (B2 16) 2 1024 = true := k_16_2
theorem k_17_2 : lev3B 17 (W2 17) (B2 17) 2 1024 = true := by decide +kernel
theorem certJ_17 : lev3B 17 (W2 17) (B2 17) 2 1024 = true := k_17_2
theorem k_18_2 : lev3B 18 (W2 18) (B2 18) 2 1024 = true := by decide +kernel
theorem certJ_18 : lev3B 18 (W2 18) (B2 18) 2 1024 = true := k_18_2
theorem cert : ∀ J, J < 19 → lev3B J (W2 J) (B2 J) 2 1024 = true := by
  intro J hJ
  interval_cases J
  exacts [certJ_0, certJ_1, certJ_2, certJ_3, certJ_4, certJ_5, certJ_6, certJ_7, certJ_8, certJ_9, certJ_10, certJ_11, certJ_12, certJ_13, certJ_14, certJ_15, certJ_16, certJ_17, certJ_18]

end BRSidon

theorem BR.solution : ¬ Boundless.Problems.Curated.BinarySidonSpaceHalfDimension.Goal := by
  intro h
  obtain ⟨F, _, _, _, U, hcard, hdim, hsid⟩ := h 5 (le_refl 5)
  exact BRSidon.main_contra F hcard U hdim hsid BRSidon.cert

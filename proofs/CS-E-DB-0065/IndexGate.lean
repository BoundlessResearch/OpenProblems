import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Support
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Packed
abbrev Store := List (ℕ × List ℕ)
def prepare (a : ℕ) (vs : List ℕ) : Store :=
  ((codes.map fun r => num {r}).filter fun r => a &&& r != 0).map
    fun r => (r,vs.filter fun x => a &&& x == r)
def lookup (S : Store) (r : ℕ) := S.flatMap fun p => if p.1 = r then p.2 else []
def pull (a b d : ℕ) (S : Store) (R : Piece) :=
  (lookup S (num {R})).filter (testX a b d (num {R}))
def bank := prepare (num fixedA) ((tiles 4 univ).map num)

theorem access {D X : Pattern} {R : Piece} (m : domainD D) (p : validAt D R X) :
    num X ∈ pull (num fixedA) (num fixedB) (num D) bank R := by
  have ⟨u,h,v,_⟩ := p
  have e : num fixedA &&& num X = num {R} := by rw [mask,h]
  have t := (mem_sdiff.mp v).1
  have l := labels first t
  have w : R ∈ codes := List.mem_dedup.mp (List.mem_toFinset.mp l)
  have ne : num fixedA &&& num {R} ≠ 0 := by
    rw [mask,Ne,null (sub (show small fixedA from labels first)),inter_eq_right.mpr (singleton_subset_iff.mpr t)]
    exact singleton_ne_empty _
  refine List.mem_filter.mpr ⟨?_,(exactX m.1 u v).mpr p⟩
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_map.mpr ⟨num {R},List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨R,w,rfl⟩,bne_iff_ne.mpr ne⟩,rfl⟩,?_⟩
  simp only [ite_true]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨X,u,rfl⟩,beq_iff_eq.mpr e⟩

def trial (a b : ℕ) (S : Store) (D : Pattern) (u : ℕ) :=
  let i := codes[u % 66]?.getD ∅
  let j := codes[u / 66 % 66]?.getD ∅
  let rem := codes.filter fun k => decide (k ∈ cells D ∧ k ≠ i ∧ k ≠ j)
  let L := pull a b (num D) S
  decide (i ∈ cells D ∧ j ∈ cells D) &&
    excludes [a,b,num D] (rem.map L) (L i) (L j) 4

def scan (a b : ℕ) (S : Store) : List Pattern → ℕ → Bool
  | [],_ => true
  | D::ds,u => trial a b S D u && scan a b S ds (u/4356)

theorem locate {a b : ℕ} {S : Store} {ds : List Pattern} {u : ℕ}
    (c : scan a b S ds u = true) {D : Pattern} (t : D ∈ ds) : ∃ v, trial a b S D v = true := by
  induction ds generalizing u with
  | nil => simp at t
  | cons d ds ih =>
    rw [scan,Bool.and_eq_true] at c
    rcases List.mem_cons.mp t with rfl|q
    · exact ⟨_,c.1⟩
    · exact ih c.2 q

def scope := (tiles 4 univ).filter fun D => testD (num fixedA) (num fixedB) (num D)
def order : Nat := 0x13279998d5eb9fe8234ec10e8aa3266f58487143ea5dcabf0fe8540e6fa2b4839bb29dbd8ae8ed25748e13e8eb59e2001d6709ba82241dd36de1e16529de5b9a47899ebd387d73dedef8cc65656e901798cb057d394126f422753403d121530bf2bbc80331fcb60ffad301c7b71422defde3b544d0c1501ad05b768e047d59a6f824dc8079f9188c2c220b9ebfcc967479b7b02015d722afbc4af881d82c3e54735bac41c7fcddf19be5e008bbde554353c3652758437a4d18d9f5d42d111682d34752c7e912777efe8b8ca78bdb66fc0ebd26d134edb3fe8e67215ada431a69dcb2be72d111376afbadfc403af9b3919e1b2a16779b3fccf39a1ecad8af67c0ea83360941b70f9e6ffed07faa11581ef12dac24252ed445c34475c2408cc027d4b0e3aae8f0dd6b4e12941f2f34f7654a06a8bc8c70250cddb6293e2cb1b410aa12be4faa9154fb84bb276d1d7dd9d8840c5c9d04284396171c925ec1a12d58ad2f9b8e396dcee93997d27ee8c7de6ece050aba1ad9f8b71965057c4db4de99832f5f8219a1088aa9bca9d90803533951053d2c9fe893bc8ba5b8e3f88b0fad6f134013f3bf1cc519a4028bdee19b210058e3b5f390a8ae51ac91c54213bef7a79a7f5e51713ca89075a56fec5a2a65eff997c6fb8a634795553a39c36d005a59b86c4249ad97d9cc3777c2a22ae1cf0f31a44c83fd6184fc8b6437f0f70573d066a7f0f210f7bdec0de75cdfe69a7aa51a081aa19ff11ab5866fd6d747496e1f907ce12cda4dfc3994a289d536d6cc5fc36d777afcd99c5c66dac568d13244f7d8185b5f5fa6cede7aadb855a159f9ed770d94dbd425184d97b8bea6c67599dc061036b8073ceb5d9c3ff79b336fb04e95e35b0ff41c398b0b4ecbd389021f49ad4caf9db9ab6b85ca10ac0624e3565009af639d6d04e3cd91dd248a69537905e1c31c7df79a83064a9466bc002a040a2cc2fefd880747c40d5afc8ab5e66730d2dc3b5b9831e93a3732537d2de806a75c0cc965c3bc906a4f22d8c7016a7e71154479e2f8b83f35ce0592c74f3efd415ffe21e50f1ef576612fd82e0eda450b648362193cafd6319ee3f83ed9d5f3262c7ae04e5c9cadb18384f33c315abd6dcfaae8683b464d038c80dba21cd7274a3334fcff43972a9fe20a129caa89d9dd281c8aae138b575a4dd035d371cb827ec2c6d9be924f55a2fa6dc25c36d0b7ead8a4aae59474eb5c77dea1db9c8c21585e0712423505bee154d0bd886f68fbe1c00f59909bda517c29f837bec50384de9fc418ec9657a91f510a426f3dad2485bbcc0de4fe17a18b074cbfb380a13ffb49a90dd91f575ef9b782c4c1ba85fb61ec855ce54802f96ea9929466c56d01f8eddf1ae6fcd5397f05e0f92e23337ac4aed6266c9251b1ed14b362155d4911bd0e931ec58d97ee7953779a0d22b001e82352da677c62885ec087aa56a77c72319ee4a9bf9c49dd221d125805ee2d6789863e9a03541c3ff06b4fc7fa4cf5c5cf3856e518798312b5067a1beb27a50d2910093605090b97776f8aa0496b3a405c6386859dff2a3416c25298d9cc46aa7535b9aa2d1db0294db7ef24d0a2288b168c021869a320f4353aa9a64fcb88db7ff83b9255a94ec0668d7864d05d4e63e9d7dac5b3e1dd8e2e8e69c4bbf92c9ecb0bc6f3d73087f3c5e0d036eeca3097a7603c49b288e97c319121e7c1d4a50cc9ef0bc13e0ae527871b4b7f8ad1cffe6559ff4271846531b21dabecc1e11a1a4aa765e6519923c873bba6a477b0f4ff4cd855c837a7ed588a6568b9850ab2b759b3eb0a21afa281dff72fe96fc76d7c9ec0b31f43b760a9c25c6c4b9c2138623de0332cbf2ba03c10b6742c969723beb38af654609ea2b6578abd9d87e9471573927bf9d79959e0ab52cca72281bc4d84ae231fd673b8b09450803dc7276ea56e04086df8c069e301979040bd87efed6fe1e1e109ebfef62b657fab81f0e724bb6ac31f3f4c5c5238810ee35c0aa97d237c82e79c3d1c1a3d44be0f7053d09d9da86f4ed18b3019d7f9765088c71a7fdc5854d39591d6f00d76e5b714ac4e83090811047e472a19e4a32085bf7806bbe5caabc3227c6b5758a113e38a6878193546537b33265d095fd1c4757c622db54ce0161117bee420b620bab1a31d52e972fb065ab60e08eea888239ba97600e5d366cffbfac1c292cc2e58709c28961d255d0267db26d3bfb543ff5b74545d514980d5f5f6f304a767124e545763e2ab4cb45b5af313f0c71870d84a09cfe299c4019bc7a3cd85dc25766c476af7262cc2245127cc4718500446b50915cac7ba30d046bdefdb2be822b0d6c9d71be8ac59bc8f7029b928aafaced45c2c18c2baa871c079039da3b298cc2ace4ed5084c71e11a26324d5b88a99203674c048f342acfc9b6063e9d29f69d2a316b86e5abbe04518179f234314d69a67de9cd5bc7405ff22f5c681a9dfc2f1041ccc1a4b79b64182ba20e87bb2c80eeacd8bdd1bb5b0808593ae40d7a96fbaea8daf468d1e374b8c59928992cea0d7e8b6e920161b3e0d5918b0fd99f5778254a78bcf04a05aedd206ce8a77872ba75fce546b7578e633447067a7c0855e6dc3839ec4629f384a42c827907eb141634c8d531ab15bde28d688f0907e6f14fe256153823fbff45d61ed87ed8c247fb840cd8bc42f290c47761c7e418904dfc3e37fd0718e7472da3a66299b2f6601eb845e4e595d031a073e99cff5f67fefce70d1d4ed87c6ca03923e39389bc32d76b1ce0767ba22fee96cc4d1ed6add65d1b25fa476f38fbb7ef4084c934a31bd600a6ad28f414bf605e3ae16201fffb2299b5208b39d75cdc0dd7b6b03bab931095b85b98b88766e90e5517d4ad857df3095802e56c14b967faded20f061773862b67792552e9182d059b81b36e529f0e2deb0d6e46192bbea1e42a72dfd973024a327afdae057ecf1a8dacb8487efd951b4b70dc05aaf8668edae3cf4b87bb6431e0371ff755d2f8cf18db0d581d4223780fd37e6b5316df6bf1528b05267af40c9dbe950667d370f6308e302b3c28a8672c1ad46d1211164653c467f9da7bc127c54b7b4e142c426ec03a1a115d00c562a8e437a37a2b471b6476a472730ca0b599e6952af5a41e53425792bae29c37bb1fd747e5934342997e6b6acf686b2695ae10de59a4431313d8aa14ca6f313a7e37dfdfabfc11
def finalCheck := scan (num fixedA) (num fixedB) bank scope order

theorem close (c : finalCheck = true) : ¬ Goal := by
  classical
  intro g
  obtain ⟨D,m,F,a,b,d,u,v⟩ := setGoal g
  have h : D ∈ scope := List.mem_filter.mpr ⟨m.1,(exactD m.1).mpr m⟩
  obtain ⟨w,z⟩ := locate c h
  let H := F.filter small
  have ok : good H := ⟨fun _ j => (mem_filter.mp j).2,v H (filter_subset _ _)⟩
  have anc : within H [num fixedA,num fixedB,num D] :=
    extend (mem_image_of_mem _ (mem_filter.mpr ⟨a,labels first⟩))
      (extend (mem_image_of_mem _ (mem_filter.mpr ⟨b,labels second⟩))
        (extend (mem_image_of_mem _ (mem_filter.mpr ⟨d,tile m.1⟩)) (by simp [within])))
  have atR (R : Piece) (r : R ∈ cells D) :
      ∃ x ∈ pull (num fixedA) (num fixedB) (num D) bank R, x ∈ H.image num := by
    obtain ⟨X,j,k⟩ := u R r
    exact ⟨_,access m k,mem_image_of_mem _ (mem_filter.mpr ⟨j,tile k.1⟩)⟩
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at z
  refine protectedPair ok anc ?_ (atR _ z.1.1) (atR _ z.1.2) 4 z.2
  intro t ht
  obtain ⟨R,k,rfl⟩ := List.mem_map.mp ht
  exact atR R (of_decide_eq_true (List.mem_filter.mp k).2).1
end Packed

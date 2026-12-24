module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Live
import Mathlib.Tactic

/-! A representative gap suffices to launch both clipped rays across a partially covered source edge. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine
open DCH.Unified.JoinDelete Cleanup

open Refine MergerCharges
open FingerTree24Mut (Step)
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g h f base : Heap} {w : Word}
  {n k limit m fuel cost i : ℕ} {j : Refine.Job S T H} {js : List (Refine.Job S T H)}
  {l r : ColumnRay.Shot} {c : PointCertificate S T H} {z : SiteData}
  {q : PayloadQuery j.state j.a j.d} {v : ColumnRay.Window}

open Index (Stored launch launch_runs shotFee)
def gapShoot : Machine :=
  .seq (port 27) (Index.launch.toRoutine (port 27)) (Ribbon.shoot true)

def gapFire : Refine.Code := Banks.feed (.skip _ _) (RegisterMap.program gapShoot rayBank)
  (port 0) (rayBank (port 0))


def Routed (x : Data) (sd : Bool) (τ : Params) (c : PointCertificate S T H)
    (l r : ColumnRay.Shot) (out : Heap) :=
  ∃ v : ColumnRay.Window, Wing.Guards out l r v ∧ v.l ∈ x.lane sd ∧ v.r ∈ x.lane sd ∧
    Exact.Bracket τ v c.origin

def Fired (x : Data) (sd : Bool) (τ : Params) (c : PointCertificate S T H) (h orig ext : Heap)
    (l r : ColumnRay.Shot) : Prop :=
  Landed x sd τ c orig l r h ∧ Routed x sd τ c l r h ∧
    ∃ y z, Refine.Written h l true y ∧ Refine.Written h r false z ∧ y.hi.matches τ true (.selected c) ∧
      z.lo.matches τ false (.selected c) ∧ siteReserve y = siteReserve l.site ∧
      siteReserve z = siteReserve r.site ∧ Inscribed x sd h y.hi ∧ Inscribed x sd h z.lo ∧
      Wall ext y.hi ∧ Wall ext z.lo ∧ Wing.RayData x sd y.hi ∧ Wing.RayData x sd z.lo

theorem gapShoot_runs (br : Branch z u t g i l r)
    (hp : s.heap = t.heap) (head : s.reg (port 0) = .ptr l.site.addr)
    (at_ : Stored t.heap (l.bound true).vertex.cache (.ptr v.l.cache) (.ptr v.r.cache))
    (pair : Ribbon.Ready x sd τ f t.heap c l r v)
    (ml : v.l ∈ x.lane sd) (mr : v.r ∈ x.lane sd) :
    ∃ y, gapShoot.Runs s y (shotFee (openColumns (UpperChain (discretize T H)) c.left.1 c.right.1))
      s.size ∧ Fired x sd τ c y.heap t.heap f l r := by
  obtain ⟨a,one,eq,ha,hb,pl,pr⟩ := launch_runs br hp head at_
  rw [←eq] at pair
  obtain ⟨y,k,mid,aL,bL,rtL,aR,bR,rtR,two,_,cl,cr,keys,_,dl,dr,guards,wl,wr,ctL,oriL,
    wallL,ctR,oriR,wallR,cost⟩ := Ribbon.shoot_runs (east:=true) pair ha hb pl pr
  obtain ⟨b,west,my,yl,ly,wy,hy⟩ := Wing.clipped_written (back:=true) ctL oriL pair.left dl wl wallL
    pair.surf.lane.pin
  obtain ⟨d,east,mz,zr,lz,wz,hz⟩ := Wing.clipped_written (back:=false) ctR oriR pair.right dr wr wallR
    pair.surf.lane.pin
  rw [eq] at cl keys
  exact ⟨y,(Routine.seq_runs (port 27) one two).mono (by unfold Wing.C_clip_base Wing.rayBase at cost;unfold shotFee Wing.C_gap_base Wing.guardedBase;omega)
    (max_le le_rfl one.output_size),⟨⟨mid,cl,cr⟩,keys,dl,dr⟩,
    ⟨v,guards,ml,mr,pair.br⟩,b,d,west,east,my,mz,yl,zr,ly,lz,wy,wz,hy,hz⟩

theorem gapFire_runs (fork : Fork s t j w g n i l r) (a : Scratch)
    (at_ : Stored t.heap (l.bound true).vertex.cache (.ptr v.l.cache) (.ptr v.r.cache))
    (pair : Ribbon.Ready x sd τ f t.heap c l r v)
    (ml : v.l ∈ x.lane sd) (mr : v.r ∈ x.lane sd) :
    ∃ y : State, ∃ b : Scratch, gapFire.Runs (packed t a) (packed y b)
       (3+shotFee (openColumns (UpperChain (discretize T H)) c.left.1 c.right.1)) t.size ∧
      y.reg = t.reg ∧ Fired x sd τ c y.heap t.heap f l r := by
  obtain ⟨u,_,_,br,_⟩ := fork
  let start := Store.put (⟨a,t.heap⟩ : Store (R_win+R_tp) 10) (rayBank (port 0)) (t.reg (port 0))
  have hd : (RegisterMap.gather rayBank start).reg (port 0) = .ptr l.site.addr := by
    simp only [RegisterMap.gather,Function.comp_apply,start,Store.put,Function.update_self]
    exact br.head
  obtain ⟨v,go,out⟩ := gapShoot_runs (s:=RegisterMap.gather rayBank start) br rfl hd at_ pair ml mr
  have step := RegisterMap.runs gapShoot rayBank start.reg go
  rw [RegisterMap.store_gather] at step
  have call := Banks.feed_runs (port 0) (rayBank (port 0)) (Routine.skip_runs t) step
  exact ⟨⟨t.reg,v.heap⟩,_,call.mono (by omega) (max_le le_rfl (max_le le_rfl le_rfl)),rfl,out⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked

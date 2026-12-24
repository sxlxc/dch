module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Boot
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Dispatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

open SplitterFast (fastSplitter)
open FingerTree24Mut (Step)
open Forward (columns)
variable {lo hi : Loc} {g : Heap} {z₀ : SiteData}
  {l d : BoundRec} {vs : List Loc} {handle : Word} {phi : ℕ}


variable {i : ℕ}
def target (sd : Bool) (i : ℕ) (l d : BoundRec) (vs : List Loc)
    (root : Word) (phi : ℕ) (g : Heap) (p q : SiteEnd S T H) (s : PayloadState S) :
    Refine.Job S T H := ⟨Candidate.header sd i l d vs root phi g,p,q,s⟩


def launch (sd : Bool) : Forward.Hardware :=
  .seq Forward.guard (Forward.bank (prepare sd)) perform

structure StartCell (x : Data) (sd : Bool) (h base : Heap) (τ : Params)
    (v : State) (j : Refine.Job S T H) (lo hi : Loc) : Prop where
  staged : Ports v j.z.lo j.z.hi lo hi j.z.handle
  payload : Payload v base j.z.lo j.z.hi j.z.storage
  low : ReadBound x sd h v.heap j.z.lo
  high : ReadBound x sd h v.heap j.z.hi
  tree : ∃ c, fastSplitter.closed j.z.handle j.z.entries c j.z.splitterPhi j.z.storage
  guards : Stamp.Guards τ S T H j.z
  pos : Reach x sd τ j lo hi
  pending : Pending x sd τ j
  flanks : Refine.Flanks j
  model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1
  above : Above (discretize T H) j

theorem lift_bound {d : BoundRec} (rd : ReadBound x sd h v.heap d)
    (inc : Seed.Contains v.heap t.heap) : ReadBound x sd h t.heap d :=
  ⟨fun _ m => inc _ _ (rd.lines _ m),rd.visible,rd.ends,rd.orient⟩

def need (base : Heap) (j : Refine.Job S T H) (B : ℕ) :=
  peak base (occupancy [j] []) + 10 * probes [j] + 10 + 2*B

theorem launch_runs (data : Ribbon.Scanner x sd τ h S T H loc)
    (access : Ribbon.Locator x (!sd) τ loc)
    (lane : LaneAccess x (!sd) h τ T)
    (inj : Forward.Unique (x.lane (!sd)))
    (inc : Seed.Contains h base)
    (cells : ∀ i, StartCell x sd h base τ v (target sd i l d vs handle phi g p q s) lo hi)
    (room : v.size+1 ≤ limit)
    (cap : ∀ i, need base (target sd i l d vs handle phi g p q s)
      (columns (x.lane (!sd)) τ lo hi).length ≤ limit)
    (search : Bool → Update.Query) (frame : CandidateFrame tab p.point q.point s.rows)
    (a b : Contact.Bank) (z : Forward.Aux) (r : Forward.Scratch) :
    ∃ o i ys n, (launch sd).Runs (Forward.load v a b z r) o (29+1+n) limit ∧
      let j := target sd i l d vs handle phi g p q s
      Output τ base tab j (RegisterMap.gather pins o) ys ∧
      Bill τ j W (columns (x.lane (!sd)) τ lo hi).length n ys ∧ Carries x sd [j] ys := by
  obtain ⟨t,i,init,first⟩ := prepare_runs (sd:=sd) (handle:=handle)
    (l:=l) (d:=d) (g:=g) (cells 0).staged (cells 0).payload vs phi
  let j := target sd i l d vs handle phi g p q s
  have cell : StartCell x sd h base τ v j lo hi := cells i
  have shape : Closed t.heap sd j.z :=
    ⟨rfl,⟨rfl,rfl⟩,first.storage,cell.tree⟩
  have live := cell.pos.ready first.hdr cell.pending lane shape first.boot.flags
    (lift_bound cell.low first.keep) (lift_bound cell.high first.keep) cell.guards
  have av := cell.pos.available first.hdr cell.pending.ordered lane data.clipped.1 inj
  have space : Space (occupancy [j] []) [j] [] :=
    ⟨le_rfl,by intro w m;rw [List.mem_singleton.mp m];exact storage_closed cell.tree⟩
  have jobs : PreparedJobs x sd τ [j] := by
    intro w m
    rw [List.mem_singleton.mp m];exact ⟨cell.pending,cell.flanks,cell.model⟩
  obtain ⟨o,ys,n,go,out,pay⟩ := run (W:=W) (j:=j) data access first.layout first.hdr.queue
    first.boot.ptr first.boot.zero first.boot.hd first.boot.start space (cap i) inc jobs live
    (cell.pos.current first.hdr) search av cell.above frame a b z r
  have start := Forward.bank_runs a b z r init
  exact ⟨o,i,ys,n,(Routine.seq_runs Forward.guard start go).mono le_rfl (max_le room le_rfl),out,pay⟩

end DCH.Unified.Merger.PhysMergerFinal.Border

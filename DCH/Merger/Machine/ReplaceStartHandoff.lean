module

public import DCH.Merger.Machine.ReplaceStartImage

/-! Keep the two source brackets and the public event address while
the bridge tickets still exist. Later passes can therefore attach
equality owners by following a stream, with no geometric re-search. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup
namespace Source
variable {I : Inputs} {h : Storage} {A B : List Cell} {loc : Point→ℕ}
    {room : Point → Bool → ℕ} {ids : List ℕ} {out : Mem}

open Reclaim (Keeps)
namespace Layout
variable {u : Layout} {k : Storage} {j : ℕ} {q : Point}

open Matching
variable {t : Leads} {ms : List Match} {v : Match} {dir : ℕ} {addr : Tagged→ℕ}
  {z : Tagged} {g : Bool}

structure Crossing where
  id : ℕ
  tag : Tagged
  left : Cell × Cell
  right : Cell × Cell

def Crossing.edge (c : Crossing) (d : Bool) := if d then c.right else c.left

def takeJob (e : Job) : Crossing := ⟨e.1.event,e.2.tag,e.2.left,e.2.right⟩

def handoff : List Job → TimeM ℕ (List Crossing)
  | [] => do TimeM.tick 1; pure []
  | e::es => do
    TimeM.tick 18
    let out ← handoff es
    pure (takeJob e::out)

theorem handoff_spec (xs : List Job) :
    (handoff xs).ret=xs.map takeJob ∧ (handoff xs).time=18*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    rw [handoff]
    simp only [TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,
      TimeM.ret_pure,List.map_cons,List.length_cons,ih.1,ih.2]
    exact ⟨trivial,by omega⟩

def launch (h : Storage) (ms : List Match) : TimeM ℕ (Storage × List Crossing) := do
  let b ← allocate h ms
  let cs ← handoff b.jobs
  let heap ← mount b.heap b.jobs
  pure (heap,cs)

structure Addresses (u : Layout) (I : Inputs) (addr : Tagged→ℕ) (cs : List Crossing) : Prop where
  all_ : (cs.map Crossing.tag).toFinset=I.eventSet
  once : (cs.map Crossing.tag).Nodup
  finite : ∀c∈cs,c.tag.tag=.finite
  stored : ∀c∈cs,c.id=addr c.tag
  edges : ∀c∈cs,∀d,Across (I.side d).toFinset c.tag.point (u.source d) (c.edge d)

theorem Known.launch (p : u.Known h I t) (s : Schedule I t ms)
    (initial : u.Directory dir h) (empty_ : Correct I (fun _ => none)) :
    let out := Layout.launch h ms
    out.time=96*ms.length+4 ∧
    ∃addr,u.Installed I h out.ret.1 dir addr ms ∧ u.Addresses I addr out.ret.2 ∧
      out.ret.2.map Crossing.tag=ms.map Match.tag := by
  obtain ⟨addr,good⟩ := p.build s initial empty_
  have names : ((Layout.allocate h ms).ret.jobs.map takeJob).map Crossing.tag=ms.map Match.tag := by
    rw [good.names,List.map_map,List.map_map]
    rfl
  have ready : u.Addresses I addr ((Layout.allocate h ms).ret.jobs.map takeJob) := by
    refine ⟨names ▸ s.all_,names ▸ s.once,?_,?_,?_⟩
    all_goals
      rw [good.names,List.map_map]
      intro c m
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    · exact (s.valid v mv).finite
    · rfl
    · intro d
      rw [←p.aligned.source]
      cases d
      · exact (s.valid v mv).left
      · exact (s.valid v mv).right
  have num := congrArg List.length good.names
  rw [List.length_map] at num
  simp only [Layout.launch,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,TimeM.time_pure,
    (handoff_spec _).1,(handoff_spec _).2,num,Nat.add_zero]
  refine ⟨?_,addr,good,ready,names⟩
  have paid := buildRooms_time h u s p
  rw [buildRooms,TimeM.time_bind] at paid
  omega

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace

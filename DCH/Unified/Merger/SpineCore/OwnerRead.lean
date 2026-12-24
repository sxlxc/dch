module
public import DCH.Unified.Merger.SpineCore.OwnerEffect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Cross
open Overlay Historical Seeding Axis DisjointCoreFront
open Set
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {A I : Inputs}
  {x : Data} {g base h f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Columns} {z : SiteData} {o : OwnerRec}

def index (high : Bool) : Fin 10 := if high then 0 else 1
def port (high : Bool) : Fin 10 := if high then 2 else 3
def col (high : Bool) : Fin 10 := if high then 3 else 2

structure Path (k : Heap) (high : Bool) (z : SiteData) : Prop where
  site : ∃ row, k.lookup z.addr = some row ∧ row (col high) = .ptr (Pin.edge high z).addr
  bound : Compare.Bound k (Pin.edge high z)

def Route (k : Heap) (high : Bool) (b : BoundRec) (dst : Option ℕ) :=
  ∃ l : Line, ∃ line a cache v loc i rec_, b.line = some l ∧ k.lookup l.addr = some line ∧
    line (index high) = .ptr a ∧ k.lookup a = some cache ∧ cache 6 = .ptr v ∧
    k.lookup v = some loc ∧ loc 6 = .ptr i ∧ k.lookup i = some rec_ ∧
    rec_ (port high) = optPtr dst

variable {k : Heap} {high : Bool}

theorem routeView (live : ViewGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split k h f) (m : Model τ A I x c) (mz : z ∈ spine x) (high : Bool) :
    Path k high z ∧ ((Pin.edge high z).kind = .equality →
      Route k high (Pin.edge high z) (target tab high z)) := by
  obtain ⟨row,lk,lo,hi⟩ := Pin.siteView live mask mz
  have ac := Compare.viewAccess live mask sp
  have bound := ac.bound z ((spine_scan x).sub mz) (Pin.edge high z)
    (by cases high <;> simp [Pin.edge])
  refine ⟨⟨⟨_,sp.read lk,by cases high <;> assumption⟩,bound.1⟩,?_⟩
  intro kind
  obtain ⟨_,_,l,ml,_⟩ := m.edges mz rfl kind
  obtain ⟨⟨line,rd,a,b,_⟩,ma,mb,_⟩ := bound.2.2 l ml
  let v := fromLine high l
  have mv : v ∈ x.all := by cases high <;> assumption
  have step : line (index high) = .ptr v.cache := by cases high <;> assumption
  have mem := List.mem_toFinset.mpr mv
  obtain ⟨cache,read_,same⟩ := mask.rows _ _ (live.placed.cache v mem)
  have back : cache 6 = .ptr v.addr := by
    rcases same 6 with eq|⟨_,nil,_⟩
    · exact eq
    change Word.ptr _ = .nil at nil
    contradiction
  obtain ⟨_,_,loc,_⟩ := live.graph.baseRows mv
  have hit := Extract.view_read_mask live mask mv (live.placed.loc v mem _ loc)
  obtain ⟨_,incident,ok⟩ := mask.read (live.placed.rows v mem)
  refine ⟨_,_,_,_,_,_,_,_,ml,rd,step,sp.read read_,back,sp.read hit,rfl,sp.read incident,?_⟩
  have dst : target tab high z = slot high (tab v) := by simp [target,sourceOf,kind,ml,v]
  rw [dst]
  cases high
  · exact ok 3 (by decide)
  exact ok 2 (by decide)

theorem route (live : LiveGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split k h f) (m : Model τ A I x c) (mz : z ∈ spine x) (high : Bool) :
    Path k high z ∧ ((Pin.edge high z).kind = .equality →
      Route k high (Pin.edge high z) (target tab high z)) :=
  routeView live.view mask sp m mz high

end Cross

end DCH.Unified.Merger.SpineCore.Init

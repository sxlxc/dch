module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.LiveFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore CertRefine
open TieBookWrapper (Heap)
open PointerBridgeSearch TaggedBridgeSearch
open MergerReplace.Search (atAddr model)
open DisjointCoreBack.LocalSearch GuardWindowBridge.Schedule

/-- A query uses the prefix ending at the west clip and the suffix beginning
at the east clip. Indices and bypasses refer to those clipped chains. -/
structure SearchBracket (d : WindowData) where
  west : List Loc
  east : List Loc
  fence : Fence
  left : ∃ tail, d.lane false = west ++ tail
  right : ∃ pre, d.lane true = pre ++ east
  last : (west.map Loc.node).getLast? = some fence.l
  first : (east.map Loc.node).head? = some fence.r
  jump : Bool → Links
  start : SearchPosition
  ul : start.left.Inside start.left.atIndex
  uh : start.left.hi ≤ west.length
  vl : start.right.Inside start.right.atIndex
  vh : start.right.hi ≤ east.length

namespace SearchBracket
variable {d : WindowData} (b : SearchBracket d)

def a := atAddr (b.west.map Loc.node)
def c := atAddr (b.east.map Loc.node)
def westWindow := PtrWindow.ofWindow b.a b.west.length b.start.left
def eastWindow := PtrWindow.ofWindow b.c b.east.length b.start.right

structure Registers (s : State) : Prop where
  ul : saved s (Emit.source 4) = b.westWindow.loPtr
  uh : saved s (Emit.source 5) = b.westWindow.hiPtr
  vl : saved s (Emit.source 6) = b.eastWindow.loPtr
  vh : saved s (Emit.source 7) = b.eastWindow.hiPtr
  left : saved s (Emit.source 8) = .ptr b.fence.l
  right : saved s (Emit.source 9) = .ptr b.fence.r

structure Stored (phy : Heap) : Prop where
  live : b.fence.live phy
  left : PtrChainTagged (b.fence.cut phy) b.a (fun i => .ptr (atAddr (b.west.map Loc.addr) i))
    ⟨model (b.west.map Loc.point),b.jump false⟩
  right : PtrChainTagged (b.fence.cut phy) b.c (fun i => .ptr (atAddr (b.east.map Loc.addr) i))
    ⟨model (b.east.map Loc.point),b.jump true⟩

def query (sep : ℕ) (z : SymbolicBridgeSearch.SymSep) : MergerBands.Update.Query :=
  ⟨model (b.west.map Loc.point),model (b.east.map Loc.point),z,b.jump,b.a,b.c,sep,b.start⟩

variable {b} {s : State} {phy : Heap}

theorem Registers.ticket (r : b.Registers s) (sep : ℕ) (z : SymbolicBridgeSearch.SymSep)
    {pool : Finset Point} {base : Heap}
    (search : ∃ regs, PhysMergerImpl.Repair.Ready (b.query sep z) pool ⟨regs,base⟩)
    (anchors : GuardWindowBridge.Schedule.anchors d.entries (saved s (Emit.source 0))
      (saved s (Emit.source 1)) = (b.westWindow.curPtr,b.eastWindow.curPtr))
    (divider : saved s (Emit.source 2) = .ptr sep)
    (rows : b.Stored phy) (line : SymbolicBridgeSearch.SymSepRow (b.fence.cut phy) sep z) :
    let e := Emit.ticket s (b.query sep z)
    Valid base pool d.entries e ∧ Nonempty (Clipped phy e) := by
  refine ⟨⟨search,anchors,divider,r.ul,?_,r.vl,?_⟩,
    ⟨b.fence,rows.live,r.left,r.right,_,_,rows.left,rows.right,line⟩⟩
  · simpa only [westWindow,Emit.ticket,query,MergerReplace.Search.model,List.length_map] using r.uh
  simpa only [eastWindow,Emit.ticket,query,MergerReplace.Search.model,List.length_map] using r.vh

end SearchBracket
end DCH.Unified.Merger.DisjointCoreTwoPhase

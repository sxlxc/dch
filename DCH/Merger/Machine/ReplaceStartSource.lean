module

public import DCH.Merger.Machine.ReplaceStartInput
public import DCH.Merger.Machine.ReplaceGapRouting

/-! Execute the actual source-table creation from the two input
chains. The output list transfers to the caller and its temporary records
are retired. Both private bridge slots start unoccupied. -/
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

abbrev Result := CallResult (interface residentCreate).machine.State

def start (I : Inputs) : Mem :=
  let m := (entry I).ret
  (⟨m.regs,m.heap⟩ : Store 10 9).extend (fun _ : Fin 182 => .nil)

def Executes (I : Inputs) (res : Result) :=
  (interface residentCreate).evaluates (residentCreate.state residentCreate.first (start I)) res

/-- The final output pass reads the list cell and next link, copies
the public handle, releases the list cell, and tests for the end. -/
def time (I : Inputs) (res : Result) := (entry I).time+res.time+5*res.output.length+1

def rate := 172+117+initCost 0+rowStep.cost+markStep.cost+4

structure Layout where
  root : ℕ
  l : ℕ
  r : ℕ
  A : List Cell
  B : List Cell
  es : List Item
  room : Point → Bool → ℕ

namespace Layout

def source (u : Layout) := fun d => cells d u.A u.B
def coords (u : Layout) := (u.A++u.B).map Cell.point
def locateAt (u : Layout) := locate u.es
def owned (u : Layout) := footprint u.root u.l u.r u.A u.B u.es

structure Base (u : Layout) (I : Inputs) (h : Storage) : Prop where
  ready : ∃ regs,SharedHandle.Creation.Ready ⟨regs,h⟩ I u.root u.l u.r u.A u.B u.es
  rooms : Rooms.EmptyIndex h u.locateAt u.A u.B u.room
  private_ : ∀q∈u.coords,∀f,u.room q f∉u.owned
  incoming : Incoming h I u.locateAt
  hidden : HiddenClear h I u.locateAt
  shown : Doubly h (I.visible.map u.locateAt)

theorem of_packet (p : ResidentPacket out h I A B loc room ids) :
    ∃ u : Layout, u.A=A ∧ u.B=B ∧ u.room=room ∧ u.Base I h ∧ I.visible.map u.locateAt=I.visible.map loc := by
  obtain ⟨root,l,r,es,regs,ready,same,private_⟩ := p.table
  let u : Layout := ⟨root,l,r,A,B,es,room⟩
  have agree (q : Point) (m : q∈I.points) : u.locateAt q=loc q := by
    apply same q
    rw [List.map_append,ready.left,ready.right]
    simpa [Inputs.points] using m
  have visible (q : Point) (m : q∈I.visible) :=
    agree q (upperVertices_subset _ (mem_upperChain.mp m))
  have eq : I.visible.map u.locateAt=I.visible.map loc := List.map_congr_left visible
  have index : Rooms.EmptyIndex h u.locateAt A B room :=
    ⟨fun q m => (show u.locateAt q=loc q from same q m).symm ▸ p.rooms.slots q m,
      p.rooms.fields,p.rooms.incoming,p.rooms.unique⟩
  refine ⟨u,rfl,rfl,rfl,⟨⟨regs,ready⟩,index,private_,incoming_congr p.image.bridges visible,?_,?_⟩,eq⟩
  · intro q m g
    rw [agree q m]
    exact p.hidden _ m g
  · rw [eq]
    exact p.image.neighbors

end Layout

structure Ready (I : Inputs) (u : Layout) (res : Result) : Prop where
  base : u.Base I res.state.heap
  handles : res.output=I.visible.map u.locateAt
  work : time I res≤rate*(1+I.left.length+I.right.length)
  peak : res.peak≤6*(I.left.length+I.right.length)+3
  space : res.state.heap.keys.card≤5*(I.left.length+I.right.length)+3

set_option maxRecDepth 9500 in
theorem create (legal : I.Legal) : ∃ res u, Executes I res ∧ Ready I u res := by
  let m := (entry I).ret
  obtain ⟨A,B,input⟩ := read_input I
  obtain ⟨out,h,loc,room,ids,run,packet,space⟩ := resident_packet m (fun _ => .nil)
    I legal A B input.left input.right input.sa input.sb input.nd input.pa input.pb
  obtain ⟨pc,halt,walk⟩ := run
  obtain ⟨full,steps,high⟩ := walk.call halt
  let res : Result := ⟨{residentCreate.state pc out with heap:=h},I.visible.map loc,full.time,full.space⟩
  have exec : Executes I res :=
    ⟨_,full,⟨ids,packet.packet,packet.allocated.nodup,by
      exact congrArg (fun (k : Storage) => ({residentCreate.state pc out with heap:=k} :
        (interface residentCreate).machine.State)) packet.allocated.erase.symm⟩,rfl,rfl⟩
  obtain ⟨u,_,_,_,base,eq⟩ := Layout.of_packet packet
  have na : A.length=I.left.length := by simpa using congrArg List.length input.pa
  have nb : B.length=I.right.length := by simpa using congrArg List.length input.pb
  have size : m.heap.keys.card≤2*(I.left.length+I.right.length) := input.live
  have rooms := Rooms.selected_length A B
  have cost := (entry_spec I).2
  have len := Creation.visible_length I
  have times := Nat.mul_le_mul_right (rowStep.cost+2+(markStep.cost+2)) len
  refine ⟨res,u,exec,base,eq.symm,?_,?_,?_⟩
  · change (entry I).time+full.time+5*(I.visible.map loc).length+1≤_
    rw [init_affine] at steps
    rw [List.length_map,rate,show 1+I.left.length+I.right.length=1+(I.left.length+I.right.length) by omega,
      Nat.mul_add,Nat.mul_one]
    rw [na,nb] at steps
    nlinarith only [len,cost,steps,times,Nat.zero_le ((I.left.length+I.right.length)*(117+initCost 0))]
  · exact high.trans (by omega)
  · exact space.trans (by omega)

end Source

end Startup

end DCH.Merger.Physical.PaperReplace

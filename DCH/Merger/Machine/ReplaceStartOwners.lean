module

public import DCH.Merger.Machine.ReplaceStartStamps

/-! Each crossing supplies the public address, the two coordinate
words and the facing source edge. Allocate two idle guard cells and
one private face row. Only the later stamp pass touches old cells. -/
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

open Source
open Source.Layout (Crossing)
open Reclaim (Keeps)
namespace Catalog
variable {I : Inputs} {d g : Bool} {h k b : Storage} {i j : ℕ} {ids : List ℕ} {u : Layout}
  {addr : Tagged→ℕ} {cs : List Crossing} {c : Crossing} {q : Point} {dir : ℕ}

structure Record where
  event : Crossing
  first : ℕ
  second : ℕ
  face : ℕ

namespace Record

def owner (r : Record) : OwnerPair := ⟨r.event.id,r.first,r.second⟩
def frontier (r : Record) (d : Bool) : EndRow :=
  ⟨r.face,r.event.tag.point.1,some (r.event.edge d)⟩
def privateRows (r : Record) := [r.face,r.first,r.second]
def stamp (r : Record) := (r.first,r.event.id)

structure Ready (r : Record) (d : Bool) (h : Storage) : Prop where
  next : read h r.first 3=some (.ptr r.second)
  off : r.first≠r.second
  idle : ∀g,read h (r.owner.cell g) 0=some .nil
  stored : (r.frontier d).Stored h

variable {r : Record}

theorem Ready.after (p : r.Ready d h) (a : Allocated h k ids) : r.Ready d k :=
  ⟨allocated_read a p.next,p.off,fun g => allocated_read a (p.idle g),EndRow.allocated a p.stored⟩

def contents (c : Crossing) (d : Bool) : Fin 9 → Word :=
  Function.update (Function.update (Function.update
    (Function.update (fun _ => .nil) 0 (.scalar c.tag.point.1)) 7 (.scalar 1))
      5 (.ptr (c.edge d).1.addr)) 6 (.ptr (c.edge d).2.addr)

def push (h : Storage) (d : Bool) (c : Crossing) : Storage × Record :=
  let r := EventPacket.fresh h
  let hr := h.insert r (fun _ => .nil)
  let l := EventPacket.fresh hr
  let hl := hr.insert l (ownerLink (.ptr r))
  let f := EventPacket.fresh hl
  (hl.insert f (contents c d),⟨c,l,r,f⟩)

theorem pushed (h : Storage) (d : Bool) (c : Crossing) :
    let y := push h d c
    Allocated h y.1 y.2.privateRows ∧ y.2.Ready d y.1 := by
  let r := EventPacket.fresh h
  let hr := h.insert r (fun _ => .nil)
  let l := EventPacket.fresh hr
  let hl := hr.insert l (ownerLink (.ptr r))
  let f := EventPacket.fresh hl
  let hf := hl.insert f (contents c d)
  let x : Record := ⟨c,l,r,f⟩
  have right : Allocated h hr [r] := .push .nil _ _ (EventPacket.absent h)
  have left : Allocated hr hl [l] := .push .nil _ _ (EventPacket.absent hr)
  have face : Allocated hl hf [f] := .push .nil _ _ (EventPacket.absent hl)
  have pair : Allocated h hl [l,r] := append_allocations right left
  have fresh : l≠r := fun e => (show l∉hr.keys from EventPacket.absent hr) (e ▸ right.listed r List.mem_cons_self)
  change Allocated h hf [f,l,r] ∧ x.Ready d hf
  refine ⟨append_allocations pair face,allocated_read face ?_,fresh,?_,?_⟩
  · change read hl l 3=some (.ptr r)
    simp [hl,FingerTree.Code.read,ownerLink]
  · intro g
    apply allocated_read face
    cases g
    · change read hl l 0=some .nil
      simp [hl,FingerTree.Code.read,ownerLink]
    · change read hl r 0=some .nil
      apply allocated_read left
      simp [hr,FingerTree.Code.read]
  · refine ⟨⟨1,one_pos,?_,?_⟩,?_⟩
    · simp [x,frontier,hf,FingerTree.Code.read,contents,Function.update]
    · simp [x,frontier,hf,FingerTree.Code.read,contents,Function.update]
    · intro g
      cases g <;> simp [x,frontier,hf,FingerTree.Code.read,contents,Function.update,shellField,
        EndRow.inside,word]

end Record

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace

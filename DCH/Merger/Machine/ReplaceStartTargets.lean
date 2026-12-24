module

public import DCH.Merger.Machine.ReplaceStartFootprint

/-! Follow both shell backlinks and the two links through the locator
to its private rooms. Construct the event record from those reads and
the crossing column. The last field of the temporary ticket is the link
to the rest of the list. -/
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

open EndpointIndex
abbrev Job := Entry × Match

def pointer (h : Storage) (i : ℕ) (f : Fin 9) : ℕ :=
  match read h i f with
  | some (.ptr a) => a
  | _ => 0

theorem pointer_of {i a : ℕ} {f : Fin 9} (p : read h i f=some (.ptr a)) :
    pointer h i f=a := by rw [pointer,p]

def targets (h : Storage) (i : ℕ) (v : Match) : Entry :=
  let l := pointer h v.bridge.1.addr 2
  let r := pointer h v.bridge.2.addr 2
  let a := pointer h l 7
  let b := pointer h r 7
  ⟨i,l,r,a,pointer h a 3,b,pointer h b 3⟩

def job (u : Layout) (addr : Tagged→ℕ) (v : Match) : Job :=
  (EndpointIndex.entry u.locateAt u.room (addr v.tag) v.edge,v)

def eventWords (e : Entry) (z : Tagged) : Fin 9 → Word :=
  Function.update (Function.update (Function.update
    (Function.update (fun _ => .nil) 0 (.scalar z.point.1)) 2 (.ptr e.left))
      3 (.ptr e.right)) 7 (.scalar 1)

def paintNew (h : Storage) (i : ℕ) (v : Match) : Storage :=
  h.insert i (eventWords (targets h i v) v.tag)

structure Filled (I : Inputs) (loc : Point→ℕ) (h : Storage) (z : Tagged) (i : ℕ) : Prop where
  live : i∈h.keys
  column : Column h (i,z.point.1)
  endLink : read h i 1=some .nil
  partner : NativePartners.Linked h loc I.left.toFinset I.right.toFinset false i z

theorem Filled.stable {i : ℕ} (a : Filled I loc h z i) (e : Keeps h k i) : Filled I loc k z i :=
  ⟨e.live a.live,e.column a.column,(e.word 1).trans a.endLink,e.partner a.partner⟩

structure Known (u : Layout) (h : Storage) (I : Inputs) (t : Leads) : Prop where
  base : u.Base I h
  shared : Shared I t
  aligned : u.Aligned t

theorem Known.stable (p : u.Known h I t) (same : ∀i∈h.keys,Keeps h k i) : u.Known k I t :=
  ⟨p.base.stable ((show u.Protect h k from fun i m _ => same i m).fields p.base.primary)
    (fun _ m g => same _ (p.base.room_live m g)),p.shared,p.aligned⟩

theorem Known.targets (p : u.Known h I t) (a : v.Valid I t) (i : ℕ) :
    Layout.targets h i v=EndpointIndex.entry u.locateAt u.room i v.edge := by
  obtain ⟨l,f⟩ := p.base.primary.visible_cell p.aligned p.shared a.start
  obtain ⟨r,b⟩ := p.base.primary.visible_cell p.aligned p.shared a.stop
  have L := p.base.rooms.slots _ l
  have R := p.base.rooms.slots _ r
  rw [Layout.targets,pointer_of f,pointer_of b,pointer_of L.first,pointer_of R.first,
    pointer_of L.second,pointer_of R.second]
  rfl

theorem Known.fill (p : u.Known h I t) (a : v.Valid I t) (i : ℕ) :
    Filled I u.locateAt (paintNew h i v) v.tag i := by
  rw [paintNew,p.targets a]
  have arc := a.assigned
  refine ⟨by rw [insertKeys];exact Finset.mem_insert_self ..,⟨1,one_pos,?_,?_⟩,?_,
    v.edge.1,v.edge.2,arc.1,arc.2.2,arc.2.1,?_,?_⟩ <;>
    simp [FingerTree.Code.read,eventWords,Function.update,EndpointIndex.entry]

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace

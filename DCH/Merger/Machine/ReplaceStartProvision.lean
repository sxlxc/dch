module

public import DCH.Merger.Machine.ReplaceStartOwners

/-! Provision the private rows in one traversal. The list of fresh
names is paired with the crossings in their original order. -/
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

variable {rs : List Record} {r : Record} {z : Tagged} {m : Storage}

/-- The cost includes the two stack operations, reading the incoming
cells, three fresh rows and their initialization, constructing the
returned descriptor and advancing the cursor. -/
def provision (d : Bool) (h : Storage) : List Crossing → TimeM ℕ (Storage × List Record)
  | [] => do TimeM.tick 1; pure (h,[])
  | c::cs => do
    TimeM.tick 31
    let tab ← provision d h cs
    let row := Record.push tab.1 d c
    pure (row.1,row.2::tab.2)

def privateRows (rs : List Record) := rs.flatMap Record.privateRows

structure Prepared (h k : Storage) (d : Bool) (cs : List Crossing) (rs : List Record) : Prop where
  space : Allocated h k (privateRows rs)
  events : rs.map Record.event=cs
  ready : ∀r∈rs,r.Ready d k

theorem provisioned (d : Bool) (h : Storage) (cs : List Crossing) :
    let run := provision d h cs
    run.time=31*cs.length+1 ∧ Prepared h run.ret.1 d cs run.ret.2 := by
  induction cs with
  | nil => exact ⟨rfl,.nil,rfl,fun _ m => by cases m⟩
  | cons c cs ih =>
    let tab := (provision d h cs).ret
    have prev : Prepared h tab.1 d cs tab.2 := ih.2
    let p := Record.push tab.1 d c
    have a : Allocated tab.1 p.1 p.2.privateRows := (Record.pushed tab.1 d c).1
    have paid := ih.1
    have step := append_allocations prev.space a
    rw [provision]
    simp only [TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_bind,TimeM.ret_pure,
      List.length_cons,paid]
    refine ⟨by omega,step,?_,?_⟩
    · exact congrArg (List.cons c) prev.events
    · intro r m
      rcases List.mem_cons.mp m with rfl | m
      · exact (Record.pushed tab.1 d c).2
      · exact (prev.ready _ m).after a

theorem Prepared.len (p : Prepared h k d cs rs) : rs.length=cs.length := by
  rw [←p.events,List.length_map]

theorem Prepared.size (p : Prepared h k d cs rs) :
    k.keys.card=h.keys.card+3*cs.length := by
  rw [p.space.size,←p.len]
  suffices ∀vs : List Record,(privateRows vs).length=3*vs.length by rw [this]
  intro vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change (v.face::v.first::v.second::privateRows vs).length=_
    simp only [List.length_cons,ih]
    omega

theorem Prepared.member (p : Prepared h k d cs rs) (m : r∈rs) : r.event∈cs := by
  rw [←p.events]
  exact List.mem_map_of_mem m

theorem rows_of (m : r∈rs) : r.face∈privateRows rs ∧ ∀g,r.owner.cell g∈privateRows rs := by
  have reg (i) (hi : i∈r.privateRows) : i∈privateRows rs := List.mem_flatMap.mpr ⟨r,m,hi⟩
  exact ⟨reg _ List.mem_cons_self,fun g => reg _ (by cases g <;> simp [Record.privateRows,
    Record.owner,OwnerPair.cell])⟩

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace

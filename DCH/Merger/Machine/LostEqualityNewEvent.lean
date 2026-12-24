module

public import DCH.Merger.Machine.LostEqualityOrientations
public import DCH.Merger.Machine.LostEqualityFaceSnapshot
public import DCH.Merger.Machine.LostEqualitySeekPoint

/-! Allocate the two owners and the new public equality record.
Allocating in reverse link order lets every store target a fresh
record. The program takes the four shell pointers and the two
homogeneous coordinates of the incident edges. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open BridgeCode.Capture
open CertificateDifference (Column Proposal)
open scoped Classical

structure Support where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  num : ℝ
  den : ℝ

def Support.load (x : Support) (s : Mem) :=
  (((((s.put 40 (.ptr x.a)).put 41 (.ptr x.b)).put 42 (.ptr x.c)).put 43 (.ptr x.d)).put 44
    (.scalar x.num)).put 45 (.scalar x.den)

def ownerLink (second : Word) : Fin 9→Word := Function.update (fun _ => .nil) 3 second

def eventData (a b c d num den owner : Word) : Fin 9→Word :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (fun _ => .nil) 2 a) 3 b) 5 c) 6 d) 0 num) 7 den) 8 owner

def installFirst : Routine R F := .seq 5 (allocate 74) ((putField 74 3 76).code 5)
def fillEvent : Code := ops [.write 73 2 40,.write 73 3 41,.write 73 5 42,.write 73 6 43,
    .write 73 0 44,.write 73 7 45,.write 73 8 74]
def installEvent : Routine R F := .seq 5 (allocate 73) (fillEvent.code 5)
def newEvent : Routine R F := .seq 5 (allocate 76) (.seq 5 installFirst installEvent)

def withFirst (s : Mem) : Mem :=
  ⟨Function.update s.reg 74 (.ptr (fresh s)),s.heap.insert (fresh s) (ownerLink (s.reg 76))⟩

def withEvent (s : Mem) : Mem :=
  ⟨Function.update s.reg 73 (.ptr (fresh s)),s.heap.insert (fresh s)
    (eventData (s.reg 40) (s.reg 41) (s.reg 42) (s.reg 43) (s.reg 44) (s.reg 45) (s.reg 74))⟩

theorem install_first (s : Mem) : installFirst.Runs s (withFirst s) 3 (s.size+1) := by
  have fill : (putField 74 3 76 : Code).exec (allocation s 74)=some (withFirst s) := by
    simp [allocation,withFirst,ownerLink,putField,Atom.exec,Script.exec]
  have sz : (allocation s 74).size=s.size+1 := by
    simp [allocation,Store.size,insertKeys,Finset.card_insert_of_notMem (fresh_unused s)]
  have run := Routine.seq_runs 5 (allocate_runs s 74) (Script.sound _ 5 fill).1
  exact run.mono le_rfl (by omega)

theorem install_event (s : Mem) : installEvent.Runs s (withEvent s) (2+fillEvent.cost) (s.size+1) := by
  have fill : fillEvent.exec (allocation s 73)=some (withEvent s) := by
    simp [fillEvent,allocation,withEvent,eventData,ops,Script.exec,Atom.exec]
  have sz : (allocation s 73).size=s.size+1 := by
    simp [allocation,Store.size,insertKeys,Finset.card_insert_of_notMem (fresh_unused s)]
  have run := Routine.seq_runs 5 (allocate_runs s 73) (fillEvent.sound 5 fill).1
  exact run.mono le_rfl (by omega)

theorem new_event (s : Mem) :
    let u := allocation s 76
    let v := withFirst u
    let t := withEvent v
    newEvent.Runs s t 24 (s.size+3) ∧ Allocated s.heap t.heap [fresh v,fresh u,fresh s] := by
  let u := allocation s 76
  let v := withFirst u
  have al : Allocated s.heap u.heap [fresh s] :=
    .push .nil _ (fun _ => .nil) (fresh_unused s)
  have av : Allocated s.heap v.heap [fresh u,fresh s] :=
    .push al _ (ownerLink (u.reg 76)) (fresh_unused u)
  have run := Routine.seq_runs 5 (allocate_runs s 76) (Routine.seq_runs 5 (install_first u) (install_event v))
  have first : u.size=s.size+1 := al.size
  have next : v.size=s.size+2 := av.size
  refine ⟨run.mono (by decide) (by omega),?_⟩
  exact .push av _ (eventData (v.reg 40) (v.reg 41) (v.reg 42) (v.reg 43)
    (v.reg 44) (v.reg 45) (v.reg 74)) (fresh_unused v)

end DCH.Merger.Physical.PaperReplace.EqualityIndex

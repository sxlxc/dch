module

public import DCH.Merger.Machine.ReplaceSeparatedPublic
public import DCH.Merger.Machine.TwoSourceRemoved

/-! Feed the existing coordinate test into the public paper Replace. The
test inspects at most the first packet shell. The returned flag selects
the retained operation even if the caller supplied a different base. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open scoped Classical
set_option maxRecDepth 12000

def pivotFlags : Link.Bytecode 3 := fun i => if i=0 then .copy 0 2 2 else if i=1 then .clear 2 2 else .halt
def pivotTarget (i : Label RetainedTest.blocks) : Fin 3 := if i=entry RetainedTest.blocks 4 then 0 else 1

def comparePivot : Routine 10 9 :=
  ⟨_,Link.left 3 (entry RetainedTest.blocks 0),Branch.switchCode (instruction RetainedTest.blocks) pivotFlags pivotTarget⟩

theorem compare_pivot (s : Memory) (old : Cell) (xs : List Cell) {I d}
    (legal : I.Legal) (edit : LegalReplace I d old.point (xs.map Cell.point)) (pay : HasPayload s.heap old)
    (packet : Chain s.heap 1 xs) (arg : s.regs 0=.ptr old.addr) (head_ : s.regs 1=head xs) :
    ∃t,comparePivot.Runs ⟨s.regs,s.heap⟩ t 12 s.heap.keys.card ∧ t.heap=s.heap ∧
      t.reg 2=(if old.point∈xs.map Cell.point then .ptr old.addr else .nil) ∧
      (∀ i : Fin 10, (i=0 ∨ i=1 ∨ (7 : ℕ) ≤ i.val) → t.reg i=s.regs i) := by
  obtain ⟨n,walk,heap,regs⟩ := RetainedTest.correct legal edit pay packet arg head_
  let b := decide (old.point∈xs.map Cell.point)
  let last := RetainedTest.answer b
  have stop : (machine RetainedTest.blocks).code (RetainedTest.At last n).pc=.halt := by
    cases h : b
    · change (machine RetainedTest.blocks).code (RetainedTest.At (RetainedTest.answer b) n).pc=.halt
      rw [h];exact Flow.halt RetainedTest.blocks (b:=3) rfl rfl n
    · change (machine RetainedTest.blocks).code (RetainedTest.At (RetainedTest.answer b) n).pc=.halt
      rw [h];exact Flow.halt RetainedTest.blocks (b:=4) rfl rfl n
  have link_ := Branch.head pivotFlags pivotTarget walk stop
  let t : Store 10 9 := ⟨Function.update n.regs 2 (if old.point∈xs.map Cell.point then .ptr old.addr else .nil),n.heap⟩
  have suffix : comparePivot.machine.step ⟨Link.right _ (pivotTarget (entry RetainedTest.blocks last)),n.regs,n.heap⟩=
      some (comparePivot.state (Link.right _ (2 : Fin 3)) t) := by
    have r0 := (regs 0 (.inl rfl)).trans arg
    by_cases kept : old.point∈xs.map Cell.point
    · have i : pivotTarget (entry RetainedTest.blocks last)=0 := by simp [pivotTarget,last,b,RetainedTest.answer,kept]
      simp [PointerMachine.step,comparePivot,Routine.machine,Routine.state,Branch.switch_right,pivotFlags,t,i,kept,r0,Link.rename]
    · have i : pivotTarget (entry RetainedTest.blocks last)=1 := by simp [pivotTarget,last,b,RetainedTest.answer,kept,SoloReplace.entries]
      simp [PointerMachine.step,comparePivot,Routine.machine,Routine.state,Branch.switch_right,pivotFlags,t,i,kept,Link.rename]
  have path := link_.then_ (Trace.step suffix (Trace.refl _))
  exact ⟨t,⟨Link.right _ (2 : Fin 3),by simp [comparePivot,pivotFlags,Link.rename],by
    simpa only [comparePivot,Link.liftState,t,Store.size,RetainedTest.At,Flow.state,Routine.state,heap,max_self] using path⟩,heap,(by simp [t]),fun i m => (Function.update_of_ne (by rcases m with rfl|rfl|h <;> omega : i≠2) ..).trans (regs i m)⟩

def testPivot := liftRoutine (comparePivot.bank 182)

theorem PacketView.evaluate_test {base : Memory} {entry : WorkingStore} {I dir l r A B es p L xs pkt}
    (data : PacketView base (smallMemory entry) I dir l r A B es p L xs pkt) (d : Bool) (legal : LegalReplace I d p L) :
    ∃t,testPivot.Runs entry t 12 entry.size ∧ t.heap=entry.heap ∧
      t.reg 0=entry.reg 0 ∧ t.reg 1=entry.reg 1 ∧ t.reg 9=entry.reg 9 ∧
      t.reg 2=(if p∈L then .ptr (locate es p) else .nil) := by
  obtain ⟨z,hz,pt⟩ := data.ready.find legal.present
  have hp := pt ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in (d:=d) hz)
  obtain ⟨⟨baseId,v⟩,_⟩ := data.ready.indexed.refs p hp
  obtain ⟨side,y,member,eq⟩ := v.owned
  obtain ⟨point,_,row,lk,bx,by'⟩ := v.rows side y member
  let h : Cell := ⟨locate es p,baseId,p⟩
  have pay : HasPayload entry.heap h := by
    change read entry.heap (locate es p) 0=some (.ptr baseId) ∧ ∃row,entry.heap.lookup baseId=some row ∧ row 0=.scalar p.1 ∧ row 1=.scalar p.2
    exact ⟨Extends.read data.ext v.primary,⟨row,eq ▸ data.ext _ row lk,point ▸ bx,point ▸ by'⟩⟩
  let m := Narrow (smallMemory entry)
  obtain ⟨n,run,heap,flag,regs⟩ := compare_pivot m h xs data.ready.legal (data.points ▸ legal) pay data.chain data.pivot data.packet
  let extra := (smallMemory entry).extra (R:=10) (K:=182)
  let inner := (entry.base (K:=R+R)).extra (R:=R)
  let outer := entry.extra (R:=R+R)
  have narrow := comparePivot.bank_runs extra run
  have all_ := lift_routine narrow inner outer
  change testPivot.Runs (((((smallMemory entry).base (R:=10) (K:=182)).extend extra).extend inner).extend outer) _ _ _ at all_
  simp only [smallMemory,outer,inner,extra,Store.extend_base] at all_
  exact ⟨_,all_,heap,regs 0 (.inl rfl),regs 1 (.inr (.inl rfl)),regs 9 (.inr (.inr (by decide))),by change n.reg 2=_;simpa only [h,data.points] using flag⟩

end DCH.Merger.Physical.PaperReplace

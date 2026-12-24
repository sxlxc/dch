module

public import DCH.Merger.Machine.RetainedCall
public import DCH.Merger.Machine.SharedExitCode
public import DCH.Merger.Machine.DiscoveryRun
public import DCH.Merger.Machine.ReplacementPacket
import Mathlib.Tactic

/-! A single pointer machine for the public left and right operations.
Creation, coordinate comparison, retained renewal and the general
linked scan share their physical register and record layout. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical
open HullRefresh (len)

def spliceF (d : Bool) : Fragment := ⟨_,fullCode d,routeEntry d,restoreExit d,by
  rw [restoreExit,fullCode,Link.right_code]
  have closed := halt restore (b:=1) rfl rfl (⟨fun _ => .nil,∅⟩ : Memory)
  change instruction restore (entry restore 1)=.halt at closed
  rw [closed];rfl⟩
def prepareRemove (d : Bool) := (Discovery.program d).seq ((spliceF d).seq ((Retire.fragment d).seq (Fragment.straight [.clear 2])))
def removeCode (d : Bool) := Branch.switchCode (prepareRemove d).code SharedExit.code (fun _ => SharedExit.start)
def removeStart (d : Bool) := Link.left (len SharedExit.code) (prepareRemove d).first

def choices (d : Bool) := Branch.eitherCode (removeCode d) (Retained.program d).code
def select (d : Bool) (i : Label RetainedTest.blocks) :=
  if i=entry RetainedTest.blocks 4 then Link.right (len (removeCode d)) (Retained.program d).first
  else Link.left (Retained.program d).length (removeStart d)
def editCode (d : Bool) := Branch.switchCode (instruction RetainedTest.blocks) (choices d) (select d)
def editStart (d : Bool) := Link.left (len (choices d)) (entry RetainedTest.blocks 0)
def edits := Branch.eitherCode (editCode false) (editCode true)
def code := Branch.eitherCode createCode edits
def createAt (i : Fin (len createCode)) := Link.left (len edits) i
def editAt (d : Bool) : Fin (len (editCode d)) → Fin (len code) :=
   match d with
   | false => fun i => Link.right (len createCode) (Link.left (len (editCode true)) i)
   | true => fun i => Link.right (len createCode) (Link.right (len (editCode false)) i)
def start := createAt createStart
def left := editAt false (editStart false)
def right := editAt true (editStart true)
def program := Branch.native code start left right

theorem code_create (i) : code (createAt i)=Link.rename createAt (createCode i) := Branch.either_left ..

theorem code_edit (d) (i) : code (editAt d i)=Link.rename (editAt d) (editCode d i) := by
  cases d <;> simp only [code,edits,editAt,Branch.either_right,Branch.either_left,SoloReplace.rename_comp] <;> rfl

theorem adapt (d : Bool) : editAt d (editStart d)=(if d then right else left) := by cases d <;> rfl

def keepAt (d : Bool) (i : Fin (Retained.program d).length) :=
  Link.right (Fintype.card (Pos RetainedTest.blocks)) (Link.right (len (removeCode d)) i)
theorem code_keep (d) (i) : editCode d (keepAt d i)=Link.rename (keepAt d) ((Retained.program d).code i) := by
  simp only [editCode,choices,keepAt,Branch.switch_right,Branch.either_right,SoloReplace.rename_comp];rfl

theorem keep_prefix (d : Bool) (m : Memory) (h : ℕ) (x : Cell) (base : ℕ)
    (record : FingerTree.Code.read m.heap h 0=some (.ptr base)) (data : Base m.heap ⟨h,base,x.point⟩)
    (cx : Chain m.heap 1 [x]) (p : m.regs 0=.ptr h) (q : m.regs 1=.ptr x.addr) :
    ∃ n : Memory, Trace (withCode (editCode d)) ⟨editStart d,m.regs,m.heap⟩
      (Link.liftState (editCode d) (keepAt d) (⟨(Retained.program d).first,n.regs,n.heap⟩ : (Retained.routine d).machine.State))
      11 m.heap.keys.card ∧ n.heap=m.heap ∧ n.regs 0=m.regs 0 ∧ n.regs 1=m.regs 1 ∧ n.regs 9=m.regs 9 := by
  obtain ⟨n,test,heap,regs⟩ := RetainedTest.run m ⟨h,base,x.point⟩ [x] ⟨record,data⟩ cx p q
  have walk : Trace (machine RetainedTest.blocks) (RetainedTest.At 0 m) (RetainedTest.At 4 n) 10 m.heap.keys.card := by
    simpa [RetainedTest.answer] using test
  have path := Branch.head (choices d) (select d) walk (halt RetainedTest.blocks (b:=4) rfl rfl n)
  exact ⟨n,by simpa only [editStart,editCode,select,ite_true,keepAt,Link.liftState,Flow.state,RetainedTest.At,heap,max_self] using path,
    heap,SoloReplace.markPort regs⟩

end DCH.Merger.Physical.TwoSource

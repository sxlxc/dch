module

public import DCH.JoinDelete.ReplyCopy
import Mathlib.Tactic

/-! Pass the child’s copied interval directly to the parent’s merger and save both occurrences and the next return address. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ReplyCopy
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical
variable {h k : Storage} {d : Directory} {node : ℕ} {pre xs post : List Cell} {s t : Mem}

variable {mid upper child : ℕ} {next front : Word}

structure Parent (h : Storage) (mid upper child : ℕ) (next front : Word) : Prop where
  header : FingerTree.Code.read h mid 2=some (.ptr child)
  first : FingerTree.Code.read h child 1=some front
  up : FingerTree.Code.read h mid 4=some (.ptr upper)
  back : FingerTree.Code.read h upper 4=some next

theorem Parent.extend (old : Parent h mid upper child next front)
    (more : Extends h k) : Parent k mid upper child next front :=
  ⟨Merger.Physical.SourceSplice.Extends.read more old.header,Merger.Physical.SourceSplice.Extends.read more old.first,Merger.Physical.SourceSplice.Extends.read more old.up,Merger.Physical.SourceSplice.Extends.read more old.back⟩

def forward : Code := ops [.assignment (.copy 0 1),.assignment (.copy 12 0),
  .read 12 4 13,.read 13 4 14,.read 12 2 15,.read 15 1 2]

def relay : Routine 16 9 := .seq 0 program (forward.code 0)

structure Passed (s : Mem) (mid upper child : ℕ) (next front : Word) : Prop where
  occurrence : s.reg 0=.ptr mid
  thread : s.reg 2=front
  lower : s.reg 12=.ptr mid
  higher : s.reg 13=.ptr upper
  back : s.reg 14=next
  level : s.reg 15=.ptr child

theorem forward_runs (parent : Parent s.heap mid upper child next front)
    (curr : s.reg 12=.ptr mid) :
    ∃t,(forward.code 0).Runs s t 12 s.size ∧ t.heap=s.heap ∧
       t.reg 1=s.reg 0 ∧ Passed t mid upper child next front := by
  obtain ⟨a,ra,head⟩ := fetch parent.header
  obtain ⟨b,rb,one⟩ := fetch parent.first
  obtain ⟨c,rc,jump⟩ := fetch parent.up
  obtain ⟨z,rz,after⟩ := fetch parent.back
  cases Option.some.inj (ra.symm.trans rc)
  let t := (((((s.put 1 (s.reg 0)).put 0 (.ptr mid)).put 13 (.ptr upper)).put 14 next).put 15
    (.ptr child)).put 2 front
  have ev : forward.exec s=some t := by
    simp [forward,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,curr,ra,rb,rz,
      head,one,jump,after,Function.update]
  exact ⟨t,(forward.sound 0 ev).1,rfl,rfl,rfl,rfl,curr,rfl,rfl,rfl⟩

theorem relay_runs (s : Mem) (th : Thread s.heap node (pre++xs++post))
    (first : s.reg 0=firstWord xs (headAddr post)) (right : s.reg 1=ptr (headAddr post))
    (root : s.reg 4=.ptr node) (bases : ∀c∈xs,c.base=d.base c.point)
    (back : s.reg 8=.ptr mid) (parent : Parent s.heap mid upper child next front) :
    ∃t,relay.Runs s t (8*xs.length+30) (s.size+xs.length) ∧
      PacketCopy.FreshPacket d s.heap t.heap (xs.map Cell.point) (t.reg 1) ∧
      ForkPath.Packet d t.heap (xs.map Cell.point) (t.reg 1) ∧
      Extends s.heap t.heap ∧ Passed t mid upper child next front := by
  obtain ⟨a,copy,fresh,packet,more,cur,_⟩ := program_runs s th first right root bases
  obtain ⟨t,run,heap,ptr,done_⟩ := forward_runs (parent.extend more) (cur.trans back)
  have size := copy.output_size
  refine ⟨_,(Routine.seq_runs 0 copy run).mono (by omega) (by omega),?_,?_,?_,done_⟩
  · rw [ptr,heap];exact fresh
  · rw [ptr,heap];exact packet
  · rw [heap];exact more

end DCH.JoinDelete.Physical.ReplyCopy

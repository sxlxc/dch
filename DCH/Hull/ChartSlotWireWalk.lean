module

public import DCH.Hull.ChartSlotWireLine
import Mathlib.Tactic

/-! The linking loop charges at most thirty steps per output and nine per input occurrence, with no allocations. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

variable {a : Sources}

def walk : Program := .repeatWhile gate 0 turn

theorem walk_runs (s : Machine) (start : Ready s a Y) :
    ∃t,walk.Runs s t (cost a Y) s.size ∧ Fixed s t ∧ Scanned s.heap t.heap Y ∧
      ∀y∈Y,Matched t.heap a y ∧ word t.heap y.addr 2=some (s.reg 9) := by
  induction Y generalizing s a with
  | nil =>
    have stop : gate.target s=some false := by
      rw [gate,Comparison.target,start.on_.2.1,start.on_.2.2];rfl
    exact ⟨s,(Routine.while_done stop).mono (by unfold cost;omega) le_rfl,
      fun _ _ => rfl,Scanned.same _,by simp⟩
  | cons y Y ih =>
    have go : gate.target s=some true := by
      rw [gate,Comparison.target,start.on_.2.1,start.on_.2.2];rfl
    obtain ⟨side,tag,z,mem,_,base⟩ := start.aligned y List.mem_cons_self
    obtain ⟨u,L,x,R,split_,pt,run,post⟩ := turn_runs s side y tag start.on_ (start.both side)
      (start.paths side) start.output (List.mem_map.mpr ⟨z,mem,base⟩)
    have live := start.output.live y.addr List.mem_cons_self
    have edit : Scanned s.heap u.heap [y] := by rw [post.heap];exact Scanned.put live _ _
    have saved : Matched u.heap a y := by
      refine ⟨side,edit.tag tag,x,split_.symm ▸ List.mem_append_right _ List.mem_cons_self,pt,?_⟩
      rw [post.heap,marked_read live,ite_eq_left ⟨rfl,rfl⟩]
    obtain ⟨t,loop,hold,more,targets⟩ := ih u (start.more post split_ pt edit)
    have full := Routine.while_step (reg:=0) go run loop
    have size : u.size=s.size := congrArg Finset.card edit.1
    have price := rebate (y:=y) (Y:=Y) split_
    refine ⟨t,full.mono (by omega) (by omega),post.hold.trans hold,edit.append more,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl|later
    · have off := (List.nodup_cons.mp start.output.nodup).1
      refine ⟨more.matched off saved,?_⟩
      have now : word u.heap c.addr 2=some (s.reg 9) := by
        rw [post.heap,marked_read live];simp
      rw [word,FingerTree.Code.read,more.2.1 _ off];exact now
    · exact ⟨(targets _ later).1.before split_,(targets _ later).2.trans (congrArg some (post.hold 9 (by decide)))⟩

def input (i : Fin 16) : Fragment := .seq (ops [.read i 3 1,.read 1 1 1,
  .read i 4 8,.read 8 1 8,.read i 1 0,.assignment (.clear 2),.assignment (.copy i 9)]) setGate

def Held (s t : Machine) := ∀i : Fin 16, 10 ≤ i.val → t.reg i=s.reg i

def program (i : Fin 16) : Program := .seq 0 ((input i).code 0) walk

def pair (A B : List Vertex) : Sources := fun d => if d then B else A

theorem thread_head (ok : Thread H n Y) : word H n 1=some (cursor Y) := by
  refine ok.forward.1.trans (congrArg some ?_)
  cases Y <;> rfl

theorem program_runs (s : Machine) (port : Fin 16) (big : 9≤port.val)
    {dir left right : ℕ}
    (arg : s.reg port=.ptr n)
    (root : JoinLevel.Root s.heap n dir left right Y)
    (lhs : Thread s.heap left A) (rhs : Thread s.heap right B)
    (out : Ordered Y) (sorted : ∀b,Ordered (pair A B b))
    (aligned : Aligned s.heap (pair A B) Y) :
    ∃t,(program port).Runs s t (cost (pair A B) Y+18) s.size ∧
      Held s t ∧ Scanned s.heap t.heap Y ∧
      ∀y∈Y,Matched t.heap (pair A B) y ∧ word t.heap y.addr 2=some (.ptr n) := by
  obtain ⟨l,hl,first⟩ := Option.map_eq_some_iff.mp (thread_head lhs)
  obtain ⟨r,hr,last⟩ := Option.map_eq_some_iff.mp (thread_head rhs)
  let u := ((((s.put 1 (cursor A)).put 8 (cursor B)).put 0 (cursor Y)).put 2 .nil).put 9 (.ptr n)
  let v := u.put 3 (gateBit (cursor Y))
  have ev : (ops [.read port 3 1,.read 1 1 1,.read port 4 8,.read 8 1 8,
      .read port 1 0,.assignment (.clear 2),.assignment (.copy port 9)]).exec s=some u := by
    have left_ : JoinLevel.header dir left right Y 3=.ptr left := rfl
    have right_ : JoinLevel.header dir left right Y 4=.ptr right := rfl
    have top : JoinLevel.header dir left right Y 1=cursor Y := rfl
    simp [ops,Script.exec,Atom.exec,Assignment.eval,arg,root.data,hl,hr,left_,right_,top,
      u,Store.put,first,last,Function.update_of_ne (show port≠1 by omega),
      Function.update_of_ne (show port≠8 by omega),Function.update_of_ne (show port≠0 by omega),
      Function.update_of_ne (show port≠2 by omega)]
  have setup : (input port).exec s=some v := by
    rw [input,Script.exec,ev];exact gate_exec u rfl
  have init : Held s v := by
    intro i hi
    have ne (j : Fin 16) (lt : j.val<10) : i≠j := fun eq => Nat.not_lt_of_ge hi (eq.symm ▸ lt)
    simp [u,v,Store.put,Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 1 (by decide)),
      Function.update_of_ne (ne 2 (by decide)),Function.update_of_ne (ne 3 (by decide)),
      Function.update_of_ne (ne 8 (by decide)),Function.update_of_ne (ne 9 (by decide))]
  have start : Ready v (pair A B) Y := by
    refine ⟨⟨rfl,rfl,rfl⟩,fun d => by cases d <;> rfl,?_,sorted,root.level.cells,out,aligned⟩
    intro d;cases d
    · exact lhs.cells
    · exact rhs.cells
  obtain ⟨t,run,fixed,foot,done⟩ := walk_runs v start
  have both := Routine.seq_runs 0 ((input port).sound 0 setup).1 run
  have size : Script.cost (input port)=17 := rfl
  exact ⟨t,both.mono (by omega) (max_le le_rfl le_rfl),fun i hi => (fixed i (by omega)).trans (init i hi),foot,done⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire

module

public import DCH.JoinDelete.PacketCopy
import Mathlib.Tactic

/-! Recover the interval guards from the child’s returned first and past-the-end pointers, then copy only the packet to fresh parent cells. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ReplyCopy
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical
variable {h k : Storage} {d : Directory} {node : ℕ} {pre xs post : List Cell} {s t : Mem}

theorem previous (th : Thread h node (pre++xs)) :
    FingerTree.Code.read h ((headAddr xs).getD node) 8=some (ptr (lastAddr pre)) := by
  cases xs with
  | nil =>
    rw [List.append_nil] at th
    exact th.backward.1.trans (congrArg some (reverseLast pre))
  | cons a as =>
    have tail : Links h 8 ((node::(as.map Cell.addr).reverse)++(a.addr::(pre.map Cell.addr).reverse)) .nil := by
      simpa only [List.map_append,List.reverse_append,List.map_cons,List.reverse_cons,
        List.append_assoc,List.nil_append,List.cons_append] using th.backward
    exact ((links_append _ _ _).mp tail).2.1.trans (congrArg some (reverseLast pre))

def args : Code := .seq (ops [.assignment (.copy 8 12),.assignment (.clear 3)])
  (.seq (.branch (.equal 1 3) (assign (.copy 4 9)) (assign (.copy 1 9)))
    (.branch (.equal 0 3) (load 4 8 1) (load 0 8 1)))

def program : Routine 16 9 := .seq 0 (args.code 0) (PacketCopy.program.bank 6)

theorem args_runs (s : Mem) (th : Thread s.heap node (pre++xs++post))
    (first : s.reg 0=firstWord xs (headAddr post)) (right : s.reg 1=ptr (headAddr post))
    (root : s.reg 4=.ptr node) :
    ∃t,(args.code 0).Runs s t 10 s.size ∧ t.heap=s.heap ∧
      t.reg 9=.ptr ((headAddr post).getD node) ∧ t.reg 1=ptr (lastAddr pre) ∧
      t.reg 12=s.reg 8 ∧ ∀i : Fin 16, 13 ≤ i.val → t.reg i=s.reg i := by
  rw [List.append_assoc] at th
  have begin_ : s.reg 0=ptr (headAddr (xs++post)) := by
    rw [first]
    cases xs <;> rfl
  obtain ⟨row,lk,data⟩ := fetch (previous th)
  let t := (((s.put 12 (s.reg 8)).put 3 .nil).put 9
    (.ptr ((headAddr post).getD node))).put 1 (ptr (lastAddr pre))
  have ev : args.exec s=some t := by
    cases h : headAddr (xs++post) <;> rw [h] at begin_ lk <;> dsimp at lk <;>
      cases r : headAddr post <;>
        simp [args,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
          assign,load,t,lk,data,root,begin_,right,r,ptr,Store.put,Function.update]
  refine ⟨t,(args.sound 0 ev).1,rfl,rfl,rfl,rfl,?_⟩
  intro i hi
  simp only [t,Store.put,Function.update_of_ne (show i≠1 by omega),
    Function.update_of_ne (show i≠9 by omega),Function.update_of_ne (show i≠3 by omega),
    Function.update_of_ne (show i≠12 by omega)]

theorem program_runs (s : Mem) (th : Thread s.heap node (pre++xs++post))
    (first : s.reg 0=firstWord xs (headAddr post)) (right : s.reg 1=ptr (headAddr post))
    (root : s.reg 4=.ptr node) (bases : ∀c∈xs,c.base=d.base c.point) :
    ∃t,program.Runs s t (8*xs.length+17) (s.size+xs.length) ∧
      PacketCopy.FreshPacket d s.heap t.heap (xs.map Cell.point) (t.reg 0) ∧
      ForkPath.Packet d t.heap (xs.map Cell.point) (t.reg 0) ∧
      Extends s.heap t.heap ∧ t.reg 12=s.reg 8 ∧
      ∀i : Fin 16, 13 ≤ i.val → t.reg i=s.reg i := by
  obtain ⟨a,start,same,guard_,bound,held,kept⟩ := args_runs s th first right root
  have current : Thread a.heap node (pre++xs++post) := same.symm ▸ th
  obtain ⟨b,ys,run,allocated,_,packet,_,fresh⟩ :=
    PacketCopy.from_thread_owned (Store.base (K:=6) a) d node pre xs post current bases guard_ bound
  let t := b.extend (Store.extra (R:=10) (K:=6) a)
  have call := PacketCopy.program.bank_runs (Store.extra (R:=10) (K:=6) a) run
  rw [Store.extend_base] at call
  have size : (a.base (R:=10) (K:=6)).size=s.size :=
    congrArg (fun h : Storage => h.keys.card) same
  have out : t.reg 0=b.reg 0 := rfl
  have fixed (i : Fin 16) (hi : 10 ≤ i.val) : t.reg i=a.reg i := by
    fin_cases i <;> first | rfl | contradiction
  refine ⟨t,(Routine.seq_runs 0 start call).mono (by omega) (by omega),?_,?_,?_,
    (fixed 12 (by decide)).trans held,fun i hi => (fixed i (by omega)).trans (kept _ hi)⟩
  · rw [←same,out];exact fresh
  · rw [out];exact packet
  · rw [←same];exact fun _ _ h => allocated.lookup h

end DCH.JoinDelete.Physical.ReplyCopy

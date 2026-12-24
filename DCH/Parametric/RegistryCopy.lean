module

public import DCH.Parametric.RegistryPacket
import Mathlib.Tactic

/-! Walk one edge backwards and push the encountered line's stable
descriptor onto the output list. The controller uses the stored count. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Incidence Merger.Physical.BridgeCode
open scoped Classical

def collectLoad : Code := ops [.read 1 1 1,.read 1 3 5,.assignment (.arithmetic .sub 2 6 2)]
def push : Code := ops [.write 7 0 5,.write 7 1 4,.assignment (.copy 7 4)]
def iteration : Routine 14 6 := .seq 3 (collectLoad.code 3) (.seq 3 (Arena.blankPtr (R:=10) (F:=4) 7) (push.code 3))
def test := Comparison.less (3 : Fin 14) 2
def collect := Routine.repeatWhile test 3 iteration

def Ready (s : Mem) (c : Directory) (k : Lane) (cursor : Ref) (n : ℕ) (out : List Entry) :=
  s.reg 1=.ptr (c.link k cursor) ∧ s.reg 2=.scalar n ∧ s.reg 3=.scalar 0 ∧ s.reg 4=front out ∧ s.reg 6=.scalar 1

theorem iteration_runs {s : Mem} {c e state base k cur r n xs} (old : At c e base state) (p : Packet c base s.heap xs)
    (ready : Ready s c k cur (n+1) xs) (live : cur∈c.nodes.live) (more : r∈c.nodes.live) (back : (k.get state).prev cur=r) :
    ∃ t a,iteration.Runs s t 15 (s.size+1) ∧ Packet c base t.heap (⟨a,r⟩::xs) ∧
      Ready t c k r n (⟨a,r⟩::xs) ∧ t.size=s.size+1 ∧ t.reg 0=s.reg 0 := by
  have regs := (p.at_ old).lanes k
  have current := regs cur live
  have next_ := regs r more
  change s.heap.lookup (c.link k cur)=some _ at current
  change s.heap.lookup (c.link k r)=some _ at next_
  let b := ((s.put 1 (.ptr (c.link k r))).put 5 (.ptr (c.nodes.address r))).put 2 (.scalar n)
  have load_ : collectLoad.exec s=some b := by
    simp [collectLoad,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,ready.1,ready.2.1,ready.2.2.2.2,
      current,Incidence.Native.values,back,Directory.sites,next_,Directory.tail,b]
  let a := s.heap.keys.sup Nat.succ
  let z : Mem := ⟨Function.update b.reg 7 (.ptr a),s.heap.insert a (fun _ => .nil)⟩
  let cell : Entry := ⟨a,r⟩
  let t : Mem := ⟨Function.update z.reg 4 (.ptr a),s.heap.insert a (packetRow c cell (front xs))⟩
  have emp : a∉s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  have alloc : (Arena.blankPtr (R:=10) (F:=4) 7).Runs b z 1 (s.size+1) := Arena.blankPtr_runs b 7
  have write : push.exec z=some t := by
    simp [push,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,b,z,t,ready.2.2.2.1]
    congr 2;funext j;fin_cases j <;> rfl
  have all_ := Routine.seq_runs 3 (collectLoad.sound 3 load_).1 (Routine.seq_runs 3 alloc (push.sound 3 write).1)
  have sz := alloc.output_size
  have keys : t.heap.keys=insert a s.heap.keys := by ext i;simp [t,Finmap.mem_keys]
  exact ⟨t,a,all_.mono (by decide) (by omega),p.cons cell emp,
    ⟨rfl,rfl,ready.2.2.1,rfl,ready.2.2.2.2⟩,by change t.heap.keys.card=_;rw [keys,Finset.card_insert_of_notMem emp];rfl,rfl⟩

end DCH.IntervalTree.Registry.Native

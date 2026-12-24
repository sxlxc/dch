module

public import DCH.Merger.Machine.SourceHeader
public import DCH.Merger.Machine.RangeOutput
import Mathlib.Tactic

/-! The one-sided creation branch chooses its source from the actual
public roots, installs a permanent header, and returns the complete
ordered locator list. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SoloCreate
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice

def choose (b : Fin 3) : Block (Fin 3) :=
  match b.val with
  | 0 => ⟨[.clear 2],.equal 0 2 1 2⟩
  | 1 => ⟨[.copy 1 0],.go 2⟩
  | _ => ⟨[],.stop⟩

def move (b : Fin 2) : Block (Fin 2) := if b=0 then ⟨[.copy 1 0,.clear 3],.go 1⟩ else ⟨[],.stop⟩
abbrev marked := Link.thenCode (instruction choose) (SourceHeader.text_ false) (SourceHeader.start false)
abbrev prep := Link.thenCode marked (instruction move) (entry move 0)
abbrev text_ := Link.thenCode prep (instruction RangeOutput.blocks) (entry RangeOutput.blocks 0)
abbrev len {n : ℕ} (_ : Link.Bytecode n) := n
abbrev start := Link.left (len (instruction RangeOutput.blocks))
  (Link.left (len (instruction move)) (Link.left (len (SourceHeader.text_ false)) (entry choose 0)))
abbrev program := standard text_ start

theorem select (m : Memory) :
    ∃ n : Memory, Trace (machine choose) (state choose (entry choose 0) m) (state choose (entry choose 2) n) 4 m.heap.keys.card ∧
      n.heap=m.heap ∧ n.regs 0=(if m.regs 0=.nil then m.regs 1 else m.regs 0) := by
  let z := m.set 2 .nil
  by_cases h : m.regs 0=.nil
  · have a := block choose (b:=0) (dst:=1) (m:=m) (n:=z) rfl (by simp [choose,Jump.target,z,Memory.set,Function.update,h])
    let n := z.set 0 (m.regs 1)
    have b := block choose (b:=1) (dst:=2) (m:=z) (n:=n) (by simp [choose,runOps,Op.apply,n,z,Memory.set,Function.update]) rfl
    exact ⟨n,by simpa [choose,Op.allocations,z,Memory.set] using a.then_ b,rfl,by simp [n,Memory.set,h]⟩
  · have a := block choose (b:=0) (dst:=2) (m:=m) (n:=z) rfl (by simp [choose,Jump.target,z,Memory.set,Function.update,h])
    exact ⟨z,a.weaken (by simp [choose]) (by simp [choose,Op.allocations]),rfl,by simp [z,Memory.set,Function.update,h]⟩

set_option maxHeartbeats 2000000 in
theorem run (m : Memory) (xs : List Cell) (source : Chain m.heap 1 xs) (input : (if m.regs 0=.nil then m.regs 1 else m.regs 0)=head xs) :
    ∃ (r : CallResult program.machine.State) (root : ℕ), program.evaluates ⟨start,m.regs,m.heap⟩ r ∧
      r.output=xs.map Cell.addr ∧ Thread r.state.heap root xs ∧ r.state.reg 9=.ptr root ∧
      r.time≤14*xs.length+23 ∧ r.peak≤m.heap.keys.card+1+xs.length ∧
      r.state.heap.keys.card=m.heap.keys.card+1 := by
  obtain ⟨n,chosen,eq,p⟩ := select m
  obtain ⟨root,u,source_,th,hdr,last,zero,size,_,_⟩ := SourceHeader.run false xs n (eq ▸ source) (p.trans input)
  let t := (u.set 0 (u.regs 1)).set 3 .nil
  have set_ := block move (b:=0) (dst:=1) (m:=u) (n:=t) rfl rfl
  have cur : t.regs 0=nextAt (xs.map Cell.addr).reverse .nil := by simp [t,Memory.set,Function.update,last,reverseLast]
  have null : t.regs 2=.nil := by simp [t,Memory.set,Function.update,zero]
  obtain ⟨v,ids,emit,alloc,nodes,lastRoot⟩ := RangeOutput.run (code:=text_) (start:=start) _ _ t.heap th.backward.2
    (fun _ _ => by simp) t [] [] .nil (null ▸ Nodes.nil) cur (by simp [t,Memory.set])
  have chooseHalt := halt choose (b:=2) rfl rfl n
  have body := Link.sequence_runs (SourceHeader.start false) chosen source_ chooseHalt rfl rfl rfl
  have sourceHalt : SourceHeader.text_ false (SourceHeader.final_ false)=.halt := by
    rw [SourceHeader.text_,SourceHeader.final_,Link.right_code]
    have stop := halt SourceHeader.finish_ (b:=1) rfl rfl u
    change instruction SourceHeader.finish_ (entry SourceHeader.finish_ 1)=.halt at stop
    rw [stop]; rfl
  have midHalt : marked (Link.right _ (SourceHeader.final_ false))=.halt := by rw [marked,Link.right_code,sourceHalt]; rfl
  have prefix_ := Link.sequence_runs (entry move 0) body set_ midHalt rfl rfl rfl
  have moveHalt := halt move (b:=1) rfl rfl t
  change instruction move (entry move 1)=.halt at moveHalt
  have prepHalt : prep (Link.right _ (entry move 1))=.halt := by rw [prep,Link.right_code,moveHalt]; rfl
  have whole := Link.sequence_runs (entry RangeOutput.blocks 0) prefix_ emit prepHalt rfl rfl rfl
  let end_ := Link.liftState text_ (Link.right _) (RangeOutput.At 2 v)
  have stop := halt RangeOutput.blocks (b:=2) rfl rfl v
  change instruction RangeOutput.blocks (entry RangeOutput.blocks 2)=.halt at stop
  have finish : program.machine.code end_.pc=.halt := by change text_ (Link.right _ (entry RangeOutput.blocks 2))=.halt; rw [text_,Link.right_code,stop]; rfl
  have bound : Trace program.machine ⟨start,m.regs,m.heap⟩ end_ (14*xs.length+23) (m.heap.keys.card+1+xs.length) := by
    apply whole.weaken
    · simp [move]; omega
    · simp [Link.liftState,Flow.state,t,Memory.set,move,Op.allocations,size,eq]
  obtain ⟨c,tm,peak⟩ := bound.call finish
  let r : CallResult program.machine.State := ⟨{end_ with heap:=t.heap},xs.map Cell.addr,c.time,c.space⟩
  refine ⟨r,root,⟨end_,c,⟨ids,?_,alloc.nodup,?_⟩,rfl,rfl⟩,rfl,th,?_,tm,peak,by change u.heap.keys.card=_; simpa only [eq] using size⟩
  · change Nodes program v.heap (v.regs 2) ids (xs.map Cell.addr)
    simpa only [List.reverse_reverse,List.append_nil] using nodes
  · change {end_ with heap:=t.heap}={end_ with heap:=ids.foldl _ v.heap}
    rw [alloc.erase]
  · change v.regs 9=.ptr root
    rw [lastRoot]; simp [t,Memory.set,Function.update,hdr]

end DCH.Merger.Physical.SoloCreate

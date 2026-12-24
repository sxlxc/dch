module

public import DCH.Merger.Machine.PublicSplice
import Mathlib.Tactic

/-! Install a permanent two-ended header above an arbitrary public
source packet. Both boundaries and the occurrence predecessor pointers
are initialized by a single linked pointer program. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SourceHeader
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice

def setupCode (b : Fin 2) : Block (Fin 2) :=
  if b=0 then ⟨[.copy 0 5,.clear 1,.clear 2],.go 1⟩ else ⟨[],.stop⟩

def finish_ (b : Fin 2) : Block (Fin 2) :=
  if b=0 then ⟨[.allocate 9,.put ⟨9,1,5⟩,.put ⟨9,8,1⟩],.go 1⟩ else ⟨[],.stop⟩

abbrev mid (d : Bool) := Link.thenCode (instruction setupCode) (instruction (SourceRows.blocks d)) (entry (SourceRows.blocks d) 0)
abbrev text_ (d : Bool) := Link.thenCode (mid d) (instruction finish_) (entry finish_ 0)
abbrev start (d : Bool) := Link.left (Fintype.card (Pos finish_)) (Link.left (Fintype.card (Pos (SourceRows.blocks d))) (entry setupCode 0))
abbrev final_ (d : Bool) := Link.right (Fintype.card (Pos setupCode)+Fintype.card (Pos (SourceRows.blocks d))) (entry finish_ 1)

def headerRow (xs : List Cell) : Fin 9 → Word :=
  Function.update (Function.update (fun _ => .nil) 1 (head xs)) 8 (ptr (lastAddr xs))

theorem run (d : Bool) (xs : List Cell) (m : Memory) (chain : Chain m.heap 1 xs) (arg : m.regs 0=head xs) :
    ∃ (root : ℕ) (n : Memory), Trace (withCode (text_ d)) ⟨start d,m.regs,m.heap⟩ ⟨final_ d,n.regs,n.heap⟩
      (7*xs.length+11) (m.heap.keys.card+1) ∧ Thread n.heap root xs ∧ n.regs 9=.ptr root ∧
      n.regs 1=ptr (lastAddr xs) ∧ n.regs 2=.nil ∧ n.heap.keys.card=m.heap.keys.card+1 ∧
      (∃ k : Storage, SourceRows.Frame m.heap k xs ∧ n.heap=k.insert root (headerRow xs) ∧ root∉k.keys) ∧
      ∀ i : Fin 10, 6 ≤ i.val → i≠9 → n.regs i=m.regs i := by
  let initial := ((m.set 5 (head xs)).set 1 .nil).set 2 .nil
  have begin_ := block setupCode (b:=0) (dst:=1) (m:=m) (n:=initial)
    (by simp [setupCode,runOps,Op.apply,initial,Memory.set,arg]) rfl
  obtain ⟨u,walk,frame,rows,_,last,registers⟩ := SourceRows.walk_state d xs .nil initial chain
    (by simp [initial,Memory.set,Function.update,arg]) (by simp [initial,Memory.set,Function.update]) (by simp [initial,Memory.set])
  have headReg : u.regs 5=head xs := by rw [registers 5 (by decide)]; simp [initial,Memory.set,Function.update]
  have endReg : u.regs 1=ptr (lastAddr xs) := by change u.regs 1=SourceRows.lastFrom (ptr none) xs at last; rw [lastFrom_eq] at last; simpa [lastWord] using last
  let v : Memory := ⟨Function.update u.regs 9 (.ptr u.fresh),u.heap.insert u.fresh (headerRow xs)⟩
  have end_ := block finish_ (b:=0) (dst:=1) (m:=u) (n:=v)
    (by simp [finish_,runOps,Op.apply,change,v,headerRow,headReg,endReg,Function.update,Finmap.insert_insert]) rfl
  have stop1 := halt setupCode (b:=1) rfl rfl initial
  have stop2 := halt (SourceRows.blocks d) (b:=2) rfl rfl u
  have first := Link.sequence_runs (entry (SourceRows.blocks d) 0) begin_ walk stop1 rfl rfl rfl
  have endMid : mid d (Link.right _ (entry (SourceRows.blocks d) 2))=.halt := by
    rw [mid,Link.right_code]; change instruction (SourceRows.blocks d) (entry (SourceRows.blocks d) 2)=.halt at stop2
    rw [stop2]; rfl
  have whole := Link.sequence_runs (entry finish_ 0) first end_ endMid rfl rfl rfl
  have keys : u.heap.keys=m.heap.keys := frame.keys
  have ex := Extends.insert u.heap u.fresh (headerRow xs) u.fresh_absent
  have cur : Chain u.heap 1 xs := frame.chain (by decide) chain
  have cells : Chain v.heap 1 xs := ex.chain cur
  have fr : u.fresh∉xs.map Cell.addr := fun h => u.fresh_absent (cur.live _ h)
  have header : Thread v.heap u.fresh xs := ⟨⟨by simp [v,headerRow,FingerTree.Code.read,Function.update,nextAt,head]; cases xs <;> rfl,
    chain_fields cells⟩,⟨by simp [v,headerRow,FingerTree.Code.read,reverseLast],Extends.links ex (rows_fields rows)⟩,
    List.nodup_cons.mpr ⟨fr,cur.nodup⟩,cells⟩
  exact ⟨u.fresh,v,whole.weaken (by simp [setupCode,finish_]; omega)
    (by simp [setupCode,finish_,Op.allocations,keys,initial,Memory.set,Flow.state,Link.liftState,SourceRows.At]),
    header,by simp [v],by simp [v,Function.update,endReg],by simp [v,Function.update,registers 2 (by decide),initial,Memory.set],
    by change (u.heap.insert u.fresh (headerRow xs)).keys.card=_; rw [insertKeys,Finset.card_insert_of_notMem u.fresh_absent,keys],⟨_,frame,rfl,u.fresh_absent⟩,
    fun i h ne => by simp [v,Function.update,ne,registers i (by omega),initial,Memory.set,show i≠2 from by omega,
      show i≠1 from by omega,show i≠5 from by omega]⟩

end DCH.Merger.Physical.SourceHeader

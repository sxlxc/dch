module

public import DCH.JoinDelete.TombstoneFlush
public import DCH.Merger.Machine.RetireSource
import Mathlib.Tactic

/-! Once the parent has read the child's upward link it clears the
downward link and releases the returned occurrence. Repeating this on
the unwind reclaims the path with constant work at each visited fork. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

structure Detached (d : Directory) (h : Storage) (p : Point) (slot : ℕ) : Prop where
  payload : HasPayload h ⟨slot,d.base p,p⟩
  bottom : FingerTree.Code.read h slot 5=some .nil

theorem Detached.preserve {d h k p slot f} (old : Detached d h p slot) (fr : Preserves h k f)
    (z : (0 : Fin 9)≠f) (o : (1 : Fin 9)≠f) (down : (5 : Fin 9)≠f) : Detached d k p slot := by
  obtain ⟨⟨edge,row,lk,x,y⟩,bottom⟩ := old
  have xx : FingerTree.Code.read h (d.base p) 0=some (.scalar p.1) := by simpa [FingerTree.Code.read,lk] using x
  have yy : FingerTree.Code.read h (d.base p) 1=some (.scalar p.2) := by simpa [FingerTree.Code.read,lk] using y
  obtain ⟨r,l,vx⟩ := fetch ((fr.2 _ 0 z).trans xx)
  exact ⟨⟨(fr.2 _ 0 z).trans edge,r,l,vx,by simpa [FingerTree.Code.read,l] using (fr.2 _ 1 o).trans yy⟩,
    (fr.2 _ 5 down).trans bottom⟩

theorem Detached.extend {d h k p slot} (old : Detached d h p slot) (ext : Extends h k) : Detached d k p slot :=
  ⟨⟨SourceSplice.Extends.read ext old.payload.1,by
    obtain ⟨r,lk,x,y⟩ := old.payload.2;exact ⟨r,ext _ _ lk,x,y⟩⟩,SourceSplice.Extends.read ext old.bottom⟩

def unwound (h : Storage) (parent below : ℕ) := (setField h parent 5 .nil).erase below
def popped (m : Mem) (parent below : ℕ) : Mem := ⟨(m.put 3 .nil).reg,unwound m.heap parent below⟩
def clearDown : Code := ops [.assignment (.clear 3),.write 10 5 3]
def freeOld : Routine 16 9 := ⟨2,0,fun l => if l=0 then .release 2 1 else .halt⟩
def unwind : Routine 16 9 := .seq 0 (clearDown.code 0) freeOld

theorem unwind_runs (m : Mem) (parent below : ℕ) (pos : m.reg 10=.ptr parent) (old : m.reg 2=.ptr below)
    (live : parent∈m.heap.keys) (used : below∈m.heap.keys) :
    unwind.Runs m (popped m parent below) 6 m.size ∧ (popped m parent below).size+1=m.size := by
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  let k : Mem := ⟨(m.put 3 .nil).reg,setField m.heap parent 5 .nil⟩
  have put : clearDown.exec m=some k := by simp [clearDown,ops,Script.exec,Atom.exec,Assignment.eval,pos,lk,k,setField,Store.put,Function.update]
  have keys : k.heap.keys=m.heap.keys := set_keys ..
  have used' : below∈k.heap := Finmap.mem_keys.mp (keys ▸ used)
  let z := popped m parent below
  have tick : freeOld.machine.step (freeOld.state freeOld.first k)=some (freeOld.state (1 : Fin 2) z) := by
    change below∈setField m.heap parent 5 .nil at used'
    simp [freeOld,Routine.machine,Routine.state,PointerMachine.step,old,Store.put,Function.update,used',z,popped,unwound,k]
  have sz : z.size+1=m.size := by
    change (k.heap.erase below).keys.card+1=m.heap.keys.card
    rw [Finmap.keys_erase,Finset.card_erase_add_one (Finmap.mem_keys.mpr used'),keys]
  have free : freeOld.Runs k z 1 m.size := by
    refine ⟨(1 : Fin 2),rfl,(Trace.step tick (.refl _)).weaken le_rfl ?_⟩
    change max k.size z.size≤m.size
    have same : k.size=m.size := congrArg Finset.card keys
    omega
  exact ⟨(Routine.seq_runs 0 (clearDown.sound 0 put).1 free).mono le_rfl (max_self _).le,sz⟩

/-- A different point's entire outgoing packet survives unlinking and
release. Physical payloads rule out aliasing the retired shell, either as
a packet shell or as a coordinate-bearing base. -/
theorem unwound_chain {d h p below} (parent : ℕ) (old : Detached d h p below) {xs : List Cell}
    (ch : Chain h 1 xs) (outside : ∀ q∈xs,q.point≠p) (parentLive : parent∈h.keys) :
    Chain (unwound h parent below) 1 xs := by
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp parentLive))
  have fr : Preserves h (setField h parent 5 .nil) 5 := by
    simpa [setField,lk] using (Preserves.edit lk (5 : Fin 9) .nil)
  have edited := fr.chain (by decide : (0 : Fin 9)≠5) (by decide : (1 : Fin 9)≠5) (by decide : (1 : Fin 9)≠5) ch
  have no (q) (hq : q∈xs) : q.addr≠below ∧ q.base≠below :=
    ⟨fun e => outside q hq (shell_same (Chain.hasPayload ch hq) old.payload e),
      base_not_shell (Chain.hasPayload ch hq).2 old.payload⟩
  apply build_chain
  · apply (chain_fields edited).erase
    exact fun bad => by obtain ⟨q,hq,addr⟩ := List.mem_map.mp bad;exact (no q hq).1 addr
  · intro q hq
    exact (Chain.hasPayload edited hq).erase (no q hq).1 (no q hq).2

theorem unwound_thread {d h p below} (parent : ℕ) (old : Detached d h p below) {xs : List Cell} {node : ℕ}
    (th : Thread h node xs) (header : node≠below) (outside : ∀ q∈xs,q.point≠p) (parentLive : parent∈h.keys) :
    Thread (unwound h parent below) node xs := by
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp parentLive))
  have fr : Preserves h (setField h parent 5 .nil) 5 := by
    simpa [setField,lk] using (Preserves.edit lk (5 : Fin 9) .nil)
  have edited : Thread (setField h parent 5 .nil) node xs := ⟨th.forward.copy (fun i _ => fr.2 i 1 (by decide)),
    th.backward.copy (fun i _ => fr.2 i 8 (by decide)),th.unique,fr.chain (by decide) (by decide) (by decide) th.cells⟩
  exact edited.erase below header (fun q hq e => outside q hq (shell_same (Chain.hasPayload th.cells hq) old.payload e))
    (fun q hq => base_not_shell (Chain.hasPayload th.cells hq).2 old.payload)

def forgetArgs (r : Fin 16) : Code := ops [.assignment (.copy r 2),.read 2 0 10]
def forget (r : Fin 16) : Routine 16 9 := .seq 0 ((forgetArgs r).code 0) unwind
def forgotten (m : Mem) (base slot : ℕ) := popped ((m.put 2 (.ptr slot)).put 10 (.ptr base)) base slot

/-- At the highest occurrence of the tombstone the base itself is the
anchor. The unique remaining pivot is released in eleven instructions. -/
theorem forget_runs (r : Fin 16) (m : Mem) (d : Directory) (p : Point) (slot : ℕ)
    (arg : m.reg r=.ptr slot) (detached : Detached d m.heap p slot) :
    (forget r).Runs m (forgotten m (d.base p) slot) 11 m.size ∧
      (forgotten m (d.base p) slot).size+1=m.size := by
  obtain ⟨row,lk,base⟩ := fetch detached.payload.1
  obtain ⟨_,bl,_,_⟩ := detached.payload.2
  let z := (m.put 2 (.ptr slot)).put 10 (.ptr (d.base p))
  have prep : (forgetArgs r).exec m=some z := by simp [forgetArgs,ops,Script.exec,Atom.exec,Assignment.eval,arg,lk,base,z,Store.put,Function.update]
  obtain ⟨pop,less⟩ := unwind_runs z (d.base p) slot (by simp [z,Store.put]) (by simp [z,Store.put,Function.update])
    (Finmap.mem_of_lookup_eq_some bl) (Finmap.mem_of_lookup_eq_some lk)
  exact ⟨(Routine.seq_runs 0 ((forgetArgs r).sound 0 prep).1 pop).mono le_rfl (max_self _).le,less⟩

end DCH.JoinDelete.Physical.ForkPath

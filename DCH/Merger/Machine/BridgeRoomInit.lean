module

public import DCH.Merger.Machine.BridgeFindPublish

/-! Allocate the outgoing and incoming rows for a newly created public
locator. Both incidences start empty and the four equality-index fields
of the outgoing row start null. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def connectRooms : Code := .seq (putField 34 3 35) (putField 0 7 34)
def attachRooms : Routine R F := .seq 5 (allocate 34) (.seq 5 (allocate 35) (connectRooms.code 5))
def initialRoom (second : ℕ) : Fin 9→Word := Function.update (fun _ => .nil) 3 (.ptr second)

theorem attach_rooms (s : Mem) (handle : ℕ) (ptr : s.reg 0=.ptr handle) (live : handle∈s.heap.keys) :
    ∃ (t : Mem) (out_ inc : ℕ),
      attachRooms.Runs s t (connectRooms.cost+4) (s.size+2) ∧ out_∉s.heap.keys ∧ inc∉s.heap.keys ∧ out_≠inc ∧
      t.heap=((setField s.heap handle 7 (.ptr out_)).insert out_ (initialRoom inc)).insert inc (fun _ => .nil) ∧
      Slots t.heap handle (fun l => if l then out_ else inc) (fun _ => none) ∧
      (∀ f,f≠3 → read t.heap out_ f=some .nil) ∧ (∀ f,read t.heap inc f=some .nil) ∧
      ∀ k,k≠34 → k≠35 → t.reg k=s.reg k := by
  let out_ := fresh s
  let u := allocation s 34
  let inc := fresh u
  let v := allocation u 35
  have nout : out_∉s.heap.keys := fresh_unused s
  have pinc : inc∉u.heap.keys := fresh_unused u
  have outU : out_∈u.heap.keys := by simp [u,out_,allocation,insertKeys]
  have apart : out_≠inc := fun eq => pinc (eq ▸ outU)
  have ninc : inc∉s.heap.keys := fun m => pinc (by simp [u,allocation,insertKeys,m])
  have one : out_≠handle := fun eq => nout (eq ▸ live)
  have two : inc≠handle := fun eq => ninc (eq ▸ live)
  let w : Mem := {v with heap:=setField v.heap out_ 3 (.ptr inc)}
  let t : Mem := {w with heap:=setField w.heap handle 7 (.ptr out_)}
  have vout : out_∈v.heap.keys := by simp [v,allocation,insertKeys,outU]
  have hV : handle∈v.heap.keys := by simp [v,u,allocation,insertKeys,live]
  have hW : handle∈w.heap.keys := by simpa [w,set_keys] using hV
  have wr : (putField 34 3 35).exec v=some w := putField_exec rfl vout
  have hd : (putField 0 7 34).exec w=some t := putField_exec ptr hW
  have attach : connectRooms.exec v=some t := by simp only [connectRooms,Script.exec,wr,Option.bind_some,hd]
  let raw := ((setField s.heap handle 7 (.ptr out_)).insert out_ (initialRoom inc)).insert inc (fun _ => Word.nil)
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  have image_ : t.heap=raw := by
    change setField (setField ((s.heap.insert out_ (fun _ => Word.nil)).insert inc (fun _ => Word.nil)) out_ 3 (.ptr inc)) handle 7 (.ptr out_)=raw
    simp only [setField,Finmap.lookup_insert_of_ne _ apart,Finmap.lookup_insert,Finmap.lookup_insert_of_ne _ one.symm,
      Finmap.lookup_insert_of_ne _ two.symm,lk]
    apply Finmap.ext_lookup
    intro k
    by_cases eq : k=handle
    · subst k;simp [raw,setField,lk,Finmap.lookup_insert_of_ne _ one.symm,Finmap.lookup_insert_of_ne _ two.symm]
    by_cases o : k=out_
    · subst k;simp [raw,initialRoom,Finmap.lookup_insert_of_ne _ apart,Finmap.lookup_insert_of_ne _ one]
    by_cases i : k=inc
    · subst k;simp [raw,Finmap.lookup_insert_of_ne _ apart.symm,Finmap.lookup_insert_of_ne _ two]
    simp [raw,setField,lk,Finmap.lookup_insert_of_ne _ eq,Finmap.lookup_insert_of_ne _ o,Finmap.lookup_insert_of_ne _ i]
  have first : read t.heap handle 7=some (.ptr out_) := by
    rw [image_];simp [raw,FingerTree.Code.read,Finmap.lookup_insert_of_ne _ one.symm,Finmap.lookup_insert_of_ne _ two.symm,setField,lk]
  have outgoing (f : Fin 9) : read t.heap out_ f=some (initialRoom inc f) := by
    rw [image_];simp [raw,FingerTree.Code.read,Finmap.lookup_insert_of_ne _ apart]
  have incoming (f : Fin 9) : read t.heap inc f=some .nil := by rw [image_];simp [raw,FingerTree.Code.read]
  have emptyOut (f : Fin 9) (n : f≠3) : read t.heap out_ f=some .nil := by simpa [initialRoom,n] using outgoing f
  have szU : u.size=s.size+1 := by simp [u,allocation,Store.size,insertKeys,Finset.card_insert_of_notMem (fresh_unused s)]
  have szV : v.size=u.size+1 := by simp [v,allocation,Store.size,insertKeys,Finset.card_insert_of_notMem (fresh_unused u)]
  have call := Routine.seq_runs 5 (allocate_runs s 34) (Routine.seq_runs 5 (allocate_runs u 35) (Script.sound _ 5 attach).1)
  refine ⟨t,out_,inc,call.mono (by omega) (by rw [szV,szU];omega),nout,ninc,apart,image_,⟨first,?_,?_,?_⟩,emptyOut,incoming,?_⟩
  · simpa [initialRoom] using outgoing 3
  · intro l _;cases l;exact incoming 0;exact emptyOut 0 (by decide)
  · intro l x eq;contradiction
  · intro k n m;exact (Function.update_of_ne m ..).trans (Function.update_of_ne n ..)

end DCH.Merger.Physical.BridgeCode.Capture

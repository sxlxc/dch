module

public import DCH.Merger.Machine.LostEqualityReserve

/-! Release a detached site interval up to its saved stop cursor.
The stop may be null or a live record in the untouched suffix. The
next pointer is fetched before each release, once per removed site. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open BridgeCode.Capture FingerTree.Code.Flow
open scoped Classical

def dropSites : Routine R F :=
  ⟨5,0,![.equal 52 55 4 1,.read 52 1 87 2,.release 52 3,.copy 87 52 0,.halt]⟩

theorem drop_sites (s : Mem) (ids : List ℕ) (stop : Word) (once : ids.Nodup)
    (thread : Links s.heap 1 ids stop) (end_ : ∀i∈ids,Word.ptr i≠stop)
    (first : s.reg 52=nextAt ids stop) (last : s.reg 55=stop) :
    ∃t,dropSites.Runs s t (4*ids.length+1) s.size ∧ t.heap=eraseAll s.heap ids ∧
      t.size+ids.length=s.size ∧ ∀j : Reg,j≠52 → j≠87 → t.reg j=s.reg j := by
  let Q := dropSites
  induction ids generalizing s with
  | nil =>
    have done_ : Q.machine.step (Q.state (0 : Fin 5) s)=some (Q.state (4 : Fin 5) s) := by
      simp [Q,dropSites,Routine.machine,Routine.state,PointerMachine.step,first,last,nextAt]
    exact ⟨s,⟨(4 : Fin 5),rfl,(Trace.step done_ (.refl _)).weaken le_rfl (by simp [Routine.state,Store.size])⟩,
      rfl,rfl,fun _ _ _ => rfl⟩
  | cons i ids ih =>
    obtain ⟨row,lookup,link⟩ := fetch thread.1
    have live := Finmap.mem_of_lookup_eq_some lookup
    let next := nextAt ids stop
    let v := Function.update s.reg 87 next
    let h := s.heap.erase i
    let u : Mem := ⟨Function.update v 52 next,h⟩
    have tag : s.reg 52=.ptr i := first
    have guard := end_ i List.mem_cons_self
    have cur : v 52=.ptr i := tag
    have follow : v 87=next := rfl
    have rest : Links u.heap 1 ids stop := thread.2.copy (fun j m => by
      have ne : j≠i := fun eq => (List.nodup_cons.mp once).1 (eq ▸ m)
      simp [u,h,FingerTree.Code.read,Finmap.lookup_erase_ne ne])
    have size : u.size+1=s.size := by
      change (s.heap.erase i).keys.card+1=s.heap.keys.card
      rw [Finmap.keys_erase,Finset.card_erase_add_one (Finmap.mem_keys.mpr live)]
    obtain ⟨t,⟨pc,halt,walk⟩,exact_,count,regs⟩ :=
      ih u (List.nodup_cons.mp once).2 rest (fun j m => end_ j (.tail _ m)) rfl last
    have one : Q.machine.step (Q.state (0 : Fin 5) s)=some (Q.state (1 : Fin 5) s) := by
      simp [Q,dropSites,Routine.machine,Routine.state,PointerMachine.step,tag,last,guard]
    have two : Q.machine.step (Q.state (1 : Fin 5) s)=some (Q.state (2 : Fin 5) ⟨v,s.heap⟩) := by
      simp [Q,dropSites,Routine.machine,Routine.state,PointerMachine.step,tag,lookup,link,v,next]
    have three : Q.machine.step (Q.state (2 : Fin 5) ⟨v,s.heap⟩)=some (Q.state (3 : Fin 5) ⟨v,h⟩) := by
      simp [Q,dropSites,Routine.machine,Routine.state,PointerMachine.step,cur,live,h]
    have four : Q.machine.step (Q.state (3 : Fin 5) ⟨v,h⟩)=some (Q.state (0 : Fin 5) u) := by
      simp [Q,dropSites,Routine.machine,Routine.state,PointerMachine.step,follow,u]
    have run := Trace.step one (Trace.step two (Trace.step three (Trace.step four walk)))
    refine ⟨t,⟨pc,halt,run.weaken (by simp;omega) ?_⟩,exact_,?_,
      fun j a b => (regs j a b).trans ((Function.update_of_ne a ..).trans (Function.update_of_ne b ..))⟩
    · change max s.size (max s.size (max s.size (max u.size u.size)))≤s.size;omega
    · rw [List.length_cons];omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex

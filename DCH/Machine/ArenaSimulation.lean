module

public import DCH.Machine.ArenaOrdinary
import Mathlib.Tactic

/-! The ownership compiler simulates each original instruction with a
bounded number of primitive steps and the same transient record count. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Arena
open RecordFields HeapFrame Protection FingerTree.Code.Flow
open scoped Classical

theorem View.wrap_eq {D s t e xs} (v : View (R:=R) (F:=F) D s t e xs) : wrap t.reg e s.heap=t := by
  cases t with | mk regs h => exact congrArg (Store.mk regs) v.heap.symm

theorem State_fresh_card {M : PointerMachine} (s : M.State) : (s.heap.insert s.fresh (fun _ => Word.nil)).keys.card=s.heap.keys.card+1 := by
  have eq : (s.heap.insert s.fresh (fun _ => Word.nil)).keys=insert s.fresh s.heap.keys := by ext;simp [Finmap.mem_keys]
  rw [eq,Finset.card_insert_of_notMem (fresh_not_mem s)]

def Segment (P : Routine R F) (D : Finset ℕ) (a b : P.machine.State) (s : Mem R F) (e : Extra 2) :=
  ∃ t g ys,View D (data b) t g ys ∧ (∀i∈D,g i=e i) ∧
    Trace (program P).machine ((program P).state (entry P a.pc) s) ((program P).state (entry P b.pc) t)
      18 (max a.heap.keys.card b.heap.keys.card)

theorem alloc_segment_live (P : Routine R F) {D a b s e xs} (old : View D (data (M:=P.machine) a) s e xs)
    (live : D⊆a.heap.keys) {r j} (op : P.code a.pc=.alloc r j) (run : P.machine.step a=some b) :
    Segment P D a b s e := by
  simp [PointerMachine.step,Routine.machine,op] at run;subst b
  let k := a.heap.insert a.fresh (fun _ => Word.nil)
  let v := asHead s.reg r a.fresh
  let g := inserted e xs a.fresh
  let t := wrap v g k
  obtain ⟨region,same⟩ := old.region.insert (fresh_not_mem a) (fun hi => fresh_not_mem a (live hi)) (fun _ => .nil)
  have native := alloc_runs s.reg e a.heap xs r old.region.resident old.first old.zero
  change (alloc r).Runs (wrap s.reg e a.heap) t 10 (a.heap.keys.card+1) at native
  have shaped : wrap s.reg e a.heap=s := old.wrap_eq
  rw [shaped] at native
  have machine := embed_alloc P op native
  refine ⟨t,g,a.fresh::xs,⟨region,rfl,?_,Function.update_self ..,?_⟩,same,machine.weaken (by decide) ?_⟩
  · intro d
    change Function.update (Function.update s.reg (port r) (Word.ptr a.fresh)) (head R) (Word.ptr a.fresh) (port d)=Function.update a.reg r (Word.ptr a.fresh) d
    rw [Function.update_of_ne (show port d≠head R from port_ne d 0)]
    by_cases eq : d=r
    · subst d;simp
    · rw [Function.update_of_ne eq,Function.update_of_ne (show port d ≠ port r from fun h => eq (Fin.castAdd_inj.mp h))]
      exact old.ports d
  · exact (Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠0)) ..).trans
      ((Function.update_of_ne (port_ne r 3).symm ..).trans old.zero)
  · change _≤max _ (a.heap.insert a.fresh (fun _ => Word.nil)).keys.card
    rw [State_fresh_card];exact le_max_right ..

theorem alloc_segment (P : Routine R F) {D G a b s e xs} (old : View D (data (M:=P.machine) a) s e xs)
    (guarded : Guard G (data a)) (covers : D⊆G) {r j} (op : P.code a.pc=.alloc r j) (run : P.machine.step a=some b) :
    Segment P D a b s e := alloc_segment_live P old (covers.trans guarded.live) op run

theorem release_segment (P : Routine R F) {D G a b s e xs} (old : View D (data (M:=P.machine) a) s e xs)
    (guarded : Guard G (data a)) (covers : D⊆G) {r j} (op : P.code a.pc=.release r j) (run : P.machine.step a=some b) :
    Segment P D a b s e := by
  cases addr : a.reg r <;> simp [PointerMachine.step,Routine.machine,op,addr] at run
  rename_i k
  by_cases live : k∈a.heap <;> simp [guard,live] at run
  subst b
  have avoid := guarded.registers r
  change Avoid G (a.reg r) at avoid
  rw [addr,ptr_avoids] at avoid
  have mem := (old.region.mem k).mpr ⟨Finmap.mem_keys.mpr live,fun hi => avoid (covers hi)⟩
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
  let g := unlinked e pre post
  let t := wrap (without s.reg pre post) g (a.heap.erase k)
  obtain ⟨reg,same⟩ := old.region.erase
  have native := release_runs s.reg e a.heap pre post r k old.region.resident ((old.ports r).trans addr) old.first old.zero
  have shaped : wrap s.reg e a.heap=s := old.wrap_eq
  rw [shaped] at native
  have machine := embed_release P op native
  refine ⟨t,g,pre++post,⟨reg,rfl,?_,Function.update_self ..,?_⟩,same,machine.weaken le_rfl (le_max_left ..)⟩
  · intro d
    exact (Function.update_of_ne (port_ne d 0) ..).trans ((Function.update_of_ne (port_ne d 2) ..).trans
      ((Function.update_of_ne (port_ne d 1) ..).trans (old.ports d)))
  · exact (Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠0)) ..).trans
      ((Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠2)) ..).trans
        ((Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠1)) ..).trans old.zero))

theorem segment (P : Routine R F) {D G a b s e xs} (old : View D (data (M:=P.machine) a) s e xs)
    (guarded : Guard G (data a)) (covers : D⊆G) (run : P.machine.step a=some b) : Segment P D a b s e := by
  by_cases plain : Plain (P.code a.pc)
  · obtain ⟨t,model,walk⟩ := ordinary_run P old plain run
    exact ⟨t,e,xs,model,fun _ _ => rfl,walk.weaken (by decide) le_rfl⟩
  · cases op : P.code a.pc <;> simp [Plain,op] at plain
    · exact alloc_segment P old guarded covers op run
    · exact release_segment P old guarded covers op run

end DCH.PointerMachine.Arena

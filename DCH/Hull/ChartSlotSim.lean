module

public import DCH.Hull.ChartSlotLive
import Mathlib.Tactic

/-! A logical allocator and a packed allocator use different fresh
names. Extend an injective pointer renaming at each allocation while
fixing every previously live address. The physical increase in size
is exactly twice the logical one. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame FingerTree.Code.Flow
open scoped Classical

variable {R : ℕ}

variable {P : Code R} {m frame : Rows 6} {H : Rows 9} {mate : ℕ → ℕ}
  {s : Host R} {x : Fin R → Word} {a b : P.machine.State} {f : Names}

theorem View.size (v : View H x s m frame mate) :
    s.size=m.keys.card+frame.keys.card := by
  have union : s.heap.keys=m.keys∪frame.keys := by rw [v.union];ext;simp [Finmap.mem_keys]
  exact (congrArg Finset.card union).trans
    (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr v.disjoint))

structure Sim (P : Code R) (a : P.machine.State) (s : Host R) (m frame : Rows 6)
    (f : Names) (H : Rows 9) (mate : ℕ → ℕ) : Prop where
  live : Opened a.heap a.reg
  names : Embeds f ∅ a.heap H
  fields : View H (HeapFrame.row f a.reg) s m frame mate

structure Progress (P : Code R) (a b : P.machine.State) (s t : Host R) (m k : Rows 6)
    (f g : Names) : Prop where
  in_use : a.heap.keys⊆b.heap.keys
  allocated : m.keys⊆k.keys
  old : ∀i∈a.heap.keys,g i=f i
  delta : t.size+2*a.heap.keys.card=s.size+2*b.heap.keys.card

theorem simulate_step (state : Sim P a s m frame f H mate)
    (ev : P.machine.step a=some b) (safe : RecordFields.Allowed true (P.code a.pc)) :
    ∃t k g K next,Run P a.pc b.pc s t 7 t.size ∧ Sim P b t k frame g K next ∧
      Progress P a b s t m k f g ∧ Kept H m mate K k next := by
  obtain ⟨end_,sub⟩ := state.live.advance ev safe
  by_cases allocated : ∃d j,P.code a.pc=.alloc d j
  · obtain ⟨d,j,op⟩ := allocated
    obtain ⟨t,k,i,next,run,ok,fresh,gain,inv,keep⟩ := allocate state.fields op
    let g := HeapFrame.extend f a.fresh i
    have agree (r) (hr : r∈a.heap.keys) : g r=f r :=
      extend_same f (fun eq => fresh_not_mem a (eq ▸ hr))
        (fun eq => fresh (eq ▸ state.names.member hr))
    have renamed : StateRep f ∅ a (atHeap f a H) := ⟨rfl,rfl,state.names⟩
    have same := renamed.relabel g agree (fun z mem => agree _ (state.live.safe z mem))
    have new_ : g a.fresh=i := extend_new ..
    have ts : t.size=s.size+2 := by rw [ok.size,state.fields.size,gain];omega
    simp [PointerMachine.step,Routine.machine,op] at ev
    subst b
    have card : (a.heap.insert a.fresh (fun _ => .nil)).keys.card=a.heap.keys.card+1 := by
      rw [keys_insert,Finset.card_insert_of_notMem (fresh_not_mem a)]
    refine ⟨t,k,g,H.insert i (fun _ => .nil),next,by rw [ts];exact run,⟨end_,?_,?_⟩,⟨sub,inv,agree,?_⟩,keep⟩
    · have added := same.heap.put a.fresh (fun _ => .nil) (by simp)
      rw [new_] at added
      exact added
    · have held : HeapFrame.row f a.reg = HeapFrame.row g a.reg := same.registers
      change View _ (HeapFrame.row g (Function.update a.reg d (.ptr a.fresh))) _ _ _ _
      rw [row_update,←held,word,new_];exact ok
    · change t.size+2*a.heap.keys.card=s.size+2*(a.heap.insert a.fresh (fun _ => .nil)).keys.card
      rw [card,ts];omega
  · have no : ∀r j,P.code a.pc≠.alloc r j := fun r j eq => allocated ⟨r,j,eq⟩
    obtain ⟨K,step,emb⟩ := HeapFrame.one ev state.names (fun r j hit => (no r j hit).elim)
    obtain ⟨t,k,run,ok,keys,keep⟩ := ordinary state.fields step safe no
    have ts : t.size=s.size := by rw [ok.size,state.fields.size,keys]
    refine ⟨t,k,f,K,mate,?_,⟨end_,emb,ok⟩,⟨sub,keys ▸ Finset.Subset.refl _,fun _ _ => rfl,?_⟩,keep⟩
    · rw [ts];exact run
    · have same : b.heap.keys=a.heap.keys := by
        cases op : P.code a.pc with
        | halt => simp [PointerMachine.step,Routine.machine,op] at ev
        | release _ _ => simp [RecordFields.Allowed,op] at safe
        | alloc d j => exact (no d j op).elim
        | clear _ _ | constant _ _ _ | copy _ _ _ | equal _ _ _ _ =>
          simp [PointerMachine.step,Routine.machine,op] at ev;subst b;rfl
        | arithmetic _ x y _ _ | less x y _ _ =>
          cases hx : a.reg x <;> cases hy : a.reg y <;>
            simp [PointerMachine.step,Routine.machine,op,hx,hy] at ev
          subst b;rfl
        | read p _ _ _ | write p _ _ _ =>
          cases hp : a.reg p <;> simp [PointerMachine.step,Routine.machine,op,hp] at ev
          rename_i i
          cases rd : a.heap.lookup i <;> simp [rd] at ev
          subst b
          first | rfl | exact (keys_insert ..).trans (Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some rd))
      rw [ts,same]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

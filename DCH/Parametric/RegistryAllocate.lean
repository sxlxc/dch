module

public import DCH.Parametric.RegistryBirthRows
import Mathlib.Tactic

/-! Allocate an incidence descriptor and all three private link rows.
Physical addresses are chosen by the allocator, independently of line IDs. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Incidence Merger.Physical.BridgeCode
open scoped Classical

private theorem add_lane (s : Mem) (base : Rows 6) (origin : ℕ) (x y tag : Word) (d : ℕ) (ls : Links)
    (b : Built base s.heap origin x y tag d ls) (k : Lane) (new_ : k∉ls.map Prod.fst)
    (ptr : s.reg 3=.ptr d) (val : s.reg 5=tag) :
    ∃ t a,(newLink k).Runs s t 12 (s.size+1) ∧ Built base t.heap origin x y tag d ((k,a)::ls) ∧
      ∀j : Fin 14,j≠4 → t.reg j=s.reg j := by
  obtain ⟨row,rd,_⟩ := b.header
  have run := newLink_runs s k rd ptr
  rw [val] at run
  exact ⟨_,_,run,b.cons rd new_,fun j hj => Function.update_of_ne hj ..⟩

def allocation (refIsHead : Bool) : Routine 14 6 := .seq 13 (descriptor refIsHead) (.seq 13 (newLink .actual)
  (.seq 13 (newLink .canonical) (newLink .settled)))

def lanes (f : Lane→ℕ) : Links := [(.settled,f .settled),(.canonical,f .canonical),(.actual,f .actual)]

theorem allocation_runs (s : Mem) (r : Ref) (origin : ℕ) (ptr : s.reg 0=.ptr origin) :
    ∃ t d f,(allocation (isHead r)).Runs s t 49 (s.size+4) ∧ Built s.heap t.heap origin (s.reg 1) (s.reg 2) (tagValue r) d (lanes f) ∧
      t.reg 3=.ptr d ∧ t.reg 0=s.reg 0 := by
  let d := fresh s.heap
  let b : Mem := ⟨Function.update (Function.update s.reg 3 (.ptr d)) 5 (tagValue r),s.heap.insert d (descRow origin (s.reg 1) (s.reg 2))⟩
  have init : (descriptor (isHead r)).Runs s b 10 (s.size+1) := descriptor_runs s r origin ptr
  obtain ⟨v,a,put,one,regs⟩ := add_lane b s.heap origin _ _ _ d [] (Built.empty ..) .actual (by simp) rfl rfl
  obtain ⟨z,n,add_,two,held⟩ := add_lane v _ _ _ _ _ _ _ one .canonical (by simp) (regs 3 (by decide)) (regs 5 (by decide))
  obtain ⟨t,m,finish,three,keep⟩ := add_lane z _ _ _ _ _ _ _ two .settled (by simp)
    ((held 3 (by decide)).trans (regs 3 (by decide))) ((held 5 (by decide)).trans (regs 5 (by decide)))
  let f : Lane→ℕ := fun k => match k with | .actual => a | .canonical => n | .settled => m
  have full := Routine.seq_runs 13 init (Routine.seq_runs 13 put (Routine.seq_runs 13 add_ finish))
  have bs := init.output_size
  have vs := put.output_size
  have zs := add_.output_size
  exact ⟨t,d,f,full.mono (by decide) (by omega),three,
    (keep 3 (by decide)).trans ((held 3 (by decide)).trans (regs 3 (by decide))),
    (keep 0 (by decide)).trans ((held 0 (by decide)).trans (regs 0 (by decide)))⟩

end DCH.IntervalTree.Registry.Native

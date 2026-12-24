module

public import DCH.Hull.ChartSlotPayload
import Mathlib.Tactic

/-! The same three-pointer commit works for a newly scheduled block
and a deletion from an existing block. Other rows are unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer.Catalog
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j h : ℕ} {m k frame : Rows 6} {ids : List ℕ} {d : Table (epochHeight j)}
  {stack count : Word} {a : Tagged hs hp j} {r : Route (epochHeight j)}

def Payload.Scattered (p : Route h → Payload) (d : Table h) (m : Rows 6)
    (xs : List (Route h)) := ∀r∈xs,(p r).present m (d.addr r)

structure Stored (a : Tagged hs hp j) (d : Table (epochHeight j)) (ids : List ℕ)
    (m k : Rows 6) (stack count : Word) (r : Route (epochHeight j)) (p : Payload) : Prop where
  schedule : Schedule a d ids k stack count
  saved : p.present k (d.addr r)
  effect : Blocks.Rewrite m k [d.addr r]
  stable : Stable d ids m k

theorem Stored.scatter {p : Payload} (ok : Stored a d ids m k stack count r p)
    {xs : List (Route (epochHeight j))} (all_ : d.All xs)
    {roots : Route (epochHeight j) → Payload}
    (old : ∀z∈xs,z≠r → (roots z).present m (d.addr z)) (known : d.Known r) :
    Payload.Scattered (Function.update roots r p) d k xs := by
  intro z mem
  by_cases eq : z=r
  · subst z;rw [Function.update_self];exact ok.saved
  rw [Function.update_of_ne eq]
  have ne := (ok.schedule.pool.table.inj (all_ _ mem) known).mt eq
  obtain ⟨row,rd,data⟩ := old z mem eq
  exact ⟨row,(ok.effect.outside _ (mt List.mem_singleton.mp ne)).trans rd,data⟩

theorem Schedule.read_runs (sched : Schedule a d ids m stack count)
    (s : Mem) (eq : s.heap=m ∪ frame) (known : d.Known r)
    (ptr : s.reg 5=.ptr (d.addr r)) :
    ∃p : Payload,p.present m (d.addr r) ∧
      (Payload.readRoots.code 7).Runs s (Payload.loaded s p) 6 s.size ∧
      Payload.entry (Payload.loaded s p)=p := by
  obtain ⟨row,rd,_⟩ := sched.pool.table.read r known
  have here : (Payload.atRow row).present m (d.addr r) := ⟨_,rd,rfl⟩
  exact ⟨_,here,Payload.read_runs s eq ptr here⟩

theorem Schedule.store_runs (sched : Schedule a d ids m stack count)
    (s : Mem) (eq : s.heap=m ∪ frame) (dis : m.Disjoint frame)
    (known : d.Known r) (ptr : s.reg 5=.ptr (d.addr r)) :
    ∃k,(Payload.setRoots.code 7).Runs s ⟨s.reg,k ∪ frame⟩ 6 s.size ∧
      k.Disjoint frame ∧ Stored a d ids m k stack count r (Payload.entry s) := by
  obtain ⟨row,rd,_⟩ := sched.pool.table.read r known
  obtain ⟨run,patch,saved⟩ := Payload.set_runs s eq ptr rd
  have stable := Payload.stable sched.pool.table sched.separated known rd (Payload.entry s)
  exact ⟨_,run,patch.away dis,sched.stable stable,saved,patch,stable⟩

theorem Schedule.erase_store_runs (sched : Schedule a d ids m stack count)
    (p : Point) (big live) (s : Mem) (eq : s.heap=m ∪ frame) (dis : m.Disjoint frame)
    (ptr : s.reg 5=.ptr (d.addr (target a p live))) :
    ∃k,(Payload.setRoots.code 7).Runs s ⟨s.reg,k ∪ frame⟩ 6 s.size ∧
      k.Disjoint frame ∧ Stored (a.erase p big live).ret d ids m k stack count
        (target a p live) (Payload.entry s) := by
  exact (sched.erase p big live).store_runs s eq dis (sched.target_known p live) ptr

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot

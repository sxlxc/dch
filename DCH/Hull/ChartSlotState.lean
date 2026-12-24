module

public import DCH.Hull.ChartSlotArchive
public import DCH.Hull.ChartRankStep
import Mathlib.Tactic

/-! At the rank controller interface the selected slot sits in
register eight. A single linked payload update suffices on deletion.
The same write commits the three roots after insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j : ℕ} {m k frame : Rows 6} {ids : List ℕ} {d : Slot.Table (epochHeight j)}
  {s : Work} {a : Tagged hs hp j} {r : Route (epochHeight j)}

theorem State.erase (ok : State a d ids s m) (p : Point) (big live) :
    State (a.erase p big live).ret d ids s m := by
  let k := checkedRun (a.data.hit p) (a.data.LiveHit p) (a.data.actual_hit p live)
  have same : (a.erase p big live).ret.data.count=a.data.count :=
    (a.data.frame.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono).count
  exact ⟨ok.ready.erase p big live,by rw [same];exact ok.space⟩

theorem State.payloads (ok : State a d ids s m)
    (stable : Slot.Stable d ids m k) (rows : m.keys=k.keys)
    (release : Slot.Release k (s.reg 14)) :
    State a d ids ⟨s.reg,k ∪ frame⟩ k :=
  ⟨(ok.ready.schedule.stable stable).entry (s:=((⟨s.reg,k ∪ frame⟩ : Work).base)) ok.ready.root ok.ready.level release,
    by rw [←rows];exact ok.space⟩

def roots (s : Work) : Slot.Payload := ⟨s.reg 3,s.reg 4,s.reg 6⟩

def writeRoots : Script ((12+3)+1) 6 := ops [.write 8 2 3,.write 8 3 4,.write 8 4 6]

theorem writeRoots_runs (s : Work) (eq : s.heap=m ∪ frame) (dis : m.Disjoint frame)
    (ok : State a d ids s m) (known : d.Known r) (ptr : s.reg 8=.ptr (d.addr r)) :
    ∃k,(writeRoots.code 0).Runs s ⟨s.reg,k ∪ frame⟩ 6 s.size ∧ k.Disjoint frame ∧
      State a d ids ⟨s.reg,k ∪ frame⟩ k ∧
      Slot.Stored a d ids m k (s.reg 12) (s.reg 13) r (roots s) := by
  obtain ⟨row,rd,_⟩ := ok.ready.pool.table.read r known
  have hit : s.heap.lookup (d.addr r)=some row := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  let k := m.insert (d.addr r) ((roots s).write row)
  have stamp : Function.update (Function.update (Function.update row 2 (s.reg 3)) 3
      (s.reg 4)) 4 (s.reg 6)=(roots s).write row := by
    funext f;fin_cases f <;> rfl
  have ev : writeRoots.exec s=some ⟨s.reg,k ∪ frame⟩ := by
    simp [writeRoots,ops,Script.exec,Atom.exec,ptr,hit,stamp,k,←Finmap.insert_union,←eq]
  have patch : Rewrite m k [d.addr r] := Rewrite.patch rd rfl
  have stable := Slot.Payload.stable ok.ready.pool.table ok.ready.separated known rd (roots s)
  have after : State a d ids ⟨s.reg,k ∪ frame⟩ k :=
    ok.payloads stable patch.keys.symm (patch.keep ok.ready.release)
  exact ⟨k,(writeRoots.sound 0 ev).1,patch.away dis,after,after.ready.schedule,
    ⟨_,Finmap.lookup_insert _,rfl⟩,patch,stable⟩

theorem eraseRoots_runs (s : Work) (eq : s.heap=m ∪ frame) (dis : m.Disjoint frame)
    (ok : State a d ids s m) (p : Point) (big live)
    (ptr : s.reg 8=.ptr (d.addr (Slot.target a p live))) :
    let b := (a.erase p big live).ret
    ∃k,(writeRoots.code 0).Runs s ⟨s.reg,k ∪ frame⟩ 6 s.size ∧ k.Disjoint frame ∧
      State b d ids ⟨s.reg,k ∪ frame⟩ k ∧
      Slot.Stored b d ids m k (s.reg 12) (s.reg 13) (Slot.target a p live) (roots s) :=
  writeRoots_runs s eq dis (ok.erase p big live) (ok.ready.schedule.target_known p live) ptr

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks

module

public import DCH.Hull.ChartEpochRosterPorts
import Mathlib.Tactic

/-! Compose a constant-time roster operation with the actual chart
register layout. The resulting mounted list has precisely the order
read by the next tagged rebuild. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j K : ℕ} {a b : Tagged hs hp j} {h frame : Rows 6}
  {H : Header K}

structure Mounted (H : Header K) (m : Store K 6) (v : Image a) (scope : Option (Finset ℕ) := none) : Prop where
  level : Header.Level (m.reg H.level) j
  count : Header.Count (m.reg H.live) a.data.scan.ret.length
  roster : At m.heap v.values v.links v.live
  release : Arena.SpineAt (F:=4) 5 m.heap v.all_
  unique : v.all_.Nodup
  cover : Arena.covered scope v.all_.toFinset=m.heap.keys
  first : m.reg H.points=Arena.front v.live .nil
  chain : m.reg H.arena=Arena.front v.all_ .nil

theorem Mounted.stored {m : Store K 6} {v : Image a} (s : Mounted H m v) :
    H.Stored j a.data.scan.ret m := by
  refine ⟨s.level,s.count,?_,v.all_,s.release,s.unique,s.cover,s.chain⟩
  rw [s.first,←v.scan]
  exact s.roster.entries

def input (s : Memory K 6) : Mem := Store.base (K:=1) s.base

variable {scope : Option (Finset ℕ)}

theorem ready {s : Memory K 6} {v : Image a} (old : Mounted H ⟨s.extra,h⟩ v scope) :
    ∃ t,((setup H).code (port 0)).Runs s t 4 s.size ∧ t.heap=s.heap ∧ t.extra=s.extra ∧
      Stored h (input t) v scope ∧ ∀i : Fin 9,i≠0 → i≠3 → t.reg (port i)=s.reg (port i) := by
  obtain ⟨t,run,same,regs,head,chain,other⟩ := setup_runs H s
  exact ⟨t,run,same,regs,⟨old.roster,old.release,old.unique,old.cover,head.trans old.first,
    chain.trans old.chain⟩,other⟩

def edit (H : Header K) (erase : Bool) (op : Routine 8 6) : Routine (9+K) 6 :=
  .seq (port 0) ((setup H).code (port 0))
    (.seq (port 0) ((op.bank 1).bank K) (finish H erase))

theorem commit {s t : Memory K 6} {w : Mem} {op : Routine 8 6} {v : Image a} {z : Image b}
    {time limit : ℕ} {data : Rows 6} {erase : Bool}
    (d : Distinct H) (old : Mounted H ⟨s.extra,h⟩ v scope)
    (setup_ : ((setup H).code (port 0)).Runs s t 4 s.size)
    (regs : t.extra=s.extra) (step : op.Runs (input t) w time limit) (space : s.size≤limit)
    (union : w.heap=data ∪ frame) (stored : Stored data w z scope)
    (amount_ : b.data.scan.ret.length=amount erase a.data.scan.ret.length)
    (pos : erase=true → 0<a.data.scan.ret.length) :
    ∃u,(edit H erase op).Runs s u (time+22) limit ∧ u.heap=data ∪ frame ∧
      Mounted H ⟨u.extra,data⟩ z scope ∧ Held H s u ∧ u.reg (port 6)=w.reg 6 := by
  let mid : Memory K 6 := (w.extend (Store.extra (K:=1) t.base)).extend t.extra
  have run := (op.bank 1).bank_runs t.extra
    (op.bank_runs (Store.extra (K:=1) t.base) step)
  unfold input at run
  rw [Store.extend_base,Store.extend_base] at run
  have eq : mid.extra=s.extra := by
    funext i
    change mid.reg (slot i)=_
    simp [mid,Store.extend,slot]
    exact congrFun regs i
  have ports (i : Fin 8) : mid.reg (port (Fin.castAdd 1 i))=w.reg i := by
    simp [mid,Store.extend,port]
  obtain ⟨u,done,heap,kept,points,all_,count,loc⟩ := finish_runs H d mid erase
    (n:=a.data.scan.ret.length) (by rw [eq];exact old.count) pos
  have go := Routine.seq_runs (port 0) setup_ (Routine.seq_runs (port 0) run done)
  have held : Held H s u := fun i il ip ia => (kept i il ip ia).trans (congrFun eq _)
  refine ⟨u,go.mono (by omega) (max_le space (max_le le_rfl run.output_size)),heap.trans union,
    ⟨?_,.inr ?_,stored.roster,stored.release,stored.unique,stored.cover,
      points.trans ((ports 0).trans stored.first),all_.trans ((ports 3).trans stored.chain)⟩,
    held,loc.trans (ports 6)⟩
  · change Header.Level (u.extra H.level) j
    rw [held H.level d.level.1 d.level.2.1 d.level.2.2]
    exact old.level
  · rw [amount_];exact count

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster

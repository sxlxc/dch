module

public import DCH.Hull.ChartRankInstall
public import DCH.Hull.ChartSlotSelect
import Mathlib.Tactic

/-! Schedule one insertion at an arbitrary valid tagged epoch. This
routine manipulates rank headers and slots, leaving the block payloads
available to the routines implementing the group operations. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t : Mem} {bs : Buckets (Route h)} {m k frame : Rows 6}

open Outer Catalog
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {d e : Slot.Table (epochHeight j)}

def schedule : Slot.Gate.Program := .seq 0 Slot.Gate.program (install.bank 3)

structure Scheduled (a b : Tagged hs hp j) (d e : Slot.Table (epochHeight j))
    (t : Slot.Gate.Wide) (m z : Rows 6) (js : List ℕ) (r : Route (epochHeight j)) : Prop where
  pick : (plan (degree j) a.data.frame.epoch.head.ranks).retired++
    a.data.frame.epoch.head.free=r::b.data.frame.epoch.head.free
  ranks : b.data.frame.epoch.head.ranks=(plan (degree j) a.data.frame.epoch.head.ranks).finish r
  more : d.Extends e
  known : e.Known r
  live : t.reg 5=.ptr (e.addr r)
  head : t.reg 7=front js .nil
  rank : Slot.Ranked e z js b.data.frame.epoch.head.ranks b.data.frame.epoch.head.free
  pool : Slot.Pool e z (t.reg 12) (t.reg 13) b.data.frame.epoch.head.free
  separate : Slot.Separated e js
  release : Slot.Release z (t.reg 6)
  bound : z.keys.card+d.next≤m.keys.card+e.next+1

def Payloads (d : Slot.Table h) (ids : List ℕ) (m z : Rows 6) : Prop :=
  (∀i∈m,i∉ids → (∀ v,d.Known v → i≠d.addr v) → z.lookup i=m.lookup i) ∧
  ∀i∈m,i∉ids → ∀row,m.lookup i=some row →
    ∃v,z.lookup i=some v ∧ ∀f : Fin 6,f≠0 → v f=row f

theorem schedule_runs (a : Tagged hs hp j) (p : Point) (big room fresh)
    (s : Slot.Gate.Wide) (eq : s.heap=m ∪ frame) (dis : m.Disjoint frame)
    (entry : Slot.Gate.Entry a d ids s m) :
    ∃t z js e r,schedule.Runs s t (214*(j+1)) (s.size+2) ∧
      t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Scheduled a (a.add p big room fresh).ret d e t m z js r ∧ Payloads d ids m z := by
  obtain ⟨u,k,e,r,run,heap,apart,out⟩ := Slot.Gate.runs a p big room fresh s eq dis entry
  obtain ⟨w,z,js,put_,union,away,released,live,head,rank,pool,sep,cells,other,held⟩ :=
    install_runs u.base heap apart out.ready out.registers out.root out.release
  obtain ⟨install_,stack,count⟩ := Slot.Gate.preserve (s:=u) install put_
  have both := Routine.seq_runs 0 run install_
  rw [←out.ranks] at rank
  refine ⟨w.extend u.extra,z,js,e,r,both.mono ?_ ?_,union,away,
    ⟨out.pick,out.ranks,out.result.more,out.ready.known,live,head,rank,?_,sep,released,?_⟩,
    ?_,?_⟩
  · have pay := selection_cost a p big
    rw [selection_eq] at pay
    unfold Slot.Gate.rate
    omega
  · change max (s.size+1) (u.size+1)≤_
    have := run.output_size
    omega
  · rw [stack,count];exact pool
  · have := out.result.cardinality
    omega

  · intro i hi miss off
    have no : i∉(plan (degree j) a.data.frame.epoch.head.ranks).retired.map d.addr := by
      obtain ⟨named,_⟩ := entry.rank.removed (degree j)
      intro bad
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp bad
      exact off _ (named _ hv) rfl
    have same := out.result.outside hi no
    have mem : i∈k := by rw [Finmap.mem_iff,same];exact Finmap.mem_iff.mp hi
    exact (other i mem miss (out.result.away hi off r out.ready.known)).trans same
  · intro i hi miss row rd
    obtain ⟨v,mid,old⟩ := out.result.kept rd
    obtain ⟨v',new_,same⟩ := held _ (Finmap.mem_of_lookup_eq_some mid) miss _ mid
    exact ⟨v',new_,fun f ne => (same f ne).trans (old f ne)⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks

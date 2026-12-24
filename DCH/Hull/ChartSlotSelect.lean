module

public import DCH.Hull.ChartSlotGate
import Mathlib.Tactic

/-! Combined register program from the epoch exponent, rank root
and pool registers to the exact entry convention of rank installation.
Every traversal, test, splice and fresh allocation is included. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Gate
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer.Catalog
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j : ℕ} {m frame : Rows 6} {ids : List ℕ} {d : Table (epochHeight j)}

structure Entry (a : Tagged hs hp j) (d : Table (epochHeight j)) (ids : List ℕ)
    (s : Wide) (m : Rows 6) : Prop where
  root : s.reg 10=front ids .nil
  level : Header.Level (s.reg 5) j
  pool : Pool d m (s.reg 12) (s.reg 13) a.data.frame.epoch.head.free
  rank : Ranked d m ids a.data.frame.epoch.head.ranks a.data.frame.epoch.head.free
  separated : Separated d ids
  release : Release m (s.reg 14)

structure Exit (a b : Tagged hs hp j) (d e : Table (epochHeight j)) (ids : List ℕ)
    (s t : Wide) (m k : Rows 6) (r : Route (epochHeight j)) : Prop where
  pick : (plan (degree j) a.data.frame.epoch.head.ranks).retired++
    a.data.frame.epoch.head.free=r::b.data.frame.epoch.head.free
  ranks : b.data.frame.epoch.head.ranks=(plan (degree j) a.data.frame.epoch.head.ranks).finish r
  result : Result d m (s.reg 14) (plan (degree j) a.data.frame.epoch.head.ranks).retired r
    b.data.frame.epoch.head.free e k (view t)
  ready : Ready e k (view t) ids a.data.frame.epoch.head.ranks (degree j) r
    b.data.frame.epoch.head.free
  registers : Blocks.Registers t.base
    (ids.drop (plan (degree j) a.data.frame.epoch.head.ranks).levels) (.ptr (e.addr r))
  root : t.base.reg 11=front ids .nil
  release : Release k (t.base.reg 6)

theorem Entry.initial (hs : Merger.Spec op rep φ C) (hp : VerticalHeap V D) (j : ℕ)
    (s : Wide) (level : Header.Level (s.reg 5) j) (root : s.reg 10=.nil)
    (stack : s.reg 12=.nil) (count : s.reg 13=.nil) (release : s.reg 14=.nil) :
    Entry (Tagged.init hs hp j).ret (Table.empty _) [] s ∅ := by
  obtain ⟨pool,rank,sep,_⟩ := Slot.initial hs hp j ∅
  refine ⟨root,level,?_,rank,sep,⟨[],trivial,.nil,?_,release⟩⟩
  · rw [stack,count];exact pool
  · ext;simp

theorem prepare (a : Tagged hs hp j) (p : Point) (big : 256≤j) (s : Wide)
    (eq : s.heap=m ∪ frame) (entry : Entry a d ids s m) :
    ∃u : Wide,(Blocks.locate.bank 3).Runs s u (88*(j+1)) s.size ∧
      u.heap=s.heap ∧ Blocks.Cut u.base ids (Blocks.selection a p).levels j ∧
      u.reg 12=s.reg 12 ∧ u.reg 13=s.reg 13 ∧ u.reg 14=s.reg 14 := by
  obtain ⟨q,select_,heap,cut⟩ :=
    Blocks.select_runs a p big s.base eq entry.rank.header entry.root entry.level
  obtain ⟨run,free,next⟩ := preserve (s:=s) Blocks.locate select_
  refine ⟨q.extend s.extra,run,heap,?_,free,next,?_⟩
  · rw [Store.base_extend];exact cut
  · change (q.extend s.extra).reg (Fin.natAdd 12 (2:Fin 3))=s.extra 2
    simp only [Store.extend,Fin.addCases_right]

def rate := 145

theorem runs (a : Tagged hs hp j) (p : Point) (big room fresh) (s : Wide)
    (eq : s.heap=m ∪ frame) (away : m.Disjoint frame) (entry : Entry a d ids s m) :
    ∃t k e r,program.Runs s t (rate*(j+1)) (s.size+1) ∧ t.heap=k ∪ frame ∧
      k.Disjoint frame ∧ Exit a (a.add p big room fresh).ret d e ids s t m k r := by
  obtain ⟨u,select_,heap,cut,stack,num,release⟩ := prepare a p big s eq entry
  let q := view (placed u)
  have pool : Pool d m (q.reg 0) (q.reg 1) a.data.frame.epoch.head.free := by
    change Pool d m (u.reg 12) (u.reg 13) _
    rw [stack,num]
    exact entry.pool
  obtain ⟨r,v,k,e,call,stored,dis,pick,finish,result,ready,_⟩ :=
    tagged_runs a p big room fresh q (heap.trans eq) away pool entry.rank entry.separated
      cut.original cut.current
  obtain ⟨t,run,union,view_,regs,root⟩ :=
    route_runs u cut _ call
  have link : q.reg 2=s.reg 14 := release
  rw [link,←view_] at result
  rw [←view_] at ready
  rw [←view_,ready.slot] at regs
  have time := Blocks.selection_cost a p big
  have peak := Nat.add_le_add_right select_.output_size 1
  refine ⟨t,k,e,r,(Routine.seq_runs 0 select_ run).mono ?_ (max_le (Nat.le_succ _) peak),
    union.trans stored,dis,?_⟩
  · unfold rate
    omega
  · rw [Blocks.selection_eq] at pick finish result regs
    exact ⟨pick,finish,result,ready,regs,root,result.release entry.release⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Gate

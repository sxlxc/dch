module

public import DCH.Hull.ChartSlotSelect
import Mathlib.Tactic

/-! The physical rank schedule is a part of the heap. It depends on
the headers and fields zero and one of issued slots, independently
of their block, chunk and owner roots. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer.Catalog
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j h : ℕ} {m k w : Rows 6} {ids : List ℕ} {d : Table h}
  {xs free : List (Route h)} {bs : Buckets (Route h)}
  {stack count : Word}

structure Stable (d : Table h) (ids : List ℕ) (m k : Rows 6) : Prop where
  headers : ∀i∈ids,k.lookup i=m.lookup i
  slots : ∀r,d.Known r → ∀row,m.lookup (d.addr r)=some row →
    ∃v,k.lookup (d.addr r)=some v ∧ v 0=row 0 ∧ v 1=row 1

theorem Stable.refl (d : Table h) (ids : List ℕ) (m : Rows 6) : Stable d ids m m :=
  ⟨fun _ _ => rfl,fun _ _ row rd => ⟨row,rd,rfl,rfl⟩⟩

theorem Stable.trans (a : Stable d ids m k) (b : Stable d ids k w) : Stable d ids m w := by
  refine ⟨fun i mem => (b.headers i mem).trans (a.headers i mem),?_⟩
  intro r used row rd
  obtain ⟨_,hit,link,mark⟩ := a.slots r used row rd
  obtain ⟨v,read_,hd,num⟩ := b.slots r used _ hit
  exact ⟨v,read_,hd.trans link,num.trans mark⟩

theorem Stable.chain (s : Stable d ids m k) (members : d.All xs)
    (path : Chain d.addr m xs) : Chain d.addr k xs := by
  induction xs with
  | nil => trivial
  | cons r xs ih =>
    obtain ⟨⟨row,rd,next⟩,tail⟩ := path
    obtain ⟨v,hit,link,_⟩ := s.slots r (members _ (.head _)) row rd
    exact ⟨⟨v,hit,link.trans next⟩,ih (fun _ mem => members _ (.tail _ mem)) tail⟩

theorem Ranked.stable (rank : Ranked d m ids bs free) (s : Stable d ids m k) :
    Ranked d k ids bs free := by
  refine ⟨rank.header.move s.headers,?_,rank.unique,rank.apart,rank.names,rank.distinct⟩
  intro b hb
  exact s.chain (fun _ mem => rank.names _ (List.mem_flatten.mpr ⟨b,hb,mem⟩)) (rank.rows b hb)

/-- Only the registers which persist between calls are arguments.
The entry and return conventions may use different register banks. -/
structure Schedule (a : Tagged hs hp j) (d : Table (epochHeight j))
    (ids : List ℕ) (m : Rows 6) (stack count : Word) : Prop where
  pool : Pool d m stack count a.data.frame.epoch.head.free
  rank : Ranked d m ids a.data.frame.epoch.head.ranks a.data.frame.epoch.head.free
  separated : Separated d ids

variable {a : Tagged hs hp j} {tab : Table (epochHeight j)}

theorem Schedule.stable (sched : Schedule a tab ids m stack count)
    (s : Stable tab ids m k) : Schedule a tab ids k stack count :=
  ⟨sched.pool.stable s.slots,sched.rank.stable s,sched.separated⟩

theorem Schedule.initial (hs : Merger.Spec op rep φ C) (hp : VerticalHeap V D)
    (j : ℕ) (m : Rows 6) :
    Schedule (Tagged.init hs hp j).ret (Table.empty _) [] m .nil .nil := by
  obtain ⟨pool,rank,sep,_⟩ := Slot.initial hs hp j m
  exact ⟨pool,rank,sep⟩

theorem Gate.Entry.schedule {s : Gate.Wide} (ok : Gate.Entry a tab ids s m) :
    Schedule a tab ids m (s.reg 12) (s.reg 13) :=
  ⟨ok.pool,ok.rank,ok.separated⟩

theorem Schedule.entry {s : Gate.Wide} (sched : Schedule a tab ids m (s.reg 12) (s.reg 13))
    (root : s.reg 10=Arena.front ids .nil) (level : Header.Level (s.reg 5) j)
    (release : Release m (s.reg 14)) : Gate.Entry a tab ids s m :=
  ⟨root,level,sched.pool,sched.rank,sched.separated,release⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot

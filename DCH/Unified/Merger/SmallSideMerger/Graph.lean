module

public import DCH.Unified.Merger.SmallSideMerger.Search
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


open Release

/-- The two source lists account for every locator and every point cache.
The third list uses the same locators and follows the visible edges. -/
structure RawGraph (d : Directory) (I : Inputs) (xs ys vs : List Cell) (h : Rows 10) : Prop where
  first : Copy.Source h (.report 1) xs
  second : Copy.Source h (.report 1) ys
  hull : Copy.Source h (.report 5) vs
  order : vs.map Cell.point = I.visible
  subset : vs ⊆ xs ++ ys
  based : Based d (xs ++ ys)
  unique : MergeMachine.Unique (xs ++ ys)
  cover : ∃ k, Thread h k xs ∧ Thread h k ys ∧
    (ids k xs ++ ids k ys).toFinset = h.keys ∧ (ids k xs ++ ids k ys).Nodup
  size : h.keys.card = 2 * (I.left.length + I.right.length)
  safe : Safe d I h

variable {d d' : Directory} {I : Inputs} {xs ys vs : List Cell} {h g frame : Rows 10}

theorem RawGraph.flip (b : RawGraph d I xs ys vs h) : RawGraph d I ys xs vs h := by
  obtain ⟨k,x,y,keys,nd⟩ := b.cover
  have swap := List.perm_append_comm (l₁:=xs) (l₂:=ys)
  refine ⟨b.second,b.first,b.hull,b.order,fun _ m => swap.mem_iff.mp (b.subset m),
    fun c m => b.based c (swap.mem_iff.mpr m),(swap.map Cell.addr).nodup_iff.mp b.unique,
    ⟨k,y,x,?_,List.perm_append_comm.nodup_iff.mp nd⟩,b.size,b.safe⟩
  rw [List.toFinset_append,Finset.union_comm,← List.toFinset_append,keys]

theorem RawGraph.move {f : Fin 10} (b : RawGraph d I xs ys vs h) (e : Edit f h g)
    (hi : 3 ≤ f.val) (ne : 5 ≠ f) : RawGraph d I xs ys vs g := by
  obtain ⟨k,x,y,keys,nd⟩ := b.cover
  have n0 : 0 ≠ f := by omega
  have n1 : 1 ≠ f := by omega
  have n2 : 2 ≠ f := by omega
  exact ⟨e.source n0 n1 b.first,e.source n0 n1 b.second,e.source n0 ne b.hull,
    b.order,b.subset,b.based,b.unique,
    ⟨k,e.thread n1 n2 x,e.thread n1 n2 y,keys.trans e.keys.symm,nd⟩,
    by rw [e.keys,b.size],e.safe b.safe⟩

theorem RawGraph.hull_unique (b : RawGraph d I xs ys vs h) : (vs.map Cell.addr).Nodup := by
  have nd : (vs.map Cell.point).Nodup := b.order.symm ▸ Tie.Book.nodup I
  exact (nd.of_map).map_on (fun _ m _ n e =>
    List.inj_on_of_nodup_map b.unique (b.subset m) (b.subset n) e)

theorem lift_source {j : Fin 10} (src : Copy.Source h (.report j) xs) :
    Copy.Source (h ∪ frame) (.report j) xs :=
  reportSource_mono src fun _ m => Finmap.lookup_union_left (Finmap.mem_keys.mp (source_live src m))

theorem thread_source {k : Cell → ℕ} (th : Thread h k xs)
    (base : ∀ c ∈ xs, ∃ r, h.lookup c.addr = some r ∧ r 0 = .ptr c.base) :
    Copy.Source h (.report 1) xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,lk,n,_⟩,_,tl⟩ := th
    obtain ⟨v,l,b⟩ := base _ List.mem_cons_self
    obtain rfl := Option.some.inj (l.symm.trans lk)
    exact ⟨⟨_,lk,b,n⟩,trivial,ih tl (fun _ m => base _ (.tail _ m))⟩

theorem graph_of_scan {a : Rows 10} (load : Loaded d I xs ys a) (chg : Changed a h)
    (src : Copy.Source (h ∪ frame) (.report 5) vs) (sub : vs ⊆ xs ++ ys)
    (vis : vs.map Cell.point = I.visible) : RawGraph d I xs ys vs h := by
  obtain ⟨x,y,keys,nd⟩ := reachable load chg
  obtain ⟨_,_,sz,unique,based,mem⟩ := load.info
  have base (c) (m : c ∈ xs ++ ys) : ∃ r, h.lookup c.addr = some r ∧ r 0 = .ptr c.base := by
    rw [based _ m]
    exact load.base chg m
  refine ⟨thread_source x (fun _ m => base _ (List.mem_append_left _ m)),
    thread_source y (fun _ m => base _ (List.mem_append_right _ m)),?_,vis,sub,based,unique,
    ⟨_,x,y,keys,nd⟩,by rw [chg.1,sz],fun _ _ l => load.closed chg l⟩
  apply reportSource_mono src
  intro c m
  exact (Finmap.lookup_union_left (Finmap.mem_keys.mp (chg.1.symm ▸ (mem _ (sub m)).1))).symm

def Oriented (I : Inputs) (side : Bool) (xs ys : List Cell) :=
  xs.map Cell.point = I.side (!side) ∧ ys.map Cell.point = I.side side ∧ ys.length ≤ 1

theorem Oriented.mem {side : Bool} (o : Oriented I side xs ys) (c : Cell) (m : c ∈ xs ++ ys) :
    c.point ∈ I.points := by
  rcases List.mem_append.mp m with m|m
  · exact Tie.side_in (d:=!side) (o.1 ▸ List.mem_map_of_mem m)
  exact Tie.side_in (d:=side) (o.2.1 ▸ List.mem_map_of_mem m)

theorem Oriented.small {side : Bool} (o : Oriented I side xs ys) : SmallSide I := by
  have l : (I.side side).length ≤ 1 := by rw [← o.2.1,List.length_map];exact o.2.2
  cases side
  · exact .inl l
  exact .inr l

end DCH.Unified.Merger.SmallSideMerger

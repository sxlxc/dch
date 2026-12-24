module

public import DCH.Hull.ChartSlotPackedEnqueue
import Mathlib.Tactic

/-! Publish commands and represented primary blocks remain valid across rank writes, including old empty blocks outside the rank allocation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

variable {K : Rows 9} {k : Rows 6} {b : Block rep} {x : Word}
  {cs : List Group.Native.Change} {ps : List Point} {p : Point}
open Merger.Physical (Cell Chain Base)
open Merger.Physical.SourceSplice (Links Thread)
variable {xs : List Merger.Physical.Cell}

theorem stream_link (ok : Stream d H x ps) : LinkWord x := by
  cases ps with
  | nil => rw [show x=.nil from ok];exact link_null
  | cons _ _ => obtain ⟨_,_,rfl,_⟩ := ok;exact link_ptr _

theorem Shield.located (safe : Shield H K) (ok : Located d H p) : Located d K p := by
  obtain ⟨v,rd,a,b⟩ := ok
  obtain ⟨row,hit,left,right⟩ := safe.base _ _ rd (fun h => h _ a)
  exact ⟨row,hit,left.trans a,right.trans b⟩

theorem Shield.stream (safe : Shield H K) (ok : Stream d H x ps) : Stream d K x ps := by
  induction ps generalizing x with
  | nil => exact ok
  | cons p ps ih =>
    obtain ⟨i,v,rfl,rd,base,pt,tail⟩ := ok
    obtain ⟨a,hit,num,_⟩ := pt
    have keep := safe.full _ _ rd ⟨stream_link tail,
      Or.inr (Or.inr ⟨_,_,base,hit,fun h => h _ num⟩)⟩
    exact ⟨_,_,rfl,keep,base,safe.located ⟨_,hit,num,by assumption⟩,ih tail⟩

theorem exposed_root {row : Primary.Record} (ok : Stream d H (row 1) ps) (ne : ps≠[]) :
    Exposed H row := by
  refine ⟨stream_link ok,Or.inr (Or.inl ?_)⟩
  cases ps with
  | nil => contradiction
  | cons _ _ =>
    obtain ⟨i,v,ptr,hit,_,_,tail⟩ := ok
    exact ⟨_,_,ptr,hit,stream_link tail⟩

theorem Shield.counted (safe : Shield H K) (ok : Group.Native.Counted d H x ps) (ne : ps≠[]) :
    Group.Native.Counted d K x ps := by
  obtain ⟨i,v,rfl,rd,src,sz⟩ := ok
  exact ⟨_,_,rfl,safe.full _ _ rd (exposed_root src ne),safe.stream src,sz⟩

theorem Shield.commands (safe : Shield H K) (ok : Group.Native.Commands d H x cs)
    (nonempty : ∀c∈cs,c.2≠[]) : Group.Native.Commands d K x cs := by
  induction cs generalizing x with
  | nil => exact ok
  | cons c cs ih =>
    obtain ⟨i,v,rfl,hit,kind,old,cur,tail⟩ := ok
    have keep := safe.full _ _ hit ⟨kind.symm ▸ link_null,Or.inl (stream_link old)⟩
    exact ⟨_,_,rfl,keep,kind,safe.stream old,safe.counted cur (nonempty _ List.mem_cons_self),
      ih tail (fun b hb => nonempty b (List.mem_cons_of_mem _ hb))⟩

theorem head_link (xs : List Merger.Physical.Cell) : LinkWord (Merger.Physical.head xs) := by
  cases xs
  · exact link_null
  · exact link_ptr _

theorem Shield.chain (safe : Shield H K) (ok : Merger.Physical.Chain H 1 xs) :
    Merger.Physical.Chain K 1 xs ∧ ∀i∈xs.map Merger.Physical.Cell.addr,K.lookup i=H.lookup i := by
  induction xs with
  | nil => exact ⟨trivial,by simp⟩
  | cons c cs ih =>
    obtain ⟨v,rd,ptr,next,⟨a,hit,num,num'⟩,tail⟩ := ok
    obtain ⟨rest,held⟩ := ih tail
    obtain ⟨b,found,x,y⟩ := safe.base _ _ hit (fun h => h _ num)
    have keep := safe.full _ _ rd ⟨next.symm ▸ head_link _,
      Or.inr (Or.inr ⟨_,_,ptr,hit,fun h => h _ num⟩)⟩
    refine ⟨⟨_,keep,ptr,next,⟨_,found,x.trans num,y.trans num'⟩,rest⟩,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl|yes
    · exact keep.trans rd.symm
    · exact held _ yes

theorem Shield.vertical (safe : Shield H K) : Above id H K := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i x rd
    obtain ⟨_,hit,num⟩ := Option.map_eq_some_iff.mp rd
    obtain ⟨_,found,zero,_⟩ := safe.base _ _ hit (fun h => h _ num)
    exact Option.map_eq_some_iff.mpr ⟨_,found,zero.trans num⟩
  · intro b node i slot _ w rd
    obtain ⟨v,found,link⟩ := Option.map_eq_some_iff.mp slot.level
    obtain ⟨z,next_,live⟩ := slot.next
    have eq : v 1=z := by simpa [FingerTree.Code.read,found] using next_
    have kept := safe.full _ _ found ⟨eq.symm ▸ live,Or.inl (link.symm ▸ link_ptr _)⟩
    rw [adjusted_id,FingerTree.Code.read,show id i=i from rfl,kept]
    rw [FingerTree.Code.read,found] at rd
    exact rd
  · intro node top _ w rd
    obtain ⟨i,_,first,stage⟩ := top.first
    obtain ⟨v,found,link⟩ := Option.map_eq_some_iff.mp first
    obtain ⟨z,next_,live⟩ := stage.next
    obtain ⟨u,hit,eq⟩ := Option.map_eq_some_iff.mp next_
    have kept := safe.full _ _ found ⟨link.symm ▸ link_ptr _,
      Or.inr (Or.inl ⟨i,u,link,hit,eq.symm ▸ live⟩)⟩
    rw [adjusted_id,FingerTree.Code.read,show id node=node from rfl,kept]
    rw [FingerTree.Code.read,found] at rd
    exact rd
  · intro i b x here base v back
    obtain ⟨row,rd,ptr⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨pt,hit,num⟩ := Option.map_eq_some_iff.mp base
    have last : row 8=.ptr v := by simpa [FingerTree.Code.read,rd] using back
    obtain ⟨z,found,zero,eight⟩ := safe.named _ _ rd ⟨b,pt,ptr,hit,fun h => h x num⟩
    exact ⟨Option.map_eq_some_iff.mpr ⟨_,found,zero.trans ptr⟩,
      Option.map_eq_some_iff.mpr ⟨_,found,eight.trans last⟩⟩

/-- A nonempty root can be distinguished from a rank header by
its first occurrence link. For an empty block we record that the
handle lies outside the rows of the rank controller. -/
def Anchor (m : Rows 6) (x : Word) (b : Block rep) :=
  UpperChain b.lines=[] → ∀i,x=.ptr i → i∉m

theorem Shield.root (safe : Shield H K) (saved : FrameChange m k H K)
    (ok : PointsTo d H x b) (anchor : Anchor m x b) : PointsTo d K x b ∧ Anchor k x b := by
  obtain ⟨i,v,ptr,hit,src⟩ := ok.stream
  have keep : K.lookup i=some v := by
    by_cases empty : UpperChain b.lines=[]
    · exact (saved.away i (Finmap.mem_of_lookup_eq_some hit) (anchor empty i ptr)).2.trans hit
    · exact safe.full i v hit (exposed_root src empty)
  obtain ⟨present,⟨q⟩⟩ := ok
  have eq : q.node=i := Word.ptr.inj (q.handle.symm.trans ptr)
  obtain ⟨fresh,held⟩ := safe.chain q.thread.cells
  have root : K.lookup q.node=H.lookup q.node := by rw [eq,keep,hit]
  have all_ (f : Fin 9) (j : ℕ) (mem : j∈q.node::q.cells.map Merger.Physical.Cell.addr) :
      FingerTree.Code.read K j f=FingerTree.Code.read H j f := by
    rcases List.mem_cons.mp mem with rfl|old
    · rw [FingerTree.Code.read,FingerTree.Code.read,root]
    · rw [FingerTree.Code.read,FingerTree.Code.read,held _ old]
  refine ⟨⟨present,⟨q.node,q.cells,q.handle,
    ⟨q.thread.forward.copy (all_ _),q.thread.backward.copy ?_,q.thread.unique,fresh⟩,
    ⟨fresh,q.hull.points,q.hull.handles⟩,(all_ _ _ List.mem_cons_self).trans q.count,safe.vertical.paths q.vertical⟩⟩,?_⟩
  · intro j mem;apply all_;simpa using mem
  · intro empty j same
    have h := Word.ptr.inj (same.symm.trans ptr)
    subst j;exact (saved.away _ (Finmap.mem_of_lookup_eq_some hit) (anchor empty i ptr)).1

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

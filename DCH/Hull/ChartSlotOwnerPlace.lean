module

public import DCH.Hull.ChartSlotOwnerErase
import Mathlib.Tactic

/-! A visible origin stores both the active slot and the occurrence in its current counted upper chain. Each join rewrites only the promoted hull. -/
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

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

variable {xs : List Merger.Physical.Cell} {q : Merger.Physical.Cell}

def place : Note := .seq (ops [.read 0 0 1,.read 1 5 1,.read 1 3 1,.read 1 3 1,
  .write 1 0 8,.write 1 1 0,.read 0 1 0]) flag
def placeAll : Code37 := .repeatWhile test 0 (place.code 0)
def locateAll : Code37 := .seq 0 (setup.code 0) placeAll

def pairedRow (v : Slot.Row) (slot : Word) (i : ℕ) :=
  Function.update (Function.update v 0 slot) 1 (.ptr i)

structure Planted (g : Point → ℕ) (xs : List Merger.Physical.Cell) (slot : Word) (book next : Rows 6) : Prop where
  keys : next.keys=book.keys
  outside : ∀i,i∉(xs.map Merger.Physical.Cell.point).map g → next.lookup i=book.lookup i
  set : ∀q∈xs,∃v,book.lookup (g q.point)=some v ∧
    next.lookup (g q.point)=some (pairedRow v slot q.addr)

theorem Planted.preserve (edit : Planted g xs slot book next) {i : ℕ} {v : Slot.Row}
    (old : book.lookup i=some v) :
    ∃row,next.lookup i=some row ∧ ∀f : Fin 6,2 ≤ f.val → row f=v f := by
  by_cases hit : i∈(xs.map Merger.Physical.Cell.point).map g
  · obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨row,read_,found⟩ := edit.set _ hq
    cases Option.some.inj (old.symm.trans read_)
    exact ⟨_,found,fun f b => by fin_cases f <;> first | rfl | contradiction⟩
  · exact ⟨_,(edit.outside _ hit).trans old,fun _ _ => rfl⟩

theorem Planted.prepend {v : Slot.Row} (old : book.lookup (g q.point)=some v)
    (nd : g q.point∉(xs.map Merger.Physical.Cell.point).map g)
    (tail : Planted g xs slot (book.insert (g q.point) (pairedRow v slot q.addr)) next) :
    Planted g (q::xs) slot book next := by
  have edit : Blocks.Rewrite book (book.insert (g q.point) (pairedRow v slot q.addr)) [g q.point] :=
    Blocks.Rewrite.patch old rfl
  refine ⟨tail.keys.trans edit.keys,?_,?_⟩
  · intro i hi
    simp only [List.map_cons,List.mem_cons,not_or] at hi
    exact (tail.outside _ hi.2).trans (Finmap.lookup_insert_of_ne _ hi.1)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hit
    · exact ⟨v,old,(tail.outside _ nd).trans (Finmap.lookup_insert ..)⟩
    · obtain ⟨row,rd,now⟩ := tail.set _ hit
      have ne : g x.point≠g q.point :=
        fun e => nd (e ▸ List.mem_map_of_mem (List.mem_map_of_mem hit))
      rw [Finmap.lookup_insert_of_ne _ ne] at rd
      exact ⟨_,rd,now⟩

theorem place_runs (s : Desk) (ok : Layout book w frame s) (on_ : Guard s)
    (packed_ : Packed H w mate) (cursor : s.reg 0=.ptr q.addr)
    (src : Merger.Physical.Chain H 1 (q::xs))
    (label : q.base=d.base q.point) (tagged : Writer.TaggedBase c w d q.point)
    (addr : Origin c g frame q.point) (here : g q.point∈book) :
    ∃t v,(place.code 0).Runs s t 17 s.size ∧
      Layout (book.insert (g q.point) (pairedRow v (s.reg 8) q.addr)) w frame t ∧
      book.lookup (g q.point)=some v ∧ Held s t ∧ Guard t ∧ t.reg 0=Merger.Physical.head xs := by
  obtain ⟨row,h,base,next_,_⟩ := src
  obtain ⟨v,hit,low⟩ := (packed_.at_ _ _ h).low
  obtain ⟨u,a,rd,link,card⟩ := tagged
  obtain ⟨x,read_,_,_,_,line⟩ := card.data
  rw [Writer.mask_nil] at read_
  obtain ⟨r,cell,ref⟩ := addr
  obtain ⟨z,found⟩ := Finmap.mem_iff.mp here
  let k := book.insert (g q.point) (pairedRow z (s.reg 8) q.addr)
  let t : Desk := ⟨((s.put 1 (.ptr (g q.point))).put 0 (v 1)).reg,k ∪ (w ∪ frame)⟩
  have edit : Blocks.Rewrite book k [g q.point] := Blocks.Rewrite.patch found rfl
  have lay : Layout k w frame t := ⟨rfl,edit.away ok.apart,ok.dis⟩
  have hh : (s.heap.insert (g q.point) (pairedRow z (s.reg 8) q.addr)).lookup q.addr=some v := by
    rw [ok.heap,Finmap.insert_union];exact lay.saved hit
  have base' : v 0=.ptr (d.base q.point) := (low 0).trans (base.trans (congrArg Word.ptr label))
  have ev : (ops [.read 0 0 1,.read 1 5 1,.read 1 3 1,.read 1 3 1,
      .write 1 0 8,.write 1 1 0,.read 0 1 0]).exec s=some t := by
    unfold pairedRow at hh
    simp [ops,Script.exec,Atom.exec,Store.put,cursor,ok.saved hit,base',ok.saved rd,link,
      ok.saved read_,line,ok.resident cell,ref,ok.lookup found,hh,t,k,pairedRow,←Finmap.insert_union,←ok.heap]
  have test_ := marked_exec t on_.1
  have run : place.exec s=some (marked t) := by rw [place,Script.exec,ev];exact test_.1
  refine ⟨_,_,(place.sound 0 run).1,⟨lay.heap,lay.apart,lay.dis⟩,found,?_,test_.2,
    (low 1).trans next_⟩
  intro j hj
  have ne (i : Fin 37) (lt : i.val<4) : j≠i := fun eq => (Nat.not_lt_of_ge hj) (eq.symm ▸ lt)
  simp [t,marked,Store.put,Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 1 (by decide)),Function.update_of_ne (ne 2 (by decide))]

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

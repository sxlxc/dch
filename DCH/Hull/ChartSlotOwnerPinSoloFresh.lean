module

public import DCH.Hull.ChartSlotOwnerPinSoloStep
import Mathlib.Tactic

/-! Publish the owner slot and occurrence only for the newly visible interval. Restore the returned cursor and endpoint for journal construction. -/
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

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}

open Merger.Physical (head)
variable {xs ys left : List Merger.Physical.Cell} {q : Merger.Physical.Cell} {stop : Word}

theorem fresh_loop (s : Desk) (ok : Layout book w frame s) (on_ : Mark s (Merger.Physical.head ys))
    (packed_ : Packed H w mate) (cursor : s.reg 0=Merger.Physical.head (xs++ys))
    (src : Merger.Physical.Chain H 1 (xs++ys))
    (labels : ∀q∈xs,q.base=d.base q.point ∧ Writer.TaggedBase c w d q.point ∧
      Origin c g frame q.point ∧ g q.point∈book)
    (nd : ((xs.map Merger.Physical.Cell.point).map g).Nodup)
    (different : ∀q∈xs,Word.ptr q.addr≠Merger.Physical.head ys) :
    ∃t k,placeFresh.Runs s t (22*xs.length+1) s.size ∧ Layout k w frame t ∧
      Planted g xs (s.reg 8) book k ∧ Held s t ∧ t.reg 0=Merger.Physical.head ys := by
  induction xs generalizing s book with
  | nil =>
    have stop : test_.target s=some false := by rw [on_.2,cursor];simp
    exact ⟨s,book,Routine.while_done stop,ok,⟨rfl,fun _ _ => rfl,by simp⟩,fun _ _ => rfl,cursor⟩
  | cons q xs ih =>
    have front : s.reg 0=.ptr q.addr := cursor
    have go : test_.target s=some true := by
      rw [on_.2,front];simp [different _ List.mem_cons_self]
    obtain ⟨label,tagged,addr,here⟩ := labels _ List.mem_cons_self
    obtain ⟨u,row,run,after,rd,held,guard_,tail⟩ :=
      place_step s ok on_ packed_ front src label tagged addr here
    obtain ⟨t,k,loop,done_,edited,same,final_⟩ := ih u after guard_ tail src.tail
      (fun z m => let ⟨base,tag,loc,hit⟩ := labels z (List.mem_cons_of_mem _ m)
                  ⟨base,tag,loc,Finmap.mem_insert.mpr (.inr hit)⟩) (List.nodup_cons.mp nd).2
      (fun z m => different z (List.mem_cons_of_mem _ m))
    rw [held 8 (by decide)] at edited
    have full := Routine.while_step (reg:=0) go run loop
    have := run.output_size
    rw [List.length_cons]
    exact ⟨t,k,full.mono (by omega) (by omega),done_,
      Planted.prepend rd (List.nodup_cons.mp nd).1 edited,held.trans same,final_⟩

def before : Note := .seq (ops [.assignment (.copy 0 7),.assignment (.copy 1 3)])
  (.seq flag (assign (.clear 1)))
def after_ : Note := ops [.assignment (.copy 0 1),.assignment (.copy 7 0),.assignment (.copy 11 2)]
def repin : Code37 := .seq 0 (before.code 0) (.seq 0 placeFresh (after_.code 0))

def Unchanged (s t : Desk) : Prop := ∀i : Fin 37,i≠3 → i≠7 → t.reg i=s.reg i

theorem repin_runs (s : Desk) (ok : Layout book w frame s)
    (packed_ : Packed H w mate) (cursor : s.reg 0=Merger.Physical.head (xs++ys)) (stop : s.reg 1=Merger.Physical.head ys)
    (erased : s.reg 2=s.reg 11)
    (src : Merger.Physical.Chain H 1 (xs++ys))
    (labels : ∀q∈xs,q.base=d.base q.point ∧ Writer.TaggedBase c w d q.point ∧
      Origin c g frame q.point ∧ g q.point∈book)
    (nd : ((xs.map Merger.Physical.Cell.point).map g).Nodup)
    (different : ∀q∈xs,Word.ptr q.addr≠Merger.Physical.head ys) :
    ∃t k,repin.Runs s t (22*xs.length+18) s.size ∧ Layout k w frame t ∧
      Planted g xs (s.reg 8) book k ∧ Unchanged s t := by
  let a := (s.put 7 (s.reg 0)).put 3 (s.reg 1)
  let b := (mark a).put 1 .nil
  have first : before.exec s=some b := by
    have ev : (ops [.assignment (.copy 0 7),.assignment (.copy 1 3)]).exec s=some a := rfl
    rw [before,Script.exec,ev]
    change (flag.seq (assign (.clear 1))).exec a=_
    rw [Script.exec,(prepared a).1];rfl
  have marked : Mark b (Merger.Physical.head ys) := by rw [←stop];exact (prepared a).2
  obtain ⟨u,k,loop,done_,edit,same,last⟩ := fresh_loop b ⟨ok.heap,ok.apart,ok.dis⟩ marked
    packed_ cursor src labels nd different
  let t := ((u.put 1 (u.reg 0)).put 0 (u.reg 7)).put 2 (u.reg 11)
  have final_ : after_.exec u=some t := rfl
  have full := Routine.seq_runs 0 (before.sound 0 first).1
    (Routine.seq_runs 0 loop (after_.sound 0 final_).1)
  have size : u.size≤s.size := loop.output_size
  have init : Script.cost before=9 := rfl
  have close : Script.cost after_=6 := rfl
  refine ⟨t,k,full.mono (by omega) (max_le le_rfl (max_le le_rfl size)),
    ⟨done_.heap,done_.apart,done_.dis⟩,edit,?_⟩
  intro i ne off
  by_cases h : i=0
  · subst i;exact same 7 (by decide)
  by_cases h' : i=1
  · subst i;exact last.trans stop.symm
  by_cases h'' : i=2
  · subst i;exact (same 11 (by decide)).trans erased.symm
  have ge : 4 ≤ i.val := by omega
  simp [t,Store.put,Function.update_of_ne h,Function.update_of_ne h',Function.update_of_ne h'',
    same _ ge,b,mark,a,Function.update_of_ne ne,Function.update_of_ne off]

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

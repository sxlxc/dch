module

public import DCH.Hull.ChartSlotOwnerPinSoloFresh
import Mathlib.Tactic

/-! Both returned boundaries and the detached occurrence coincide with the exact span between two untouched sublists. Every new occurrence is in this span. -/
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

variable {T₀ : Rows 9} {at_ : At v p live db m fork side}
  {z : Rows 6} {nextMate : ℕ → ℕ}
variable {xs ys left : List Merger.Physical.Cell} {q : Merger.Physical.Cell} {stop : Word}

def report (S T : Finset Point) (side : Bool) (p : Point) :=
  let I := inputsAt false S T
  I.report (I.replace side p [])

structure Slice (big : 256≤j) (at_ : At v p live db m fork side)
    (t : Desk) (K : Rows 9) (before fresh after_ : List Merger.Physical.Cell)
    (old : Merger.Physical.Cell) : Prop where
  point : old.point=p
  was : let r := Slot.target v p live
        ∃q : Root d H (v.data.frame.epoch.head.blocks.get r).lines (content m db r).block,
          q.cells=before++old::after_
  now : let r := Slot.target v p live
        ∃q : Root d K ((v.erase p big live).ret.data.frame.epoch.head.blocks.get r).lines
          (content m db r).block,q.cells=before++fresh++after_
  points : fresh.map Merger.Physical.Cell.point=report S T side p
  first : t.reg 0=Merger.Physical.head (fresh++after_)
  stop : t.reg 1=Merger.Physical.head after_
  oldAddr : t.reg 2=.ptr old.addr
  slot : t.reg 8=.ptr (db.addr (Slot.target v p live))
  saved : t.reg 11=.ptr old.addr
  root : t.reg 4=.ptr root

theorem At.original (issued : At v p live db m fork side)
    {r : Route (epochHeight j)} (same : r=Slot.target v p live)
    (q : Root d H (v.data.frame.epoch.head.blocks.get r).lines (content m db r).block) :
    q.cells=fork.fork.upper := by
  subst r
  have eq : q.node=root := Word.ptr.inj (q.handle.symm.trans issued.stored)
  have start := first_cell q
  rw [eq] at start
  have hd : FingerTree.Code.read H root 1=some (Merger.Physical.head fork.fork.upper) := by
    refine fork.parent.level.forward.1.trans (congrArg some ?_)
    cases fork.fork.upper <;> rfl
  exact same_cells q.thread.cells fork.parent.level.cells (Option.some.inj (start.symm.trans hd))
    (q.hull.points.trans ((congrArg UpperChain issued.lines).trans fork.fork.upperHull.points.symm))

theorem Result.slice (out : Result big at_ s t K) :
    ∃left xs ys q, Slice big at_ t K left xs ys q := by
  obtain ⟨x,_,pt,_,ok,keep⟩ := out.actual
  obtain ⟨old,_⟩ := out.entry.entered.cell
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,P,Q,_,_,_,zs,_,_,snd,eq,_⟩ := ok.path.records
  have order := (snd.call at_.outside at_.single).2.2.2.trans eq
  refine ⟨P,Upper.above zs,Q,x,pt,⟨old,(at_.original rfl old).trans snd.active⟩,
    ?_,order,?_,?_,snd.output.old,out.slot,keep.1,snd.output.parent⟩
  · dsimp only
    rw [at_.stored,at_.remaining big]
    exact ⟨snd.current at_.outside at_.src at_.lhs at_.rhs at_.single pt,rfl⟩
  · rw [snd.output.front]
    cases Upper.above zs <;> cases Q <;> rfl
  · rw [snd.output.stop];cases Q <;> rfl

theorem Slice.different (sl : Slice big at_ t K left xs ys q) :
    ∀u∈xs,Word.ptr u.addr≠Merger.Physical.head ys := by
  obtain ⟨b,eq⟩ := sl.now
  have uniq := (List.nodup_cons.mp b.thread.unique).2
  rw [eq,List.map_append,List.map_append] at uniq
  intro u hu
  cases ys with
  | nil => intro e;cases e
  | cons y ys =>
    intro e
    exact (List.nodup_append.mp uniq).2.2 _
      (List.mem_append_right _ (List.mem_map_of_mem hu)) _ List.mem_cons_self (Word.ptr.inj e)

theorem drop_chain (h : Merger.Physical.Chain H 1 (left++xs)) : Merger.Physical.Chain H 1 xs := by
  induction left with
  | nil => exact h
  | cons x tail ih => exact ih h.tail

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

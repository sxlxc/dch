module

public import DCH.Hull.ChartSlotGroveTarget
import Mathlib.Tactic

/-! Stage the retired short chain and open the exact occurrence for recursive deletion. -/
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


variable {fb : Fallback} {k : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
open Buckets.Packet (LineStack)

structure RoutedTree (v : Tagged hs hp j) (p : Point) (big : 256≤j) (live : p∈v.data.live)
    (c : Config) (d : JoinDelete.Physical.Directory) (db : Slot.Table (epochHeight j))
    (ids : List ℕ) (m w k : Rows 6) (H : Rows 9) (mate : ℕ → ℕ) (fb : Fallback)
    (g : Point → ℕ) (book frame : Rows 6) (s : Desk)
    (evidence : Prop := Grove.Cover v d db m H) : Prop where
  path : Positive v p big live db m H d s
  keptImage : evidence
  ready : Lift.Layout c v d db ids s m k H mate (some fb)
  split : s.heap=k ∪ (book ∪ frame)
  apart : k.Disjoint (book ∪ frame)
  separated : book.Disjoint frame
  kept : Preserves w k
  pins : Pins v db g book m H d
  origin : Origin c g frame p
  input : s.reg 33=incidence c p
  saved : LineStack c (fixedRows H k mate) (s.reg 34) ((Solo.prior v p live).map c.tag).reverse

def routeTree : Code37 := .seq 0 Solo.collect (.seq 0 (Solo.reload.code 0) (openOccurrence.code 0))

theorem routeTree_runs (v : Tagged hs hp j) (p : Point) (big live)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d)
    (origin : Origin c g frame p) (arg : s.reg 33=incidence c p)
    (seen : Visible v p live) (bottom : ¬rankZero v p live) {evidence : Prop} (cover : evidence) :
    let n := (Solo.prior v p live).length
    ∃t k,routeTree.Runs s t (35*n+67) (s.size+n) ∧
      RoutedTree v p big live c d db ids m w k H mate fb g book frame t evidence := by
  obtain ⟨b,k,push,heap,free,ext,ready,handle,_,_,stack⟩ :=
    Solo.collect_runs s ok eq dis apart old origin arg seen
  have lay : Layout book k frame b := Layout.opened heap free apart
  obtain ⟨x,run,hold,ptr⟩ := Solo.reload_runs v p live b ready lay old origin handle seen
  have size : x.size=b.size := congrArg (fun h : Rows 6 => h.keys.card) hold.heap
  have input : x.reg 33=incidence c p := (hold.same 33 (by decide) (by decide)).trans handle
  obtain ⟨t,call,same,kept,entry⟩ := openOccurrence_runs v p live x (hold.reuse ready).ranks
    (hold.layout lay) old origin input ptr seen
  have use_ : Chosen x t := ⟨same,fun i h _ => kept i h⟩
  have pos : Positive v p big live db m H d t := ⟨seen,bottom,entry,traversal v p big live seen⟩
  have all_ := Routine.seq_runs 0 push (Routine.seq_runs 0 run call)
  have cap := push.output_size
  refine ⟨t,k,all_.mono (by omega) (by omega),pos,cover,use_.reuse (hold.reuse ready),
    same.trans (hold.heap.trans heap),free,apart,ext,old,origin,(kept 33 (by decide)).trans input,?_⟩
  rw [kept 34 (by decide),hold.same 34 (by decide) (by decide)]
  exact stack

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

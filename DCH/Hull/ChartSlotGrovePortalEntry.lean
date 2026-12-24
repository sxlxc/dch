module

public import DCH.Hull.ChartSlotGrovePortalTerminal
public import DCH.Hull.ChartSlotGrovePortalLoop
import Mathlib.Tactic

/-! The actual terminal deletion supplies the stronger call invariant for the indexed ascent. All earlier aliases remain in the chosen pair or its original children. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

open Prepare (OutsideTree HeaderFields TaggedRow chain_payload)
open Merger.Physical (Base)
open JoinDelete.Physical.JoinFork (extends_mem)
variable {pt : Point}

theorem Replaced.localPaths (out : Replaced hs ranks d p H node x n s t L e S) :
    Prepare.LocalPaths d H e.heap L e.scene.root := by
  intro X th N frame
  obtain ⟨a,done_⟩ := out.run
  have step : Prepare.Agrees (fun i => i∈L.keys ∧
      SingletonEdit.Join.Needed (expand e.scene.pair e.more) i) L N := by
    apply frame.mono
    intro i hi
    refine ⟨hi.1,fun before => ?_⟩
    have active : i∈K.keys := by rw [out.links.keys];exact before
    exact (hi.2 active).elim (fun h => extends_mem e.scene.pair.extends_ h)
      (fun h => e.scene.pair.owned_live i h)
  exact done_.result.path.later e.scene.other_side step e.scene.children
    e.scene.lhs.current.vertical e.scene.rhs.current.vertical
    (e.scene.single e.terminal) e.scene.px th

namespace Prepare.Operand.Index

theorem initial_placed (res : Replaced hs ranks d p H node x n s t L e S)
    (blank : HeaderFields e.scene) (layout : Layout H node) :
    Placed hs ranks d p H node x S n e.scene.lines (caller t L) := by
  obtain ⟨a,out⟩ := res.run
  refine ⟨res.untouched blank,e.heap,e.scene.root,e.scene.x,?_,
    out.window rfl rfl rfl rfl,terminal out,res.localPaths⟩
  have stack := res.trace.stack out
  change Route hs ranks d p L H node x S e.heap e.scene.root e.scene.x (t.reg 8) e.scene.lines n
  rw [res.parent]
  simpa only [Nat.zero_add] using Route.add_frames stack Route.done layout

theorem Journey.localReturn {xs : List (Finset Point)} {work : ℕ}
    (out : Journey hs ranks d p H node x S n s u J xs work)
    (blank : ∀{G},∀v : Layer hs ranks d p G,HeaderFields v) (layout : Layout H node) :
    LinkedAt J node := by
  obtain ⟨t,L,K,e,ys,cost,step_,sent,_,_⟩ := out.path
  obtain ⟨dst,go,path,g,image,fixed⟩ := sent.trace
  obtain ⟨_,_,_,thread,_⟩ := path.output.2.rows
  have close := path.paths (initial_placed step_ (blank _) layout) blank
  have old : node∈H.keys := by
    cases step_.trace with
    | halt v => exact Merger.Physical.SharedHandle.Retained.read_live v.pair.parent.level.forward.1
    | push v => exact Merger.Physical.SharedHandle.Retained.read_live v.pair.parent.level.forward.1
  exact close.embed thread image (fixed _ (step_.keys old))

end Prepare.Operand.Index

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

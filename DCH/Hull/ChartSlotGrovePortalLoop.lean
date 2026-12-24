module

public import DCH.Hull.ChartSlotGrovePortalExclusion
public import DCH.Machine.Call
import Mathlib.Tactic

/-! Strengthen the recorded ascent with paths for every survivor. Uniqueness of a machine call identifies each frame calculation with the iteration in the costed trace. -/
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

namespace Prepare.Operand.Index
open Upward (checked)
variable {bad : List Point} {work : ℕ} {xs : List (Finset Point)}

theorem same_return {P : Routine 16 9} {u : ExtractorMove.Mem} {a b i j : ℕ}
    (one : P.Runs src dst a b) (two : P.Runs src u i j) : dst=u := by
  obtain ⟨z,out,c,_⟩ := one.call
  obtain ⟨w,end_,r,_⟩ := two.call
  exact out.symm.trans ((congrArg P.memory (c.unique r).1).trans end_)

structure Placed (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Merger.Physical.Cell) (S : Finset Point)
    (n : ℕ) (T : Finset Point) (src : ExtractorMove.Mem) : Prop where
  clean : OutsideTree H src.heap T
  up : ∃K j z,Route hs ranks d p src.heap H node x S K j z (src.reg 8) T n ∧
    Window d p T j src ∧ From K src.heap j p ∧ LocalPaths d H K src.heap j

theorem Went.continue_ (call : Went v w src dst bad)
    (route : Route hs ranks d p src.heap K node x S H v.root v.x w v.lines n)
    (prior : OutsideTree K src.heap v.chosen.lines)
    (keep : From v.prior src.heap v.nodeOf p)
    (chosen : LocalPaths d K v.prior src.heap v.nodeOf)
    (more : src.heap.keys⊆dst.heap.keys) (blank : HeaderFields v) :
    Placed hs ranks d p K node x S n v.lines dst := by
  have subset := route.stack.enclosed
  have links := turn_local call subset prior.keys keep chosen (prior.sibling subset)
  refine ⟨prior.turn subset blank call more,H,v.root,v.x,?_,call.window,call.retain,links⟩
  rw [call.parent]
  have frame := turn_future call subset
  apply route.renew _ frame.point
  intro i hi off
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
  obtain ⟨_,a,_,_,ext,step⟩ := call.record
  exact (step.repaired.frame _ (extends_mem ext hi) (fun h => off (v.pair.owned_live _ h))).trans
    ((ext _ _ rd).trans rd.symm)

theorem Placed.at_root (ok : Placed hs ranks d p H node x S 0 T src) :
    LinkedAt src.heap node := by
  obtain ⟨K,j,z,route,win,_,paths⟩ := ok.up
  have root_ := route.stack.empty.2.2.2.1
  subst j
  obtain ⟨_,_,_,cnt,hull,_⟩ := win.stored
  have th := cnt.chain
  apply linked_of_paths th
  intro y hy
  rw [hull.handles _ hy]
  exact paths _ th _ ⟨fun _ _ _ => rfl,fun _ h => h⟩ y hy

theorem Climbed.paths (path : Climbed hs ranks d p H node x S n T src dst xs work)
    {U : Finset Point} (start : Placed hs ranks d p H node x S n U src)
    (blank : ∀{G},∀v : Layer hs ranks d p G,HeaderFields v) : LinkedAt dst.heap node := by
  induction path generalizing U with
  | done => exact start.at_root
  | @more n work first mid dst bad J xs v turn rest ih =>
    obtain ⟨w,turn⟩ := turn
    obtain ⟨K,j,z,route,win,keep,paths⟩ := start.up
    have clean := start.clean
    generalize reg : first.reg 8=ptr at route
    cases route with
    | more u prior top old =>
      have window : Window d p u.chosen.lines u.nodeOf (checked first) := ⟨win.header,win.stored⟩
      obtain ⟨skip,m,run,ret⟩ := climb_runs (s:=checked first) top reg window (keep _ u.selected_tree.current.thread) old
      obtain rfl := same_return turn.run run
      have size := Upward.growing_keys run climb_growing
      exact ih (ret.continue_ prior clean keep paths size (blank u))

end Prepare.Operand.Index

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

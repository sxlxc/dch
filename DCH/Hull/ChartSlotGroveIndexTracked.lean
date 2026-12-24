module

public import DCH.Hull.ChartSlotGroveIndexTrack
import Mathlib.Tactic

/-! Reconstruct the represented post-delete family by replaying exactly the costed upward calls. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


open Upward (checked)
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

structure Tracked (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Vertex) (out : Block rep)
    (n : ℕ) (src : Store 16 9) (Sound : Rows 9 → Rows 9 → Finset Point → Prop) : Prop where
  up : ∃K j z prior,Track hs ranks d p src.heap H node x out K j z (src.reg 8) prior n ∧
    Window d p prior.lines j src ∧ From K src.heap j p ∧ LocalPaths d H K src.heap j ∧
    Edited hs ranks d p H K src.heap j prior ∧ Sound H src.heap prior.lines

theorem Tracked.at_root (ok : Tracked hs ranks d p H node x out 0 s Sound) :
    ∃A,Family hs ranks ∅ d s.heap ((BlockState.primary hs).erase out p).ret node A := by
  obtain ⟨K,j,z,prior,track,_,_,_,edited,_⟩ := ok.up
  generalize h : s.reg 8=ptr at track
  cases track
  exact edited.full

theorem Tracked.retained (ok : Protection hs ranks d p Sound)
    (call : Turn (K:=K) (node:=node) (x:=x) (S:=out.lines) (n:=n) v w s c skipped)
    (track : Track hs ranks d p s.heap K node x out H v.root v.x w prior n)
    (pts : prior.lines=v.lines)
    (size : prior.weight=v.leftBlock.weight+v.rightBlock.weight)
    (paths : LocalPaths d K v.prior s.heap v.nodeOf)
    (edited : Edited hs ranks d p K v.prior s.heap v.nodeOf v.chosen)
    (sound : Sound K s.heap v.chosen.lines) :
    Tracked hs ranks d p K node x out n c Sound := by
  have enclosed := call.route.stack.enclosed
  have sibling := ok.sibling v sound enclosed
  obtain ⟨tree,reach,_⟩ := call.edited (ok.forget sound) paths edited sibling pts size
  have clean := ok.turn sound enclosed call.toWent (Upward.growing_keys call.run climb_growing)
  rw [←pts] at clean
  refine ⟨H,v.root,v.x,prior,?_,pts.symm ▸ call.window,call.retain,reach,tree,clean⟩
  rw [call.parent]
  apply track.renew _ (turn_future call.toWent enclosed).point
  intro i hi off
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
  obtain ⟨_,a,_,_,ext,step⟩ := call.record
  exact (step.repaired.frame _ (extends_mem ext hi) (fun h => off (v.pair.owned_live _ h))).trans
    ((ext _ _ rd).trans rd.symm)

theorem Climbed.families (path : Climbed hs ranks d p H node x S n T s t xs work)
    (ok : Protection hs ranks d p Sound)
    (start : Tracked hs ranks d p H node x out n s Sound) :
    ∃A,Family hs ranks ∅ d t.heap ((BlockState.primary hs).erase out p).ret node A := by
  induction path with
  | done => exact start.at_root
  | @more n work first mid dst bad J xs v turn rest ih =>
    obtain ⟨w,turn⟩ := turn
    obtain ⟨K,j,z,prior,track,win,keep,paths,edited,sound⟩ := start.up
    generalize reg : first.reg 8=ptr at track
    cases track with
    | more u prev pts size top =>
      have window : Window d p u.chosen.lines u.nodeOf (checked first) := ⟨win.header,win.stored⟩
      obtain ⟨skip,m,run,ret⟩ := climb_runs (s:=checked first) top reg window
        (keep _ u.selected_tree.current.thread) u.index.current
      obtain rfl := same_return turn.run run
      have route := prev.route
      rw [pts] at route
      exact ih (Tracked.retained ok (s:=checked first) (c:=mid) (v:=u) (skipped:=skip)
        ⟨ret,route,top,u.index.current,reg,window,keep,run⟩ prev pts size paths edited sound)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index

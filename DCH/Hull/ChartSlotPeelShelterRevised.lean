module

public import DCH.Hull.ChartSlotPeelShelterApplied
public import DCH.Hull.ChartSlotGroveIndexTracked

public import DCH.Hull.ChartSlotGrovePortalLoop
import Mathlib.Tactic

/-! Move one level up the suspended path, restoring the exact functional block and its neighboring links. -/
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


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}

variable {bank debt chosen : ℕ}

def InstalledEdit (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ) (d : JoinDelete.Physical.Directory)
    (p : Point) (ambient old current : Rows 9) (root : ℕ) (before : Block rep) (cash : ℕ) :=
  let z := ((BlockState.primary hs).erase before p).ret
  ∃A,InstalledTree hs ranks d (slice ambient old current) z root A cash

def Revised (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ) (d : JoinDelete.Physical.Directory)
    (p : Point) (ambient old current : Rows 9) (root : ℕ) (before : Block rep) (cash : ℕ) :=
  let z := ((BlockState.primary hs).erase before p).ret
  ∃A,InstalledTree hs ranks d (slice ambient old current) z root A cash ∧
    LivePair d (slice ambient old current) z.lines root A

theorem Applied.revised (call : Applied v w s c skipped K)
    (ok : OutsideTree K s.heap v.chosen.lines)
    (reach : LocalPaths d K v.prior s.heap v.nodeOf)
    (child : InstalledEdit hs ranks d p K v.prior s.heap v.nodeOf v.chosen leftCash)
    (sibling : OtherInstalled v (slice K v.prior s.heap) rightCash)
    (lines : out.lines=v.lines)
    (amount : out.weight=v.leftBlock.weight+v.rightBlock.weight) :
    Revised hs ranks d p K H c.heap v.root out (leftCash+rightCash+7000*credit (v.lines.erase p)) ∧ LocalPaths d K H c.heap v.root ∧
      OutsideTree K c.heap v.lines := by
  obtain ⟨Z,chosen⟩ := child
  have prev := call.enclosed
  have paths := turn_local call.toWent prev ok.keys call.surviving reach (ok.sibling prev)
  have current : p∈out.lines := lines.symm ▸ upperVertices_subset _ (mem_upperChain.mp v.hit)
  have eq : ((BlockState.primary hs).erase out p).ret.lines=v.lines.erase p :=
    ((BlockState.eraseCall hs out p).property.set_eq current).trans (congrArg (fun X => Finset.erase X p) lines)
  have fit : ((BlockState.primary hs).erase out p).ret.weight=v.leftBlock.weight+v.rightBlock.weight :=
    (BlockState.eraseCall hs out p).property.weight.trans amount
  have blank : Prepare.HeaderFields v :=
    ⟨v.index.lower_zero,v.index.upper_zero,v.index.lower_empty,v.index.upper_empty⟩
  exact ⟨call.reassemble ok.keys paths chosen
      ((BlockState.eraseCall hs v.chosen p).property.set_eq v.selected_point)
      (BlockState.eraseCall hs v.chosen p).property.weight sibling eq fit,
    paths,ok.turn prev blank call.toWent (Upward.growing_keys call.run adapt_growing)⟩


open Upward (checked)
open JoinDelete.Physical.JoinFork (extends_mem)

structure Returning (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Vertex) (out : Block rep)
    (n : ℕ) (src : Store 16 9) (Sound : Rows 9 → Rows 9 → Finset Point → Prop)
    (T : Finset Point) (bank : ℕ) (rebuilt : Prop) (funds debt : ℕ) : Prop where
  stableMode : StableMode (hs:=hs) (ranks:=ranks) (d:=d) (p:=p) Sound
  up : ∃K j z prior cash left,LinkedTrack hs ranks d p src.heap H node x out K j z (src.reg 8) prior n bank funds cash ∧
    prior.lines=T ∧ Window d p prior.lines j src ∧ From K src.heap j p ∧
    LocalPaths d H K src.heap j ∧ InstalledEdit hs ranks d p H K src.heap j prior left ∧
    Sound H src.heap prior.lines ∧ (rebuilt → Revised hs ranks d p H K src.heap j prior left) ∧
    left+debt≤cash

theorem Returning.retained (ok : Protection hs ranks d p Sound)
    (call : Applied v w s c skipped K)
    (st : StableMode (hs:=hs) (ranks:=ranks) (d:=d) (p:=p) Sound)
    (other : OtherInstalled v v.prior rightCash)
    (supply : chosen+rightCash+7000*credit v.lines+7*pendingCredit v.pair≤held)
    (bill : leftCash+debt≤chosen)
    (track : LinkedTrack hs ranks d p s.heap K node x out H v.root v.x w prior n bank funds held)
    (pts : prior.lines=v.lines)
    (size : prior.weight=v.leftBlock.weight+v.rightBlock.weight)
    (paths : LocalPaths d K v.prior s.heap v.nodeOf)
    (edited : InstalledEdit hs ranks d p K v.prior s.heap v.nodeOf v.chosen leftCash)
    (sound : Sound K s.heap v.chosen.lines) :
    Returning hs ranks d p K node x out n c Sound v.lines bank True funds
      (debt+28000*((packet v.lines p).length+1)+7*pendingCredit v.pair) := by
  have enclosed := call.enclosed
  have sibling := st v sound enclosed other
  obtain ⟨tree,reach,_⟩ := call.revised (ok.forget sound) paths edited sibling pts size
  have clean := ok.turn sound enclosed call.toWent (Upward.growing_keys call.run adapt_growing)
  rw [←pts] at clean
  refine ⟨st,H,v.root,v.x,prior,held,leftCash+rightCash+7000*credit (v.lines.erase p),?_,pts,pts.symm ▸ call.window,call.retain,reach,?_,clean,(fun _ => tree),?_⟩
  · rw [call.parent]
    apply track.renew _ (turn_future call.toWent enclosed).point
    intro i hi off
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
    obtain ⟨_,a,_,_,ext,step⟩ := call.record
    exact (step.repaired.frame _ (extends_mem ext hi) (fun h => off (v.pair.owned_live _ h))).trans
      ((ext _ _ rd).trans rd.symm)
  · obtain ⟨A,proof,_⟩ := tree
    exact ⟨A,proof⟩
  have drop : credit (v.lines.erase p)+4*((packet v.lines p).length+1)=credit v.lines :=
    JoinDelete.ReplyPath.release v.hit
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index

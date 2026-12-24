module

public import DCH.Hull.ChartSlotPeelAnchorCommit
public import DCH.Hull.ChartSlotGrovePeerSibling
public import DCH.Hull.ChartSlotGroveIndexWeighed
public import DCH.Hull.ChartSlotGrovePortalEntry
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Every turn conserves the parent frame and prepays the packet sent to the next level. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Priced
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


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}

open Charged (Ledger)
open Compact.Zig.RimDelete (count_delta visible_count)
open JoinDelete (inputsAt)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
local notation "size_" => Compact.Zig.RimDelete.count
local notation "lowerRate" => (Compact.Zig.Port.Anchor.rate Books.rate)
local notation "lowerSpace" => (Compact.Zig.Port.Anchor.capacity Books.rate)
local notation "input_" => (packet v.chosen.lines p)
variable {e e' : Ledger} {ticks high : ℕ}
variable {rate : ℕ} {st : Option Ledger}

variable {r : Block rep}
variable {db da lb rb : Archive}

variable {socket : Archive → Archive}

variable {debt chosen : ℕ}
def Edited (rate : ℕ) (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ) (d : JoinDelete.Physical.Directory)
    (p : Point) (ambient old current : Rows 9) (root : ℕ) (before : Block rep) (db : Archive) (cash : ℕ) :=
  let z := ((BlockState.primary hs).erase before p).ret
  ∃A,Tree rate hs ranks d (slice ambient old current) z root A db cash

theorem Commit.revised (call : Commit v w s c skipped K st e ticks high)
    (ok : OutsideTree K s.heap v.chosen.lines)
    (reach : LocalPaths d K v.prior s.heap v.nodeOf)
    (child : Edited rate hs ranks d p K v.prior s.heap v.nodeOf v.chosen lb leftCash)
    (sibling : Sibling rate v (slice K v.prior s.heap) rb rightCash)
    (lines : out.lines=v.lines)
    (amount : out.weight=v.leftBlock.weight+v.rightBlock.weight) :
    Edited rate hs ranks d p K H c.heap v.root out (plug v.side (some e) rb lb)
      (leftCash+rightCash+rate*credit (v.lines.erase p)+e.phi) ∧ LocalPaths d K H c.heap v.root ∧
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
    paths,ok.turn prev blank call.toWent call.run.keys⟩


open Upward (checked)
open JoinDelete.Physical.JoinFork (extends_mem)

private theorem released {rate old current rhs n m top held reserve debt work freshLeft peer : ℕ}
    (low : 3000≤rate)
    (supply : top+peer+rate*old+reserve≤held)
    (edit : freshLeft+debt+2*(rate*n)≤top)
    (paid : work+rhs≤reserve+rate*(1+n+m)+8)
    (drop : current+4*(m+1)=old) :
    freshLeft+peer+rate*current+rhs+(debt+work+9+1200)+2*(rate*m)≤held := by
  rw [←drop,Nat.mul_add,show rate*(4*(m+1))=4*(rate*m)+4*rate by ring] at supply
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at paid
  omega

structure Ongoing (rate : ℕ) (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Vertex) (out : Block rep)
    (n : ℕ) (src : Store 16 9) (T : Finset Point) (db : Archive) (funds debt : ℕ) : Prop where
  up : ∃K j z prior cash left socket lb,
    Frames rate hs ranks d p src.heap H node x out K j z (src.reg 8) prior n socket funds cash ∧
    prior.lines=T ∧ Window d p prior.lines j src ∧ From K src.heap j p ∧
    LocalPaths d H K src.heap j ∧ Edited rate hs ranks d p H K src.heap j prior lb left ∧
    Prepare.Sound H src.heap prior.lines ∧ db=socket lb ∧
    left+debt+2*(rate*(packet T p).length)≤cash

theorem Ongoing.retained (low : 3000≤rate)
    (call : Commit v w s c skipped K st e ticks high)
    (paid : ticks+e.phi≤creditAt rate v.before st+rate*(1+(input_).length+(report_).length)+8)
    (other : Sibling rate v v.prior rb rightCash)
    (supply : chosen+rightCash+rate*credit v.lines+creditAt rate v.before st≤held)
    (bill : leftCash+debt+2*(rate*(input_).length)≤chosen)
    (track : Frames rate hs ranks d p s.heap K node x out H v.root v.x w prior n socket funds held)
    (pts : prior.lines=v.lines)
    (size : prior.weight=v.leftBlock.weight+v.rightBlock.weight)
    (paths : LocalPaths d K v.prior s.heap v.nodeOf)
    (edited : Edited rate hs ranks d p K v.prior s.heap v.nodeOf v.chosen lb leftCash)
    (sound : Prepare.Sound K s.heap v.chosen.lines) :
    Ongoing rate hs ranks d p K node x out n c v.lines (socket (plug v.side (some e) rb lb)) funds
      (debt+ticks+9+1200) := by
  have ok := protection hs ranks d p
  have enclosed := call.enclosed
  have sibling := peer_slice sound enclosed other
  obtain ⟨tree,reach,_⟩ := call.revised (ok.forget sound) paths edited sibling pts size
  have clean := ok.turn sound enclosed call.toWent call.run.keys
  rw [←pts] at clean
  refine ⟨H,v.root,v.x,prior,held,_,socket,_,?_,pts,pts.symm ▸ call.window,call.retain,reach,tree,clean,rfl,?_⟩
  · rw [call.parent]
    apply track.renew _ (turn_future call.toWent enclosed).point
    intro i hi off
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
    obtain ⟨_,a,_,_,ext,step⟩ := call.record
    exact (step.repaired.frame _ (extends_mem ext hi) (fun h => off (v.pair.owned_live _ h))).trans
      ((ext _ _ rd).trans rd.symm)
  have drop : credit (v.lines.erase p)+4*((packet v.lines p).length+1)=credit v.lines :=
    JoinDelete.ReplyPath.release v.hit
  exact released low supply bill paid drop

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Priced

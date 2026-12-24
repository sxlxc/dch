module

public import DCH.Hull.ChartSlotPeelAnchorClimb
public import DCH.Hull.ChartSlotPeelShelterAdaptive
import Mathlib.Tactic

/-! Reach the renewed lower directory through the returned counted header, then install its persistent costed manager. -/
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

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

open Merger.Physical.SharedHandle.Alignment (locate)
open JoinDelete (inputsAt)
open Charged (Ledger JoinCall)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
variable {e e' : Ledger} {ticks high : ℕ}
local notation "input_" => (packet v.chosen.lines p)
local notation "lowerRate" => (Compact.Zig.Port.Anchor.rate Books.rate)
local notation "lowerSpace" => (Compact.Zig.Port.Anchor.capacity Books.rate)

open JoinDelete.Physical.ReplyCopy (Passed)
open JoinDelete.Physical.ForkPath (Packet)
variable {first : Word}

open Compact.Zig.Port.Anchor (startCost startPeak open_stored Opened)
open Compact.Zig.RimDelete (count count_delta visible_count)
open Merger.Physical.PaperReplace.Direct
open Merger.Physical.PaperReplace.Direct.Junction.Gaps.Books (ResidentState)
open JoinDelete.Physical.ExtractorMove (Local)
def afterStep : Script 10 9 := ops [.read 4 3 9,.read 9 0 9]

def activation (I : Merger.Inputs) (ans : Merger.CallResult ResidentState)
    (links : Compact.Zig.Port.Table ans.state) : Ledger :=
  ⟨⟨ans.state,links⟩,Symbolic.table ans.state.base (Merger.Tie.Book.first I)⟩

def Awaken (c : Store 16 9) (I : Merger.Inputs) (e : Ledger) (ticks high : ℕ) :=
  ∃s : Local,(afterStep.code 0).Runs (sector c) s 4 c.size ∧
  ∃loc ans links,Opened s I loc ans links ∧ e=activation I ans links ∧
    ticks=4+startCost (Compact.Zig.RimDelete.count I) ans ∧ high=c.size+startPeak (Compact.Zig.RimDelete.count I) ans

theorem awaken (run : Went v w s c skipped) (scratch : Scratch v c.heap) :
    ∃e ticks high,Awaken c v.after e ticks high ∧ Renewed v e c.heap ∧
      ticks+e.phi≤4+lowerRate*(1+Compact.Zig.RimDelete.count v.after) ∧
      high≤c.size+lowerSpace*(1+Compact.Zig.RimDelete.count v.after) := by
  obtain ⟨Z,a,t,b,u,e,X,Y,P,Q,U,V,loc,name,lo,up,pre,post,lhs,rhs,R,
    _th,_,_more,res,_low,_heap,_high,_carry,put,scan,_links,_below,saved⟩ :=
      run.cache_pair
  obtain ⟨lower,upper⟩ := kept_roots res put scan scratch
  let dst := (sector c).put 9 (.ptr v.pair.fork.childDir)
  have current : (sector c).reg 4=.ptr v.root := run.window.header
  have rd : afterStep.exec (sector c)=some dst := by
    have one : (sector c).heap.lookup v.root=_ := upper.data
    have two : (sector c).heap.lookup v.child=_ := lower.data
    unfold dst
    simp [afterStep,ops,Script.exec,Atom.exec,Store.put,current,one,two,JoinLevel.header]
  obtain ⟨ans,links,ok⟩ := open_stored (s:=dst) saved.low v.lower.2.2.2.1 rfl
  refine ⟨_,_,_,⟨dst,(afterStep.sound 0 rd).1,loc,ans,links,ok,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · exact fun q => managed q lower saved.low ok.channels
  · rw [Nat.add_assoc]
    exact Nat.add_le_add_left ok.bound.1 _
  exact Nat.add_le_add_left ok.bound.2 _

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index

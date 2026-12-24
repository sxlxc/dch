module

public import DCH.Merger.Machine.ScanPivotNativePortLedger
import Mathlib.Tactic

/-! Run the physical fork and the two-book creator from the same two input headers. The returned directory gives the exact starting cursor for both link-field walks. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
open Junction.Gaps
open Junction.Gaps.Books (ResidentState)
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
  {ans : CallResult ResidentState}

  {bank : Store}


open History
open RimDelete (packetSize count_delta report_delta visible_count)
variable {links : Table ans.state} {before after : State} {e : Request}
local notation "total_" => RimDelete.count I
local notation "input_" => RimDelete.count before.input

local notation "rate_" => revised Books.rate
local notation "cap_" => enlarge Books.rate
variable {last : Store} {nextBook : LocatorTable} {jobs : List Request}
  {time high : ℕ} {calls : List (CallResult ResidentState)}

variable {X Y : Finset Point} {base end_ : ExtractorMove.Mem}
  {node : ℕ} {cells_ : List Cell} {n_ : ℕ}

def state (end_ : ExtractorMove.Mem) : Memory :=
  ⟨fun i => end_.reg ⟨i.val,by omega⟩,end_.heap⟩

def cost (n : ℕ) (ans : CallResult ResidentState) :=
  170*n+204+(18*n+12)+ans.time+(64*n+74)

def launchPeak (base : ExtractorMove.Mem) (n : ℕ) (ans : CallResult ResidentState) :=
  base.size+ans.peak+3*Books.ops.space ans.state+300*(1+n)

def input (h : Storage) (root : Word) (xs : List Point) :=
  ∃i w,root=.ptr i ∧ FingerTree.Code.read h i 1=some w ∧ ReadPacket h w xs (18*xs.length+2)

structure Built (D : Physical.Directory) (base end_ : ExtractorMove.Mem)
    (node dir l r : ℕ) (X Y : Finset Point) (n : ℕ) (cells_ : List Cell)
    (c : Init.Primed base.heap end_.heap D (inputsAt false X Y) dir cells_)
    (ans : CallResult ResidentState) (links : Table ans.state) : Prop where
  amount : RimDelete.count (inputsAt false X Y)=n
  start : Init.fork.Runs base end_ (170*n+204) (base.size+3*n+4)
  root : JoinLevel.Root end_.heap node dir l r cells_
  hull : JoinVisibility.HullList D end_.heap (X∪Y) cells_
  directory : end_.reg 9=.ptr dir
  left : input base.heap (base.reg 12) (UpperChain X)
  right : input base.heap (base.reg 15) (UpperChain Y)
  manager : Books.ops.create (UpperChain X) (UpperChain Y) ans
  channel : Begin (state end_) (inputsAt false X Y) ans links
    ((inputsAt false X Y).visible.map (locate c.entries))
  session : (initial c).Valid D base.heap dir c.l c.r
  routed : Good ⟨ans.state,links⟩ (inputsAt false X Y) (locate c.entries)
    (Symbolic.table ans.state.base (Tie.Book.first (inputsAt false X Y)))

theorem input_chain {w : Word} (th : Thread h i xs) (ptr : w=.ptr i)
    (points : xs.map Cell.point=L) (bases : ∀q∈xs,q.base=D.base q.point) :
    input h w L := by
  refine ⟨i,head xs,ptr,?_,read_packet (D:=D) ⟨xs,rfl,th.cells,points,bases⟩⟩
  rw [th.forward.1];cases xs <;> rfl

theorem build (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap X A) (b : JoinVisibility.HullList D m.heap Y B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (dis : exclusive (inputsAt false X Y))
    (manager : Books.ops.create (UpperChain X) (UpperChain Y) ans) :
    ∃(n : ExtractorMove.Mem) (node dir : ℕ) (out : List Cell)
      (c : Init.Primed m.heap n.heap D (inputsAt false X Y) dir out) (links : Table ans.state),
      Built D m n node dir l r X Y (A.length+B.length) out c ans links := by
  obtain ⟨n,node,dir,out,act,root,hull,⟨c⟩,_,_,_,_,home,_⟩ :=
    Init.fork_runs m lhs rhs a b leftReg rightReg
  have list_ : out.map Cell.point=(inputsAt false X Y).visible := hull.points.trans (inputsAt_visible _ _ _).symm
  have session := start_session c list_
  obtain ⟨reg,v⟩ := session.resident.1.index
  have st : Staged (state n) (inputsAt false X Y) dir c.l c.r c.a c.b
      (locate c.entries) (inputsAt false X Y).visible := by
    exact ⟨v.legal,⟨home,v.roots.leftHeader,v.roots.rightHeader,v.roots.leftSource,v.roots.rightSource⟩,
      v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,v.privateHeaders,
      v.refs,fun _ _ => id⟩
  obtain ⟨links,channel,current⟩ := start_good st dis manager
  have amount : RimDelete.count (inputsAt false X Y)=A.length+B.length := by
    simp [RimDelete.count,inputsAt,←a.points,←b.points]
  exact ⟨n,node,dir,out,c,links,amount,act,root,hull,home,input_chain lhs leftReg a.points a.handles,
    input_chain rhs rightReg b.points b.handles,manager,channel,session,current⟩
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

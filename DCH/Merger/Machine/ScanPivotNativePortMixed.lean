module

public import DCH.Merger.Machine.ScanPivotNativePortTotal
import Mathlib.Tactic

/-! Creation and arbitrary legal Replace histories with overlapping horizontal extents, ties, and no cap on the number of source switches. Each manager execution is projected alongside the exact native session. -/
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

theorem disjoint (dis : Disjoint X Y) : exclusive (inputsAt false X Y) := by
  refine Finset.disjoint_left.mpr ?_
  intro q hq kq
  exact Finset.disjoint_left.mp dis
    (upperVertices_subset X (mem_upperChain.mp (List.mem_toFinset.mp hq)))
    (upperVertices_subset Y (mem_upperChain.mp (List.mem_toFinset.mp kq)))

theorem fork_sequence (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap X A) (b : JoinVisibility.HullList D m.heap Y B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (dis : exclusive (inputsAt false X Y))
    (legal : Zig.Legal D m.heap (inputsAt false X Y) jobs) :
    let I := inputsAt false X Y
    let n := A.length+B.length
    ∃(end_ : ExtractorMove.Mem) (node dir : ℕ) (out : List Cell)
      (c : Init.Primed m.heap end_.heap D I dir out)
      (ans : CallResult ResidentState) (links : Table ans.state)
      (after : State) (last : Store) (nextBook : LocatorTable)
      (calls : List (CallResult ResidentState)) (time high : ℕ),
      Built D m end_ node dir l r X Y n out c ans links ∧
      Executes D m.heap dir c.l c.r (initial c) ⟨ans.state,links⟩
        (Symbolic.table ans.state.base (Tie.Book.first I)) jobs after last nextBook calls time high ∧
      after.Valid D m.heap dir c.l c.r ∧
      Good last after.input after.loc nextBook ∧ after.input=final I jobs ∧
      after.heap.keys.card+2*jobs.length=end_.size+volume I jobs ∧
      cost n ans+time+Books.potential last.paper≤totalRate Books.rate*(1+n+units I jobs) ∧
      cost n ans+time+Books.potential last.paper≤totalRate Books.rate*(1+3*n+3*packetSize jobs) ∧
      max (launchPeak m n ans) high≤m.size+totalSpace Books.rate*(1+n+packetSize jobs) ∧
      ∀c,∀b : c∈last.paper.base.support,∃a,Books.Realized c ans.state a
        (jobs.map request) calls last.paper b := by
  have ok : (inputsAt false X Y).Legal := by simp [Inputs.Legal,inputsAt]
  obtain ⟨ans,manager⟩ := Books.create_total ok
  obtain ⟨end_,node,dir,out,c,links,built⟩ := build m lhs rhs a b leftReg rightReg dis manager
  obtain ⟨after,last,nextBook,calls,time,high,run⟩ := sequence built.session built.routed legal
  obtain ⟨valid,good,eq,count⟩ := run.terminal
  obtain ⟨paid,total,space⟩ := built.total run
  exact ⟨end_,node,dir,out,c,ans,links,after,last,nextBook,calls,time,high,built,run,valid,good,eq,
    count,paid,total,space,fun _ n => run.project n⟩
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

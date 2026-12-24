module

public import DCH.Merger.Machine.ScanPivotNativePortActual
import Mathlib.Tactic

/-! For every legal mixed sequence there is one finite manager and one actual native session through its full set of edits. The physical client frame is retained and charged separately at peak. -/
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

open Filter
local notation "arena_" => (Ultrafilter.toFilter (Symbolic.Scale.filter Symbolic.Online.scale))

variable {id : ℕ} {q₀ q₁ : Image c} {nextName : Point → ℕ}

def Completed (c : Specialized.Setting) (D : Physical.Directory) (m : ExtractorMove.Mem)
    (l r : ℕ) (X Y : Finset Point) (n : ℕ) (jobs : List Request) : Prop :=
  let I := inputsAt false X Y
  ∃(end_ : ExtractorMove.Mem) (node dir : ℕ) (out : List Cell)
    (c₀ : Init.Primed m.heap end_.heap D I dir out)
    (after : State) (first last : Image c) (name : Point → ℕ)
    (create reserve elapsed high : ℕ),
    Launch c D m end_ node dir l r X Y n out c₀ first create reserve ∧
    Path c D m.heap dir c₀.l c₀.r (initial c₀) first (Tie.Book.first I)
      jobs after last name elapsed high ∧
    Config D m.heap dir c₀.l c₀.r after last name ∧ after.input=final I jobs ∧
    after.heap.keys.card+2*jobs.length=end_.size+volume I jobs ∧
    elapsed+phi last≤phi first+rate_*units I jobs ∧
    create+elapsed+phi last≤totalRate Books.rate*(1+n+units I jobs) ∧
    create+elapsed+phi last≤totalRate Books.rate*(1+3*n+3*packetSize jobs) ∧
    max reserve high≤m.size+totalSpace Books.rate*(1+n+packetSize jobs)

theorem finite_family (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap X A) (b : JoinVisibility.HullList D m.heap Y B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (dis : exclusive (inputsAt false X Y))
    (legal : Zig.Legal D m.heap (inputsAt false X Y) jobs) :
    ∀ᶠ c in arena_,Completed c D m l r X Y (A.length+B.length) jobs := by
  obtain ⟨end_,node,dir,out,c₀,ans,links,after,last,nextBook,calls,time,high,
    built,actual,valid,good,eq,count,paid,total,space,_⟩ :=
      fork_sequence m lhs rhs a b leftReg rightReg dis legal
  filter_upwards [actual.finite] with c selected
  obtain ⟨f,g,initial_,final_,path⟩ := selected
  have start_ := built.project f initial_
  exact ⟨end_,node,dir,out,c₀,after,_,_,_,_,_,_,_,start_,path,config valid good g,eq,count,
    path.paid,by rw [final_];exact paid,by rw [final_];exact total,space⟩

theorem finite (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap X A) (b : JoinVisibility.HullList D m.heap Y B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (dis : Disjoint X Y)
    (legal : Zig.Legal D m.heap (inputsAt false X Y) jobs) :
    ∃c,Completed c D m l r X Y (A.length+B.length) jobs :=
  (finite_family m lhs rhs a b leftReg rightReg (disjoint dis) legal).exists
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

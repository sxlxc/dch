module

public import DCH.Merger.Machine.ScanPivotNativeCampaign
import Mathlib.Tactic

/-! Create on two physical child lists and execute any admissible history on that actual shared heap. Charge initialization, every API invocation and the maximum footprint including transferred rows. -/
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

namespace History

variable {S T : Finset Point} {jobs : List Request}

def initial (c : Init.Primed h k D I dir xs) : State :=
  ⟨k,I,c.a,c.b,locate c.entries⟩

theorem fork_sequence (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (legal : Legal D m.heap (inputsAt false S T) jobs) :
    let I := inputsAt false S T
    let total := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir : ℕ) (out : List Cell) (c : Init.Primed m.heap n.heap D I dir out) (after : State) (peak : ℕ),
      Init.fork.Runs m n (170*total+204) (m.size+3*total+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Executes D m.heap dir c.l c.r (initial c) jobs after (work I jobs) peak ∧
      after.Valid D m.heap dir c.l c.r ∧ after.input=final I jobs ∧
      170*total+204+work I jobs≤446*(1+total+units I jobs) ∧
      max (m.size+3*total+4) peak ≤ m.size+3*total+4+volume I jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs := by
  obtain ⟨n,node,dir,out,run,root,hull,⟨c⟩,_⟩ := Init.fork_runs m lhs rhs a b leftReg rightReg
  have start_ : (initial c).Valid D m.heap dir c.l c.r :=
    start_session c (hull.points.trans (inputsAt_visible _ _ _).symm)
  obtain ⟨after,peak,path⟩ := sequence start_ legal
  obtain ⟨ok,eq,_,clock,cap,size⟩ := path.bounds
  refine ⟨n,node,dir,out,c,after,peak,run,root,hull,path,ok,eq,?_,?_,size⟩
  · change work (inputsAt false S T) jobs≤446*units (inputsAt false S T) jobs at clock
    omega
  · change peak≤n.size+volume (inputsAt false S T) jobs at cap
    have hs := run.output_size
    omega

end History

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

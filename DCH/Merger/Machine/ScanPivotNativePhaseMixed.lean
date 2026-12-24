module

public import DCH.Merger.Machine.ScanPivotNativePhaseExecute
import Mathlib.Tactic

/-! Two phase reserves coexist on a common heap. An edit on one source only adds opposite reserve for the newly inserted rows. -/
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

namespace Zig.Phase
open March Memo Trim Region Glide Turn
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Balanced (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  Starts I d p L ∧ p∉L ∧ ∃left right y,I.visible=left++p::y::right ∧
    ((y∈I.side d ∧ (∀a∈left.getLast?,a∈I.side (!d)) ∧ Quiet I d left) ∨
     (y∈I.side (!d) ∧ ∃x∈(I.report (I.replace d p L)).getLast?,x∈(I.replace d p L).side d))

def joint (I : Inputs) (f : Mate) := potential I false f+potential I true f

theorem joint_at : joint I f=potential I d f+potential I (!d) f := by
  cases d
  · rfl
  · exact Nat.add_comm _ _

theorem joint_cap : joint I f≤650*(I.left.length+I.right.length) := by
  have a : potential I false f≤650*I.right.length := cap
  have b : potential I true f≤650*I.left.length := cap
  unfold joint
  omega

theorem Balanced.paid (pass : Balanced I d p L) (ready : Ready a I dir l r A B es)
    (old : Law I f) (next : Law target_ F)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (path_ : Full.Receipt I d p L f F j skipped) :
    150*j+350*skipped.length+joint target_ F≤
      joint I f+650+650*L.length+500*(fresh_).length := by
  obtain ⟨first,gone,left,right,y,cut,condition⟩ := pass
  have after : (target_).visible=left++fresh_++y::right :=
    JoinDelete.chain_splice (absent ready legal gone away) legal.union_shrinks
      (fun _ m ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp m)) ne) cut
  have e : Change I d p L left (y::right) :=
    ⟨cut,after,gone,legal,ready.legal,dis,was_exclusive away dis⟩
  have main := Phase.paid first ready old next legal away dis path_
  have idle : potential target_ (!d) F≤potential I (!d) f+650*L.length := by
    rcases condition with ⟨high,mixed,quiet⟩|⟨high,last⟩
    · have stay : y≠p := fun eq => (advance_guard cut (show y∈(y::right).head? from rfl)).2.ne'
        (congrArg Prod.fst eq)
      exact e.cost (Or.inl ⟨y,rfl,keep_side high stay⟩) old (stable_same e old mixed high quiet path_)
    · exact e.cost (Or.inr last) old (stable_other e old high path_)
  rw [joint_at (d:=d),joint_at (I:=I) (d:=d)]
  omega

theorem Balanced.billed (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (pass : Balanced I d p L) :
    ∃F j skipped t es loc time,Full.Receipt I d p L f F j skipped ∧
      (Full.algorithm d).Runs s t time (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧
      time+joint target_ F≤joint I f+3822*(1+L.length+(fresh_).length) := by
  obtain ⟨F,j,skipped,t,es,loc,path,run,⟨reg,ready⟩,result,out,ok,fields⟩ :=
    Full.runs initial law tab arg root packet legal away dis private_
  have cost := pass.paid ready law ok legal away dis path
  exact ⟨F,j,skipped,t,es,loc,_,path,run,⟨reg,ready⟩,result,out,ok,fields,by omega⟩

open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {e : Request}

theorem Balanced.invoked (call : Full.Invoked D h dir l r before e after s t i f F j skipped)
    (enter : Balanced before.input e.side e.point e.packet) :
    Full.clock e before.input j skipped+joint after.input F≤
      joint before.input f+3831*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  have fee := enter.paid ready call.old.law call.law call.eligible.edit call.eligible.away
    call.eligible.exclusive call.receipt
  rw [call.update,Full.clock,Request.units,Request.output,Request.next]
  omega

def Mixed : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => Balanced I e.side e.point e.packet ∧ Mixed (e.next I) es

theorem mixed (run : Full.Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Mixed before.input jobs) :
    time+joint after.input F≤joint before.input f+3831*units before.input jobs := by
  induction run with
  | nil => simp [units]
  | cons head _ ih =>
    obtain ⟨enter,rest⟩ := h
    have fee := Balanced.invoked head enter
    rw [←head.update] at rest
    have later := ih rest
    rw [units,←head.update]
    omega

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

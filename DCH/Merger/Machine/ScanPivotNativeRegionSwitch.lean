module

public import DCH.Merger.Machine.ScanPivotNativeRegionCrossing
import Mathlib.Tactic

/-! On either side, shifting or deleting the guard costs linear time in the opposite-only report without any initial reserve. -/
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

namespace Zig.Region
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

variable {b u v : Point} {j₁ j₂ : ℕ}
open History

def Switch (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  Front I d p ∧ p∉L ∧ I.report (I.replace d p L) ⊆ I.side (!d)

theorem Switch.charge (pass : Switch I d p L) (ready : Ready a I dir l r A B es)
    (old : Law I f) (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (path_ : Anchor.Receipt I d p L f F j skipped) :
    j≤2*((fresh_).length+1) ∧ skipped.length≤(fresh_).length+1 := by
  obtain ⟨front,gone,out⟩ := pass
  rcases front.covered ready legal away dis gone out with allowed|⟨_,_,alone⟩
  · obtain ⟨left,right,y,e,h⟩ := allowed.edit ready legal away dis
    obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := path_
    obtain ⟨rfl,rfl⟩ := same_position e.cut eq
    obtain ⟨mid,_,guards⟩ := move.sweep old e.ok e.legal.present e.prev_dis e.cut
    obtain ⟨on,starting,ending⟩ := guards y rfl e.high
    obtain ⟨_,up,down⟩ := plan.warm ready e.legal mid e.away e.dis h on (Or.inl rfl)
    have clear := e.clear out
    have gain := e.bill_gain (j:=j₁) out old mid (by unfold floorRank;omega)
    omega
  · obtain ⟨_,rfl,rfl⟩ := alone.path (was_exclusive away dis) path_
    simp

theorem Switch.billed (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (pass : Switch I d p L) :
    ∃F j skipped t es loc time,Anchor.Receipt I d p L f F j skipped ∧
      (Anchor.algorithm d).Runs s t time (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧ time≤3212+357*L.length+991*(fresh_).length := by
  obtain ⟨F,j,skipped,t,es,loc,path,run,⟨reg,ready⟩,result,out,ok,fields⟩ :=
    Anchor.runs initial law tab arg root packet legal away dis private_
  have cost := pass.charge ready law legal away dis path
  exact ⟨F,j,skipped,t,es,loc,_,path,run,⟨reg,ready⟩,result,out,ok,fields,by omega⟩

variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {e : Request}

theorem Switch.invoked (call : Anchor.Invoked D h dir l r before e after s t i f F j skipped)
    (enter : Switch before.input e.side e.point e.packet) :
    Anchor.clock e before.input j skipped≤3221*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  have fee := enter.charge ready call.old.law call.eligible.edit call.eligible.away
    call.eligible.exclusive call.receipt
  rw [Anchor.clock,Request.units]
  unfold Request.output Request.next
  omega

def CrossingEdits : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => Switch I e.side e.point e.packet ∧ CrossingEdits (e.next I) es

theorem crossing (run : Anchor.Executes D h dir l r before f jobs after F time peak j skipped)
    (h : CrossingEdits before.input jobs) : time≤3221*units before.input jobs := by
  induction run with
  | nil => simp [units]
  | cons head _ ih =>
    obtain ⟨enter,rest⟩ := h
    have fee := Switch.invoked head enter
    rw [←head.update] at rest
    have later := ih rest
    rw [units,←head.update]
    omega

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

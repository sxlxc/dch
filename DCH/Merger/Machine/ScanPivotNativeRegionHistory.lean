module

public import DCH.Merger.Machine.ScanPivotNativeRegionBudget
import Mathlib.Tactic

/-! Physical calls may interleave arbitrary disjoint runs on the same source. The next pivot need not be the old guard or lie to its right. -/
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

open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {e : Request}

def Allowed (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  ∃left right y,Window I d left right p y ∧
    (L=[] ∨ (p∉L ∧ Single I d p L ∧ Swing.Eligible I d p L y))

theorem Allowed.edit (h : Allowed I d p L) (ready : Ready a I dir l r A B es)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_) :
    ∃left right y,Edit I d p L left right y ∧ Swing.Eligible I d p L y := by
  obtain ⟨left,right,y,window,empty|⟨gone,single,gate⟩⟩ := h
  · subst L
    have gone : p∉([] : List Point) := by simp
    obtain ⟨U,V,cut⟩ := Tie.split ready.legal legal gone
    have single : Single I d p [] := by
      intro u hu um v hv vm
      have first := Swing.one_edited ready.legal legal window.cut window.high cut hu um
      have second := Swing.one_edited ready.legal legal window.cut window.high cut hv vm
      exact Option.some.inj (first.symm.trans second)
    exact ⟨left,right,y,⟨window,ready.legal,legal,gone,absent ready legal gone away,away,dis,single⟩,
      window.high,left,right,window.cut,Or.inl rfl⟩
  · exact ⟨left,right,y,⟨window,ready.legal,legal,gone,absent ready legal gone away,away,dis,single⟩,gate⟩

theorem billed (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (pass : Allowed I d p L) :
    ∃F j skipped t es loc time,Anchor.Receipt I d p L f F j skipped ∧
      (Anchor.algorithm d).Runs s t time (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧
      time+potential target_ d F≤potential I d f+3212*(1+L.length+(fresh_).length) := by
  obtain ⟨F,j,skipped,t,es,loc,path,run,⟨reg,ready⟩,result,out,ok,fields⟩ :=
    Anchor.runs initial law tab arg root packet legal away dis private_
  obtain ⟨_,_,_,edit_,gate⟩ := pass.edit ready legal away dis
  have cost := paid ready law ok edit_ gate path
  exact ⟨F,j,skipped,t,es,loc,_,path,run,⟨reg,ready⟩,result,out,ok,fields,by omega⟩

theorem invoked (call : Anchor.Invoked D h dir l r before e after s t i f F j skipped)
    (enter : Allowed before.input e.side e.point e.packet) :
    Anchor.clock e before.input j skipped+potential after.input e.side F≤
      potential before.input e.side f+3221*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  obtain ⟨_,_,_,edit_,gate⟩ :=
    enter.edit ready call.eligible.edit call.eligible.away call.eligible.exclusive
  have fee := paid ready call.old.law call.law edit_ gate call.receipt
  rw [call.update,Anchor.clock,Request.units,Request.next]
  omega

def Unordered (d : Bool) : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => e.side=d ∧ Allowed I d e.point e.packet ∧ Unordered d (e.next I) es

theorem amortized (run : Anchor.Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Unordered d before.input jobs) :
    time+potential after.input d F≤potential before.input d f+3221*units before.input jobs := by
  induction run with
  | nil => simp [units]
  | cons head _ ih =>
    obtain ⟨rfl,enter,rest⟩ := h
    have fee := invoked head enter
    rw [←head.update] at rest
    have later := ih rest
    rw [units,←head.update]
    omega

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

module

public import DCH.Merger.Machine.ScanPivotDynamicInventory
import Mathlib.Tactic

/-! Public replacement with both complete descriptor books, a charged run on the actual selected side and an explicit bound on live and temporary records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps.Books
open Ordinary Rim Bordered Seeding
open PaperReplace.Extended (Request Safe targets budget Domain)
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point} {f : Rim.Frame}
  {R : Finset Point} {w : Bordered.State f} {loc : LocatorTable}
  {r : CallResult (Bordered.State f)}
local notation "J" => I.replace d p L


variable {h h' : Inventory} {work : ℕ} {next : LocatorTable}

inductive Execute (w : Bordered.State f) (h : Inventory) (d : Bool) (p : Point) (L : List Point) :
    CallResult (Bordered.State f) → Inventory → ℕ → Prop
  | update {Y : Inputs} {raw : CallResult (Active (f.pad Y))} {a b m n work}
      (go : MeasuredCall w.store d p L (fun _ => none) 125 h.front h.rear h.first h.last
        raw a b m n work) :
    Execute w h d p L (Bordered.finish (f:=f) Y raw) ⟨a,b,m,n⟩ work

structure Recorded (w : Bordered.State f) (I : Inputs) (loc : LocatorTable) (h : Inventory)
    (d : Bool) (p : Point) (L : List Point) (r : CallResult (Bordered.State f))
    (next : LocatorTable) (h' : Inventory) (work : ℕ) : Prop where
  exec : Execute w h d p L r h' work
  run : (Bordered.ops f).replace w d (loc.locate p) L r
  post : Bordered.Returned w I (I.replace d p L) loc L r next
  ready : Own r.state h'
  paid : work+reserve r.state h'≤reserve w h+bound*(1+L.length+r.output.length)
  peak_ : peak r h work≤bound*(1+I.left.length+I.right.length+L.length)
  live_ : live r.state h'≤bound*(1+(I.replace d p L).left.length+(I.replace d p L).right.length)

private theorem room_any {raw : CallResult (Active Y)} {a b m n}
    (go : MeasuredCall w.store d p L (fun _ => none) 125 h.front h.rear h.first h.last raw a b m n work)
    (eq : Y=(f.pad w.inputs).replace d p L) (own : Own w h) :
    room raw h.front h.rear work≤bound*(1+w.inputs.left.length+w.inputs.right.length+L.length) := by
  subst Y
  apply (go.room_bound own.ready).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (show 9*capacity 125≤bound by unfold bound;omega))
  rw [Nat.mul_comm 9,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  obtain ⟨x,y⟩ := f.length w.inputs
  omega

theorem recorded (valid : f.Suitable R) (ok : Bordered.rep w I loc) (old : Domain R I)
    (legal : LegalReplace I d p L) (new_ : Domain R (J)) (own : Own w h)
    (run : (Bordered.ops f).replace w d (loc.locate p) L r) :
    ∃next h' work, Recorded w I loc h d p L r next h' work := by
  obtain ⟨next,post⟩ := Bordered.replace_correct valid ok old legal new_ run
  obtain ⟨rfl,ready,rfl⟩ := ok
  obtain ⟨Y,raw,trace,rfl⟩ := run
  have step := valid.commute old.within legal.present L
  have geo := new_.geometry valid
  rw [←step] at geo
  have edit := valid.edit old.within new_.within legal
  obtain ⟨eq,_⟩ := Direct.Replace.correct trace ready edit
    (old.geometry valid).1 geo.1 (old.geometry valid).2 geo.2
  obtain ⟨a,b,m,n,k,go⟩ := measure trace own edit
    (old.geometry valid).1 geo.1 (old.geometry valid).2 geo.2
  refine ⟨next,⟨a,b,m,n⟩,k,.update go,⟨Y,raw,trace,rfl⟩,post,go.installed,?_,
    room_any go eq own,space post.valid go.installed⟩
  exact go.price.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (show Gaps.rate 125≤bound by unfold bound;omega)) _)

theorem replace (valid : f.Suitable R) (ok : Bordered.rep w I loc) (old : Domain R I)
    (legal : LegalReplace I d p L) (new_ : Domain R (J)) (own : Own w h) :
    ∃r next h' work, Recorded w I loc h d p L r next h' work := by
  obtain ⟨r,run⟩ := Bordered.replace_total valid ok old legal new_
  exact ⟨r,recorded valid ok old legal new_ own run⟩
end Gaps.Books
end DCH.Merger.Physical.PaperReplace.Direct.Junction

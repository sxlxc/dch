module

public import DCH.Merger.Machine.ScanPivotNativeHotGuide
import Mathlib.Tactic

/-! The normal and chord paths agree on the new contacts and preserve the right one. No restriction is imposed on the left visible neighbor. -/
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

namespace Zig.Hot
open March Memo Trim Region Glide Turn Phase Bypass Fence
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

structure Site (I : Inputs) (d : Bool) (p : Point) (L left right : List Point) (y : Point) (f : Mate) : Prop
    extends Change I d p L left (y::right) where
  high : y∈I.side d
  active : Memo.Active f y
  absent_ : I.report (I.replace d p L)=[]
  safe : Fence.Safe I d p L

namespace Site

variable (e : Site I d p L left right y f)
include e

theorem before : Public I d y := ⟨e.high,(advance_guard e.cut (show y∈(y::right).head? from rfl)).1⟩

theorem next : Adjacent (upperVertices I.points) p y :=
  (prev_iff (show I.visible=(left++[p])++y::right by simpa using e.cut)).mp (by simp)

theorem stay : y≠p := fun eq => e.next.2.2.1.ne' (congrArg Prod.fst eq)

theorem away : p∉I.side (!d) := fun h => distinct e.off e.legal.present h rfl

theorem after : (target_).visible=left++y::right := by simpa [e.absent_] using e.now

theorem keep (vis : u∈(target_).visible) : u∈I.visible := by
  by_contra no
  have m : u∈fresh_ := List.mem_filter.mpr ⟨vis,decide_eq_true no⟩
  simp [e.absent_] at m

theorem zone : FreshZone I d y⊆FreshZone target_ d y := by
  unfold FreshZone
  rw [Solo.other_after]
  intro z hz
  obtain ⟨own,low⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨own,?_⟩
  rintro ⟨a,side,vis,m⟩
  exact low ⟨a,side,e.keep vis,m⟩

theorem standard (old : Law I f) (ready : Ready a I dir l r A B es)
    (path : Full.Receipt I d p L f F j skipped) :
    F=spliced f p L ∧ j≤1 ∧ skipped.length≤1 := by
  obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := path.same e.cut e.high e.away e.dis
  obtain ⟨rfl,rfl⟩ := same_position e.cut eq
  obtain ⟨rfl,rfl⟩ := warm e.ok e.off old e.cut e.legal.present e.high e.active move
  have gate : Swing.Eligible I d p L y :=
    ⟨e.high,left,right,e.cut,Or.inr (Or.inl (Or.inl (no_report e.after)))⟩
  obtain ⟨_,up,down⟩ := plan.warm ready e.legal old e.away e.dis gate e.active (Or.inr rfl)
  have len := Finset.card_le_card e.zone
  obtain ⟨_,U,V,P,Q,piece,where_,survey⟩ := plan.resolve_left (fun m => e.gone m.1)
  obtain ⟨rfl,rfl⟩ := same_position e.cut where_
  have on := active_after e.ok e.legal e.gone old e.dis e.away e.high e.stay e.active
  exact ⟨(survey.traced (split_after piece) on (keep_side e.high e.stay)).1,by omega,by omega⟩

theorem trace (old : Law I f) (ready : Ready a I dir l r A B es)
    (path : Bypass.Receipt I d p L f F j skipped) :
    F=spliced f p L ∧ j≤1 ∧ skipped.length≤1 ∧ Memo.Active F y := by
  have same : F=spliced f p L ∧ j≤1 ∧ skipped.length≤1 := by
    cases path with
    | standard _ _ plan => exact e.standard old ready plan
    | chord => simp [Bypass.kept,e.gone]
  obtain ⟨rfl,a,b⟩ := same
  exact ⟨rfl,a,b,active_after e.ok e.legal e.gone old e.dis e.away e.high e.stay e.active⟩

end Site

end Zig.Hot

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

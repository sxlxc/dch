module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreTickets
import Mathlib.Tactic

/-! Construct rows from the addressed streams with no random access by geometric value. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

open FingerTree.Code.Flow
namespace Plan

variable {id : Map} {ls : List Label} {rs : Entries} {cost : ℕ} {u : Storage}

/-- All arguments of these row emitters are cursor values or constant
data. The labels on emitted rows identify the allocation stream. -/
def lace : Word → List (Point × ℕ) → Entries
  | _,[] => []
  | prev,(p,i)::xs =>
    let next := (xs.head?.map (fun x => Word.ptr x.2)).getD .nil
    (.sample p,chainRow p prev next)::lace (.ptr i) xs

theorem lace_spec (id : Map) (prev : Word) (ps : List Point) :
    lace prev (sourced (id ∘ Label.sample) ps)=threadRows id prev ps := by
  induction ps generalizing prev with
  | nil => rfl
  | cons p ps ih =>
    rw [show sourced (id ∘ Label.sample) (p::ps)=
      (p,id (.sample p))::sourced (id ∘ Label.sample) ps from rfl,lace,threadRows,ih]
    cases ps <;> rfl

def extentRow (g : CutGuard) (lo hi : ℕ) : Row := fun f => match f.val with
  | 0 => .scalar (ClippedLookup.slope g.cut)
  | 1 => .scalar g.hi
  | 2 => .ptr lo
  | 3 => .ptr hi
  | 4 => .scalar (ClippedLookup.intercept g.cut)
  | 5 => .scalar (ClippedLookup.denominator g.cut)
  | 6 => .scalar 1
  | _ => .nil

def extents : List CutGuard → List ℕ → List ℕ → Entries
  | g::gs,i::is,j::js => (.guard g.cut,extentRow g i j)::extents gs is js
  | _,_,_ => []

theorem extents_spec (id : Map) (gs : List CutGuard) :
    extents gs (gs.map fun g => id (.sample (facePoint g.cut g.lo)))
      (gs.map fun g => id (.sample (facePoint g.cut g.hi))) =
    gs.map (fun g => (.guard g.cut,cutRow id g)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,extents,ih];rfl

def ownerRow (p : Point) (k : Option ℕ) (ref : Word) : Row := fun f => match f.val with
  | 0 => .scalar p.1
  | 1 => BridgeCode.name k
  | 2 => ref
  | _ => .nil

def records : Tickets → List ℕ → Entries
  | [],_ => []
  | (v,some i)::ts,ds => (.record v.p,ownerRow v.p (some i) .nil)::records ts ds
  | (_,none)::_,[] => []
  | (v,none)::ts,i::ds => (.record v.p,ownerRow v.p none (.ptr i))::records ts ds

theorem records_spec (id : Map) (ms : List MarkedVertex) :
    records (tickets id ms)
      ((ms.filter (fun v => v.owner.isNone)).map (fun v => id (.sample v.p))) =
    ms.map (fun v => (.record v.p,recordRow id v)) := by
  induction ms with
  | nil => rfl
  | cons v ms ih =>
    unfold tickets at ih ⊢
    cases eq : v.owner <;> simp only [List.map_cons,List.filter_cons,eq,Option.isNone_none,
      Option.isNone_some,Option.map_none,Option.map_some,ite_true,ite_false,Bool.false_eq_true,
      records,ih] <;> congr 2 <;> funext f <;> fin_cases f <;> simp [ownerRow,recordRow,eq]

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core

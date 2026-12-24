module

public import DCH.Hull.ChartGroupWriterVolume
import Mathlib.Tactic

/-! Input commands and packets ready for the index. Both lists share the first four fields with the journal dispatcher. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

open Buckets.PairPage (mask mask_keep)
variable {A : Finset ℕ}
variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Outer.Catalog (SCall)
variable {ch : Native.Change} {changes : List Native.Change} {calls rest : List SCall}

def InboxOn (A : Finset ℕ) (c : Config) (m : Rows 6) : Word → List Native.Change → Prop
  | w,[] => w=.nil
  | w,ch::cs => ∃i row,w=.ptr i ∧ m.lookup i=some row ∧ Increasing ch.2 ∧
      PointsOn A c m (row 2) ch.1 ∧ SourceOn A c m (row 3) ch.2 ∧ InboxOn A c m (row 0) cs

abbrev Inbox := InboxOn ∅

def Ready (c : Config) (m : Rows 6) (fb : Row) : Word → List SCall → Prop
  | w,[] => w=.nil
  | w,x::xs => ∃i row,w=.ptr i ∧ m.lookup i=some row ∧ row 1=.nil ∧
      Presents c m fb (row 2) (row 3) x ∧ Ready c m fb (row 0) xs

theorem Presents.kept {x : SCall} (ok : Presents c (mask m A) fb w w' x) (ext : Preserves m k) :
    Presents c (mask k A) fb w w' x := by
  cases x with
  | publish => exact ⟨stack_more ok.1 (restrict A ext),input_more ok.2 ext⟩
  | erase => exact ok

theorem Presents.more {x : SCall} (ok : Presents c m fb w w' x) (ext : Preserves m k) :
    Presents c k fb w w' x := by
  simpa only [mask_nil] using Presents.kept (A:=∅) (x:=x) (c:=c) (fb:=fb) (w:=w) (w':=w')
    (by rw [mask_nil];exact ok) ext

theorem Ready.more (ok : Ready c (mask m A) fb w calls) (ext : Preserves m k) :
    Ready c (mask k A) fb w calls := by
  induction calls generalizing w with
  | nil => exact ok
  | cons x xs ih =>
    obtain ⟨i,v,rfl,rd,tag,body_,tail⟩ := ok
    exact ⟨_,_,rfl,restrict A ext _ _ rd,tag,body_.kept ext,ih tail⟩

theorem InboxOn.more (ok : InboxOn A c m w changes) (ext : Preserves m k) :
    InboxOn A c k w changes := by
  induction changes generalizing w with
  | nil => exact ok
  | cons x xs ih =>
    obtain ⟨i,v,rfl,rd,order,old,src,tail⟩ := ok
    exact ⟨_,_,rfl,ext _ _ rd,order,old.more ext,src.more ext,ih tail⟩

theorem inbox_of {S : Finset Point} (packed_ : Slot.Primary.Packed H m mate)
    (queue : Native.Commands d H w changes)
    (known : ∀ch∈changes,Safe S ch ∧ (∀x∈ch.1,TaggedBaseOn A c m d x) ∧
      (∀x∈ch.2,TaggedBaseOn A c m d x)) : InboxOn A c m w changes := by
  induction changes generalizing w with
  | nil => exact queue
  | cons x xs ih =>
    obtain ⟨i,v,rfl,rd,_,old,src,tail⟩ := queue
    obtain ⟨row,read_,fields_⟩ := (packed_.at_ _ _ rd).low
    obtain ⟨ok,a,b⟩ := known _ (.head _)
    refine ⟨i,row,rfl,read_,ok.order,?_,?_,?_⟩
    · rw [show row 2=v 2 from fields_ 2];exact of_stream packed_ old a
    · rw [show row 3=v 3 from fields_ 3];exact of_counted packed_ src b
    · rw [show row 0=v 0 from fields_ 0];exact ih tail (fun _ hit => known _ (.tail _ hit))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer

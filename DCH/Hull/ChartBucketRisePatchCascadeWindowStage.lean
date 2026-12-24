module

public import DCH.Hull.ChartGroupWriterBorn
import Mathlib.Tactic

/-! Write a counted interior window while retaining the untouched suffix as lookahead. -/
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
open Buckets.Stream (Input)
namespace Window
variable {A : Finset ℕ} {m k frame : Rows 6} {c : Config} {fb : Row} {p : Point}
  {ps xs ys tail_ : List Point} {prev : Option Point} {h : ℕ}
  {cs : List (List Point)} {rs : List Sentinels.Symbolic.Report}

/-- The unmodified suffix remains linked to the input stream. Its first
point, if any, is visible to the last arc lookup. The count omits all
suffix points, so the writer does not traverse them. -/
structure Listing (tail_ : List Point) (A : Finset ℕ) (c : Config) (m : Rows 6) (fb : Row) (prev : Option Point)
    (ps : List Point) (rs : List Sentinels.Symbolic.Report) (h : ℕ) (s : Machine) : Prop where
  rest : PointsOn A c m (s.reg 5) (ps++tail_)
  zero : s.reg 6=.scalar 0
  last : Boundary c (mask m A) fb (s.reg 10) .bottom
  side : Boundary c (mask m A) fb (s.reg 11) (divider prev (ps++tail_).head?)
  data : Input c (mask m A) fb c.tag (s.reg 16) rs
  unit : s.reg 17=.scalar h
  count : s.reg 18=.scalar ps.length

theorem Listing.ready {s : Machine} (entry : Listing tail_ A c m fb prev (xs++ys) rs h s)
    (len : width h (xs++ys).length=xs.length) :
    Cursor A c m fb prev ((xs++ys)++tail_) [] xs.length (prepare s h xs ys).base := by
  refine ⟨entry.rest,entry.zero,entry.last,entry.side,rfl,?_⟩
  change Word.scalar (width h (xs++ys).length)=_
  rw [len]

structure Draft (tail_ : List Point) (A : Finset ℕ) (c : Config) (m : Rows 6) (fb : Row) (prev : Option Point)
    (p : Point) (xs ys : List Point) (rs : List Sentinels.Symbolic.Report)
    (h : ℕ) (s : Machine) : Prop where
  ready : Cursor A c m fb (afterPoint prev (p::xs)) (ys++tail_) (groupReport prev p xs (ys++tail_)).arcs.reverse 0 s.base
  data : Input c (mask m A) fb c.tag (s.reg 16) rs
  unit : s.reg 17=.scalar h
  count : s.reg 18=.scalar ys.length
  high : Boundary c (mask m A) fb (s.reg 19) (Sentinels.Symbolic.upper p prev)


theorem draft_runs (s : Machine) (room : Buffer A s.base m frame)
    (entry : Listing tail_ A c m fb prev ((p::xs)++ys) rs h s)
    (len : width h ((p::xs)++ys).length=(p::xs).length)
    (lt : Increasing (((p::xs)++ys)++tail_)) :
    let n := (p::xs).length
    ∃t k,draft.Runs s t (108*n+13) (s.size+3*n) ∧ Buffer A t.base k frame ∧
      Preserves m k ∧ Draft tail_ A c k fb prev p xs ys rs h t := by
  let u := prepare s h (p::xs) ys
  have run := setup_ok s entry.unit entry.count len
  have ready := entry.ready len
  rw [List.append_assoc] at ready lt
  have mid : Buffer A u.base m frame := ⟨room.heap,room.apart,room.release,room.live⟩
  obtain ⟨t,k,loop,ok,ext,out⟩ := emitArcs_runs (p::xs) (ys++tail_) u.base mid lt ready
  rw [List.append_nil] at out
  have bank := emitArcs.bank_runs u.extra loop
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 run bank
  have ceil : Boundary c (mask k A) fb (s.reg 11) (Sentinels.Symbolic.upper p prev) := by
    rw [←divider_right];exact entry.side.kept ext
  refine ⟨t.extend u.extra,k,full.mono (by omega)
    (max_le (Nat.le_add_right ..) le_rfl),?_,ext,?_,?_,?_,?_,?_⟩
  · rw [Store.base_extend];exact ok
  · rw [Store.base_extend];exact out
  · exact input_more entry.data ext
  · exact entry.unit
  · rfl
  · exact ceil

end Window
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer

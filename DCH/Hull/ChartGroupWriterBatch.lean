module

public import DCH.Hull.ChartGroupWriterPrepare
import Mathlib.Tactic

/-! A chunk under construction keeps the incoming separator and the partial report stack in the reserved register bank. -/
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

open Sentinels.Symbolic (Leaf Arc Report edge upper lower)
open Buckets.Packet (ArcStack)
variable {prev : Option Point} {n : ℕ} {arcs : List Sentinels.Symbolic.Arc}


variable {h : ℕ} {cs : List (List Point)} {rs : List Sentinels.Symbolic.Report}


open Buckets.Stream (Input)

structure Listing (A : Finset ℕ) (c : Config) (m : Rows 6) (fb : Row) (prev : Option Point)
    (ps : List Point) (rs : List Sentinels.Symbolic.Report) (h : ℕ) (s : Machine) : Prop where
  rest : PointsOn A c m (s.reg 5) ps
  zero : s.reg 6=.scalar 0
  last : Boundary c (mask m A) fb (s.reg 10) .bottom
  side : Boundary c (mask m A) fb (s.reg 11) (divider prev ps.head?)
  data : Input c (mask m A) fb c.tag (s.reg 16) rs
  unit : s.reg 17=.scalar h
  count : s.reg 18=.scalar ps.length

theorem input_more (stk : Input c (mask m A) fb c.tag w rs) (ext : Preserves m k) :
    Input c (mask k A) fb c.tag w rs := by
  induction rs generalizing w with
  | nil => exact stk
  | cons r rs ih =>
    obtain ⟨i,v,rfl,rd,keys,arcs,tail⟩ := stk
    exact ⟨_,_,rfl,restrict A ext _ _ rd,Buckets.Payload.pair_mono keys (restrict A ext),arcs_more arcs ext,ih tail⟩

theorem Listing.ready {s : Machine} (entry : Listing A c m fb prev (xs++ys) rs h s)
    (len : width h (xs++ys).length=xs.length) :
    Cursor A c m fb prev (xs++ys) [] xs.length (prepare s h xs ys).base := by
  refine ⟨entry.rest,entry.zero,entry.last,entry.side,rfl,?_⟩
  change Word.scalar (width h (xs++ys).length)=_
  rw [len]

def groupReport (prev : Option Point) (p : Point) (xs ys : List Point) :
    Sentinels.Symbolic.Report :=
  ⟨p::xs,divider (afterPoint prev (p::xs)) ys.head?,Sentinels.Symbolic.upper p prev,
    (Sentinels.Symbolic.arcStream prev ys.head? (p::xs)).ret⟩

structure Draft (A : Finset ℕ) (c : Config) (m : Rows 6) (fb : Row) (prev : Option Point)
    (p : Point) (xs ys : List Point) (rs : List Sentinels.Symbolic.Report)
    (h : ℕ) (s : Machine) : Prop where
  ready : Cursor A c m fb (afterPoint prev (p::xs)) ys (groupReport prev p xs ys).arcs.reverse 0 s.base
  data : Input c (mask m A) fb c.tag (s.reg 16) rs
  unit : s.reg 17=.scalar h
  count : s.reg 18=.scalar ys.length
  high : Boundary c (mask m A) fb (s.reg 19) (Sentinels.Symbolic.upper p prev)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer

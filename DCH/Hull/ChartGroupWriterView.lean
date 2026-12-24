module

public import DCH.Hull.ChartGroupWriterSeek
import Mathlib.Tactic

/-! Compute an arc's lower endpoint from the current point, preserving its upper endpoint and the chunk counter. -/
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


structure AtArc (A : Finset ℕ) (c : Config) (m : Rows 6) (fb : Row) (p : Point) (ps : List Point)
    (s t : Work) : Prop where
  short : ∃a,t.reg 8=.ptr a ∧ Card c (mask m A) a p
  side : Boundary c (mask m A) fb (t.reg 7) (Sentinels.Symbolic.lower p ps.head?)
  rest : PointsOn A c m (t.reg 13) ps
  last : t.reg 10=s.reg 10
  high : t.reg 11=s.reg 11
  stack : t.reg 12=s.reg 12
  left : t.reg 14=s.reg 14

theorem look_runs (s : Work) (room : Buffer A s m frame)
    (src : PointsOn A c m (s.reg 5) (p::ps)) (lt : Increasing (p::ps))
    (last : Boundary c (mask m A) fb (s.reg 10) .bottom) :
    ∃t k,look.Runs s t 66 (s.size+2) ∧ Buffer A t k frame ∧ Preserves m k ∧
      AtArc A c k fb p ps s t := by
  obtain ⟨_,v,_,b,a,ptr,rd,pbase,hit,pcard,card,tail⟩ := src
  let u := (((s.put 8 (.ptr a)).put 13 (v 1)).put 6 .nil)
  have ev : scan.exec s=some u := by
    simp [scan,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,u,ptr,room.read rd,
      pbase,room.read hit,pcard]
  obtain ⟨t,k,run,out,ext,side,h8,h10,h11,h12,h13,h14⟩ :=
    seek_runs u ⟨room.heap,room.apart,room.release,room.live⟩ rfl card tail lt rfl last
  refine ⟨_,_,(Routine.seq_runs 0 (scan.sound 0 ev).1 run).mono le_rfl
    (max_le (Nat.le_add_right ..) le_rfl),out,ext,⟨a,h8,card.more (restrict A ext)⟩,side,?_,h10,h11,h12,h14⟩
  rw [h13];exact tail.more ext

theorem arcs_more (data : ArcStack c (mask m A) fb c.tag w arcs) (ext : Preserves m k) :
    ArcStack c (mask k A) fb c.tag w arcs := by
  induction arcs generalizing w with
  | nil => exact data
  | cons a as ih =>
    obtain ⟨i,v,rfl,rd,active,ptr,pair,tail⟩ := data
    exact ⟨_,_,rfl,restrict A ext _ _ rd,active,ptr,Buckets.Payload.pair_mono pair (restrict A ext),ih tail⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer

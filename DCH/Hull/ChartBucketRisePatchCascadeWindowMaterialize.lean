module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowLeft
import Mathlib.Tactic

/-! Recreate the exact born reports of a local journal patch without scanning either exterior chain. -/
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

open Outer Catalog ChainTree JoinDelete
variable {S : Finset Point} {z : Catalog.Patch} {before after : List Point}

/-- Align the left neighbor, then stream the changed interval. -/
def materialize : Routine20 := .seq 0 (align.bank 4) born

theorem materialize_runs (s : Machine) (room : Buffer A s.base m frame)
    (src : CursorAt A c m s.base (ps++tail_) prev)
    (lt : Increasing (prev.toList++(ps++tail_))) (pos : 0<h)
    (last : Boundary c (mask m A) fb (s.reg 10) .bottom)
    (first : Boundary c (mask m A) fb (s.reg 11) .top)
    (unit : s.reg 17=.scalar h) (count : s.reg 18=.scalar ps.length) :
    ∃t k,materialize.Runs s t (189*ps.length+96) (s.size+2+5*ps.length) ∧
      Buffer A t.base k frame ∧ Preserves m k ∧
      Input c (mask k A) fb c.tag (t.reg 16) (reports prev tail_ h ps) := by
  obtain ⟨u,y,run,mid,ext,points,low,high⟩ := align_runs s.base room src lt last first
  have bank := align.bank_runs s.extra run
  rw [Store.extend_base] at bank
  have held : Buffer A (u.extend s.extra).base y frame := by rw [Store.base_extend];exact mid
  have sorted := (List.pairwise_append.mp lt).2.1
  obtain ⟨t,k,go,done_,more,out⟩ :=
    born_runs (u.extend s.extra) held points sorted pos low high unit count
  refine ⟨t,k,(Routine.seq_runs 0 bank go).mono (by omega) ?_,done_,preserve ext more,out⟩
  have bound := bank.output_size
  change max (s.size+2) ((u.extend s.extra).size+_)≤_
  change (u.extend s.extra).size≤s.size+2 at bound
  omega

theorem PatchAt.sorted (ok : PatchAt S p h z before after) :
    Increasing (z.left.toList++(z.born.flatMap Piece.points++after)) := by
  have all_ := upperChain_increasing (S.erase p)
  rw [ok.result,List.append_assoc] at all_
  rw [ok.left]
  by_cases empty : before=[]
  · subst before;exact all_
  rw [List.getLast?_eq_some_getLast empty]
  have suffix : before=before.dropLast++[before.getLast empty] :=
    (List.dropLast_append_getLast empty).symm
  rw [suffix,List.append_assoc] at all_
  exact (List.pairwise_append.mp all_).2.1

theorem patch_runs (s : Machine) (ok : PatchAt S p h z before after)
    (room : Buffer A s.base m frame)
    (src : CursorAt A c m s.base (z.born.flatMap Piece.points++after) z.left)
    (pos : 0<h)
    (last : Boundary c (mask m A) fb (s.reg 10) .bottom)
    (first : Boundary c (mask m A) fb (s.reg 11) .top)
    (unit : s.reg 17=.scalar h) (count : s.reg 18=.scalar (lineCount z.born)) :
    let n := (newlyVisible S (S.erase p)).length
    ∃t k,materialize.Runs s t (1134*h+189*n+96) (s.size+2+30*h+5*n) ∧
      Buffer A t.base k frame ∧ Preserves m k ∧
      Input c (mask k A) fb c.tag (t.reg 16) (buildSymbolic z.left z.right z.born).ret := by
  obtain ⟨t,k,run,ready,ext,out⟩ :=
    materialize_runs s room src ok.sorted pos last first unit count
  have bound := ok.fresh
  unfold lineCount at bound
  refine ⟨t,k,run.mono (by omega) (by omega),ready,ext,?_⟩
  rw [buildSymbolic,ok.right,ok.repacked]
  exact out

end Window
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer

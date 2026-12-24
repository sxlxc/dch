module

public import DCH.Hull.ChartGroupWriterLoad
import Mathlib.Tactic

/-! Retire the old hulls into a stack and fetch the new hull's first shell and length from its stored root. -/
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


open Buckets.Packet (LineStack)
open Buckets.Stream (Input)

def base (s : Host) : Work := PointerMachine.Store.base (K:=5) s
def extra (s : Host) : Fin 5 → Word := PointerMachine.Store.extra (K:=5) s

structure Opened (A : Finset ℕ) (c : Config) (m : Rows 6) (fb : Row) (ps xs : List Point) (h : ℕ) (s : Host) : Prop where
  retired : LineStack c (mask m A) (s.reg 20) (ps.map c.tag).reverse
  src : PointsOn A c m (s.reg 5) xs
  bottom : Boundary c (mask m A) fb (s.reg 10) .bottom
  top : Boundary c (mask m A) fb (s.reg 11) .top
  unit : s.reg 17=.scalar h
  count : s.reg 18=.scalar xs.length

theorem openPacket_runs (s : Host) (room : Buffer A (base s) m frame)
    (args : Args A c m fb ps xs h s) :
    ∃t k,openPacket.Runs s t (35*ps.length+17) (s.size+ps.length) ∧
      Buffer A (base t) k frame ∧ Preserves m k ∧ Opened A c k fb ps xs h t := by
  obtain ⟨v,k,run,mid,ext,keep,old⟩ := gone_runs (base s) room args.old
  let u : Host := v.extend (extra s)
  have bank := gone.bank_runs (extra s) run
  rw [base,extra,Store.extend_base] at bank
  have eq : u.reg 8=s.reg 8 := keep 8 (by decide) (by decide) (by decide)
  obtain ⟨i,row,cur,hit,data,len⟩ := args.cur.more ext
  have ptr := eq.trans cur
  have rd : u.heap.lookup i=some row := mid.read hit
  let t := (((u.put 20 (u.reg 0)).put 11 (u.reg 9)).put 5 (row 1)).put 18 (row 2)
  have ev : openCount.exec u=some t := by
    simp [openCount,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,rd,t]
  have full := Routine.seq_runs 0 bank (openCount.sound 0 ev).1
  have low : t.reg 10=s.reg 10 := keep 10 (by decide) (by decide) (by decide)
  have high : t.reg 11=s.reg 9 := keep 9 (by decide) (by decide) (by decide)
  refine ⟨t,k,full.mono le_rfl
    (max_le le_rfl bank.output_size),⟨mid.heap,mid.apart,mid.release,mid.live⟩,ext,
    old,data,?_,?_,args.unit,len⟩
  · rw [low];exact args.bottom.kept ext
  · rw [high];exact args.top.kept ext

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer

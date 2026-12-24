module

public import DCH.Hull.ChartGroupWriterBorn
import Mathlib.Tactic

/-! Read the counted header and the ordered retirement list from one packed publication. -/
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

def SourceOn (A : Finset ℕ) (c : Config) (m : Rows 6) (w : Word) (ps : List Point) :=
  ∃i v,w=.ptr i ∧ m.lookup i=some v ∧ PointsOn A c m (v 1) ps ∧ v 2=.scalar ps.length

theorem SourceOn.more (q : SourceOn A c m w ps) (ext : Preserves m k) : SourceOn A c k w ps := by
  obtain ⟨i,v,rfl,rd,src,len⟩ := q
  exact ⟨_,_,rfl,ext _ _ rd,src.more ext,len⟩

theorem of_counted (packed_ : Slot.Primary.Packed H m mate)
    (q : Native.Counted d H w ps) (known : ∀p∈ps,TaggedBaseOn A c m d p) : SourceOn A c m w ps := by
  obtain ⟨i,v,rfl,hit,stream,n⟩ := q
  obtain ⟨row,rd,part⟩ := (packed_.at_ _ _ hit).low
  have key : row 1=v 1 := part 1
  exact ⟨_,_,rfl,rd,key.symm ▸ of_stream packed_ stream known,(part 2).trans n⟩

abbrev Source := SourceOn ∅

abbrev Host := PointerMachine.Store ((16+4)+1) 6
abbrev Action := Routine ((16+4)+1) 6
abbrev Code := Script ((16+4)+1) 6

def openCount : Code := ops [.assignment (.copy 0 20),.assignment (.copy 9 11),
  .read 8 1 5,.read 8 2 18]

def openPacket : Action := .seq 0 (gone.bank 5) (openCount.code 0)
def materialize : Action := .seq 0 openPacket (born.bank 1)

structure Args (A : Finset ℕ) (c : Config) (m : Rows 6) (fb : Row) (ps xs : List Point) (h : ℕ) (s : Host) : Prop where
  old : PointsOn A c m (s.reg 5) ps
  cur : SourceOn A c m (s.reg 8) xs
  top : Boundary c (mask m A) fb (s.reg 9) .top
  bottom : Boundary c (mask m A) fb (s.reg 10) .bottom
  unit : s.reg 17=.scalar h

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer

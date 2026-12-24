module

public import DCH.Merger.SearchSpineCrossFields
import Mathlib.Tactic

/-! The edge fields and the two inward contact fields on each source vertex survive reorientation. They depend only on the actual crossing rows and interval payloads. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {written : ℕ} {patch : ArchivePatch part ss written}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}
  {v : SpliceView} {read : GuardAccess} {blocks : List (HeldSegment S K tab)}
  {hd : Opposite (K:=K) source part.before.bands} {md : Opposite (K:=K) source part.live.bands}
  {tl : Opposite (K:=K) source part.after.bands}

open ReverseWing Links
variable {g h : Store} {l r' : Ref} {k : Cut} {src : PacketStream PhaseRef} {fee : ℕ}
variable {bits : SideBits} {d left right : Bool}

variable {lo hi : Point}
open ReverseJobs

structure Cache where
  edges : EdgeFields
  regs : LostTables

def Cache.turn (c : Cache) : Cache := ⟨c.edges.turn,c.regs.turn⟩

structure Cached (d : Bool) (g : Store) (cache : Cache)
    (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands) : Prop where
  paired : BothEdges S T w.point (crossingPoints ss) cache.edges
  stored : Indexed d g cache.edges cache.regs ss rev

variable {cache : Cache} {fields : EdgeFields} {regs : LostTables}

theorem Cached.flip (ok : Cached d g cache ss rev)
    (ready : Exchange.Ready ss rev)
    {next : Sites tab p q} {inv : Opposite (K:=H) table next.bands}
    (turn : Exchange.Reoriented ss rev next inv) :
    Cached (!d) g cache.turn next inv :=
  ⟨ok.paired.flip ready turn,ok.stored.flip turn.toSwapped⟩

variable {M N : Finset Shortcut} {i j : SiteEnd S T M} {front : Sites table i j}
  {back_ : Opposite (K:=N) tab front.bands}

structure SameCells (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands)
    (front : Sites table i j) (back_ : Opposite (K:=N) tab front.bands) : Prop where
  forward : front.slots=ss.slots
  reverse : flat back_.blocks=flat rev.blocks
  last : j.point=w.point
  events : crossingPoints front=crossingPoints ss

theorem SameCells.unique (same : SameCells ss rev front back_)
    (ready : Exchange.Ready front back_) (live : Resident g front back_)
    (ok : BothEdges S T w.point (crossingPoints ss) fields) :
    Unique ((held rev).flatMap (hits g fields.moving)) ∧
      Unique (ss.slots.flatMap (hits g fields.fixed)) := by
  rw [←same.last,←same.events] at ok
  have both := (ok.faces_ ready).unique ready live
  rw [held,same.reverse,same.forward] at both
  exact both

theorem Cached.transfer (ok : Cached d g cache ss rev)
    (same : SameCells ss rev front back_) :
    Cached d g cache front back_ := by
  have seen := ok.stored
  refine ⟨?_,?_⟩
  · rw [same.last,same.events]
    exact ok.paired
  · constructor <;> simp only [same.forward,held,same.reverse] <;>
      first | exact seen.divides | exact seen.moving | exact seen.fixed | exact seen.one | exact seen.two

end Spine
end DCH.Merger.ReversePatch

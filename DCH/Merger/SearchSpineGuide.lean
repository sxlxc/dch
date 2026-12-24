module

public import DCH.Merger.SearchSpineAlong
public import DCH.Merger.SearchSpineHost
public import DCH.Merger.Machine.GuardGuideRun
import Mathlib.Tactic

/-! Search from the two saved equality registers or from the first
clipped source contact. A register contains a pointer to the same
station as the corresponding link, even when this is the list header. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {part : ss.Local i j} {v : SpliceView} {l r' : Point}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {book : StationStore} {names : Stations.Names} {data : Stations.Exits}
  {d : Bool} {h : ℝ} {es : List (SiteEnd S T H)} {fuel : ℕ} {z : SiteEnd S T H}

open PointerMachine ClipAccess
variable {guide : Stations.Guide} {nameAt : SiteEnd S T H → ℕ}
  {lo hi saved : Word} {left right saved' : Option Ref} {pins : Point → Ref}
  {contacts : SourceFace.Slots} {ps : List Point} {src : List Physical.Cell}
  {a₀ a₁ a₂ : Physical.Cell} {old : List CutGuard}

/-- A pin is a station pointer on a clipped source row. -/
def Pinned (site : Sites table u w) (pins : Point → Ref) :=
  ∀z∈ClippedChain T H, z.1∈Icc u.point.1 w.point.1 → z.1∈forwardZone S T H →
    ∃e, site.Landing z.1 e ∧ pins z=address w.point e

inductive Register (site : Sites table u w) (nameAt : End → ℕ) : Word → Option Ref → Prop
  | empty : Register site nameAt .nil none
  | full {m : Word} {l : Ref} (at_ : Hosts site nameAt m l) : Register site nameAt m (some l)

theorem Register.nil (ok : Register ss nameAt saved saved') (eq : saved=.nil) :
    saved'=none := by
  subst saved
  cases ok with
  | empty => rfl
  | full host => obtain ⟨_,_,no,_⟩ := host; cases no

theorem Register.ptr {port : End → EndPort} (ok : Register ss nameAt saved saved')
    (line : StationLine book nameAt port ss) (mem : i∈u::ss.records)
    (eq : saved=.ptr (nameAt i)) : saved'=some (address w.point i) := by
  subst saved
  cases ok with
  | full host => exact congrArg some (host.functional line ⟨i,mem,rfl,rfl⟩)

def anchor (pins : Point → Ref) (ps : List Point) (lo hi : Option Ref) : TimeM ℕ Ref := do
  TimeM.tick 12
  match lo,hi with
  | some k,_ => return k
  | _,some k => return k
  | _,_ =>
    let z ← SourceFace.earliest ps
    return (z.map pins).getD none

def outward (g : Store) (d : Bool) (h : ℝ) (saved : Option Ref) (start : Ref) :
    TimeM ℕ (Option Ref) := do
  TimeM.tick 4
  match saved with
  | some k => return some k
  | none => seek g d h 25 start

/-- The input packet contains six contact ports at three source rows.
The cost includes testing, compacting and filtering those ports. -/
def readGuards (g : Store) (pins : Point → Ref) (contacts : SourceFace.Slots)
    (a₀ a₁ a₂ : Physical.Cell) (lo hi : Option Ref) : TimeM ℕ (Option Ref × Option Ref) := do
  TimeM.tick 112
  let start ← anchor pins (readThree contacts a₀ a₁ a₂) lo hi
  let x ← outward g false a₀.point.1 lo start
  let y ← outward g true a₂.point.1 hi start
  return (x,y)

theorem anchor_cost (short : ps.length≤6) : (anchor pins ps left right).time≤61 := by
  unfold anchor
  simp only [TimeM.time_bind,TimeM.time_tick]
  split <;> simp only [TimeM.time_pure,TimeM.time_bind,SourceFace.earliest_time] <;> omega

theorem outward_cost (g : Store) (d : Bool) (h : ℝ) (saved : Option Ref) (start : Ref) :
    (outward g d h saved start).time≤305 := by
  have bill := seek_time g d h 25 start
  unfold outward
  simp only [TimeM.time_bind,TimeM.time_tick]
  split
  · simp
  · omega

theorem readGuards_cost :
    (readGuards g pins contacts a₀ a₁ a₂ left right).time≤783 := by
  let init := anchor pins (readThree contacts a₀ a₁ a₂) left right
  have initial : init.time≤61 := anchor_cost (read_size ..)
  have first_ := outward_cost g false a₀.point.1 left init.ret
  have last_ := outward_cost g true a₂.point.1 right init.ret
  simp only [readGuards,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
  unfold init at *
  omega

end Spine
end DCH.Merger.ReversePatch

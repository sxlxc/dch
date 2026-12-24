module

public import DCH.Merger.SearchSpineUnpaid
import Mathlib.Tactic

/-! Each clipped vertex has one attachment field. The two
families of fields live on different clipped lists. Exchanging the
roles of the lists exchanges the roots and touches no vertex. -/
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

open ReverseWing ReverseJobs CreateShortcuts Links
variable {l r' : Point} {m : HeldSegment S K source} {at_ : ℝ}
  {js : List Job} {stream : List (SiteBand S T H)}

local notation "active" => reverseZone S T H
local notation "slab" => Icc (Prod.fst (SiteEnd.point i₀)) (Prod.fst (SiteEnd.point j₀))
local notation "model_" => RoofSite S T (discretize T H) H (Prod.fst (SiteEnd.point a₀)) (Prod.fst (SiteEnd.point b₀))
local notation "local_" => RoofSite S T (discretize T H) H (Prod.fst (SiteEnd.point i₀)) (Prod.fst (SiteEnd.point j₀))


variable {d : Point} {N : Finset Shortcut} {range : Set ℝ}

variable {L R : Point} {α β : Signal} {k : Cut} {ptr : Ref}

variable {g : Store} {ps qs : List Point} {G : Finset Shortcut}

structure PinTables where
  front : Point → Ref
  back : Point → Ref

variable {book : PinTables}

def PinTables.exchange (book : PinTables) : PinTables := ⟨book.back,book.front⟩

def Attached (S T : Finset Point) (H : Finset Shortcut) (a b : Point)
    (xs : Tape) (f : Point → Ref) :=
  ∀z∈ClippedChain T H, z.1∈Icc a.1 b.1 → z.1∈forwardZone S T H →
    Position b xs z.1 (f z)

structure Seated (S T : Finset Point) (H K : Finset Shortcut) (a b : Point)
    (xs : Tape) (book : PinTables) : Prop where
  front : Attached S T H a b xs book.front
  back : Attached T S K a b xs book.back

def Anchored (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands)
    (book : PinTables) := ∀xs,Cover ss rev xs → Seated S T H K u.point w.point xs book

theorem Seated.index (valid : Seated S T H K u.point w.point xs book)
    (cv : Cover ss rev xs) : Anchored ss rev book := by
  intro ys found
  exact cv.unique found ▸ valid

theorem Anchored.front (anch : Anchored ss rev book) : Planted ss rev book.front := by
  obtain ⟨xs,cv⟩ := cover ss rev
  exact fun z m pos zone => ((anch _ cv).front z m pos zone).mono cv.2.subset

theorem Anchored.exchange {next : Sites tab p q} {back : Opposite (K:=H) table next.bands}
    (anch : Anchored ss rev book) (sw : Exchange.Swapped ss rev next back)
    (lo : p.point=u.point) (hi : q.point=w.point) : Anchored next back book.exchange := by
  obtain ⟨xs,cv⟩ := cover ss rev
  apply Seated.index _ (cv.swap sw)
  rw [lo,hi]
  exact ⟨(anch xs cv).back,(anch xs cv).front⟩

def PinTables.write (book : PinTables) (g : Store) (cells : Tape) (ps qs : List Point) :
    TimeM ℕ PinTables := do
  let front ← attach g book.front cells ps
  let back ← attach g book.back cells qs
  TimeM.tick 4
  return ⟨front,back⟩

theorem PinTables.cost (book : PinTables) (g : Store) (cells : Tape) (ps qs : List Point) :
    (book.write g cells ps qs).time ≤ 48*cells.length+24*(ps.length+qs.length)+12 := by
  simp only [write,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
  have left := attach_time (g:=g) (pins:=book.front) (xs:=cells) (ps:=ps)
  have right := attach_time (g:=g) (pins:=book.back) (xs:=cells) (ps:=qs)
  omega

def emptyTables : PinTables := ⟨fun _ => none,fun _ => none⟩

theorem initial_pins (cv : Cover ss rev xs) (valid : Valid g xs)
    (wide : u.point.1<w.point.1)
    (left : Ascending ps) (right : Ascending qs)
    (one : ∀z∈ClippedChain T H,z.1∈Icc u.point.1 w.point.1 → z∈ps)
    (two : ∀z∈ClippedChain S K,z.1∈Icc u.point.1 w.point.1 → z∈qs) :
    Anchored ss rev (emptyTables.write g xs ps qs).ret := by
  apply Seated.index _ cv
  constructor
  · intro z m pos _
    exact attach_complete cv.1 cv.1 valid (List.Subset.refl _) left (one z m pos) (cv.1.hits wide pos)
  · intro z m pos _
    exact attach_complete cv.1 cv.1 valid (List.Subset.refl _) right (two z m pos) (cv.1.hits wide pos)

end Spine
end DCH.Merger.ReversePatch

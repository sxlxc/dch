module

public import DCH.Merger.SearchSpineWrite
public import DCH.Merger.SearchSpineSingle
public import DCH.Merger.SearchSpineRelease
public import DCH.Merger.ExchangeBoundary
import Mathlib.Tactic

/-! The same execution which installs the splitters supplies the
handles for both sets of attachments. The proof uses the actual
second phase, the shortcut queue and the old pin fields. -/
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

open ClipAccess
variable {book : PinTables}
local notation "limits" => Icc (Prod.fst (SiteEnd.point a₀)) (Prod.fst (SiteEnd.point b₀))

variable {h : Store} {start stop : Ref} {src : PacketStream PhaseRef} {fee : ℕ}
  {sweep : Sweep} {old : List CutGuard} {edge : Fields} {links : CutGuard → ShortcutRuns.Links}

theorem same_signal {e : EdgeEquality S V H} (key : ownerKey u=ownerKey (.equality e)) :
    signal u=signal (.equality e) := by
  cases u with
  | selected => cases key
  | equality f =>
    have eq : f.point=e.point := Sum.inr.inj key
    simp only [signal,eq]

theorem fixed_signals (patch : ArchivePatch part ss written) (bound : Exchange.Braced a₀ b₀ K) :
    signal u=signal a₀ ∧ signal w=signal b₀ := by
  obtain ⟨e,f,_,_,rfl,rfl,_⟩ := bound
  refine ⟨same_signal patch.initial,same_signal ?_⟩
  rw [←terminalKey patch.window.after,←terminalKey patch.old.back,patch.highOwner,patch.suffixKeys]

theorem Cover.valid (cv : Cover ss rev xs) (res : Resident g ss rev) : Valid g xs := by
  obtain ⟨ys,ok,live⟩ := res
  rwa [cv.unique ok]

theorem Update.tables
    (run : Update patch v prior back tab read fetch blocks src fee g start stop h n)
    (pass : VisitedSecond phase v prior back tab read fetch blocks rev.blocks)
    (swept : ReverseJobs.Run phase v prior rev blocks old edge links sweep N)
    (installed : Resident h ss rev)
    (pre : Anchored hist prior book) (bound : Exchange.Braced a₀ b₀ K)
    (fr : FringeInput part prior v l r' T) (br : patch.Brackets l r')
    (domain : ∀x∈limits,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (front : Stations.Band ps i₀.point.1 j₀.point.1 T G)
    (left : ∀z : Point,z.1∉slab → z∈ClippedChain T G → z∈ClippedChain T H)
    (sorted : Ascending qs)
    (rear : ∀z,z∈qs ↔ z∈ClippedChain S N ∧ OnJobs sweep.jobs z.1)
    (right : ∀z : Point,OffJobs sweep.jobs z.1 → z∈ClippedChain S N → z∈ClippedChain S K) :
    ∃k : Cut,
      Release patch v prior back tab read fetch blocks src fee g start stop k.fresh h n ∧
      Cover ss rev k.after ∧ 14*k.fresh.length≤n ∧
      Window a₀.point b₀.point i₀.point j₀.point (inward v false i₀.point) (inward v true j₀.point) k ∧
      Seated S T G N u.point w.point k.after (book.write h k.fresh ps qs).ret := by
  obtain ⟨k,cv,next,interval,release,cost⟩ := run.release pass
  have cuts (f) (m : f∈H) := (fr.cuts _ m).shrink (Set.Subset.rfl : upperClosure S⊆_) fr.shrink
  have model := RoofSite.on_domains fr.gp fr.dis cuts domain
  obtain ⟨lo,hi,_⟩ := frame patch
  obtain ⟨first,last⟩ := fixed_signals patch bound
  have line := next.1
  have track := next.track
  rw [lo,hi] at line
  rw [first,last] at track
  obtain ⟨L,R,α,β,s,nearL,nearR⟩ := interval.stretch fr.width cv.track track line (fun _ m => next.tidy m)
  have rim := shoulders s cv fr swept.supplied model nearL nearR
  have order := (blocks_layout ss rev).1.sublist swept.sub.sublist
  have fit := fun j m => job_bounds (c:=j) s rim nearL nearR swept.queue order (reached fr model pass) m
  have done := next.valid installed
  refine ⟨k,release,next,cost,interval,?_⟩
  rw [lo,hi]
  exact ⟨write_front s done (pre _ cv) fr br rim nearL nearR front left,
    write_back s done cv (pre _ cv) fr swept.supplied model rev domain rim sorted rear right fit⟩

end Spine
end DCH.Merger.ReversePatch

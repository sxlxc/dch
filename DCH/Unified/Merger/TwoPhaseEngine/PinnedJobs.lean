module
public import DCH.Unified.Merger.TwoPhaseEngine.TakePinned
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


namespace Second.Pinned
open Fusion CertRefine DCH.Unified.JoinDelete
open FingerTree24Mut (Step)

variable {S T : Finset Point} {D : Finset Shortcut} {tab : CandidateTable T}
    {x : Data} {side : Bool} {τ : Params} {f g h : Heap} {w : Word}
    {blocks : List (HeldSegment S D tab)} {s : State} {j : BandJob} {block : HeldSegment S D tab}

/-- Only locator field five is needed to enter the tagged source table. -/
abbrev Nodes := NodeRows

theorem Nodes.mono (read : Nodes x f side) (inc : Seed.Contains f g) : Nodes x g side := by
  intro v m
  obtain ⟨_,lk,nd⟩ := read _ m
  exact ⟨_,inc _ _ lk,nd⟩

/-- Local data consumed by fusion. The candidate segment is on the
edited source. The two cursor paths are on the stationary roof. -/
structure Ready (j : BandJob) (f : Heap) (x : Data) (side : Bool) (τ : Params)
    (block : HeldSegment S D tab) : Prop where
  nodes : Nodes x f (!side)
  left : j.lo.matches τ false (.equality block.a)
  right : j.hi.matches τ true (.equality block.b)
  lo : j.lo.vertex ∈ x.lane (!side)
  hi : j.hi.vertex ∈ x.lane (!side)
  lr : f.lookup j.lo.addr = some (boundRow j.lo)
  rr : f.lookup j.hi.addr = some (boundRow j.hi)
  west : ∀ a ∈ j.lo.line, f.lookup a.addr = some (lineRow a) ∧ Wing.Backlink f a.a
  east : ∀ b ∈ j.hi.line, f.lookup b.addr = some (lineRow b) ∧ Wing.Backlink f b.b
  exits : (∀ a ∈ j.lo.line, a.a ∈ x.lane side) ∧ (∀ a ∈ j.hi.line, a.b ∈ x.lane side)
  paths : BracketPaths f j.lo j.hi
  source : ∃ row, ∃ vs : List Loc, f.lookup j.lo.vertex.addr = some row ∧
    Candidate.Segment f (row 3) (.ptr j.hi.vertex.addr) vs.reverse ∧
    vs.map (Loc.eval τ) = closedPart (UpperChain T) block.a.point.1 block.b.point.1 ∧
    vs.Sublist (x.lane (!side)) ∧ (Candidate.keys vs).Pairwise (· < ·)

theorem backlink_mono {v : Loc} (read : Wing.Backlink f v) (inc : Seed.Contains f g) :
    Wing.Backlink g v := by
  obtain ⟨_,rd,ptr⟩ := read
  exact ⟨_,inc _ _ rd,ptr⟩

theorem Ready.mono (v : Ready j f x side τ block) (inc : Seed.Contains f g) :
    Ready j g x side τ block := by
  obtain ⟨_,_,lk,seg,more⟩ := v.source
  exact ⟨v.nodes.mono inc,v.left,v.right,v.lo,v.hi,inc _ _ v.lr,inc _ _ v.rr,
    fun a m => ⟨inc _ _ (v.west a m).1,backlink_mono (v.west a m).2 inc⟩,
    fun a m => ⟨inc _ _ (v.east a m).1,backlink_mono (v.east a m).2 inc⟩,
    v.exits,v.paths.mono inc,_,_,inc _ _ lk,seg.mono inc,more⟩

theorem of_valid (v : j.Valid f x side τ block) : Ready j f x side τ block := by
  obtain ⟨_,vs,lk,seg,pts,sub⟩ := v.live.equality_interval (e:=block.a) (f:=block.b)
    v.chain v.left.2.1 v.right.2.1 v.lo v.hi v.width
  refine ⟨fun _ m => Second.node v.live m,v.left,v.right,v.lo,v.hi,v.lr,v.rr,?_,?_,
    ⟨fun _ m => (v.facing.left _ m).2,fun _ m => (v.facing.right _ m).2⟩,
    v.facing.paths v.left v.right v.width,_,vs,lk,seg,pts,sub,v.order vs sub pts⟩
  · intro a m
    exact ⟨(v.facing.left a m).1,_,v.facing.live.cache _ (v.facing.left a m).2,rfl⟩
  intro a m
  exact ⟨(v.facing.right a m).1,_,v.facing.live.cache _ (v.facing.right a m).2,rfl⟩

inductive Tape (f : Heap) (x : Data) (side : Bool) (τ : Params) :
    Heap → Word → List (HeldSegment S D tab) → Prop
  | nil : Tape f x side τ ∅ .nil []
  | cons {h w next bs block j} (tail : Tape f x side τ h next bs)
      (data : Ready j f x side τ block) (fresh : j.addr ∉ h) :
      Tape f x side τ (h.insert j.addr (j.packed w next)) (.ptr j.addr) (block::bs)

theorem Tape.mono (tape : Tape f x side τ h w blocks) (inc : Seed.Contains f g) :
    Tape g x side τ h w blocks := by
  induction tape with
  | nil => exact .nil
  | cons _ data fresh ih => exact .cons ih (data.mono inc) fresh

end Second.Pinned
end DCH.Unified.Merger.TwoPhaseEngine

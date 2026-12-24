module
public import DCH.Unified.Merger.TwoPhaseEngine.SplitLayout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay
open scoped Classical

namespace Refine
variable {S T : Finset Point} {H : Finset Shortcut} {s t : State} {w : Word} {g h : Heap}
  {x : Data} {b : Bool} {τ : Params} {j : Job S T H} {i n : ℕ} {l r : ColumnRay.Shot}
  {c : PointCertificate S T H} {y z : SiteData} {q : PayloadQuery j.state j.a j.d}


theorem Fork.here {lane : List Loc} (fork : Fork s t j w g n i l r)
    (ori : Access.Origins lane [l.site,r.site])
    (west : Written h l true y) (east : Written h r false z) :
    Access.Here lane y.hi ∧ Access.Here lane z.lo := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := west
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := east
  obtain ⟨left,right⟩ := ori _ _ rfl
  refine ⟨⟨left.1,?_⟩,right.1,?_⟩
  · intro d m
    cases Option.some.inj m
    have ans := left.2 _ rfl
    exact ans
  intro d m
  cases Option.some.inj m
  have ans := right.2 _ rfl
  exact ans

/-- Job facts which depend on the packed interval and the successive
split ranks, independently of the current position in the queue. -/
structure Pending (x : Data) (b : Bool) (τ : Params) (j : Job S T H) : Prop where
  ordered : j.a.Ordered j.d
  rows : SliceRows j.a.point j.d.point j.state.rows
  fresh : j.state = .fresh j.state.rows
  low : j.z.lo.matches τ false j.a
  high : j.z.hi.matches τ true j.d
  points : j.z.inner.map (Loc.eval τ) = j.state.rows.items.map SiteInput.p
  keys : j.z.keys = Candidate.keys j.z.inner
  plain : j.z.owner = none
  side : j.z.polarity = b
  lane : j.z.inner.Sublist (x.lane b)
  neighbors : ∀ v ∈ j.z.inner, ∃ a d, ShadowNeighbors (x.lane b) v (some a) (some d)

theorem Pending.query (p : Pending x b τ j) : Nonempty (PayloadQuery j.state j.a j.d) := by
  rw [p.fresh]
  exact ⟨PayloadQuery.fresh p.rows⟩

theorem Pending.children (p : Pending x b τ j) (fork : Fork s t j w g n i l r)
    (free : q.colors.Uncolored (i+1)) (fits : Fits j c i free.real.2)
    (west : Written h l true y) (east : Written h r false z)
    (hi : y.hi.matches τ true (.selected c)) (lo : z.lo.matches τ false (.selected c)) :
    Pending x b τ (eastJob j c i free.real.2 z) ∧ Pending x b τ (westJob j c i free.real.2 y) := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨_,_,_,_,_,_,lr,rr,lp,rp⟩ := br.geometry free p.rows p.points
  rw [←fits.1] at lr rr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := west
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := east
  refine ⟨⟨fits.2.2,rr,rfl,lo,p.high,rp,?_,rfl,p.side,?_,?_⟩,
    ⟨fits.2.1,lr,rfl,p.low,hi,lp,?_,rfl,p.side,?_,?_⟩⟩
  · change j.z.keys.drop i = Candidate.keys (j.z.inner.drop i)
    rw [p.keys,Candidate.keys,Candidate.keys,List.map_drop]
  · exact (List.drop_sublist _ _).trans p.lane
  · exact fun _ m => p.neighbors _ (List.mem_of_mem_drop m)
  · change j.z.keys.take (i+1) = Candidate.keys (j.z.inner.take (i+1))
    rw [p.keys,Candidate.keys,Candidate.keys,List.map_take]
  · exact (List.take_sublist _ _).trans p.lane
  exact fun _ m => p.neighbors _ (List.mem_of_mem_take m)

end Refine

namespace Second
open Fusion Refine
variable {S T : Finset Point} {L : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S L tab)} {b : Bool} {τ : Params} {base : Heap} {x : Data}
  {ys zs : List SiteData} {start v : State} {regs : Fin DisjointCoreWindow.R_win → Word}

theorem Constructed.pending (built : Constructed x b τ base zs blocks start regs v ys)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (widths : ∀ block ∈ blocks, block.a.point.1 < block.b.point.1) :
    ∀ j ∈ jobs blocks ys, Pending x b τ j := by
  obtain ⟨info,⟨_,_,_,found⟩,_⟩ := built
  intro j m
  have mem := List.mem_map_of_mem (f:=Refine.Job.z) m
  rw [(jobs_sites info.models).1] at mem
  obtain ⟨block,mb,z,rfl,model⟩ := from_jobs info.models m
  have sub := (found z (List.mem_reverse.mp mem)).1
  have tree := (info.flags _ mem).1
  obtain ⟨rows,eq⟩ := job_rows model (widths block mb).le
  exact ⟨⟨widths block mb,by simp [initialJob]⟩,rows,rfl,model.1,model.2.1,eq,tree.keys,tree.plain,
    (model.2.2.2.2.1.trans (Bool.not_not b)),sub,fun _ m => candidate_neighbors chain model sub m⟩

end Second
end DCH.Unified.Merger.TwoPhaseEngine

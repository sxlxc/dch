module
public import DCH.Unified.Merger.TwoPhaseEngine.PendingSource
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedBracket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase ColumnRay MergerBands MergerCharges
open TieBookWrapper (Heap)
open PerturbCmp Overlay CertRefine Fusion Refine ArchiveWindow SplitterFast
open scoped Classical

variable {S T : Finset Point} {L H : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S L tab)} {b : Bool} {τ : Params} {base f : Heap} {x : Data}
  {ys zs : List SiteData} {start v : State} {regs : Fin R_win → Word}
  {raw : List (SiteBand S T H)} {j : Refine.Job T S L} {js : List (Refine.Job T S L)}
  {size : ℕ} {mode : BandJob → HeldSegment S L tab → Prop}
  {rel : SiteBand S T H → SiteData → Prop}


theorem exits_between {z : SiteData} {block : HeldSegment S L tab}
    (model : CandidateModels (!b) τ block z)
    (width : block.a.point.1 < block.b.point.1)
    (exits : (∀ a ∈ z.lo.line, a.a ∈ x.lane (!b)) ∧ (∀ a ∈ z.hi.line, a.b ∈ x.lane (!b)))
    (live : PinnedLane x f (!b)) (chain : ChainAt (x.lane (!b)) τ S) :
    BracketPaths f z.lo z.hi := by
  obtain ⟨_,_,l,lo,adj,hit⟩ := model.1
  obtain ⟨_,_,r,hi,adj',hit'⟩ := model.2.1
  have le := (DCH.Merger.Exterior.segment_column adj.2.2.1.le hit).1
  have lt := lt_of_le_of_lt le (lt_of_lt_of_le width
    (DCH.Merger.Exterior.segment_column adj'.2.2.1.le hit').2)
  obtain ⟨_,_,_,_,paths⟩ := live.between chain (exits.1 l lo) (exits.2 r hi) lt
  change z.lo.line = some l at lo
  change z.hi.line = some r at hi
  rw [BracketPaths,bracketL,bracketR,lo,hi]
  exact ⟨_,_,paths⟩

theorem Constructed.resident (built : Constructed x b τ base zs blocks start regs v ys)
    (live : PinnedLane x f (!b)) (chain : ChainAt (x.lane (!b)) τ S)
    (widths : ∀ block ∈ blocks, block.a.point.1 < block.b.point.1) :
    ∀ j ∈ jobs blocks ys, Resident x b f v j.z := by
  obtain ⟨info,⟨g,_,stack,found⟩,_⟩ := built
  intro j m
  have mem := List.mem_map_of_mem (f:=Refine.Job.z) m
  rw [(jobs_sites info.models).1] at mem
  obtain ⟨block,mb,z,rfl,model⟩ := from_jobs info.models m
  have mz : z ∈ ys := List.mem_reverse.mp mem
  obtain ⟨tree,closed,opened⟩ := info.flags z mem
  obtain ⟨_,exits,lines⟩ := found z mz
  obtain ⟨w,head⟩ := (stack.brackets z mz).1
  have lo : z.lo.kind = .equality := model.1.1
  have hi : z.hi.kind = .equality := model.2.1.1
  change Resident x b f v z
  refine ⟨tree.sub,?_,⟨?_,opened⟩,fun _ m => stack.contains _ _ (lines _ m),?_,?_,
    equality_oriented model⟩
  · intro p q l r w' hdr
    have eq := Option.some.inj (hdr.symm.trans head)
    have left : l = bracketL z.lo := congrFun eq 7
    have right : r = bracketR z.hi := congrFun eq 8
    rw [left,right,TreeAt,ite_eq_left tree.closed]
    exact ⟨tree.tree,exits_between model (widths _ mb) exits live chain⟩
  · rw [closed];simp [SiteData.flags,tree.closed]
  · simp [Access.Supported,lo,hi]
  simp [facingLine,lo,hi]

end DCH.Unified.Merger.TwoPhaseEngine.Second

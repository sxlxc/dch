module
public import DCH.Unified.Merger.TwoPhaseEngine.PhysicalCursors
public import DCH.Unified.Merger.TwoPhaseEngine.ContactClipped
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine DCH.Unified.JoinDelete DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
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



theorem Constructed.cursors (built : Constructed x b τ base zs blocks start regs v ys)
    (cover : ClippedChain S L ⊆ upperVertices S)
    (gp : GeneralPosition (T ∪ S : Finset Point)) (dis : Disjoint T S)
    (cuts : ∀ k ∈ L, k.Local (upperClosure T) (upperClosure S))
    (width : ∀ block ∈ blocks, block.a.point.1 < block.b.point.1)
    (pos : Positive (discretize S L) (jobs blocks ys)) :
    ∀ j ∈ jobs blocks ys, Cursors x b τ v j := by
  obtain ⟨info,⟨g,_,stack,found⟩,_⟩ := built
  intro j m
  have mem := List.mem_map_of_mem (f:=Refine.Job.z) m
  rw [(jobs_sites info.models).1] at mem
  obtain ⟨block,mb,z,rfl,model⟩ := from_jobs info.models m
  have mz : z ∈ ys := List.mem_reverse.mp mem
  obtain ⟨_,exits,_⟩ := found z mz
  obtain ⟨w,head⟩ := (stack.brackets z mz).1
  obtain ⟨_,_,l,lo,adj,hit⟩ := model.1
  obtain ⟨_,_,r,hi,adj',hit'⟩ := model.2.1
  have roof : RoofSite T S (discretize S L) L block.a.point.1 block.b.point.1 := (pos _ m).1
  have le := (width block mb).le
  obtain ⟨left,ll,lr⟩ := Contact.covered_edge (e:=block.a) cover gp dis cuts roof ⟨le_rfl,le⟩ adj hit
  obtain ⟨right,_,rr⟩ := Contact.covered_edge (e:=block.b) cover gp dis cuts roof ⟨le,le_rfl⟩ adj' hit'
  refine ⟨_,exits.1 l lo,_,exits.2 r hi,?_,?_,left.1,right.2.1,ll,rr,?_⟩
  · change field v.heap z.addr 7 = _
    change z.lo.line = some l at lo
    simp [field,head,siteRow,bracketL,lo,optPtr]
  · change field v.heap z.addr 8 = _
    change z.hi.line = some r at hi
    simp [field,head,siteRow,bracketR,hi,optPtr]
  intro p mp hlt
  have m : p ∈ ClippedChain S L := by
    simpa only [ClippedChain,upperVertices,discretize_exact] using mem_upperChain.mp mp
  exact lr.trans_le (left.2.2.2 p m hlt)

end DCH.Unified.Merger.TwoPhaseEngine.Second

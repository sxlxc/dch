module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Shape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open FingerTree24Mut (Step)
open Second.Direction (Keeps bit)
variable {S T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {blocks old : List (HeldSegment S D tab)} {x : Data} {side : Bool} {τ : Params}
    {d f h base : Heap} {s t : State} {bs : List (SiteBand S T H)}
    {w : Word} {zs prior : List SiteData} {pins : List ℕ}


open Second Refine Historical
variable {raw : List (SiteBand S T H)} {ys : List SiteData} {b : Bool} {size : ℕ}

variable {v : State}
open MergerCharges SplitterFast

theorem Loaded.pending (built : Loaded x b τ base zs blocks v ys)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (widths : ∀ block ∈ blocks, block.a.point.1 < block.b.point.1) :
    ∀ j ∈ jobs blocks ys, Refine.Pending x b τ j := by
  obtain ⟨_,_,_,found⟩ := built.retained
  intro j m
  have mem := List.mem_map_of_mem (f:=Refine.Job.z) m
  rw [(jobs_sites built.models).1] at mem
  obtain ⟨block,mb,z,rfl,model⟩ := from_jobs built.models m
  have sub := (found z (List.mem_reverse.mp mem)).1
  have tree := (built.flags _ mem).1
  obtain ⟨rows,eq⟩ := job_rows model (widths block mb).le
  exact ⟨⟨widths block mb,by simp [initialJob]⟩,rows,rfl,model.1,model.2.1,eq,tree.keys,tree.plain,
    (model.2.2.2.2.1.trans (Bool.not_not b)),sub,fun _ m => candidate_neighbors chain model sub m⟩

theorem Loaded.resident (built : Loaded x b τ base zs blocks v ys)
    (live : PinnedLane x f (!b)) (chain : ChainAt (x.lane (!b)) τ S)
    (widths : ∀ block ∈ blocks, block.a.point.1 < block.b.point.1) :
    ∀ j ∈ jobs blocks ys, Resident x b f v j.z := by
  obtain ⟨g,_,stack,found⟩ := built.retained
  intro j m
  have mem := List.mem_map_of_mem (f:=Refine.Job.z) m
  rw [(jobs_sites built.models).1] at mem
  obtain ⟨block,mb,z,rfl,model⟩ := from_jobs built.models m
  have mz : z ∈ ys := List.mem_reverse.mp mem
  obtain ⟨tree,closed,opened⟩ := built.flags z mem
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

theorem Loaded.cursors (built : Loaded x b τ base zs blocks v ys)
    (cover : ClippedChain S D ⊆ upperVertices S)
    (gp : GeneralPosition (T ∪ S : Finset Point)) (dis : Disjoint T S)
    (cuts : ∀ k ∈ D, k.Local (upperClosure T) (upperClosure S))
    (width : ∀ block ∈ blocks, block.a.point.1 < block.b.point.1)
    (pos : Positive (discretize S D) (jobs blocks ys)) :
    ∀ j ∈ jobs blocks ys, Cursors x b τ v j := by
  obtain ⟨g,_,stack,found⟩ := built.retained
  intro j m
  have mem := List.mem_map_of_mem (f:=Refine.Job.z) m
  rw [(jobs_sites built.models).1] at mem
  obtain ⟨block,mb,z,rfl,model⟩ := from_jobs built.models m
  have mz : z ∈ ys := List.mem_reverse.mp mem
  obtain ⟨_,exits,_⟩ := found z mz
  obtain ⟨w,head⟩ := (stack.brackets z mz).1
  obtain ⟨_,_,l,lo,adj,hit⟩ := model.1
  obtain ⟨_,_,r,hi,adj',hit'⟩ := model.2.1
  have roof : RoofSite T S (discretize S D) D block.a.point.1 block.b.point.1 := (pos _ m).1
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
  have m : p ∈ ClippedChain S D := by
    simpa only [ClippedChain,upperVertices,discretize_exact] using mem_upperChain.mp mp
  exact lr.trans_le (left.2.2.2 p m hlt)

theorem Loaded.space (built : Loaded x b τ base zs blocks v ys)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (d : Repaired raw) (p : d.Packet size)
    (shape : Shape raw blocks) :
    Refine.Space (slotBound size blocks.length) (jobs blocks ys) [] := by
  have models := built.models
  have pending := built.pending chain (shape.widths d)
  constructor
  · have len := (shape.source_size d p models).1
    have bound := pending_probes pending
    obtain ⟨eq,count⟩ := jobs_sites models
    rw [eq,List.map_reverse,List.sum_reverse,count] at bound
    rw [occupancy,eq,List.append_nil,DisjointCore.slots,List.length_reverse,List.map_reverse,
      List.sum_reverse,←models.length_eq]
    unfold slotBound
    omega
  intro j m
  obtain ⟨_,_,_,rfl,model⟩ := from_jobs models m
  exact storage_closed ⟨_,model.2.2.2.2.2⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse

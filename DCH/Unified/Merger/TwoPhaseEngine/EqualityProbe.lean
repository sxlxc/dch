module
public import DCH.Unified.Merger.TwoPhaseEngine.RefineStep
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedRoof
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

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Refine
open CertRefine Archive
open SplitterFast (fastSplitter)

variable {S T : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {z : SiteData} {c : ProtectedColoring z.entries.length} {u : PayloadState S}
  {query : PayloadQuery u a d} {s' t : State} {g h : Heap} {x : Data}
  {l lowWord highWord w prev next : Word} {n : ℕ}

open Fusion OracleArray
variable {lane : List Loc} {tab : CandidateTable T} {block : HeldSegment S H tab}

def clearColors (n : ℕ) : ProtectedColoring n := ⟨0,⟨n,Nat.lt_succ_self _⟩⟩

theorem equality_bits {rows : Slice (SiteInput T)}
    (tree : ReverseTree (!b) h z)
    (pts : z.inner.map (Loc.eval τ) = rows.items.map SiteInput.p) :
    ExactColors (z:=z) rows.items (SiteEnd.equality block.a).redExit
      (SiteEnd.equality block.b).blueExit (clearColors _) := by
  have len := congrArg List.length pts
  simp only [List.length_map] at len
  have eq : rows.items.length = z.entries.length := by
    simp [SiteData.entries,tree.keys,Candidate.keys,len]
  refine ⟨eq,fun i hi => ?_⟩
  have lt : i < z.entries.length := eq ▸ hi
  simp [clearColors,ProtectedColoring.inspect,SiteEnd.redExit,SiteEnd.blueExit,siteRed,siteBlue,
    show ¬z.entries.length < i+1 by omega]

theorem equality_oracle (model : CandidateModels (!b) τ block z)
    (reads : Access.Reads (g.erase z.addr) lane z)
    (inner : ∀ v ∈ z.inner, ∃ i j, ShadowNeighbors lane v (some i) (some j)) :
    SplitterIO.Oracle shadowOracle coreOracleCost g (Shadow.lineWord (facingLine z.lo))
      (Shadow.lineWord (facingLine z.hi)) z.entries (clearColors _) := by
  have ext : Access.Reads g lane z := reads.mono (by
    intro i row lk
    rwa [Finmap.lookup_erase_ne (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1] at lk)
  have lo : z.lo.kind = .equality := model.1.1
  have hi : z.hi.kind = .equality := model.2.1.1
  apply ext.oracle
  intro i
  have ii : i.val < z.inner.length := by
    have bound := i.isLt
    simp only [SiteData.entries,List.length_zip,List.length_map] at bound
    omega
  obtain ⟨v,r,adj⟩ := inner _ (List.getElem_mem ii)
  refine ⟨_,_,_,?_,adj,?_⟩
  · change z.entries[i.val].2 = _
    simp [SiteData.entries]
  simp [facingLine,lo,hi,Shadow.value,clearColors,ProtectedColoring.inspect,
    show ¬z.entries.length < i.val+1 by omega]

theorem equality_oriented (model : CandidateModels (!b) τ block z) : Oriented x b [z] := by
  have lo : z.lo.kind = .equality := model.1.1
  have hi : z.hi.kind = .equality := model.2.1.1
  simp [Oriented,lo,hi]


end Refine

end DCH.Unified.Merger.TwoPhaseEngine

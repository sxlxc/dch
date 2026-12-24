module
public import DCH.Unified.Merger.TwoPhaseEngine.FacingEdges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

variable {p v a : Loc} {dir : Bool} {z : SiteData} {m o : ℕ} {u y' : Splitter.Mem}
  {query : PayloadQuery j.state j.a j.d}

theorem setup_child (created : Divide.Built u y' dir z v a i m o)
    (side : z.polarity = sd) (face : Access.Facing h (!dir) v (some a))
    (away : ∀ k ∈ (childShot u dir z v a i m o).cells dir, k ∉ h)
    (org : v.eval τ = c.origin)
    (adj : Adjacent (upperVertices S) ((if dir then v else a).eval τ)
      ((if dir then a else v).eval τ)) :
    Wing.Setup x (!sd) τ h c (childShot u dir z v a i m o) dir := by
  have head : o ≠ m := by
    intro eq
    exact created.freshHeader (Finmap.mem_insert.mpr (.inl eq))
  have line : o ≠ i := by
    intro eq
    exact created.freshHeader (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inl eq))))
  have bound : m ≠ i := fun e => created.freshBound (Finmap.mem_insert.mpr (.inl e))
  obtain ⟨cv,⟨_,rv,ptr⟩,nb⟩ := face
  obtain ⟨ca,_,ra,cache⟩ := nb a rfl
  cases dir
  · exact ⟨congrArg Bool.not side.symm,head,line,bound,away,rfl,rfl,rfl,
      ⟨_,_,rv,ptr,ra,cache⟩,cache_tag ca,cache_tag cv,adj,org,org⟩
  exact ⟨congrArg Bool.not side.symm,head,line,bound,away,rfl,rfl,rfl,
    ⟨_,_,rv,ptr,ra,cache⟩,cache_tag cv,cache_tag ca,adj,org,org⟩

theorem Fork.setup (fork : Fork s t j w g n i l r) (pending : Pending x sd τ j)
    (access : LaneAccess x sd base τ S) (inc : Seed.Contains base (g.erase j.z.addr))
    (free : query.colors.Uncolored (i+1)) (fit : Fits j c i free.real.2) :
    Wing.Setup x (!sd) τ (g.erase j.z.addr) c l true ∧
    Wing.Setup x (!sd) τ (g.erase j.z.addr) c r false := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨_,hi,cache,eq,_⟩ := br.geometry free pending.rows pending.points
  obtain ⟨next,prev,nb⟩ := pending.neighbors _ (List.getElem_mem hi)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,v,d,a,li,_,_,ri,_,_,_,_,right,left,rfl,rfl⟩ := br.allocation
  obtain ⟨east,west⟩ := br.faces _ _ rfl
  have east' : Access.Facing (g.erase j.z.addr) false v (some a) :=
    east (Divide.edge true v a ri) rfl
  have west' : Access.Facing (g.erase j.z.addr) true v (some d) :=
    west (Divide.edge false v d li) rfl
  obtain ⟨at_,ve,wv⟩ := actual_edges access inc nb cache east' west'
  have pivot := at_.trans (eq.trans fit.1.symm)
  exact ⟨setup_child left pending.side east'
      (fun _ m => br.off _ (List.mem_append_left _ m)) pivot ve,
    setup_child right pending.side west'
      (fun _ m => br.off _ (List.mem_append_right _ m)) pivot wv⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine

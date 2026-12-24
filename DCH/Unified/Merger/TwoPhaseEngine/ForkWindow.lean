module
public import DCH.Unified.Merger.TwoPhaseEngine.ForkSetup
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

variable {q : PayloadQuery j.state j.a j.d} {v : ColumnRay.Window}

theorem clipped_window (path : Wing.Path true T H τ h loc)
    (mem : ∀ z ∈ ClippedChain T H, loc z ∈ x.lane (!sd))
    {hi : i < j.state.rows.size} (fit : Fits j c i hi)
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1) :
    ∃ v : ColumnRay.Window, v.all ⊆ x.lane (!sd) ∧
      Adjacent (ClippedChain T H) (v.l.eval τ) (v.r.eval τ) ∧ Exact.Bracket τ v c.origin := by
  let U := discretize T H
  let raw := UpperChain U
  let vs := raw.map loc
  have clipped : ClippedChain T H = upperVertices U := by
    simp only [U,upperVertices,ClippedChain,discretize_exact]
  have cover (z) (m : z ∈ raw) : z ∈ ClippedChain T H := by
    rw [clipped];exact mem_upperChain.mp m
  have eq : vs.map (Loc.eval τ) = raw := by
    rw [show vs = raw.map loc from rfl,List.map_map]
    exact List.map_congr_left (g:=id) (fun z m => path.eval _ (cover z m)) |>.trans (List.map_id _)
  have sorted := upperChain_increasing U
  change raw.Pairwise _ at sorted
  rw [←eq,List.pairwise_map] at sorted
  obtain ⟨⟨p,mp,lt⟩,d,md,gt⟩ := model.outerSpan c.origin.1 ⟨fit.2.1.1.le,fit.2.2.1.le⟩
  have span : Exact.Spans vs τ c.origin :=
    ⟨⟨loc p,List.mem_map_of_mem mp,by rw [path.eval _ (cover _ mp)];exact lt.le⟩,
      loc d,List.mem_map_of_mem md,by rw [path.eval _ (cover _ md)];exact gt⟩
  obtain ⟨v,all,br⟩ := Exact.bracket_exists sorted span
  refine ⟨v,?_,?_,br⟩
  · rw [all]
    intro z mz
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mz
    exact mem _ (cover _ ma)
  have shape : UpperChain U = v.before.map (Loc.eval τ) ++
      v.l.eval τ :: v.r.eval τ :: v.after_.map (Loc.eval τ) := by
    change raw = _
    rw [←eq,←all]
    simp [Window.all,ColumnRay.Window.left,ColumnRay.Window.right]
  rw [clipped]
  apply SourceFace.adjacent (e:=⟨v.l.eval τ,v.r.eval τ⟩) _ (br.left.trans_lt br.right)
  rw [shape,edges_append];exact List.mem_append_right _ List.mem_cons_self

theorem start_words (pin : PinnedLane x h sd) (inc : Seed.Contains h t.heap)
    (sub : v.all ⊆ x.lane sd) : ∃ p d, Wing.Starts t.heap v.l v.r p d := by
  obtain ⟨_,_,el⟩ := List.append_of_mem (sub (a:=v.l) (by simp [Window.all,ColumnRay.Window.left]))
  obtain ⟨_,_,er⟩ := List.append_of_mem (sub (a:=v.r) (by simp [Window.all,ColumnRay.Window.right]))
  obtain ⟨row,lk,_⟩ := pin.links _ _ _ el
  obtain ⟨next,rd,_⟩ := pin.links _ _ _ er
  by_cases eq : row 1 = .ptr v.r.addr
  · exact ⟨.ptr v.l.addr,.ptr v.r.addr,row,inc _ _ lk,by rw [ite_eq_left eq];exact ⟨rfl,rfl⟩⟩
  exact ⟨row 1,next 3,row,inc _ _ lk,by rw [ite_eq_right eq];exact ⟨_,inc _ _ rd,rfl,rfl⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine

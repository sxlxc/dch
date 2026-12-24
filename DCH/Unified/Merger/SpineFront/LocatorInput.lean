module
public import DCH.Unified.Merger.SpineFront.LocatorReplace
public import DCH.Unified.Merger.SpineFront.PostFront
public import DCH.Unified.Merger.SpineFront.FinalMetadata
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing Sweep CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)
  {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)
  {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}
  {k : Heap} {ws : Port → Word}
  (log : StageLog x root lo a.pivot hi flip tab ws dst k (ids rows))

theorem DLinks.repair {ls : List ℕ} (links : DLinks g ls) (a p b : Loc) (vs : List Loc) :
    DLinks (Passage.complete g a p b vs) ls := by
  intro l i r eq
  obtain ⟨_,lk,n,pr⟩ := links l i r eq
  unfold Passage.complete repaired retarget
  obtain ⟨_,rd,u⟩ := read_update lk (guardTarget p b) 8 (.ptr (westGuard a b vs).cache)
  obtain ⟨_,get,w⟩ := read_update rd (guardTarget p a) 9 (.ptr (eastGuard a b vs).cache)
  obtain ⟨_,seen,z,_⟩ := Passage.read get a p b vs
  exact ⟨_,seen,by simp +decide [z,u,w,n,pr]⟩

theorem DLinks.atIndex {lane : List Loc} (links : DLinks g (lane.map Loc.addr))
    (i : ℕ) (hi : i < lane.length) :
    DCell g lane[i].addr (prev (lane.map Loc.addr) i) (DisjointCore.next (lane.map Loc.addr) i) := by
  have eq : lane = lane.take i ++ lane[i] :: lane.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have link := links ((lane.take i).map Loc.addr) lane[i].addr ((lane.drop (i+1)).map Loc.addr)
    (by rw [←List.map_cons,←List.map_append,←eq])
  simpa [prev,DisjointCore.next,backPtr,front,List.head?_drop,List.map_take,List.map_drop] using link

include live ov in
theorem old_links (d : Bool) :
    ((x.lane d).map Loc.addr).Nodup ∧ DLinks h ((x.lane d).map Loc.addr) := by
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have all := nd.2.1.1.1.1
  rw [Data.all,List.map_append,List.nodup_append] at all
  refine ⟨by cases d;exact all.1;exact all.2.1,?_⟩
  intro l i r e
  have bound : l.length < (x.lane d).length := by
    rw [←List.length_map (f:=Loc.addr),e];simp
  have key : (x.lane d)[l.length].addr = i := by
    have eq : ((x.lane d).map Loc.addr)[l.length]? = some i := by rw [e];simp
    simpa [bound] using eq
  have m := inAll (x:=x) (b:=d) (List.getElem_mem bound)
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ bound
  have read := view_read live ov m (live.placed.loc _ (List.mem_toFinset.mpr m) _ lk)
  rw [key] at read
  have prevEq : prev ((x.lane d).map Loc.addr) l.length = backPtr l := by
    simp [prev,e,backPtr]
  have nextEq : DisjointCore.next ((x.lane d).map Loc.addr) l.length = front r := by
    rw [DisjointCore.next,e,List.getElem?_append_right (by omega)]
    simp [front,List.head?_eq_getElem?]
  exact ⟨_,read,nextEq,prevEq⟩

end DCH.Unified.Merger.SpineFront

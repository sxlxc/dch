module
public import DCH.Unified.Merger.SpineCore.Access
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow ArchivePath HeapFrame DisjointCoreFront
open FingerTree24Mut (Step)
namespace Extract

variable {x : Data} {g h base f : Heap} {root : ℕ} {tab : IncidentTable}
  {v : Loc} {p : Patch} {i : ℕ} {row : Row}

def area (x : Data) := x.all.map Loc.cache ++ (x.cuts false ++ x.cuts true).flatMap Cut.ids ++
  x.both.flatMap SiteData.ids

theorem job_area (b : Bool) (d : Phase) (arg : p ∈ (jobs x b d).map d.patch) : p.addr ∈ area x := by
  obtain ⟨e,n,rfl⟩ := List.mem_map.mp arg
  cases d with
  | lane =>
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp n
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (inAll m)))
  | site =>
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp n
    have mem : z ∈ x.both := by cases b <;> simp [Data.both,m]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨z,mem,?_⟩
    cases e : z.owner <;> simp [siteEntry,Phase.patch,SiteData.ids,e]
  | cut =>
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp n
    have mem : c ∈ x.cuts false ++ x.cuts true := by cases b <;> simp [m]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,mem,List.mem_cons_self⟩))

theorem view_read_mask (live : ViewGraph x root base g tab) (ov : Mask g h (schedule x))
    (mv : v ∈ x.all) (lk : g.lookup v.addr = some row) : h.lookup v.addr = some row := by
  obtain ⟨q,rd,fields⟩ := ov.rows _ _ lk
  rw [rd]
  apply congrArg some
  funext j
  rcases fields j with same|⟨_,_,_,p,m,addr,_⟩
  · exact same
  have mem : p.addr ∈ area x := by
    simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at m
    rcases m with m|m|m|m|m|m <;> exact job_area _ _ m
  rw [addr] at mem
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have atLoc : v.addr ∈ x.all.map Loc.addr := List.mem_map_of_mem mv
  have pair := List.mem_append_left (x.all.map Loc.cache) atLoc
  have lane := List.mem_append_left (x.all.map Loc.node) pair
  rcases List.mem_append.mp mem with m|m
  · rcases List.mem_append.mp m with m|m
    · exact (nd.2.1.1.1.2.2 _ atLoc _ m rfl).elim
    exact (nd.2.1.2.2 _ lane _ m rfl).elim
  exact (nd.2.2.2 _ (List.mem_append_left _ lane) _ m rfl).elim

theorem view_read (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (mv : v ∈ x.all) (lk : g.lookup v.addr = some row) : h.lookup v.addr = some row :=
  view_read_mask live ov.toMask mv lk

theorem loc_read_mask (live : LiveGraph x root base g tab) (ov : Mask g h (schedule x))
    (mv : v ∈ x.all) (lk : g.lookup v.addr = some row) : h.lookup v.addr = some row :=
  view_read_mask live.view ov mv lk

theorem loc_read (live : LiveGraph x root base g tab) (ov : SpineOverlay x g h)
    (mv : v ∈ x.all) (lk : g.lookup v.addr = some row) : h.lookup v.addr = some row :=
  view_read live.view ov mv lk

structure Vertex (h : Heap) (v : Loc) (u : IncidentRec) : Prop where
  loc : ∃ row, h.lookup v.addr = some row ∧ row 2 = .ptr v.cache ∧ row 6 = .ptr u.addr ∧
    row 7 = optPtr v.shortcut
  incident : ∃ row, h.lookup u.addr = some row ∧ row 0 = optPtr u.contactLeft ∧
    row 1 = optPtr u.contactRight

theorem vertex (live : LiveGraph x root base g tab) (ov : SpineOverlay x g h)
    (m : v ∈ x.all) : Vertex h v (tab v) := by
  obtain ⟨_,r,lk,cache,_,cut⟩ := live.graph.baseRows m
  have n := List.mem_toFinset.mpr m
  obtain ⟨q,rd,same⟩ := ov.read (live.placed.rows v n)
  exact ⟨⟨_,loc_read live ov m (live.placed.loc v n r lk),cache,rfl,cut⟩,
    q,rd,same 0 (by decide),same 1 (by decide)⟩



def Decoded (h : Heap) (l v r : Loc) := ∀ w ∈ [l,v,r], ¬scalarTag h w.addr

theorem plain_tag (live : LiveGraph x root base g tab) (ov : SpineOverlay x g h)
    (m : v ∈ x.all) : ¬scalarTag h v.addr := by
  obtain ⟨r,lk,_,_,tag⟩ := (vertex live ov m).loc
  rintro ⟨q,lq,eq⟩
  rw [Option.some.inj (lq.symm.trans lk),tag] at eq
  cases e : v.shortcut <;> simp [e,optPtr] at eq

theorem viewed (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (m : v ∈ x.all) : (∃ row, h.lookup v.addr = some row ∧ row 2 = .ptr v.cache ∧
      row 6 = .ptr (tab v).addr ∧ (row 7 = optPtr v.shortcut ∨ row 7 = .scalar 1 ∧ Interior x v.addr)) ∧
    ∃ row, h.lookup (tab v).addr = some row ∧ row 0 = optPtr (tab v).contactLeft ∧
      row 1 = optPtr (tab v).contactRight := by
  obtain ⟨_,r,lk,cache,_,cut⟩ := live.graph.baseRows m
  have n := List.mem_toFinset.mpr m
  obtain ⟨q,rd,same⟩ := ov.read (live.placed.rows v n)
  refine ⟨⟨_,view_read live ov m (live.placed.loc v n r lk),cache,rfl,?_⟩,
    q,rd,same 0 (by decide),same 1 (by decide)⟩
  rw [viewLoc,Function.update_self]
  split
  next yes => exact .inr ⟨rfl,live.interior _ m yes⟩
  exact .inl cut

theorem vertexAt (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (m : v ∈ x.all) (off : ¬scalarTag h v.addr) : Vertex h v (tab v) := by
  obtain ⟨⟨r,rd,c,i,e⟩,rec_⟩ := viewed live ov m
  exact ⟨⟨_,rd,c,i,e.resolve_right (fun hit => off ⟨_,rd,hit.1⟩)⟩,rec_⟩

end Extract

end DCH.Unified.Merger.SpineCore

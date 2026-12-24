module
public import DCH.Unified.Merger.DisjointCoreWindow.PacketNodes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane
open IncidentLane
open TieBookWrapper (Mem)
open DCH.JoinDelete.Physical (Directory)

def Assets (h : Heap) (vs : List Loc) :=
  ∀ v ∈ vs, (∃ row, h.lookup v.cache = some row ∧ row 6 = .ptr v.addr) ∧
    ∃ u, IndexedLoc h v u ∧ ∀ w ∈ vs, Avoids u.addr (pins w)

variable {vs : List Loc} {ads : List ℕ} {s : Mem} {f h g k : Heap} {p : Word}
  {ys : List (Loc × IncidentRec)} {v : Loc} {D : Directory} {xs : List Point} {b : Bool}

theorem Tagged.mem {j} (chain : Tagged h vs j) (m : v ∈ vs) : v.node ∈ h := by
  obtain ⟨l,r,e⟩ := List.append_of_mem m
  obtain ⟨_,_,_,_,lk⟩ := read chain e
  exact Finmap.mem_of_lookup_eq_some lk

theorem Assets.loc (assets : Assets h vs) (m : v ∈ vs) : v.addr ∈ h := by
  obtain ⟨_,_,⟨⟨_,rd,_⟩,_⟩,_⟩ := assets _ m
  exact Finmap.mem_of_lookup_eq_some rd

theorem packet_assets (rows : PatchRows D b false xs f s)
    (acc : PatchAccess s f vs ads) (bk : Book s.heap g p ys)
    (order : ys.map Prod.fst = vs.reverse) (sp : Split g k f) :
    Assets k (packed vs ads) := by
  have sub (z) (m : z ∈ ys) : z.1 ∈ vs :=
    List.mem_reverse.mp (by rw [← order];exact List.mem_map_of_mem m)
  have base := fun z m => vacant_read acc.vacant (sub z m)
  obtain ⟨u,pre,_⟩ := rows.frame
  have old : Tagged s.heap (packed vs ads) (fun _ _ => none) := by
    obtain ⟨la,na,pa⟩ := packed_maps acc.len
    unfold Tagged
    rw [la,na,pa];exact acc.search
  intro w mw
  obtain ⟨v,mv,i,_,rfl⟩ := packed_mem mw
  obtain ⟨cache,off,out⟩ := acc.caches v mv
  have read := book_same bk cache (fun z mz e => off (e.symm ▸ List.mem_map_of_mem (sub z mz)))
  have hit : v ∈ ys.map Prod.fst := by rw [order];exact List.mem_reverse.mpr mv
  obtain ⟨⟨v',a⟩,ma,e⟩ := List.mem_map.mp hit
  change v' = v at e
  subst v'
  have fresh := book_out bk ma
  have away : a.addr ∉ f := by
    intro n
    apply fresh
    rw [pre.eq]
    exact Finmap.mem_union.mpr (.inr n)
  obtain ⟨⟨_,lk,ptr,cut⟩,rec_⟩ := bk.indexed base ma
  refine ⟨⟨_,unframe sp read out,rfl⟩,a,⟨⟨_,unframe sp lk (acc.locOut v mv),ptr,cut⟩,
    unframe sp rec_ away⟩,?_⟩
  intro q mq
  have node := old.mem mq
  obtain ⟨v,mv,_,_,rfl⟩ := packed_mem mq
  exact ⟨fun e => fresh (e.symm ▸ linked_port_live acc v mv),fun e => fresh (e.symm ▸ node)⟩

theorem packet_separate (acc : PatchAccess s f vs ads)
    {v w : Loc} (mv : v ∈ packed vs ads) (mw : w ∈ packed vs ads) : v.node ≠ w.addr := by
  obtain ⟨_,_,i,mi,rfl⟩ := packed_mem mv
  obtain ⟨q,mq,_,_,rfl⟩ := packed_mem mw
  change i ≠ q.addr
  exact fun e => (acc.nodeOut i mi).2 (e.symm ▸ List.mem_map_of_mem mq)

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow

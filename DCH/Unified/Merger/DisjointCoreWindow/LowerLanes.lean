module
public import DCH.Unified.Merger.DisjointCoreWindow.LowerQueue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

def loweredLoc (x : Data) (a : Anchors) (lo hi q : Loc) : Loc :=
  if q = a.pivot then assigned x lo a.pivot hi (lowerLoc q) else q

theorem loweredOwner (x : Data) (a : Anchors) (lo hi : Loc) :
    optPtr (assigned x lo a.pivot hi (lowerLoc a.pivot)).shortcut =
      winnerWord x lo a.pivot hi (lowerLoc a.pivot).point := by
  simp only [assigned,winnerWord,ownerWord,expectedOwnerWord]
  cases List.find? _ _ <;> rfl

theorem lower_lane_safe
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : Lowered x a lo hi (scrubIncident v (tab a.pivot)) s t w g) (d : Bool) :
    (∃ j, Tagged g ((x.lane d).map (loweredLoc x a lo hi)) j) ∧
    ∀ q ∈ x.lane d, (Live g (loweredLoc x a lo hi q) ∧ Safe x g (loweredLoc x a lo hi q)) ∧
      g.lookup q.cache = some (cached (demoted a.pivot q)) := by
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,log,idx,det,_⟩ := st.history
  have mp := inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
  obtain ⟨q,lk,rfl⟩ := post.shape
  obtain ⟨chains,_,rows⟩ := old_rows st
  let owner := winnerWord x lo a.pivot hi (lowerLoc a.pivot).point
  let rec_ := scrubIncident v (tab a.pivot)
  have diff (z : Loc) (m : z ∈ x.all) : a.pivot.addr ≠ z.node := (node_apart live.graph mp m).1
  constructor
  · apply map_lane (chains d) _ (by intro i;unfold loweredLoc;split <;> rfl)
    intro z mz l r a' b' rd
    rw [loweredHeap,Finmap.lookup_insert_of_ne _ (diff _ (inAll mz)).symm]
    unfold loweredLoc
    split
    next e =>
      subst z
      obtain rfl := Option.some.inj (lk.symm.trans rd)
      rw [lowerRows,Finmap.lookup_insert]
      congr 1;funext i;fin_cases i <;> rfl
    next ne =>
      rw [lowerRows,Finmap.lookup_insert_of_ne _ (mt (nodeInj live.graph (inAll mz) mp).mp ne),
        Finmap.lookup_insert_of_ne _ (node_apart live.graph mp (inAll mz)).2.symm,rd]
  intro z mz
  have m := inAll mz
  have off := (tag_index_off live log ((tag_incident live log m).trans_ne (by simp))).1
  have inc : (tab z).addr ≠ a.pivot.addr := fun e => off (e.symm ▸ loc_key mp)
  obtain ⟨_,index⟩ := rows z m
  have read : (loweredHeap w a rec_ q owner).lookup z.cache = some (cached (demoted a.pivot z)) := by
    rw [loweredHeap,Finmap.lookup_insert_of_ne _ (live.graph.separate mp m).1.symm,
      lowerRows,Finmap.lookup_insert_of_ne _ (node_apart live.graph m mp).2]
    unfold demoted
    split
    next e => subst z;rw [Finmap.lookup_insert]
    next ne =>
      have key := cache_key m
      rw [Finmap.lookup_insert_of_ne _ ((live.graph.separate m mp).2 ne).2]
      exact (det.same _ (lane_away live.graph _ key).1 (lane_away live.graph _ key).2).trans
        ((idx.other _ (tag_lane live log key)).trans ((log.lane live key).trans
          (live.placed.cache _ (List.mem_toFinset.mpr m))))
  have index' : IndexedLoc (loweredHeap w a rec_ q owner) (loweredLoc x a lo hi z)
      (scrubIncident v (tab z)) := by
    constructor
    · by_cases e : z = a.pivot
      · subst z
        rw [show loweredLoc x a lo hi a.pivot = assigned x lo a.pivot hi (lowerLoc a.pivot) by simp [loweredLoc]]
        refine ⟨Function.update (pinned a.row rec_) 7 owner,Finmap.lookup_insert _,rfl,?_⟩
        exact (loweredOwner ..).symm
      · rw [show loweredLoc x a lo hi z = z by simp [loweredLoc,e]]
        obtain ⟨_,rd,field,cut⟩ := index.loc
        refine ⟨_,?_,field,cut⟩
        rw [loweredHeap,lowerRows,Finmap.lookup_insert_of_ne _ ((live.graph.separate m mp).2 e).1,
          Finmap.lookup_insert_of_ne _ (node_apart live.graph m mp).1,
          Finmap.lookup_insert_of_ne _ (live.graph.separate m mp).1,rd]
    rw [loweredHeap,lowerRows,Finmap.lookup_insert_of_ne _ (show (scrubIncident v (tab z)).addr ≠
      a.pivot.addr from inc),Finmap.lookup_insert_of_ne _ (show (scrubIncident v (tab z)).addr ≠
      a.pivot.node from fun e => off (e.symm ▸ node_key mp)),Finmap.lookup_insert_of_ne _
        (show (scrubIncident v (tab z)).addr ≠ a.pivot.cache from fun e => off (e.symm ▸ cache_key mp))]
    exact index.record
  obtain ⟨_,rd,six,_⟩ := index'.loc
  have clean : Safe x (loweredHeap w a rec_ q owner) (loweredLoc x a lo hi z) :=
    old_safe live log m (by unfold loweredLoc;split <;> rfl)
      (by unfold loweredLoc;split <;> rfl) (by unfold loweredLoc;split <;> rfl) rd six
  refine ⟨⟨⟨⟨cached (demoted a.pivot z),?_,?_⟩,_,index'⟩,clean⟩,read⟩
  · rw [show (loweredLoc x a lo hi z).cache = z.cache by unfold loweredLoc;split <;> rfl]
    exact read
  unfold demoted loweredLoc;split <;> rfl

theorem lower_lane
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : Lowered x a lo hi (scrubIncident v (tab a.pivot)) s t w g) (d : Bool) :
    (∃ j, Tagged g ((x.lane d).map (loweredLoc x a lo hi)) j) ∧
    ∀ q ∈ x.lane d, Live g (loweredLoc x a lo hi q) ∧
      g.lookup q.cache = some (cached (demoted a.pivot q)) := by
  obtain ⟨path,rows⟩ := lower_lane_safe st post d
  exact ⟨path,fun z m => ⟨(rows z m).1.1,(rows z m).2⟩⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow

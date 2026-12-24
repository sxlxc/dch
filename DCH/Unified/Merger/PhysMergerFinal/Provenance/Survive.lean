module
public import DCH.Unified.Merger.PhysMergerFinal.Provenance.Splice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront.Lineage
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
open PointerBridgeSearch TaggedBridgeSearch
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : Full}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d dir : Bool} {v z : Loc} {o : OwnerRec} {i j : ℕ} {row : Row}

theorem erased
    (out : GuardedEdit root I J K G u u' b false p xs h f s t owned ext x data a lo hi rows l r vs)
    (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (bl : Blanked ext k (damageMask x a.pivot false tab ws))
    (same : ∀ i, archiveOff x root i → OffIndex x tab i → dst.lookup i = k.lookup i)
    (post : PostSlab root I J K G u b false p xs h f (low mid) owned before x a lo hi rows l r)
    (change : guardChange x a lo hi false xs before ext root vs)
    (snap : Snapshot x lo a.pivot hi root ws)
    (edit : PerturbedEdit I K b p xs J G false)
    (cur : v ∈ data.lane d) : Safe x lo a.pivot hi d dst v := by
  have ch := change
  rw [guardChange,ite_eq_right (by decide),(post.plan edit).side] at ch
  obtain ⟨patch,g',idx,e,m,step,dis,cells,eq,_,ready,ends⟩ := ch
  have reduce := out.reduced live ov bl same post change edit eq d
  have join := post.join step cells dis ready ends
  obtain ⟨pre,tail,span,now⟩ := out.model.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  by_cases new : v ∈ vs
  · exact new_point join reduce cur new
  have past : v ∈ x.lane d ∧ v ≠ a.pivot := by
    by_cases side : d = b
    · subst d
      rw [now] at cur
      have mv : v ∈ (pre ++ [lo]) ++ hi :: tail := by
        simp only [List.mem_append,new,or_false] at cur ⊢
        exact cur
      exact ⟨(by simp [span];simp at mv;tauto),(mem_remaining.mp (outside_span live.graph span mv)).2⟩
    have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    subst d
    rw [out.model.other] at cur
    exact ⟨cur,fun e => side ((lane_side live.graph (e ▸ cur : a.pivot ∈ x.lane (!b))).symm.trans
      (lane_side live.graph mp))⟩
  exact surviving join reduce post.logical (post.tagged d) snap live.graph (inAll mp) cur past.1 past.2

theorem lowered_source
    (out : GuardedEdit root I J K G u u' b true p xs h f s t owned ext x data a lo hi rows l r vs)
    (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (bl : Blanked ext k (damageMask x a.pivot true tab ws))
    (same : ∀ i, archiveOff x root i → OffIndex x tab i → dst.lookup i = k.lookup i)
    (post : PostSlab root I J K G u b true p xs h f (low mid) owned before x a lo hi rows l r)
    (change : guardChange x a lo hi true xs before ext root vs)
    (snap : Snapshot x lo a.pivot hi root ws)
    (edit : PerturbedEdit I K b p xs J G true)
    (cur : v ∈ data.lane d) : Safe x lo a.pivot hi d dst v := by
  have ch := change
  rw [guardChange,ite_eq_left rfl] at ch
  obtain ⟨l₀,c,n,dst₀,rd,rfl,drop,eq⟩ := ch
  have reduce := out.reduced live ov bl same post change edit eq d
  obtain ⟨pre,tail,span,now⟩ := out.model.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  have past : (v = single x a lo hi ∧ d = b) ∨ (v ∈ x.lane d ∧ v ≠ a.pivot) := by
    by_cases side : d = b
    · subst d
      by_cases new : v = single x a lo hi
      · exact .inl ⟨new,rfl⟩
      rw [now] at cur
      have mv : v ∈ (pre ++ [lo]) ++ hi :: tail := by simp [new] at cur ⊢;exact cur
      exact .inr ⟨(by simp [span];simp at mv;tauto),(mem_remaining.mp (outside_span live.graph span mv)).2⟩
    have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    subst d
    have m := cur
    rw [out.model.other] at m
    exact .inr ⟨m,fun e => side ((lane_side live.graph (e ▸ m : a.pivot ∈ x.lane (!b))).symm.trans
      (lane_side live.graph mp))⟩
  rcases past with ⟨rfl,rfl⟩|⟨m,ne⟩
  · obtain ⟨l,r,eq⟩ := List.append_of_mem mp
    obtain ⟨u,w,_,_,old⟩ := TaggedLane.read (post.tagged _) eq
    obtain rfl := Option.some.inj (rd.nodeRead.symm.trans old)
    have off := node_apart live.graph (inAll mp) (inAll mp)
    have link : dst₀.lookup a.pivot.node =
        some (searchRow (single x a lo hi) (TaggedLane.before l) (after r) u w) := by
      rw [drop.lane_lookup live.graph (node_key (inAll mp)),lowered,flipHeap,
        Finmap.lookup_insert_of_ne _ off.1.symm,Finmap.lookup_insert]
      congr 1
      funext i;fin_cases i <;> rfl
    exact shifted post.logical (post.tagged _) snap mp (.inl rfl) old
      (reduce _ cur _ _ _ _ link) rfl (.inr rfl)
  obtain ⟨l,r,eq⟩ := List.append_of_mem m
  obtain ⟨_,_,_,_,old⟩ := TaggedLane.read (post.tagged _) eq
  have off := node_apart live.graph (inAll mp) (inAll m)
  have link : dst₀.lookup v.node = before.lookup v.node := by
    rw [drop.lane_lookup live.graph (node_key (inAll m)),lowered,flipHeap,
      Finmap.lookup_insert_of_ne _ off.1.symm,
      Finmap.lookup_insert_of_ne _ (mt (nodeInj live.graph (inAll m) (inAll mp)).mp ne),
      Finmap.lookup_insert_of_ne _ off.2.symm]
  exact shifted post.logical (post.tagged _) snap m (.inl rfl) old
    (reduce _ cur _ _ _ _ (link.trans old)) rfl (.inl rfl)

theorem safe {s t : FrontMem}
    (out : OwnerEdit root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)
    (edit : PerturbedEdit I K b p xs J G flip)
    (cur : v ∈ data.lane d) : Safe x lo a.pivot hi d ext v := by
  obtain ⟨v,g,row,w,tab,y,guard,snap,bl,wash,log,regs,base,old,live,ov,idx⟩ := out.trace
  obtain ⟨mid,before,post,change⟩ := guard.slab
  have same : ∀ i, archiveOff x root i → OffIndex x tab i → ext.lookup i = w.lookup i :=
    fun i off no => (log.same i off.1 off.2).trans (wash _ no)
  cases flip
  · exact erased guard live ov bl same post change snap edit cur
  exact lowered_source guard live ov bl same post change snap edit cur

end DCH.Unified.Merger.SpineFront.Lineage

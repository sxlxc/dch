module
public import DCH.Unified.Merger.SpineFront.GuardPins
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {root : ℕ} {x : Data} {base g h : Heap} {d b : Bool} {c z : Cut} {gone : Finset Cut}
  {i : ℕ} {v w : Loc}

theorem cut_off (graph : Graph x root base)
    (mc : c ∈ x.cuts d) (mz : z ∈ x.cuts b) (ne : c ≠ z) : c.ids.Disjoint z.ids := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp graph.unique).2).1).2.1
  obtain ⟨j,lj,ej⟩ := List.mem_iff_getElem.mp (Cut.both mc)
  obtain ⟨l,ll,el⟩ := List.mem_iff_getElem.mp (Cut.both mz)
  have pw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp nd).2
  rcases lt_trichotomy j l with lt|eq|lt
  · have dis := pw j l lj ll lt
    rwa [ej,el] at dis
  · subst l;exact (ne (ej.symm.trans el)).elim
  have dis := pw l j ll lj lt
  rw [ej,el] at dis
  exact dis.symm

theorem DroppedCut.pins (graph : Graph x root base) (change : DroppedCut root x b gone h g)
    (mc : c ∈ retainedCuts x b gone d) (row : PinnedRow h c v w) : PinnedRow g c v w := by
  rcases change with ⟨_,rfl⟩|⟨z,pre,tail,span,rfl,rfl⟩
  · exact row
  obtain ⟨old,safe⟩ := retained_mem.mp mc
  have mz : z ∈ x.cuts b := by simp [span]
  have away := cut_off graph old mz (by
    rintro rfl
    exact safe (cut_side graph old (List.mem_map_of_mem mz)) (by simp))
  have nr {i} (m : i ∈ c.ids) : i ≠ root := fun e =>
    (List.nodup_cons.mp graph.unique).1 (e ▸ List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Cut.both old,m⟩)))
  let p := (pre.map Cut.addr).getLast?
  let q := (tail.map Cut.addr).head?
  have same {i} (m : i ∈ c.ids) :
      (CutList.drop h root b pre z tail).lookup i =
        (updField (bypassCut h root b p q) q 7 (optPtr p)).lookup i := by
    have n : i ∉ z.ids := fun e => away m e
    simp [Cut.ids] at n
    rw [CutList.drop,unlinkedCut,erasedHead,Finmap.lookup_erase_ne n.2.2,
      Finmap.lookup_erase_ne n.2.1,Finmap.lookup_erase_ne n.1]
  have point {i} (m : i ∈ c.ids) (ne : i ≠ c.addr) :
      (CutList.drop h root b pre z tail).lookup i = h.lookup i := by
    have miss : i ∉ (x.cuts b).map Cut.addr := by
      intro hit
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp hit
      exact cut_off graph old mu (fun e => ne (by rw [e])) m List.mem_cons_self
    rw [span,List.map_append,List.map_cons] at miss
    rw [same m,updField_lookup_ne _ _ (fun e => miss (List.mem_append_right _
      (.tail _ (List.mem_of_head? e))))]
    cases ep : p

    · exact updField_lookup_ne _ _ (mt Option.some.inj (nr m).symm)
    next j => exact updField_lookup_ne _ _ (mt Option.some.inj (fun e =>
      miss (List.mem_append_left _ (e ▸ List.mem_of_getLast? ep))))
  obtain ⟨⟨l,r⟩,head,rd,one,two,west,east⟩ := row
  have nd := graph.cut_unique old
  simp [Cut.ids] at nd
  refine ⟨⟨(point (by simp [Cut.ids]) (Ne.symm nd.1.1)).trans l,
    (point (by simp [Cut.ids]) (Ne.symm nd.1.2)).trans r⟩,?_⟩
  have first : ∃ row, (bypassCut h root b p q).lookup c.addr = some row ∧
      ∀ j : Fin 10, j ≠ 2 → row j = head j := by
    cases ep : p

    · exact ⟨_,(updField_lookup_ne _ _ (mt Option.some.inj
        (nr List.mem_cons_self).symm)).trans rd,fun _ _ => rfl⟩
    next i =>
      obtain ⟨_,lk,eq⟩ := read_update rd (some i) 2 (optPtr q)
      exact ⟨_,lk,fun j ne => by simp [eq,ne]⟩
  obtain ⟨_,lk,eq⟩ := first
  obtain ⟨_,out,read⟩ := read_update lk q 7 (optPtr p)
  exact ⟨_,(same List.mem_cons_self).trans out,by simp +decide [read,eq,one,two,west,east]⟩

theorem DroppedCut.retarget_pins (graph : Graph x root base)
    (change : DroppedCut root x b gone h g) (mc : c ∈ retainedCuts x b gone d)
    (lo pivot hi west east : Loc)
    (off : ∀ i ∈ [c.left.cache,c.right.cache],
      guardTarget pivot lo ≠ some i ∧ guardTarget pivot hi ≠ some i)
    (before : PinnedRow h c v w)
    {v' w' : Loc}
    (after_ : PinnedRow (retarget h lo pivot hi west.cache east.cache) c v' w') :
    PinnedRow (retarget g lo pivot hi west.cache east.cache) c v' w' := by
  obtain ⟨⟨dl,dr⟩,a,rd,al,ar,aw,ae⟩ := change.pins graph mc before
  obtain ⟨_,q,lk,_,_,wl,wr⟩ := before
  obtain ⟨z,read,_,_,_,outW,outE⟩ := retarget_read lk lo pivot hi west east
  obtain ⟨_,u,look,_,_,wantW,wantE⟩ := after_
  obtain rfl := Option.some.inj (read.symm.trans look)
  obtain ⟨a',rd',l',r',_,w',e'⟩ := retarget_read rd lo pivot hi west east
  have keep (i) (m : i ∈ [c.left.cache,c.right.cache]) :
      (retarget g lo pivot hi west.cache east.cache).lookup i = g.lookup i := by
    rw [retarget,updField_lookup_ne _ _ (off i m).1,updField_lookup_ne _ _ (off i m).2]
  refine ⟨⟨(keep _ (by simp)).trans dl,(keep _ (by simp)).trans dr⟩,
    a',rd',l'.trans al,r'.trans ar,?_,?_⟩
  · rw [w',aw,←wl,←outW]
    exact wantW
  rw [e',ae,←wr,←outE]
  exact wantE

theorem PostSlab.guard_target_live {I J : Inputs} {K G : Finset Point} {u : Name}
    {flip : Bool} {p : Point} {xs : List Point} {f owned ext : Heap} {s : ArchivePath.State}
    {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
    (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
    (drop : DroppedCut root x b (obsolete x b a lo hi flip xs) ext g)
    {v : Loc} (mv : v ∈ [lo,a.pivot,hi]) {i : ℕ} (hit : i ∈ guardTarget a.pivot v) : i ∈ g := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  have e := guardTarget_eq_some.mp hit
  obtain ⟨c,mc,rfl⟩ := SpineCore.Init.Ends.target live.graph (anchor_lane post.near mv) e.2
  have retained : c ∈ retainedCuts x b (obsolete x b a lo hi flip xs) b := retained_mem.mpr ⟨mc,fun _ dead => e.1 (obsolete_owner dead)⟩
  obtain ⟨v,w,_,_,lk,l,r⟩ := post.exterior.cuts b c mc
  obtain ⟨defs,q,rd,left,right⟩ := post.definitions mc
  cases Option.some.inj (lk.symm.trans rd)
  obtain ⟨_,_,out,_⟩ := drop.pins live.graph retained ⟨defs,_,rd,left,right,l,r⟩
  exact Finmap.mem_of_lookup_eq_some out

end DCH.Unified.Merger.SpineFront

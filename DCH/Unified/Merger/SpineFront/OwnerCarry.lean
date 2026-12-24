module
public import DCH.Unified.Merger.SpineFront.OwnerSnapshot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

variable {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)

theorem DroppedCut.carry {i} {gone : Finset Cut} (step : DroppedCut root x b gone ext dst)
    (off : i ∉ cutKeys x) {row : Row} (lk : ext.lookup i = some row) :
    ∃ q, dst.lookup i = some q ∧ q 4 = row 4 ∧ q 5 = row 5 ∧ (i ≠ root → q = row) := by
  by_cases ne : i ≠ root
  · exact ⟨_,(step.same ne off).trans lk,rfl,rfl,fun _ => rfl⟩
  rcases step with ⟨_,rfl⟩|⟨c,pre,tail,span,_,rfl⟩
  · exact ⟨_,lk,rfl,rfl,fun _ => rfl⟩
  have miss : i ∉ c.ids := fun m => off (List.mem_flatMap.mpr
    ⟨_,Cut.both (show c ∈ x.cuts b by simp [span]),m⟩)
  simp [Cut.ids] at miss
  rw [CutList.drop,unlinkedCut,erasedHead,Finmap.lookup_erase_ne miss.2.2,
    Finmap.lookup_erase_ne miss.2.1,Finmap.lookup_erase_ne miss.1]
  have mid : ∃ q, (bypassCut ext root b (pre.map Cut.addr).getLast? (tail.map Cut.addr).head?).lookup i =
      some q ∧ q 4 = row 4 ∧ q 5 = row 5 := by
    unfold bypassCut
    split
    · obtain ⟨_,rd,bits⟩ := read_update lk (some root) (cutHeadField b) (front (tail.map Cut.addr))
      exact ⟨_,rd,by cases b <;> simp +decide [bits]⟩
    next j _ =>
      obtain ⟨_,rd,bits⟩ := read_update lk (some j) 2 (front (tail.map Cut.addr))
      exact ⟨_,rd,by simp +decide [bits]⟩
  obtain ⟨_,rd,e,f⟩ := mid
  obtain ⟨_,out,bits⟩ := read_update rd (tail.map Cut.addr).head? 7 (optPtr (pre.map Cut.addr).getLast?)
  exact ⟨_,out,by simp +decide [bits,e,f,ne]⟩

include post change
theorem PostSlab.carry (edit : PerturbedEdit I K b p xs J G flip)
    {i} (m : i = root ∨ i ∈ x.both.flatMap SiteData.ids) {row : Row} (lk : ext.lookup i = some row) :
    ∃ q, dst.lookup i = some q ∧ q 4 = row 4 ∧ q 5 = row 5 ∧ (i ≠ root → q = row) := by
  obtain ⟨base,_,tab,live,ov⟩ := post.input
  obtain ⟨diff,nd⟩ := List.nodup_cons.mp live.graph.unique
  have off : i ∉ laneIds x ++ cutKeys x := by
    rcases m with rfl|hit
    · exact fun n => diff (List.mem_append_left _ n)
    exact fun n => (List.nodup_append.mp nd).2.2 _ n _ hit rfl
  have away {j} (mem : j ∈ laneIds x) : i ≠ j := fun e => off (List.mem_append_left _ (e ▸ mem))
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have before : i ∈ base := by
    rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    exact List.mem_cons.mpr (m.imp_right (List.mem_append_right _))
  have no {v} (mv : v ∈ [lo,a.pivot,hi]) : v.shortcut ≠ some i := by
    intro e
    obtain ⟨c,mc,addr⟩ := List.mem_map.mp
      (live.graph.shortcut _ (inAll (anchor_lane post.near mv)) i e)
    exact off (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Cut.both mc,addr ▸ List.mem_cons_self⟩))
  have same (k : Heap) : (Passage.complete k lo a.pivot hi vs).lookup i = k.lookup i := by
    rw [Passage.complete,Passage.patch_ne (no (v:=a.pivot) (by simp))]
    unfold repaired retarget
    rw [updField_lookup_ne _ _ (fun e => no (v:=lo) (by simp) (guardTarget_eq_some.mp e).2),
      updField_lookup_ne _ _ (fun e => no (v:=hi) (by simp) (guardTarget_eq_some.mp e).2)]
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨patch,g,idx,e,m,step,dis,cells,rfl,_,ready,ends⟩ := change
    obtain ⟨q,rd,four,five,rest⟩ := step.carry (fun n => off (List.mem_append_right _ n)) lk
    have ni : i ≠ idx.addr := by
      rw [post.idx_addr step cells live ov]
      exact fun e => live.placed.fresh _ (List.mem_toFinset.mpr mp) (e ▸ before)
    have avoid {z : Loc} (mz : z ∈ [lo,a.pivot,hi]) : Avoids i (pins z) :=
      ⟨away (loc_key (inAll (anchor_lane post.near mz))),away (node_key (inAll (anchor_lane post.near mz)))⟩
    have free : i ∉ patch := fun hit => dis _ hit (Finmap.mem_of_lookup_eq_some rd)
    have fresh (z) (mz : z ∈ vs) : Avoids i (pins z) :=
      avoid_live free ⟨ready.assets.loc mz,ready.tagged.mem mz⟩
    rw [same,spliced,(caps ends).away (avoid (z:=lo) (by simp)) (avoid (z:=hi) (by simp)) fresh,
      Finmap.lookup_union_right free,stripped,Anchors.rest,Finmap.lookup_erase_ne (away (loc_key mp)),
      Finmap.lookup_erase_ne (away (cache_key mp)),Finmap.lookup_erase_ne (away (node_key mp)),
      Finmap.lookup_erase_ne ni]
    exact ⟨_,rd,four,five,rest⟩
  rw [ite_eq_left rfl] at change
  obtain ⟨l,c,n,g,_,rfl,drop,rfl⟩ := change
  have old : (lowered ext x a lo hi l c n).lookup i = some row := by
    rw [lowered,flipHeap,Finmap.lookup_insert_of_ne _ (away (loc_key mp)),
      Finmap.lookup_insert_of_ne _ (away (node_key mp)),Finmap.lookup_insert_of_ne _ (away (cache_key mp))]
    exact lk
  rw [same]
  exact drop.carry (fun n => off (List.mem_append_right _ n)) old

end DCH.Unified.Merger.SpineFront

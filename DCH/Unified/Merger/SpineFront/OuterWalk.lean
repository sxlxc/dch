module
public import DCH.Unified.Merger.SpineFront.SearchLanes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : FrontMem}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : OwnerEdit root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)
def OwnerRows (x : Data) (h ext : Heap) (lo p hi : Loc) :=
  ∀ z ∈ x.both, ∀ o ∈ z.owner, o ∉ damageOwners x lo p hi → ext.lookup o.addr = h.lookup o.addr

include out
theorem OwnerEdit.outer (edit : PerturbedEdit I K b p xs J G flip) :
    line ext (l ++ r) ∧ OwnerRows x h ext lo a.pivot hi := by
  obtain ⟨v,g,row,w,tab,y,guard,snap,bl,wash,log,regs,base,old,live,ov,idx⟩ := out.trace
  obtain ⟨mid,before,post,change⟩ := guard.slab
  obtain ⟨k,tr,free⟩ := log.trace
  have top {i} (m : i ∈ x.both.flatMap SiteData.ids) : i ≠ root :=
    fun e => (List.nodup_cons.mp live.graph.unique).1 (List.mem_append_right _ (e ▸ m))
  have read {i q} (m : i ∈ x.both.flatMap SiteData.ids) (rd : before.lookup i = some q) :
      y.lookup i = some q := by
    obtain ⟨_,lk,_,_,eq⟩ := post.carry change edit (.inr m) rd
    rw [wash _ (fun v mv e => (writes_off live (i:=i) (j:=0) ⟨v,mv,.inr ⟨e,by decide⟩⟩).1.2 m),
      bl.same (fun _ hit => (writes_off live (reaches live.graph hit)).1.2 m),lk,eq (top m)]
  have keep {z} (mz : z ∈ x.both) (safe : ∀ o ∈ z.owner, o ∉ damageOwners x lo a.pivot hi)
      {i} (n : i ∈ z.ids) : ext.lookup i = k.lookup i := by
    rw [free.other _ (snap.untouched live.graph mz safe n),
      Finmap.lookup_insert_of_ne _ (top (List.mem_flatMap.mpr ⟨_,mz,n⟩))]
  have cells {i} (m : i ∈ l ++ r) : i ∈ x.both.flatMap SiteData.ids ∧
      ext.lookup i = k.lookup i := by
    have mem : i ∈ addresses x := by rw [post.interval];simp at m ⊢;tauto
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mem
    have n : z ∈ History.plain x z.polarity := by rw [←ov.streams];simp [mz]
    have own := Option.isNone_iff_eq_none.mp (List.mem_filter.mp n).2
    have hit := in_archive ov mz
    have key : z.addr ∈ z.ids := by simp [SiteData.ids]
    exact ⟨List.mem_flatMap.mpr ⟨_,hit,key⟩,keep hit (by simp [own]) key⟩
  have path : line y (l ++ r) :=
    ⟨post.exterior.spineLive.1.move fun i m _ rd => ⟨_,read (cells m).1 rd,rfl⟩,
     post.exterior.spineLive.2.move fun i m _ rd => ⟨_,read (cells (List.mem_reverse.mp m)).1 rd,rfl⟩⟩
  have after := trail_line tr path
  refine ⟨⟨after.1.move fun i m _ rd => ⟨_,(cells m).2.trans rd,rfl⟩,
    after.2.move fun i m _ rd => ⟨_,(cells (List.mem_reverse.mp m)).2.trans rd,rfl⟩⟩,?_⟩
  intro z mz o own safe
  change z.owner = some o at own
  have key : o.addr ∈ z.ids := by simp [SiteData.ids,own]
  have off : o.addr ∉ both (outside (archives x) (ids rows)) := by
    intro m
    obtain ⟨d,md⟩ := member_iff.mp m
    obtain ⟨y,my,e⟩ := List.mem_map.mp ((Extract.exterior ..).mp md).1
    obtain ⟨_,_,lk⟩ := (Scrubbing.site_old live.graph (both_mem my)).1
    rw [e,(owner_access live.graph mz own).2.1] at lk
    have diff := congrFun (Option.some.inj lk) 6
    contradiction
  obtain ⟨q,lk,_⟩ := (post.owner_box mz own).control
  rw [keep mz (by simpa [own] using safe) key,tr.same _ off,←post.exterior.owner z mz o own,lk]
  exact read (List.mem_flatMap.mpr ⟨_,mz,key⟩) lk

end DCH.Unified.Merger.SpineFront

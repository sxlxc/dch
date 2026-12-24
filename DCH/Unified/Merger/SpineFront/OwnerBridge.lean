module
public import DCH.Unified.Merger.SpineFront.OwnerCarry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath Crossing
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

variable {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)

structure ArchiveState (x : Data) (root : ℕ) (h : Heap) (xs : List ℕ) : Prop where
  chains : Chains h (outside (archives x) xs)
  header : ∃ row, h.lookup root = some row ∧
    row 4 = front (outside (archives x) xs false) ∧ row 5 = front (outside (archives x) xs true)
  stock : ∀ z ∈ x.both, ∀ o, z.owner = some o → Box x z o h

variable {k : Heap} {ys : List ℕ}

theorem ArchiveState.move (stock : ArchiveState x root ext ys) {base : Heap}
    (graph : Graph x root base)
    (carry : ∀ i, i = root ∨ i ∈ x.both.flatMap SiteData.ids → ∀ row, ext.lookup i = some row →
      ∃ q, k.lookup i = some q ∧ q 4 = row 4 ∧ q 5 = row 5 ∧ (i ≠ root → q = row)) :
    ArchiveState x root k ys := by
  have transfer {i} (m : i ∈ x.both.flatMap SiteData.ids) {row} (lk : ext.lookup i = some row) :
      k.lookup i = some row := by
    obtain ⟨_,rd,_,_,same⟩ := carry _ (.inr m) _ lk
    rw [rd,same (fun e => (List.nodup_cons.mp graph.unique).1 (List.mem_append_right _ (e ▸ m)))]
  have lnk (d i) (m : i ∈ outside (archives x) ys d) : i ∈ x.both.flatMap SiteData.ids := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp ((Extract.exterior ..).mp m).1
    exact List.mem_flatMap.mpr ⟨z,both_mem mz,by simp [SiteData.ids]⟩
  obtain ⟨chains,⟨row,lk,lf,rt⟩,boxes⟩ := stock
  obtain ⟨_,hd,l,r,_⟩ := carry _ (.inl rfl) _ lk
  refine ⟨⟨fun d => ?_,chains.unique⟩,⟨_,hd,l.trans lf,r.trans rt⟩,?_⟩
  · exact ⟨(chains.path d).1.move fun i m _ rd => ⟨_,transfer (lnk d i m) rd,rfl⟩,
      (chains.path d).2.move fun i m _ rd => ⟨_,transfer (lnk d i (List.mem_reverse.mp m)) rd,rfl⟩⟩
  intro z mz o own
  have box := boxes z mz o own
  have mem (i) (m : i ∈ z.ids) := List.mem_flatMap.mpr
    (show ∃ y ∈ x.both, i ∈ y.ids from ⟨z,mz,m⟩)
  apply box.move
  · obtain ⟨_,rd,rest⟩ := box.sealedRow
    exact ⟨_,transfer (mem _ (by simp [SiteData.ids])) rd,rest⟩
  intro i m
  have pos : i ∈ z.ids := (split_keys z).mem_iff.mpr (by
    simp only [controlKeys,own,Option.map_some,Option.toList_some,List.cons_append,List.nil_append]
    exact .tail _ m)
  obtain ⟨_,frag,_⟩ := (box.build (site_unique graph mz).1).parts
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp ((frag.mem _).mpr pos)
  exact (transfer (mem i pos) (frag.read _ _ rd)).trans (frag.read _ _ rd).symm

include post change
theorem PostSlab.archives_after (edit : PerturbedEdit I K b p xs J G flip) :
    ArchiveState x root dst (ids rows) := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  have stock : ArchiveState x root ext (ids rows) :=
    ⟨post.exterior.archivesLive,⟨_,post.exterior.header,rfl,rfl⟩,fun _ m _ n => post.owner_box m n⟩
  exact stock.move live.graph fun _ m _ rd => post.carry change edit m rd

theorem PostSlab.dispose {v : State} {frame : Heap}
    (edit : PerturbedEdit I K b p xs J G flip) (snap : Snapshot x lo a.pivot hi root v.reg)
    (sp : Split v.heap dst frame) :
    ∃ t k row, removeOwners.Runs v t ownerTime v.size ∧ Split t.heap k frame ∧
      RemovedSites x root row dst k (outside (archives x) (ids rows)) (Crossing.slots.map v.reg) := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨chains,⟨q,hdr,lf,rt⟩,stock⟩ := post.archives_after change edit
  have sub : both (outside (archives x) (ids rows)) ⊆ both (archives x) := by
    intro i m
    obtain ⟨d,n⟩ := member_iff.mp m
    exact member_iff.mpr ⟨_,((Extract.exterior ..).mp n).1⟩
  obtain ⟨t,k,run,part,log⟩ := removeOwners_runs live.graph chains sub sp hdr lf rt snap.top (by
    intro j m
    rcases snap.inputs j m with nil|⟨i,ptr⟩
    · exact .inl nil
    obtain ⟨z,mz,o,own,_,rfl⟩ := ownerSites_iff.mp ((snap.image i).mp (List.mem_map.mpr ⟨j,m,ptr⟩))
    exact .inr ⟨_,mz,ptr,(post.owner_outside mz own).1,_,stock _ mz _ own⟩)
  exact ⟨_,_,_,run,part,log⟩

end DCH.Unified.Merger.SpineFront

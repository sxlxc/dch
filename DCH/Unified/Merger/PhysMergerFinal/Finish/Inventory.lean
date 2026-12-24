module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Publication
import Mathlib.Tactic

/-! Recover both archive links on a completed join directly from the
inventory of its published rows. This needs no model of the new hull. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open SpineCore.Init ArchivePath
open TieBookWrapper (Row)
set_option maxRecDepth 4096

theorem line_ports {h g : Heap} {xs : List ℕ} (left : Extract.line h xs)
    (right : Extract.line g xs) : Ports h g xs := by
  intro i m a lk
  obtain ⟨b,rd⟩ := Finmap.mem_iff.mp (right.1.member m)
  have field {j : Fin 10} {ys : List ℕ} (one : Walk h j ys) (two : Walk g j ys)
      (hit : i ∈ ys) : b j = a j := by
    obtain ⟨l,r,e⟩ := List.append_of_mem hit
    rw [e] at one two
    obtain ⟨_,old,src⟩ := one.head
    obtain ⟨_,new,dst⟩ := two.head
    obtain rfl := Option.some.inj (lk.symm.trans old)
    obtain rfl := Option.some.inj (rd.symm.trans new)
    exact dst.trans src.symm
  exact ⟨b,rd,field left.2 right.2 (List.mem_reverse.mpr m),field left.1 right.1 m⟩

theorem inventory_ports {x : Data} {p : Plan} {w : SpineBack.Window}
    {tab : IncidentTable} {base placed core H f : Heap} {v : TieBookWrapper.Data}
    {ps : List Point} {qs rs}
    (safe : SiteFrame p w.ids) (joined : Joined p qs rs H) (part : Partition p H core f)
    (sk : Skeleton x p.hull v ps base)
    (placement : Placement base placed x.all.toFinset tab)
    (mask : Mask placed (w.clean core) (schedule x))
    (order : spine x = w.sites.full) (sub : w.touched ⊆ x.all) :
    Ports p.frame (w.clean core) w.ids := by
  have sites (i) (m : i ∈ w.ids) : i ∈ x.both.flatMap SiteData.ids := by
    have eq : (spine x).map SiteData.addr = w.ids := by
      simp only [order,Slice.full,List.map_append,Window.ids,Window.left,Window.fresh,Window.right]
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp (eq.symm ▸ m : i ∈ (spine x).map SiteData.addr)
    exact Pin.site_mem mem
  have live (i) (m : i ∈ w.ids) : i ∈ core := by
    have body : i ∈ x.bodyIds := List.mem_append_right _ (sites i m)
    have key : i ∈ base.erase p.hull.root := by
      rw [← Finmap.mem_keys,sk.inv.keys,List.mem_toFinset]
      exact body
    rw [←Finmap.mem_keys,←Wipe.keys (vs:=w.touched),←Window.clean,mask.keys]
    exact Finmap.mem_keys.mpr (placement.old (Finmap.mem_erase.mp key).2)
  apply (safe.ports joined part live).through _ (List.Subset.refl _)
  intro i m row lk
  have off : i ∉ w.touched.map Loc.cache := by
    intro hit
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hit
    have n := List.mem_append_left (x.all.map Loc.node)
      (List.mem_append_right (x.all.map Loc.addr) (List.mem_map_of_mem (f:=Loc.cache) (sub mem)))
    exact (List.nodup_append.mp sk.inv.simple).2.2 _ (List.mem_append_left _ n) _ (sites _ m) rfl
  exact ⟨_,(Wipe.off off).trans lk,rfl,rfl⟩


end DCH.Unified.Merger.PhysMergerFinal.Finish

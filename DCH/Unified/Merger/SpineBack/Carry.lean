module
public import DCH.Unified.Merger.SpineBack.SiteFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open DisjointCoreBack DisjointCoreFront Extract
variable {x : Data} {g h placed base H f : Heap} {z : Hull.Window}
  {v : TieBookWrapper.Data} {xs : List Point} {p : Plan} {w : Window} {r : ℕ}
  {tab : IncidentTable} {τ : Params} {A I : Inputs} {c : Columns}

def Window.ids (w : Window) := w.left ++ (w.fresh ++ w.right)

theorem Ports.through {ls all : List ℕ} (a : Ports g h ls) (b : Ports h f all)
    (sub : ls ⊆ all) : Ports g f ls := by
  intro i n row lk
  obtain ⟨_,rd,u,v⟩ := a _ n _ lk
  obtain ⟨_,at_,x,y⟩ := b _ (sub n) _ rd
  exact ⟨_,at_,x.trans u,y.trans v⟩

theorem carry {qs rs} (safe : SiteFrame p w.ids) (a : Joined p qs rs H)
    (part : Partition p H h f) (sk : Skeleton x z v xs base)
    (mask : Mask placed (w.clean h) (schedule x))
    (live : LiveGraph x r g (z.heap v xs placed) tab) (m : Cross.Model τ A I x c)
    (order : spine x = w.sites.full) (sub : w.touched ⊆ x.all) :
    Ports p.frame (w.clean h) w.ids := by
  have eq : addresses x = w.ids := by
    simp only [addresses,order,Slice.full,List.map_append,Window.ids,Window.left,Window.fresh,Window.right]
  have key (i) (n : i ∈ w.ids) : i ∈ h := by
    rw [←eq] at n
    have k := (permits live m i n i rfl).1.mem
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp k)
    rw [hullKeep sk (areaSite n)] at lk
    rw [←Finmap.mem_keys,←Wipe.keys (vs:=w.touched),←Window.clean,mask.keys]
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  apply (safe.ports a part key).through _ (List.Subset.refl _)
  intro i n row lk
  have off : i ∉ w.touched.map Loc.cache := by
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (eq.symm ▸ n : i ∈ addresses x)
    rintro hit
    obtain ⟨v,mv,e⟩ := List.mem_map.mp hit
    exact (Pin.away live.graph (sub mv)).2.2 (e.symm ▸ Pin.site_mem mu)
  exact ⟨_,(Wipe.off off).trans lk,rfl,rfl⟩

end DCH.Unified.Merger.SpineBack

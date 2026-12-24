module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinIncoming
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinOverlay
import Mathlib.Tactic

/-! Paths, owners and chord endpoints live outside the cache rows, so replacing pins preserves all of them. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinCourse
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}

open GraphRows
variable {w : SpineBack.Window} {tab : IncidentTable} {I : Inputs} {G : Finset Point}
  {row : Row} {t : Params} {cols : Columns}



variable {g : Heap} {i : ℕ} {ns : List ℕ}

structure Circuit (x : Data) (h : Heap) (w : SpineBack.Window) : Prop where
  plain : ∀ z ∈ x.both, z.owner = none → z.addr ∈ w.left ++ w.right ∨ z.addr ∈ w.fresh
  west : Extract.line h (w.left ++ w.right)
  fresh : Extract.line h w.fresh
  owner : ∀ o ∈ DisjointCoreFront.owners x, ∀ row, h.lookup o.addr = some row →
    Pointer (row 6) ∧ Pointer (row 7)
  cut : CutEndpoints x h

theorem Circuit.ports (c : Circuit x h w) (raw : Raw x r tab h) (support : Supported x I G h) :
    Ports x h w := ⟨c.plain,c.west,c.fresh,c.owner,c.cut,caches raw support⟩

theorem site_stable (nd : x.bodyIds.Nodup) (p : PinsOnly x h g)
    (m : i ∈ x.both.flatMap SiteData.ids) : g.lookup i = h.lookup i := by
  apply p.off
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  exact fun e => nd.2.2 _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ e))) _ m rfl

theorem owner_stable (nd : x.bodyIds.Nodup) (p : PinsOnly x h g)
    {o : OwnerRec} (m : o ∈ DisjointCoreFront.owners x) : g.lookup o.addr = h.lookup o.addr := by
  obtain ⟨z,mz,eq⟩ := List.mem_filterMap.mp m
  exact site_stable nd p (List.mem_flatMap.mpr ⟨z,mz,by simp [SiteData.ids,eq]⟩)

theorem line_stable (nd : x.bodyIds.Nodup) (p : PinsOnly x h g)
    (sub : ns ⊆ x.both.map SiteData.addr) (line : Extract.line h ns) :
    Extract.line g ns := by
  have eq : ∀ i ∈ ns, g.lookup i = h.lookup i := by
    intro i mi
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp (sub mi)
    exact site_stable nd p (List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self⟩)
  exact ⟨line.1.move fun i mi q lk => ⟨_,(eq _ mi).trans lk,rfl⟩,
    line.2.move fun i mi q lk => ⟨_,(eq _ (List.mem_reverse.mp mi)).trans lk,rfl⟩⟩

theorem Circuit.move_on (c : Circuit x h w) (sub : w.sites.full ⊆ x.both)
    (nd : x.bodyIds.Nodup) (p : PinsOnly x h g) : Circuit x g w := by
  refine ⟨c.plain,line_stable nd p ?_ c.west,line_stable nd p ?_ c.fresh,?_,?_⟩
  · apply List.Subset.trans _ (List.map_subset SiteData.addr sub)
    intro i hi
    simp only [Window.left,Window.right,Slice.full,List.map_append,List.mem_append] at *
    tauto
  · apply List.Subset.trans _ (List.map_subset SiteData.addr sub)
    intro i hi
    simp only [Window.fresh,Slice.full,List.map_append,List.mem_append] at *
    tauto
  · intro o mo q lk
    exact c.owner o mo q ((owner_stable nd p mo).symm.trans lk)
  intro d z mz
  obtain ⟨_,_,br,_,lk,ptr⟩ := c.cut d z mz
  refine ⟨_,_,br,_,(p.off _ ?_).trans lk,ptr⟩
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  have m : z.addr ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids :=
    List.mem_flatMap.mpr ⟨z,Cut.both mz,List.mem_cons_self⟩
  exact fun e => nd.1.2.2 _ (List.mem_append_left _ (List.mem_append_right _ e)) _ m rfl

theorem Circuit.move (c : Circuit x h w) (ord : Interval x w)
    (nd : x.bodyIds.Nodup) (p : PinsOnly x h g) : Circuit x g w :=
  c.move_on (by rw [← ord.order]; exact (spine_scan x).sub) nd p

theorem owners_move {ns : List SiteData} (old : OwnerFrame x tab h ns) (nd : x.bodyIds.Nodup)
    (p : PinsOnly x h g) : OwnerFrame x tab g ns := by
  intro o mo b untouched other
  obtain ⟨_,lk,ptr⟩ := old o mo b untouched other
  exact ⟨_,(owner_stable nd p mo).trans lk,ptr⟩


theorem Interval.finish (ord : Interval x w)
    (raw : Raw x r tab h) (parts : Pieces x (GraphRows.body x h))
    (circuit : Circuit x h w) (owners : OwnerFrame x tab h w.band.mid)
    (p : PinsOnly x h g) (support : Supported x I G g)
    (pins : ∀ᶠ t in levels, PinFrame x w t (painted t I G)
      (Axis.columns t (painted t I G) x) g) :
    Incoming x tab w I G r (GraphRows.placed x r tab h) g := by
  have post : Raw x r tab g := p.raw raw
  have facts := circuit.move ord parts.unique p
  have owner := owners_move owners parts.unique p
  have data : Pieces x (GraphRows.body x g) := by rwa [p.body_eq]
  have result := ord.incoming (h:=g) (tab:=tab) (r:=r) (I:=I) (G:=G)
  simp only [ord.clean] at result
  rw [←p.placed_eq]
  exact result post data (facts.ports post support) owner support pins

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish

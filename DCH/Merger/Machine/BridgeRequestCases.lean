module

public import DCH.Merger.Machine.BridgeRetarget

/-! An equality whose old edge touches the removed point must be searched
if the equality survives. Every scheduled equality outside the guard
interval is therefore genuinely new. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Overlay
open scoped Classical

theorem requested_current {I J p z} (scheduled : z∈requests I J p) : z∈J.eventSet := by
  rcases Finset.mem_union.mp scheduled with born|old
  · exact (Finset.mem_sdiff.mp born).1
  · exact (Finset.mem_inter.mp (Finset.mem_filter.mp old).1).2

theorem inactive_request_born {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (gp : GeneralPosition (I.replace d p L).points) (dis : exclusive (I.replace d p L)) {z : Tagged}
    (scheduled : z∈requests I (I.replace d p L) p) (inactive : ¬activeTag pre.getLast? post.head? z) :
    z∈(I.replace d p L).eventSet \ I.eventSet := by
  rcases Finset.mem_union.mp scheduled with born|old
  · exact born
  obtain ⟨both,e,was,hit⟩ := Finset.mem_filter.mp old
  let J := I.replace d p L
  let b := RequestQueue.partner J z
  have now : Assigned J z b := RequestQueue.partner_spec legal.result gp dis (Finset.mem_inter.mp both).2
  have prior := (outside_edge legal gone cut dis now inactive).1
  have same : e=b := event_edge_unique upperVertex_x_injective was.1 prior z.tag was.2.1 now.2.1
  subst e
  rcases hit with hit|hit
  · exact (gone ((congrArg (fun u => u∈J.points) hit).mp (upperVertices_subset _ now.1.1))).elim
  · exact (gone ((congrArg (fun u => u∈J.points) hit).mp (upperVertices_subset _ now.1.2.1))).elim

end DCH.Merger.Physical.BridgeCode

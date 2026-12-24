module

public import DCH.Unified.Merger.PhysMergerWindow.Walk
public import DCH.Unified.Merger.MergerReplace.ReportLink
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Hull
open Arena (back front Thread)
open DirectLinks (DLL at_read fieldAt)

variable {I J : Inputs} {loc : LocatorTable} {d : Directory} {h g : Rows 10}
    {pre post : List Point} {cs : List Cell} {p : Point} {side : Bool} {L : List Point}

/-- A shared coordinate belongs to the surviving suffix, so even the
edited locator is retained in that case. -/
def suffixFor (J : Inputs) (p : Point) (post : List Point) :=
  if p ∈ J.points then p :: post else post

theorem order (edit : LegalReplace I side p L) (cut : I.visible = pre ++ p :: post) :
    let K := I.replace side p L
    K.visible = pre ++ I.report K ++ suffixFor K p post := by
  intro K
  unfold suffixFor
  split
  · rename_i m
    rw [(edit.retained_coordinate m).2.2,List.append_nil,(edit.retained_coordinate m).2.1,cut]
  rename_i absent
  exact DCH.JoinDelete.chain_splice absent edit.union_shrinks
    (fun _ hx ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp hx)) ne) cut

theorem addresses (order : J.visible = pre ++ I.report J ++ post)
    (oldL : pre ⊆ I.visible) (oldR : post ⊆ I.visible)
    (pts : cs.map Cell.point = I.report J) (t : LocatorTable)
    (names : ∀ c ∈ cs, c.addr = t.locate c.point)
    (keep : ∀ q ∈ I.visible, q ∈ J.visible → t.locate q = loc.locate q) :
    J.visible.map t.locate = pre.map loc.locate ++ cs.map Cell.addr ++ post.map loc.locate := by
  rw [order,List.map_append,List.map_append,← pts,List.map_map]
  refine congrArg₂ List.append (congrArg₂ List.append ?_ ?_) ?_
  · exact List.map_congr_left fun q m => keep q (oldL m) (by simp [order,m])
  · exact List.map_congr_left fun x m => (names x m).symm
  exact List.map_congr_left fun q m => keep q (oldR m) (by simp [order,m])

theorem Edit.shells {is : List ℕ} (e : Edit h g is) (a : Update.Shells d h loc J) :
    Update.Shells d g loc J := by
  intro q m
  obtain ⟨r,lk,base⟩ := a q m
  have hit : loc.locate q ∈ g.keys := e.keys.symm ▸ Finmap.mem_of_lookup_eq_some lk
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hit)
  exact ⟨v,rd,(at_read rd 0).symm.trans ((e.low _ _ (by decide)).trans
    ((at_read lk 0).trans base))⟩

/-- The visible thread can have stale pointers into the retired gap at
both ends. None of them are dereferenced. -/
structure Exposed (d : Directory) (I J : Inputs) (loc : LocatorTable)
    (pre post : List Point) (cs : List Cell) (h : Rows 10) : Prop where
  fromLeft : pre ⊆ I.visible
  fromRight : post ⊆ I.visible
  visible : J.visible = pre ++ I.report J ++ post
  points : cs.map Cell.point = I.report J
  bases : Based d cs
  arc : Copy.Source h (.report 9) cs
  left : ∃ w, Thread (links h) .nil (pre.map loc.locate) w
  right : ∃ w, Thread (links h) w (post.map loc.locate) .nil
  survive : ∀ q ∈ I.visible, q ∈ J.visible →
    ∃ r, h.lookup (loc.locate q) = some r ∧ r 0 = .ptr (d.base q)

theorem Exposed.layout (a : Exposed d I J loc pre post cs h)
    (inj : Set.InjOn d.base (↑J.points : Set Point)) :
    let t := Update.nextTable I J loc cs
    let ads := pre.map loc.locate ++ cs.map Cell.addr ++ post.map loc.locate
    t.Valid J ∧ Update.Shells d h t J ∧ J.visible.map t.locate = ads ∧
      ads.Nodup ∧ ∀ i ∈ ads, i ∈ h := by
  intro t ads
  have shells := Update.next_shells a.arc a.bases a.points a.survive
  have valid := Update.valid_next inj shells
  have eq : J.visible.map t.locate = ads := addresses a.visible a.fromLeft a.fromRight a.points t
    (Update.names loc a.points) (Update.stable I J loc cs)
  refine ⟨valid,shells,eq,?_,?_⟩
  · rw [← eq]
    exact (Tie.Book.nodup J).map_on (fun _ m _ n e => LocatorTable.injOn valid m n e)
  rw [← eq]
  intro i mi
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp mi
  obtain ⟨_,lk,_⟩ := shells q m
  exact Finmap.mem_of_lookup_eq_some lk

end Hull

end DCH.Unified.Merger.PhysMergerWindow

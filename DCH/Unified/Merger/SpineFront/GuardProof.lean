module
public import DCH.Unified.Merger.SpineFront.DeleteRun
import Mathlib.Tactic

/-! Guard updates for actual deletions. The old bracket refers to a site
in the extracted slab. A missing endpoint can be replaced by its adjacent
survivor even when that neighbor belongs to a different shortcut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open Extract CutList

variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b : Bool}
  {p : Point} {h f owned ext : Heap} {s : ArchivePath.State} {D : Directory}
  {x y : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b false p [] h f s owned ext x a lo hi rows l r)
  (out : Forecast x y I J K G b false a lo hi [] [])

include post out in
theorem Forecast.deleted_guard_rows (edit : PerturbedEdit I K b p [] J G false) :
    GuardRows y (repaired ext lo a.pivot hi []) := by
  intro d c mc
  obtain ⟨z,mz,addr,left,right⟩ := out.cuts d c mc
  have m := (retained_mem.mp mz).1
  obtain ⟨defs,v,w,br,pins⟩ := post.repointed m lo hi
  have keep (q : Loc) (hq : q ∈ x.lane d) (alternate : Loc)
      (ha : alternate ∈ x.lane b) (ne : alternate ≠ a.pivot) :
      fallback a.pivot alternate q ∈ y.lane d := by
    apply (out.delete_mem post).mpr
    by_cases eq : q = a.pivot
    · subst q
      obtain ⟨_,_,_,live,_⟩ := post.input
      have db := (lane_side live.graph hq).symm.trans
        (lane_side live.graph (anchor_lane post.near (by simp : a.pivot ∈ [lo,a.pivot,hi])))
      rw [db,fallback,ite_eq_left rfl]
      exact ⟨ha,ne⟩
    exact ⟨by simpa [fallback,eq] using hq,by simp [fallback,eq]⟩
  obtain ⟨pre,tail,span⟩ := post.near.span
  have nd := List.Nodup.of_map _ (simple_source post.logical b)
  rw [span] at nd
  obtain ⟨off,rest⟩ := List.nodup_cons.mp (List.nodup_append.mp nd).2.1
  have ml := keep _ br.left lo (by simp [span]) (fun e => off (e.symm ▸ List.mem_cons_self))
  have mr := keep _ br.right hi (by simp [span]) (fun e => (List.nodup_cons.mp rest).1
    (by simp [e]))
  have nonempty := out.hit edit.pivot.2.2.2 mc
  have order := out.delete_order post br.left br.right
  have run : ∀ᶠ τ in levels,
      (y.lane d).Pairwise (fun v w => (v.eval τ).1 < (w.eval τ).1) ∧
      ∀ t ∈ y.lane d, t.shortcut = some c.addr ↔
        (t.eval τ).1 ∈ Set.Ioo ((fallback a.pivot lo v).eval τ).1
          ((fallback a.pivot hi w).eval τ).1 := by
    filter_upwards [order, br.run, out.exact, TieBookWrapper.padded edit.pivot.2.2.2 G]
      with τ same old model pad
    have inc := (BaseChain.of_canonical (pad.legal.side_canonical d)).increasing
    rw [←(model d).2.1,List.pairwise_map] at inc
    refine ⟨inc,fun t mt => ?_⟩
    rw [addr, old.2 t ((out.delete_mem post).mp mt).1, same t mt]
  have tip {q v : Loc} (old : q.point ∈ (x.lane d).map Loc.point → v.point = q.point)
      (mv : v ∈ x.lane d) (alt : Loc)
      (hit : q.point ∈ (y.lane d).map Loc.point) : (fallback a.pivot alt v).point = q.point := by
    obtain ⟨t,mt,eq⟩ := List.mem_map.mp hit
    obtain ⟨was,ne⟩ := (out.delete_mem post).mp mt
    have eq' := old (eq ▸ List.mem_map_of_mem was)
    have vt := List.inj_on_of_nodup_map (simple_source post.logical d) mv was (eq'.trans eq.symm)
    rw [fallback,ite_eq_right (vt ▸ ne : v ≠ a.pivot),eq']
  obtain ⟨_,_,test⟩ := run.exists
  refine ⟨_,_,⟨ml,mr,fun e => (lt_irrefl _) (((test _ ml).mp e).1),
    fun e => (lt_irrefl _) (((test _ mr).mp e).2),?_,?_,nonempty,run⟩,?_,?_⟩
  · rw [left];exact tip br.leftTip br.left lo
  · rw [right];exact tip br.rightTip br.right hi
  · unfold Definitions;rw [left,right];exact defs
  rw [addr,left,right];exact pins

include post out in
theorem Forecast.deleted_pins (edit : PerturbedEdit I K b p [] J G false) :
    SurvivingCutPins y (retarget ext lo a.pivot hi lo.cache hi.cache) := by
  refine Forecast.guards (out.deleted_guard_rows post edit) ?_ (fun _ _ _ _ _ h => h)
  intro d v mv
  obtain ⟨_,lk,ptr⟩ := (post.cache (inAll ((out.delete_mem post).mp mv).1)).2
  obtain ⟨_,rd,_,_,same,_⟩ := retarget_read lk lo a.pivot hi lo hi
  exact ⟨_,rd,same.trans ptr⟩

end DCH.Unified.Merger.SpineFront

module
public import DCH.Unified.Merger.SpineFront.SearchDelete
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
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : Full}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : GuardedEdit root I J K G u u' b true p xs h f s t owned ext x data a lo hi rows l r vs)
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
  (bl : Blanked ext k (damageMask x a.pivot true tab ws))
  (same : ∀ i, archiveOff x root i → OffIndex x tab i → dst.lookup i = k.lookup i)
  {mid : Machine}
  (post : PostSlab root I J K G u b true p xs h f (low mid) owned before x a lo hi rows l r)
  (change : guardChange x a lo hi true xs before ext root vs)
include out live ov bl same post change
theorem GuardedEdit.flipTagged
    (edit : PerturbedEdit I K b p xs J G true) (d : Bool) :
    ∃ u, Tagged dst (data.lane d) u := by
  have ch := change
  rw [guardChange,ite_eq_left rfl] at ch
  obtain ⟨l₀,c,n,dst₀,rd,rfl,drop,eq⟩ := ch
  have reduce := out.reduced live ov bl same post change edit eq d
  obtain ⟨pre,tail,span,now⟩ := out.model.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  let f' := fun v => if v = a.pivot then single x a lo hi else v
  have idn (v : Loc) : (f' v).node = v.node := by
    unfold f';split
    next e => subst v;rfl
    rfl
  have kept {ys : List Loc} (off : a.pivot ∉ ys) : ys.map f' = ys := by
    refine (List.map_congr_left (g:=id) (fun w m => ?_)).trans (List.map_id _)
    simp [f',show w ≠ a.pivot from fun e => off (e ▸ m)]
  have lane : data.lane d = (x.lane d).map f' := by
    by_cases side : d = b
    · subst d
      have old : x.lane b = (pre ++ [lo]) ++ a.pivot :: hi :: tail := by simp [span]
      have nd := lane_nodup live.graph b
      rw [old] at nd
      have left : a.pivot ∉ pre ++ [lo] := fun m =>
        (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
      have right := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
      rw [now,old,List.map_append,List.map_cons,kept left,kept right]
      simp [f']
    have off : a.pivot ∉ x.lane d := fun m =>
      side ((lane_side live.graph m).symm.trans (lane_side live.graph mp))
    rw [kept off,show d = !b by cases b <;> cases d <;> first | rfl | contradiction]
    exact out.model.other
  rw [lane] at reduce ⊢
  suffices ∃ j, Tagged dst₀ ((x.lane d).map f') j by
    obtain ⟨_,tag⟩ := this
    exact reduced_tagged tag reduce
  apply map_lane (post.tagged d) _ idn
  intro v m l' r' u w read
  rw [drop.lane_lookup live.graph (node_key (inAll m))]
  unfold f'
  have off := node_apart live.graph (inAll mp) (inAll m)
  split
  next e =>
    subst v
    obtain rfl := Option.some.inj (rd.nodeRead.symm.trans read)
    rw [lowered,flipHeap,Finmap.lookup_insert_of_ne _ off.1.symm,Finmap.lookup_insert]
    congr 1
    funext i;fin_cases i <;> rfl
  next ne =>
    rw [lowered,flipHeap,Finmap.lookup_insert_of_ne _ off.1.symm,
      Finmap.lookup_insert_of_ne _ (mt (nodeInj live.graph (inAll m) (inAll mp)).mp ne),
      Finmap.lookup_insert_of_ne _ off.2.symm,read]

end DCH.Unified.Merger.SpineFront

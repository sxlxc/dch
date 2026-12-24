module
public import DCH.Unified.Merger.SpineFront.ReducedSplice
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
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b false p xs h f s owned ext x a lo hi rows l r)

variable {dst patch : Heap} {idx : IncidentRec} {m : Full} {e : Option Endpoints}
  {vs : List Loc} {pre tail : List Loc}
  (step : DroppedCut root x b (obsolete x b a lo hi false xs) ext dst)
  (cells : PivotCells a idx dst) (dis : patch.Disjoint dst)
  (ready : PacketReady x a lo hi xs patch vs m)
  (ends : Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e)

theorem outside_span {base : Heap} (graph : Graph x root base)
    (span : x.lane b = pre ++ lo :: a.pivot :: hi :: tail) :
    (pre ++ [lo]) ++ hi :: tail ⊆ remaining x a.pivot := by
  have nd := lane_nodup graph b
  have eq : x.lane b = (pre ++ [lo]) ++ a.pivot :: hi :: tail := by simp [span]
  rw [eq] at nd
  intro v mv
  apply mem_remaining.mpr
  refine ⟨inAll (b:=b) (by rw [eq];simp at mv ⊢;tauto),?_⟩
  rintro rfl
  rcases List.mem_append.mp mv with m|m
  · exact (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 m

include post step cells dis ready ends in
theorem PostSlab.join :
    ViewJoined ext (stripped a idx dst) patch (remaining x a.pivot) vs lo hi e (MaskedAt x h) := by
  obtain ⟨_,_,_,live,ov⟩ := post.input
  obtain ⟨_,_,span⟩ := post.near.span
  have sub := outside_span live.graph span
  refine ⟨post.remnant live ov step (post.idx_addr step cells live ov),ready.assets,ready.tagged,
    ready.separate,?_,sub (by simp),sub (by simp),caps ends⟩
  intro i n hit
  simp only [stripped,Anchors.rest,Finmap.mem_erase] at hit
  exact dis i n hit.2.2.2.2

theorem reduced_changed {g k w final : Heap} {mask : Masked}
    {allow : Loc → Prop} (join : ViewJoined w g k (remaining x a.pivot) vs lo hi e allow)
    {j : PointerBridgeSearch.Links}
    (chain : Tagged w ((pre ++ [lo]) ++ a.pivot :: hi :: tail) j)
    (free : NoJump mask w ((pre ++ [lo]) ++ a.pivot :: hi :: tail) a.pivot)
    (sub : (pre ++ [lo]) ++ hi :: tail ⊆ remaining x a.pivot)
    (reduce : Reduced mask (linked (k ∪ g) (pins lo) (pins hi) e) final
      (((pre ++ [lo]) ++ vs) ++ hi :: tail)) :
    ∃ u, Tagged final (((pre ++ [lo]) ++ vs) ++ hi :: tail) u := by
  have old : Reduced mask (linked (k ∪ g) (pins lo) (pins hi) e) final
      ((pre ++ [lo]) ++ hi :: tail) := by
    intro v m
    exact reduce v (by simp at m ⊢;tauto)
  have edit : Existing w (linked (k ∪ g) (pins lo) (pins hi) e) lo hi vs
      ((pre ++ [lo]) ++ hi :: tail) := fun v m => join.existing v (sub m)
  apply Segment.tagged _ (join.nodup chain.nd sub)
  apply Segment.append
  · rw [List.append_nil]
    exact Segment.append (reduced_prefix chain free old edit)
      (reduced_segment (join.packet pre tail) (fun v m => reduce _ (by simp [m])))
  rw [List.nil_append]
  exact reduced_suffix chain free old edit

end DCH.Unified.Merger.SpineFront

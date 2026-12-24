module
public import DCH.Unified.Merger.SpineFront.Repoint
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

open SpineCore.Init.Ends DisjointCoreCreate.Bridge

variable {c : Cut} {d : Bool}

theorem cut_side {g : Heap} (graph : Graph x root g)
    (mc : c ∈ x.cuts d) (hit : c.addr ∈ (x.cuts b).map Cut.addr) : d = b := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp graph.unique).2).1).2.1
  have un := (Cut.addr_sub _).nodup nd
  rw [List.map_append] at un
  have dis := (List.nodup_append.mp un).2.2
  have m := List.mem_map_of_mem (f:=Cut.addr) mc
  cases d <;> cases b <;> first | rfl | exact (dis _ m _ hit rfl).elim | exact (dis _ hit _ m rfl).elim

include post
theorem PostSlab.signal (mc : c ∈ x.cuts d) {v w : Loc}
    (br : Bracket (x.lane d) c v w) :
    (v = a.pivot ↔ a.pivot.shortcut ≠ some c.addr ∧ hi.shortcut = some c.addr) ∧
    (w = a.pivot ↔ a.pivot.shortcut ≠ some c.addr ∧ lo.shortcut = some c.addr) := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨τ,pad,cert,_⟩ := post.logical.geometry.exists
  obtain ⟨pre,tail,eq⟩ := post.near.span
  have l : Consecutive (x.lane b) lo a.pivot := ⟨pre,_,eq⟩
  have u : Consecutive (x.lane b) a.pivot hi := ⟨pre ++ [lo],tail,by simp [eq]⟩
  have side {z : Loc} (mz : z ∈ x.lane b) (hit : z.shortcut = some c.addr) : d = b := by
    have m := live.graph.shortcut z (inAll mz) _ hit
    rw [lane_side live.graph mz] at m
    exact cut_side live.graph mc m
  have laneSide {z : Loc} (m : z ∈ x.lane d) (e : z = a.pivot) : d = b := by
    subst z
    exact (lane_side live.graph m).symm.trans (lane_side live.graph l.mem.2)
  constructor
  · constructor
    · intro e
      obtain rfl := laneSide br.left e
      subst v
      have run := owner_iff (cert.directions d).bare pad.legal mc br
      obtain ⟨k,mk,hit⟩ := br.nonempty
      have mid := (run _ mk).mp hit
      have adj := u.eval ((cert.directions d).source.trans (pad.legal.side_canonical d))
      exact ⟨br.neLeft,(run _ u.mem.2).mpr ⟨adj.2.2.1,
        (adj.2.2.2 _ (vertex_of_lane (cert.directions d).bare pad.legal mk) mid.1).trans_lt mid.2⟩⟩
    rintro ⟨nil,hit⟩
    obtain rfl := side u.mem.2 hit
    exact (enter_guard (cert.directions d) pad.legal u
      ⟨fun eq => nil (eq.trans hit),hit⟩ br.left (owner_iff (cert.directions d).bare pad.legal mc br)).symm
  constructor
  · intro e
    obtain rfl := laneSide br.right e
    subst w
    have run := owner_iff (cert.directions d).bare pad.legal mc br
    obtain ⟨k,mk,hit⟩ := br.nonempty
    have mid := (run _ mk).mp hit
    have adj := l.eval ((cert.directions d).source.trans (pad.legal.side_canonical d))
    have le := le_of_not_gt fun lt => mid.2.not_ge
      (adj.2.2.2 _ (vertex_of_lane (cert.directions d).bare pad.legal mk) lt)
    exact ⟨br.neRight,(run _ l.mem.1).mpr ⟨mid.1.trans_le le,adj.2.2.1⟩⟩
  rintro ⟨nil,hit⟩
  obtain rfl := side l.mem.1 hit
  exact (leave_guard (cert.directions d) pad.legal l
    ⟨fun eq => nil (eq.symm.trans hit),hit⟩ br.right (owner_iff (cert.directions d).bare pad.legal mc br)).symm

theorem PostSlab.cut_access {v : Loc} (mv : v ∈ x.lane b) {i : ℕ}
    (hit : v.shortcut = some i) : ∃ q, ext.lookup i = some q ∧ ∃ j, q 0 = .ptr j := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp (live.graph.shortcut v (inAll mv) i hit)
  obtain ⟨_,row,lk,val,_⟩ := post.definitions mz
  exact ⟨_,lk,_,val⟩

end DCH.Unified.Merger.SpineFront

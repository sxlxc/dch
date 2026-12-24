module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Raise
import Mathlib.Tactic

/-! Locate the first remaining clipped vertex from the stored bracket,
on either side. The other defining vertex of the cut is still live. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Shorten
open Set DisjointCoreCreate.Bridge SpineCore.Init.Ends
variable {x : Data} {c : Cut} {l r v : Loc} {τ : Params} {A B : Inputs}


structure Place (x : Data) (b east : Bool) (c : Cut) (l r v : Loc) : Prop where
  bracket : DisjointCore.Bracket (x.lane b) c l r
  edge : if east then Consecutive (x.lane b) l v else Consecutive (x.lane b) v r
  fixed : if east then r.point = c.right.point else l.point = c.left.point
  mark : v.shortcut = some c.addr

def move (east : Bool) (c : Cut) (v : Loc) : Cut :=
  if east then {c with left := {v with cache := c.left.cache, shortcut := none}}
  else {c with right := {v with cache := c.right.cache, shortcut := none}}

def west (east : Bool) (l v : Loc) := if east then v else l
def right (east : Bool) (r v : Loc) := if east then r else v

theorem place (w : Work root I J K G u b flip p xs h f s out)
    (old : Chords w.x b) (mc : c ∈ w.data.cuts b) (tip : AtTip w east c)
    (br : DisjointCore.Bracket (w.data.lane b) c l r) :
    ∃ v, Place w.data b east c l r v := by
  obtain ⟨q,mq,_,le,re⟩ := w.post.model.cuts _ _ mc
  have mem := (CutList.retained_mem.mp mq).1
  obtain ⟨τ,cert⟩ := (before w).logical.cert.exists
  have diff : q.left.point ≠ q.right.point := by
    intro eq
    apply ((cert.directions b).valid _ mem).ne
    simp only [Loc.eval,eq]
  obtain ⟨_,ord,run⟩ := br.run.exists
  cases east
  · obtain ⟨v,prev,_,hit⟩ := leave_of (x:=w.data) (d:=b) ord br.right br.neRight run br.nonempty
    refine ⟨v,br,prev,?_,hit⟩
    apply br.leftTip
    rw [w.post.model.src,le]
    apply lane_retains w (old q mem).1
    change c.right.point = _ at tip
    rw [re] at tip
    exact fun _ eq => diff (eq.trans tip.symm)
  obtain ⟨v,next,_,hit⟩ := enter_of (x:=w.data) (d:=b) ord br.left br.neLeft run br.nonempty
  refine ⟨v,br,next,?_,hit⟩
  apply br.rightTip
  rw [w.post.model.src,re]
  apply lane_retains w (old q mem).2
  change c.left.point = _ at tip
  rw [le] at tip
  exact fun _ eq => diff (tip.trans eq.symm)

namespace Place
variable (a : Place x b east c l r v)
include a

theorem live : v ∈ x.lane b := by
  cases east
  · exact Consecutive.mem a.edge |>.1
  exact Consecutive.mem a.edge |>.2

theorem ends :
    (move east c v).left.point = (west east l v).point ∧
    (move east c v).right.point = (right east r v).point := by
  cases east
  · exact ⟨Eq.symm a.fixed,rfl⟩
  exact ⟨rfl,Eq.symm a.fixed⟩

theorem chord : (move east c v).left.point ∈ (x.lane b).map Loc.point ∧
    (move east c v).right.point ∈ (x.lane b).map Loc.point := by
  rw [a.ends.1,a.ends.2]
  cases east
  · exact ⟨List.mem_map_of_mem a.bracket.left,List.mem_map_of_mem a.live⟩
  exact ⟨List.mem_map_of_mem a.live,List.mem_map_of_mem a.bracket.right⟩

def More (x : Data) (b : Bool) (c : Cut) (v : Loc) :=
  ∃ u ∈ x.lane b, u.shortcut = some c.addr ∧ u ≠ v

theorem ordered (run : ∀ y ∈ x.lane b, y.shortcut = some c.addr ↔
    (y.eval τ).1 ∈ Ioo (l.eval τ).1 (r.eval τ).1) :
    ((west east l v).eval τ).1 < ((right east r v).eval τ).1 := by
  have mid := (run v a.live).mp a.mark
  cases east
  · exact mid.1
  exact mid.2

theorem interval {T : Finset Point} (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (run : ∀ y ∈ x.lane b, y.shortcut = some c.addr ↔
      (y.eval τ).1 ∈ Ioo (l.eval τ).1 (r.eval τ).1)
    (y : Loc) (my : y ∈ x.lane b) :
    (y.eval τ).1 ∈ Ioo ((west east l v).eval τ).1 ((right east r v).eval τ).1 ↔
      y.shortcut = some c.addr ∧ y ≠ v := by
  have mid := (run v a.live).mp a.mark
  have vert : y.eval τ ∈ upperVertices T :=
    mem_upperChain.mp (chain ▸ List.mem_map_of_mem my)
  have distinct (ne : y ≠ v) : (y.eval τ).1 ≠ (v.eval τ).1 := by
    have nd : ((x.lane b).map (Loc.eval τ)).Nodup := by
      rw [chain]
      exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
    have vv : v.eval τ ∈ upperVertices T := mem_upperChain.mp (chain ▸ List.mem_map_of_mem a.live)
    exact fun eq => ne (List.inj_on_of_nodup_map nd my a.live
      (upperVertex_x_injective vert vv eq))
  rw [run _ my]
  cases east
  · have adj := Consecutive.eval a.edge chain
    change (y.eval τ).1 ∈ Ioo (l.eval τ).1 (v.eval τ).1 ↔ _
    constructor
    · intro m
      exact ⟨⟨m.1,m.2.trans mid.2⟩,fun e => m.2.ne (by rw [e])⟩
    rintro ⟨mem,ne⟩
    exact ⟨mem.1,lt_of_not_ge fun h => mem.2.not_ge
      (adj.2.2.2 _ vert (lt_of_le_of_ne h (distinct ne).symm))⟩
  have adj := Consecutive.eval a.edge chain
  change (y.eval τ).1 ∈ Ioo (v.eval τ).1 (r.eval τ).1 ↔ _
  constructor
  · intro m
    exact ⟨⟨mid.1.trans m.1,m.2⟩,fun e => m.1.ne (by rw [e])⟩
  rintro ⟨mem,ne⟩
  exact ⟨lt_of_le_of_ne (adj.2.2.2 _ vert mem.1) (distinct ne).symm,mem.2⟩

end Place
end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish

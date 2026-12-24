module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Adjusted
import Mathlib.Tactic

/-! Follow the two bracket links inward by one raw step. The resulting
pointers differ exactly when a shortened cut still has a strict witness. -/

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

open TieBookWrapper (Row)
variable {g : Heap} {i : ℕ} {u' : Loc}

theorem current_tip (w : Work root I J K G u b flip p xs h f s out)
    (answer : Tip.Matches w east (.ptr i)) :
    ∃ c ∈ w.data.cuts b, c.addr = i ∧ AtTip w east c := by
  obtain ⟨z,mz,tip,rfl⟩ := (answer.2 i).mp rfl
  obtain ⟨_,_,_,live,_⟩ := (before w).physical
  obtain ⟨_,_,past,now⟩ := w.post.model.span
  have was : Tip.guard w east ∈ w.x.lane b := by cases east <;> simp [Tip.guard,past]
  have here : Tip.guard w east ∈ w.data.lane b := by cases east <;> simp [Tip.guard,now]
  have addr : (suspect w east).map Cut.addr = (Tip.guard w east).shortcut :=
    linked_addr live.graph (inAll was)
  have sh : (Tip.guard w east).shortcut = some z.addr := by
    rw [←addr,show suspect w east = some z from mz]
    rfl
  obtain ⟨c,mc,eq⟩ := w.post.targets _ _ here _ sh
  obtain ⟨q,mq,ad,l,r⟩ := w.post.model.cuts _ _ mc
  obtain rfl := cut_addr_inj live.graph (suspect_mem mz) (CutList.retained_mem.mp mq).1
    (eq.symm.trans ad)
  exact ⟨c,mc,eq,by rw [AtTip,l,r];exact tip⟩

def nearField (east : Bool) : Fin 10 := if east then 8 else 9
def stepField (east : Bool) : Fin 10 := if east then 1 else 3

def Inward (g : Heap) (row : Row) (east : Bool) (v : Loc) : Prop :=
  ∃ i a j b, row (nearField east) = .ptr i ∧ g.lookup i = some (a : Row) ∧
    a 6 = .ptr j ∧ g.lookup j = some (b : Row) ∧ b (stepField east) = .ptr v.addr

theorem inward {row : Row} {left right' : Row}
    (pins : PinnedLane x g b)
    (west : row 8 = .ptr l.cache) (right : row 9 = .ptr r.cache)
    (lo : g.lookup l.cache = some left) (hi : g.lookup r.cache = some right')
    (a : left 6 = .ptr l.addr) (z : right' 6 = .ptr r.addr)
    (edge : if east then Consecutive (x.lane b) l v else Consecutive (x.lane b) v r) :
    Inward g row east v := by
  cases east
  · obtain ⟨pre,tail,eq⟩ := show Consecutive (x.lane b) v r from edge
    have e : x.lane b = (pre ++ [v]) ++ r :: tail := by simp [eq]
    obtain ⟨q,rd,_,_,prev,_⟩ := pins.links _ _ _ e
    refine ⟨_,_,_,_,right,hi,z,rd,?_⟩
    rw [show stepField false = 3 from rfl,prev]
    simp [Direct.last,DCH.Unified.JoinDelete.optPtr]
  obtain ⟨pre,tail,eq⟩ := show Consecutive (x.lane b) l v from edge
  obtain ⟨q,rd,next,_⟩ := pins.links _ _ _ eq
  exact ⟨_,_,_,_,west,lo,a,rd,next⟩

theorem Place.more (a : Place w.data b east c l r v)
    (edit : PerturbedEdit I K b p xs J G flip)
    (other : if east then Consecutive (w.data.lane b) u' r
      else Consecutive (w.data.lane b) l u')
    (hit : u'.shortcut = some c.addr) : More w.data b c v ↔ v.addr ≠ u'.addr := by
  have mem : u' ∈ w.data.lane b := by
    cases east
    · exact Consecutive.mem other |>.2
    exact Consecutive.mem other |>.1
  constructor
  · rintro ⟨y,my,hold,ne⟩ eq
    obtain rfl := List.inj_on_of_nodup_map (w.post.lanes _).unique a.live mem eq
    obtain ⟨τ,model,⟨_,run⟩,pad⟩ :=
      (w.post.model.exact.and (a.bracket.run.and (TieBookWrapper.padded edit.pivot.2.2.2 G))).exists
    have chain := (model b).2.1.trans (pad.legal.side_canonical b)
    have vert := mem_upperChain.mp (show y.eval τ ∈ UpperChain _ from
      chain ▸ List.mem_map_of_mem my)
    have inside := (a.interval chain run y my).mpr ⟨hold,ne⟩
    cases east <;> exact inside.2.not_ge ((Consecutive.eval other chain).2.2.2 _ vert inside.1)
  intro ne
  exact ⟨u',mem,hit,fun h => ne (congrArg Loc.addr h.symm)⟩

theorem ends (w : Work root I J K G u b flip p xs h f s out)
    (old : Chords w.x b) (edit : PerturbedEdit I K b p xs J G flip)
    (pins : PinnedLane w.data g b) (mc : c ∈ w.data.cuts b) (tip : AtTip w east c) :
    ∃ l r v u' row, Place w.data b east c l r v ∧ g.lookup c.addr = some row ∧
      Inward g row east v ∧ Inward g row (!east) u' ∧ (Place.More w.data b c v ↔ v.addr ≠ u'.addr) := by
  obtain ⟨_,l,r,br,⟨_,_,lo,hi,wa,ea⟩,row,lk,_,_,west,right⟩ := pins.pins _ _ mc
  obtain ⟨v,pos⟩ := place w old mc tip br
  have at_ := inward pins west right lo hi wa ea pos.edge
  obtain ⟨_,ord,run⟩ := br.run.exists
  cases east
  · obtain ⟨u',first,_,hit⟩ := enter_of (x:=w.data) (d:=b) ord br.left br.neLeft run br.nonempty
    exact ⟨_,_,_,u',row,pos,lk,at_,inward pins west right lo hi wa ea first,pos.more edit first hit⟩
  obtain ⟨u',last,_,hit⟩ := leave_of (x:=w.data) (d:=b) ord br.right br.neRight run br.nonempty
  exact ⟨_,_,_,u',row,pos,lk,at_,inward pins west right lo hi wa ea last,pos.more edit last hit⟩

end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish

module

public import DCH.Hull.ChartSlotGroveIndexDispatch
import Mathlib.Tactic

/-! A child interval stays readable while activating the parent. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete.Physical.ExtractorMove (Local)
open Merger.Physical.SharedHandle.Alignment (locate Item)
open Merger.Physical.SharedHandle.Creation (Ready)
open JoinDelete.Physical.ForkPath (Packet)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
variable {D : JoinDelete.Physical.Directory} {s t : Store 16 9}
    {m : FingerTree.Code.Memory} {dir l r i : ℕ} {A B : List Cell} {es : List Item}
    {I : Inputs} {p : Point} {d : Bool} {L : List Point} {loc : Point → ℕ}


variable {P Q Y : List Cell} {first : Word}

structure Feed (h : Storage) (A B P Q : List Cell) (p : Point) (d : Bool)
    (L : List Point) (first : Word) : Prop where
  stable : ArenaEdit.Survivors h A B P Q p
  inserted : ∃(Y : List Cell),∃end_,Y.map Cell.point=L ∧ Y⊆Wire.pair P Q d ∧
    first=nextAt (Y.map Cell.addr) end_ ∧ Links h 1 (Y.map Cell.addr) end_ ∧
    ∀x∈Y,HasPayload h x

theorem shell_hidden {x : Cell} (payload : HasPayload h x) (fresh : x.point∉I.points)
    (store : Compact.Stored D dir l r A B I loc (publicFields h I loc)) :
    x.addr∉I.visible.map loc := by
  have base : x.base∉I.visible.map loc := by
    intro hit
    obtain ⟨q,hq,id⟩ := List.mem_map.mp hit
    have primary := (store.1.point hq).1
    rw [id,PaperReplace.public_frame _ _ _ _ _ (.inr (by decide))] at primary
    obtain ⟨pt,at_,hx,hy⟩ := payload.2
    simp [FingerTree.Code.read,at_,hx] at primary
  intro hit
  obtain ⟨q,hq,id⟩ := List.mem_map.mp hit
  obtain ⟨primary,record,addr,xq,yq⟩ := store.1.point hq
  rw [id,PaperReplace.public_frame _ _ _ _ _ (.inr (by decide))] at primary
  have eq : x.base=D.base q := Word.ptr.inj (Option.some.inj (payload.1.symm.trans primary))
  obtain ⟨pt,at_,hx,hy⟩ := payload.2
  rw [←eq,protect at_ base] at addr
  obtain rfl := Option.some.inj addr
  have same : x.point=q := Prod.ext
    (Word.scalar.inj (hx.symm.trans xq)) (Word.scalar.inj (hy.symm.trans yq))
  exact fresh (same.symm ▸ upperVertices_subset _ (mem_upperChain.mp hq))

theorem Feed.positions {u : Local} (feed : Feed h A B P Q p d L first)
    (fresh : ∀q∈L,q∉I.points) (top : u.reg 8=first)
    (state : u.heap=publicFields h I loc) (store : Compact.Stored D dir l r A B I loc u.heap) :
    ArenaEdit.Positions u A B P Q p d L := by
  obtain ⟨stable,Y,last,pts,inside,src,chain,payload⟩ := feed
  refine ⟨?_,Y,last,pts,inside,top.trans src,chain.copy ?_⟩
  · intro e x hx ne
    obtain ⟨y,hy,pt,ref⟩ := stable e x hx ne
    exact ⟨y,hy,pt,by rw [state,PaperReplace.public_frame _ _ _ _ _ (.inr (by decide))];exact ref⟩
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  have away := shell_hidden (payload x hx) (fresh _ (pts ▸ List.mem_map_of_mem hx)) (state ▸ store)
  rw [state,PaperReplace.public_frame _ _ _ _ _ (.inl away)]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare

module

public import DCH.Hull.ChartSlotGroveLiftCosts
import Mathlib.Tactic

/-! The output interval survives allocation renaming with the original header and the original point records. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

namespace Upward
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

open Merger.Physical (Base)
open Merger.Physical.SourceSplice (Chain.hasPayload)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Lift (renamed_thread moved)

theorem leafBase (tree : Family hs ranks ∅ d H l node X)
    {q : Point} (member : q∈l.lines) :
    ∃z : Merger.Physical.Cell,Base H z ∧ z.base=d.base q ∧ z.point=q := by
  induction tree with
  | @tip H l _ _ live mem _ =>
    obtain ⟨u,one⟩ := Finset.card_eq_one.mp
      (Nat.le_antisymm mem.small (Finset.card_pos.mpr ⟨q,member⟩))
    have seen : q∈UpperChain l.lines := by
      rw [one,BlockState.singleton_chain];rw [one] at member;simpa using member
    rw [←live.hull.points] at seen
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp seen
    exact ⟨z,(Chain.hasPayload live.hull.chain hz).2,live.hull.handles z hz,rfl⟩
  | branch points _ _ fork _ _ apart _ _ ih₁ ih₂ =>
    rw [points] at member
    obtain ⟨z,⟨row,rd,hx,hy⟩,id⟩ := (Finset.mem_union.mp member).elim ih₁ ih₂
    exact ⟨z,⟨row,fork.extends_ _ _ rd,hx,hy⟩,id⟩

theorem allocated (cur : Returning hs ranks d p H node x S n T src) :
    node∈src.heap.keys ∧ ∀q∈UpperChain (S.erase p),d.base q∈src.heap.keys := by
  obtain ⟨_,_,_,path,win⟩ := cur.up
  generalize src.reg 8=w at path
  cases path with
  | done =>
    obtain ⟨pre,xs,post,cnt,hull,_⟩ := win.stored
    refine ⟨read_live cnt.chain.forward.1,?_⟩
    intro q h
    rw [←hull.points] at h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    rw [←hull.handles z hz]
    obtain ⟨_,rd,_⟩ := (Chain.hasPayload hull.chain hz).2
    exact Finmap.mem_of_lookup_eq_some rd
  | @push H _ _ _ _ _ _ _ v top _ =>
    refine ⟨read_live top.parent.level.forward.1,?_⟩
    intro q h
    obtain ⟨z,⟨row,rd,hx,hy⟩,id,_⟩ :=
      (Finset.mem_union.mp (Finset.mem_erase.mp (upperVertices_subset _ (mem_upperChain.mp h))).2).elim (leafBase v.lhs) (leafBase v.rhs)
    have at_ : Base H z := ⟨row,v.pair.extends_ _ _ rd,hx,hy⟩
    rw [←id]
    exact Finmap.mem_of_lookup_eq_some (base_copy at_ (top.coord z at_)).choose_spec.1

variable {g : Names} {out : Lift.Host 16}

theorem rename (win : Window d p S node dst)
    (image : Embeds g ∅ dst.heap J)
    (same : ∀i∈src.heap.keys,g i=i)
    (cur : Returning hs ranks d p H node x S n T src)
    (regs : out.reg ∘ Lift.reg=HeapFrame.row g dst.reg) :
    Window d p S node (Lift.window out J) := by
  obtain ⟨pre,cs,post,cnt,hull,points,lo,hi⟩ := win.stored
  obtain ⟨header,stable⟩ := allocated cur
  have moved_ := renamed_thread image cnt.chain
  have renamed : JoinVisibility.HullList d J (S.erase p) ((pre++cs++post).map (moved g)) := by
    refine ⟨moved_.cells,?_,?_⟩
    · rw [List.map_map];exact hull.points
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      change g z.base=d.base z.point
      rw [hull.handles _ hz]
      exact same _ (stable _ (hull.points ▸ List.mem_map_of_mem (f:=Merger.Physical.Cell.point) hz))
  have count := Lift.renamed_read image cnt.count
  rw [same _ header] at count
  rw [same _ header,List.map_append,List.map_append] at moved_
  rw [List.map_append,List.map_append] at renamed
  have port (i : Fin 16) : (Lift.window out J).reg i=word g (dst.reg i) :=
    congrFun regs i
  refine ⟨by rw [port,win.header];simp [word,same _ header],
    _,_,_,⟨moved_,?_⟩,renamed,?_,?_,?_⟩
  · change FingerTree.Code.read J node 2=_
    simpa [word] using count
  · rw [List.map_map];exact points
  · rw [port,lo];cases cs <;> cases post <;> rfl
  · rw [port,hi];cases post <;> rfl

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

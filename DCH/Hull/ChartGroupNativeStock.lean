module

public import DCH.Hull.ChartGroupNativePerform
import Mathlib.Tactic

/-! Resolve every input in the common primary heap at the address
copied by the slot traversal. This also covers the incoming block. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

def Live (d : JoinDelete.Physical.Directory) (H : Rows 9) (p : Slot.Payload) (l : Block rep) :=
  Present l ∧ Nonempty (Root d H l.lines p.block)

def Resident (d : JoinDelete.Physical.Directory) (H : Rows 9) (u : Item) (l : Block rep) :=
  ∃p,u=.leaf p ∧ Live d H p l

theorem stock_of (chain : Line m a (xs++zs)) (ext : Extends H (RecordFields.heap e m))
    (old : List.Forall₂ (Resident d H) (xs.map Cell.value) bs) :
    Stock d (RecordFields.heap e m) xs bs := by
  induction xs generalizing bs with
  | nil =>
    cases old
    exact .nil
  | cons x xs ih =>
    obtain ⟨⟨row,rd,_,data⟩,tail⟩ := chain
    cases old with
    | cons head rest =>
      obtain ⟨p,eq,alive,⟨q⟩⟩ := head
      have root_ := data 3 (by decide)
      rw [eq] at root_
      have next : RecordFields.extend row (e x.addr) 3=p.block := root_
      refine .cons ⟨alive,RecordFields.extend row (e x.addr),?_,?_⟩ (ih tail rest)
      · rw [RecordFields.lookup,rd];rfl
      · rw [next];exact ⟨q.move ext (fun _ _ => rfl)⟩

theorem ofJob (q : Job m s xs zs root b)
    (old : List.Forall₂ (Resident d (RecordFields.heap e m)) (xs.map Cell.value) bs) :
    Ready d (RecordFields.heap e s.heap) xs bs zs b :=
  ⟨stock_of q.buffer.line (wider _ q.buffer) old,
    widened_tape q.buffer.line.suffix_,q.buffer.fresh,by
      rw [FingerTree.Code.read,RecordFields.lookup,q.buffer.hole];rfl⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native

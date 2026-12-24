module

public import DCH.Hull.ChartGroupNativeStock
import Mathlib.Tactic

/-! Separate the queue from the returned root by its record layout.
Queue links point inside the queue or to nil, and field two never
contains a scalar. Both facts survive all join invocations. -/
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

variable {ids : List ℕ}

structure Scratch (H : Rows 9) (ids : List ℕ) : Prop where
  chain : Arena.SpineAt (F:=7) 0 H ids
  plain : ∀i∈ids,∀row,H.lookup i=some row → ∀n,row 2≠.scalar n

theorem plain_item (u : Item) (n : ℝ) : u.write a 2≠.scalar n := by
  cases u <;> simp [Item.write]

theorem scratch_of (line : Line m a xs) (hole : m.lookup a=some blank)
    (changed : Changes (RecordFields.heap e m) J zs) :
    Scratch J (xs.map Cell.addr++[a]) := by
  induction xs with
  | nil =>
    have hit : (RecordFields.heap e m).lookup a=some (RecordFields.extend blank (e a)) := by
      rw [RecordFields.lookup,hole];rfl
    obtain ⟨row,rd,next,col⟩ := changed.links _ _ hit
    refine ⟨⟨⟨_,rd,next⟩,trivial⟩,?_⟩
    intro i hi u read_ n
    obtain rfl := List.mem_singleton.mp hi
    rw [Option.some.inj (read_.symm.trans rd)]
    change row 2=.nil at col
    rw [col];simp
  | cons x xs ih =>
    obtain ⟨⟨v,rd,link,data⟩,rest⟩ := line
    have hit : (RecordFields.heap e m).lookup x.addr=some (RecordFields.extend v (e x.addr)) := by
      rw [RecordFields.lookup,rd];rfl
    obtain ⟨row,read_,next,col⟩ := changed.links _ _ hit
    have tail := ih rest
    refine ⟨⟨⟨_,read_,?_⟩,tail.chain⟩,?_⟩
    · rw [next]
      change v 0=_
      rw [link];cases xs <;> rfl

    · intro i hi u hu n
      rcases List.mem_cons.mp hi with eq|mem
      · subst i
        rw [Option.some.inj (hu.symm.trans read_),col]
        change v 2≠_
        rw [data 2 (by decide)]
        exact plain_item _ _
      · exact tail.plain _ mem _ hu n

theorem inside (spine : Arena.SpineAt (F:=7) 0 H ids) (hi : i∈ids) (rd : H.lookup i=some v) :
    v 0=.nil ∨ ∃j∈ids,v 0=.ptr j := by
  induction ids with
  | nil => cases hi
  | cons a ids ih =>
    obtain ⟨⟨row,hit,next⟩,rest⟩ := spine
    rcases List.mem_cons.mp hi with eq|mem
    · subst i
      rw [Option.some.inj (rd.symm.trans hit),next]
      cases ids with
      | nil => exact .inl rfl
      | cons b bs => exact .inr ⟨b,.tail _ (.head _),rfl⟩
    rcases ih rest mem with z|⟨j,hj,link⟩
    · exact .inl z
    · exact .inr ⟨j,.tail _ hj,link⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native

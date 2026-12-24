module

public import DCH.Hull.ChartSlotState
public import DCH.JoinDelete.SingletonDelete
public import DCH.JoinDelete.JoinCreate
import Mathlib.Tactic

/-! A nine-field Join--Delete record occupies two ordinary chart
rows. The primary address is the lower row. Field four links the
upper row. Both rows reserve field five for the arena release list.
The logical pointers in every payload are the actual lower addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

abbrev Work := PointerMachine.Store 16 6
abbrev Program := Routine 16 6
abbrev Text := Script 16 6
abbrev Reg := Fin 16
abbrev Record := Fin 9 → Word
abbrev Part := Fin 5 → Word

def lower (v : Record) (hi : ℕ) : Part := ![v 0,v 1,v 2,v 3,.ptr hi]
def upper (v : Record) : Part := ![v 4,v 5,v 6,v 7,v 8]
def row (part : Part) (old : Row) : Row := ![part 0,part 1,part 2,part 3,part 4,old 5]

def At (m : Rows 6) (i : ℕ) (part : Part) :=
  ∃v,m.lookup i=some v ∧ ∀f : Fin 5,v (Fin.castAdd 1 f)=part f

structure Pair (m : Rows 6) (lo hi : ℕ) (v : Record) : Prop where
  low : At m lo (lower v hi)
  high : At m hi (upper v)

/-- A footprint for an arbitrary family of Join--Delete records.
No heap address is shared between two encoded rows. -/
structure Packed (H : Rows 9) (m : Rows 6) (mate : ℕ → ℕ) : Prop where
  apart : ∀i∈H.keys,mate i∉H.keys
  unique : Set.InjOn mate (↑H.keys)
  at_ : ∀i v,H.lookup i=some v → Pair m i (mate i) v

variable {m k frame : Rows 6} {a b : ℕ} {v : Record} {part : Part}

theorem At.live (at_ : At m a part) : a∈m :=
  let ⟨_,rd,_⟩ := at_
  Finmap.mem_of_lookup_eq_some rd

theorem At.move (at_ : At m a part) (held : k.lookup a=m.lookup a) : At k a part := by
  obtain ⟨r,rd,data⟩ := at_
  exact ⟨r,held.trans rd,data⟩

theorem Pair.move (p : Pair m a b v) (lo : k.lookup a=m.lookup a)
    (hi : k.lookup b=m.lookup b) : Pair k a b v :=
  ⟨p.low.move lo,p.high.move hi⟩

theorem Packed.move {H : Rows 9} {mate : ℕ → ℕ} (ok : Packed H m mate)
    (held : ∀i∈m,k.lookup i=m.lookup i) : Packed H k mate := by
  refine ⟨ok.apart,ok.unique,?_⟩
  intro i w rd
  have pair := ok.at_ _ _ rd
  exact pair.move (held _ pair.low.live) (held _ pair.high.live)

def setPart (dst : Reg) (src : Fin 5 → Reg) : Text := ops [
  .write dst 0 (src 0),.write dst 1 (src 1),.write dst 2 (src 2),
  .write dst 3 (src 3),.write dst 4 (src 4)]

theorem setPart_runs (s : Work) (dst : Reg) (src : Fin 5 → Reg)
    (eq : s.heap=m ∪ frame) (ptr : s.reg dst=.ptr a) (live : a∈m)
    (source : s.reg ∘ src=part) :
    ∃k,((setPart dst src).code 0).Runs s ⟨s.reg,k ∪ frame⟩ 10 s.size ∧
      Blocks.Rewrite m k [a] ∧ At k a part := by
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp live
  have hit : s.heap.lookup a=some r := by rw [eq,Finmap.lookup_union_left live,rd]
  let k := m.insert a (row part r)
  have stamp : Function.update (Function.update (Function.update (Function.update
      (Function.update r 0 (s.reg (src 0))) 1 (s.reg (src 1))) 2 (s.reg (src 2)))
      3 (s.reg (src 3))) 4 (s.reg (src 4))=row part r := by
    rw [←source];funext f;fin_cases f <;> rfl
  have ev : (setPart dst src).exec s=some ⟨s.reg,k ∪ frame⟩ := by
    simp [setPart,ops,Script.exec,Atom.exec,ptr,hit,stamp,k,←Finmap.insert_union,←eq]
  refine ⟨k,((setPart dst src).sound 0 ev).1,Blocks.Rewrite.patch rd rfl,
    _,Finmap.lookup_insert _,?_⟩
  intro f;fin_cases f <;> rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary

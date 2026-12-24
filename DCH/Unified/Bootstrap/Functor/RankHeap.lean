module

public import DCH.Unified.Bootstrap.Functor.RowPartition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

variable {b : TicketBook} {tk : ℕ → ℕ} {ts : Rows 12}
  {rt cnt pow hd : Word} {dir : TicketState}
  {d : Controls} {q : Payload j} {l : Tier j} {s : AddStore J}
  {z : Operand} {o c : Rows 12} {cs : List IntervalTree.Sentinels.Symbolic.RecordKeys.Call}

variable {m old blocks a h₁ h₂ h₃ rest f : Rows 12} {A B C : Finset ℕ} {i : ℕ} {r : Fin 12 → Word}

def rankRows (a m rest f : Rows 12) := a ∪ (m ∪ (rest ∪ f))

structure RankHeap (a m rest f : Rows 12) : Prop where
  slots : a.Disjoint (m ∪ (rest ∪ f))
  md : m.Disjoint (rest ∪ f)
  restDis : rest.Disjoint f

def keptRows (a h₂ rest : Rows 12) := a ∪ (h₂ ∪ rest)

theorem RankHeap.split (whole : RankHeap (old ∪ (blocks ∪ a)) m rest f)
    (part : ThreeParts m h₁ h₂ h₃ A B C)
    (trees : old.Disjoint (blocks ∪ a)) (peers : blocks.Disjoint a) :
    SliceHeap (rankRows (old ∪ (blocks ∪ a)) m rest f) old blocks
      (keptRows a h₂ rest) h₁ (h₃ ∪ f) := by
  obtain ⟨slots, md, dis⟩ := whole
  have left := part.left
  have right := part.right
  rw [part.heap] at slots md
  simp only [rows_disjoint_union_left] at slots md
  simp only [rows_disjoint_union_right] at slots md left trees
  refine ⟨?_, ?_, ?_, ?_, rows_disjoint_union_right.mpr ⟨left.2, md.1.2⟩⟩
  · simp only [rankRows, keptRows, part.heap, rows_union_assoc]
    rw [swap_left left.1, swap_left md.2.2.1, swap_left md.1.1]
  · simp only [keptRows, rows_disjoint_union_right]
    exact ⟨trees.1, ⟨trees.2, slots.1.1.2.1, slots.1.2.1⟩, slots.1.1.1, slots.1.1.2.2, slots.1.2.2⟩
  · simp only [keptRows, rows_disjoint_union_right]
    exact ⟨⟨peers, slots.2.1.1.2.1, slots.2.1.2.1⟩,
      slots.2.1.1.1, slots.2.1.1.2.2, slots.2.1.2.2⟩
  · rw [keptRows, rows_disjoint_union_left, rows_disjoint_union_left]
    simp only [rows_disjoint_union_right]
    exact ⟨⟨slots.2.2.1.1, slots.2.2.1.2.2, slots.2.2.2.2⟩,
      ⟨rows_disjoint_comm left.1, right, md.2.1.2⟩,
      rows_disjoint_comm md.1.1, rows_disjoint_comm md.2.2.1, dis⟩

theorem RankHeap.next (whole : RankHeap (old ∪ (blocks ∪ a)) m rest f)
    (part : ThreeParts m h₁ h₂ h₃ A B C) (mem : i ∈ C) (r : Fin 12 → Word) :
    RankHeap a (h₂ ∪ h₃.insert i r) rest f ∧
    keptRows a h₂ rest ∪ (h₃ ∪ f).insert i r = rankRows a (h₂ ∪ h₃.insert i r) rest f := by
  obtain ⟨_, _, _, inc⟩ := part.dropFirst (r := r) mem
  have sub := (rows_disjoint_union_left.mp (rows_disjoint_union_left.mp whole.slots).2).2
  have next := inc _ whole.md
  have frame := (rows_disjoint_union_right.mp (rows_disjoint_union_left.mp next).2).1
  have out := whole.md
  rw [part.heap] at out
  have edge := (rows_disjoint_union_right.mp (rows_disjoint_union_left.mp
    (rows_disjoint_union_left.mp out).2).2).2
  have i3 : i ∈ h₃ := Finmap.mem_keys.mp (part.third.footprint.symm ▸ mem)
  refine ⟨⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_comm (inc _
    (rows_disjoint_comm (rows_disjoint_union_right.mp sub).1)), (rows_disjoint_union_right.mp sub).2⟩,
    next, whole.restDis⟩, ?_⟩
  rw [rows_insert_union (edge _ i3)]
  simp only [rankRows, keptRows, rows_union_assoc]
  rw [swap_left frame]

end DCH.Unified.Bootstrap.Functor

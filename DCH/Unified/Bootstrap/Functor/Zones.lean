module

public import DCH.Unified.Bootstrap.Functor.RankHeap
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

variable {l₀ : Layout j} {m : Rows 12} {dest cell : ℕ} {vs ws : List (Slot j)}

def controls (l : Layout j) := (l.header :: l.buckets).toFinset
def stationary (l : Layout j) (dest cell : ℕ) := insert cell (insert dest l.scan.toFinset)
def suffixKeys (l : Layout j) (dest cell : ℕ) (vs : List (Slot j)) :=
  (ids vs).toFinset ∪ stationary l dest cell

structure Zones (l : Layout j) (dest cell : ℕ) : Prop where
  unique : (ids l.ranks.flatten).Nodup
  old : Disjoint (ids l.ranks.flatten).toFinset (stationary l dest cell ∪ controls l)
  fixed : Disjoint (stationary l dest cell) (controls l)

theorem Zones.split (z : Zones l₀ dest cell) {pre : List (Slot j)}
    (eq : l₀.ranks.flatten = pre ++ (vs ++ ws)) :
    Disjoint (ids vs).toFinset (suffixKeys l₀ dest cell ws ∪ controls l₀) ∧
    Disjoint (suffixKeys l₀ dest cell ws) (controls l₀) := by
  have nd := z.unique
  have old := z.old
  simp only [eq, ids_eq, List.map_append, List.nodup_append, List.toFinset_append,
    Finset.disjoint_union_left, Finset.disjoint_union_right] at nd old
  simp only [suffixKeys, ids_eq, Finset.disjoint_union_left, Finset.disjoint_union_right]
  exact ⟨⟨⟨Finset.disjoint_left.mpr (fun _ hx hy => nd.2.1.2.2 _
    (List.mem_toFinset.mp hx) _ (List.mem_toFinset.mp hy) rfl), old.1.2.1⟩, old.2.2.1⟩,
    old.2.2.2, z.fixed⟩

theorem Valid.zones (ok : Valid J cp u x amount)
    {ticket : ℕ} {site : AddSite x.layout.metadata ts ticket} (res : Reserved s site) :
    Zones x.layout (scratchAddr J s) (cellAddr J s) := by
  have nd := ok.primary.unique
  have parts : x.layout.spine = (x.layout.header :: x.layout.buckets) ++
      (ids x.layout.ranks.flatten ++ x.layout.scan.reverse) := by
    simp [Layout.spine, ids_eq, ok.shape.free]
  rw [parts] at nd
  have dt := res.dest
  have ct := res.cell
  rw [← Finmap.mem_keys, ok.primary.keys, parts, List.toFinset_append,
    List.toFinset_append, List.toFinset_reverse] at dt ct
  simp only [Finset.mem_union, not_or] at dt ct
  have separate {as bs : List ℕ} (h : ∀ a ∈ as, ∀ b ∈ bs, a ≠ b) :
      Disjoint as.toFinset bs.toFinset :=
    Finset.disjoint_left.mpr fun _ ha hb => h _ (List.mem_toFinset.mp ha) _ (List.mem_toFinset.mp hb) rfl
  obtain ⟨_, right, split⟩ := List.nodup_append.mp nd
  have ds := separate (List.nodup_append.mp right).2.2
  have de := separate split
  rw [List.toFinset_append, List.toFinset_reverse, Finset.disjoint_union_right] at de
  rw [List.toFinset_reverse] at ds
  refine ⟨slot_names ok, Finset.disjoint_union_right.mpr ⟨?_, de.1.symm⟩, ?_⟩
  · exact Finset.disjoint_insert_right.mpr ⟨ct.2.1, Finset.disjoint_insert_right.mpr ⟨dt.2.1, ds⟩⟩
  · exact Finset.disjoint_insert_left.mpr ⟨ct.1, Finset.disjoint_insert_left.mpr ⟨dt.1, de.2.symm⟩⟩

theorem Valid.reserve_keys (ok : Valid J cp u x amount)
    {ticket : ℕ} {site : AddSite x.layout.metadata ts ticket} (res : Reserved s site) :
    (bookRows s site).keys =
      suffixKeys x.layout (scratchAddr J s) (cellAddr J s) x.layout.ranks.flatten ∪ controls x.layout := by
  rw [res.keys, ok.primary.keys]
  ext i
  simp [controls, suffixKeys, ids_eq, stationary, Layout.spine, ok.shape.free, or_assoc, or_comm, or_left_comm]


end DCH.Unified.Bootstrap.Functor

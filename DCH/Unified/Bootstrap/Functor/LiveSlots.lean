module

public import DCH.Unified.Bootstrap.Functor.PieceClosure
public import DCH.Unified.Bootstrap.Functor.BucketCut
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

variable {vs ws : List (Slot j)} {v : Slot j} {p : Point}
  {gs rs : List (List (Slot j))} {ps : List Point}

theorem ByRank.cover (order : ByRank j rs ps) : ps.toFinset = rankLive rs := by
  induction order with
  | nil => rfl
  | cons h _ ih => rw [List.toFinset_append, h, ih, rank_cons]

theorem Valid.lines (ok : Valid J cp u x amount) : u.data.live = rankLive x.layout.ranks :=
  ok.primary.live.symm.trans ok.shape.order.cover

theorem Valid.slots_apart (ok : Valid J cp u x amount) :
    x.layout.ranks.flatten.Pairwise (fun v w => Disjoint v.live w.live) := by
  refine (slot_routes ok).of_map.pairwise_of_forall_ne ?_
  intro a ha w hw ne
  apply Finset.disjoint_left.mpr
  intro p pa pw
  exact ne (unique_owner ok (ok.lines.symm ▸ rankLive_mem.mpr ⟨a, ha, pa⟩) ha hw pa pw)

theorem live_handles {i : ℕ} :
    i ∈ queueHandles (vs.map Slot.operand) ↔
    ∃ v ∈ vs, ∃ p ∈ v.live, v.handle p = i := by
  induction vs with
  | nil => simp [queueHandles]
  | cons v vs ih =>
    change i ∈ v.live.image v.handle ∪ queueHandles (vs.map Slot.operand) ↔ _
    simp [Finset.mem_image, ih]

theorem handle_in {a m : Rows 12} {keys : Finset ℕ} (rep : Slots12 J b tk keys m vs a) :
    queueHandles (vs.map Slot.operand) ⊆ a.keys := by
  intro i hi
  obtain ⟨w, hw, p, hp, rfl⟩ := live_handles.mp hi
  obtain ⟨st, _, rest, eq, _⟩ := rep.focus hw
  rw [eq, Finmap.keys_union]
  exact Finset.mem_union_left _ (by simpa using (J.handle_mem st.1).1 p hp)

theorem handle_append :
    queueHandles ((vs ++ ws).map Slot.operand) =
      queueHandles (vs.map Slot.operand) ∪ queueHandles (ws.map Slot.operand) := by
  ext i
  simp only [live_handles, Finset.mem_union, List.mem_append]
  grind

theorem slot_names (ok : Valid J cp u x amount) :
    (ids x.layout.ranks.flatten).Nodup := by
  have nd := ok.primary.unique
  rw [ids_eq]
  simp only [Layout.spine, List.nodup_cons, List.nodup_append] at nd
  exact nd.2.1.1.2.1

end DCH.Unified.Bootstrap.Functor

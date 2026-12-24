module

public import DCH.Unified.Bootstrap.Functor.TicketClosure
import Mathlib.Tactic

/-! Split the physical rank table at the abstract carry boundary. The
number of owner writes is bounded by the total weight of the consumed
groups, even after deletions have made individual groups sparse. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


def consumed (rs : List (List (Slot j))) := rs.take (Kinetic.plan (degree j) rs).levels
def pending (rs : List (List (Slot j))) := rs.drop (Kinetic.plan (degree j) rs).levels

theorem cut_ranks (rs : List (List (Slot j))) :
    rs = consumed rs ++ pending rs := (List.take_append_drop ..).symm

theorem cut_plan (rs : List (List (Slot j))) (small : ∀ vs ∈ rs, vs.length < degree j) :
    let a := Kinetic.plan (degree j) rs
    (consumed rs).length = a.levels ∧ (consumed rs).flatten = a.retired ∧
    (pending rs).head?.getD [] = a.first ∧ (pending rs).drop 1 = a.tail ∧
    ∀ vs ∈ consumed rs, vs.length + 1 = degree j := by
  induction rs with
  | nil => simp [consumed, pending, Kinetic.plan]
  | cons vs rs ih =>
    have lt := small vs List.mem_cons_self
    have rec_ := ih (fun w hw => small w (.tail _ hw))
    by_cases h : vs.length + 1 < degree j
    · simp [consumed, pending, Kinetic.plan, h]
    · have eq : vs.length + 1 = degree j := by omega
      simp only [consumed, pending, Kinetic.plan, h, ite_false, List.take_succ_cons,
        List.drop_succ_cons, List.length_cons, List.flatten_cons, List.mem_cons] at rec_ ⊢
      refine ⟨congrArg Nat.succ rec_.1, congrArg (vs ++ ·) rec_.2.1, rec_.2.2.1, rec_.2.2.2.1, ?_⟩
      intro w hw
      rcases hw with rfl | hw
      · exact eq
      · exact rec_.2.2.2.2 _ hw

theorem publish_plan (rs : List (List (Slot j))) (small : ∀ vs ∈ rs, vs.length < degree j)
    (v : Slot j) :
    publishRanks (consumed rs).length v (pending rs) =
      (Kinetic.plan (degree j) rs).finish v := by
  obtain ⟨len, _, first, tail, _⟩ := cut_plan rs small
  rw [publishRanks, len, first, tail, Kinetic.Plan.finish]

def rankLive (rs : List (List (Slot j))) := queueLive (rs.flatten.map Slot.operand)

theorem rankLive_mem {rs : List (List (Slot j))} {p : Point} :
    p ∈ rankLive rs ↔ ∃ v ∈ rs.flatten, p ∈ v.live := by
  unfold rankLive
  induction rs.flatten with
  | nil => simp [queueLive]
  | cons v vs ih =>
    change p ∈ v.live ∪ queueLive (vs.map Slot.operand) ↔ _
    simp [ih]

theorem rankLive_bound (rs : List (List (Slot j)))
    (bound : ∀ v ∈ rs.flatten, v.live.card ≤ v.weight) :
    (rankLive rs).card ≤ (rs.map scanMass).sum := by
  have total : (rs.map scanMass).sum = (rs.flatten.map Slot.weight).sum := by
    clear bound
    induction rs with
    | nil => rfl
    | cons v vs ih => simp [ih, scanMass]
  rw [total, rankLive]
  generalize rs.flatten = slots at bound ⊢
  induction slots with
  | nil => simp [queueLive]
  | cons v vs ih =>
    change (v.live ∪ queueLive (vs.map Slot.operand)).card ≤ v.weight + _
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (bound _ List.mem_cons_self)
      (ih (fun w hw => bound w (.tail _ hw))))

def moving (l : Layout j) := l.points.filter (fun p => decide (p ∈ rankLive (consumed l.ranks)))

theorem moving_bound (ok : Valid J cp u x amount) :
    (moving x.layout).length ≤ ((consumed x.layout.ranks).map scanMass).sum := by
  rw [moving, ← List.toFinset_card_of_nodup (ok.primary.nodup.filter _)]
  apply le_trans _ (rankLive_bound _ _)
  · exact Finset.card_le_card (fun p hp => of_decide_eq_true
      (List.mem_filter.mp (List.mem_toFinset.mp hp)).2)
  · intro v hv
    have all : v ∈ x.layout.ranks.flatten := by
      rw [cut_ranks x.layout.ranks, List.flatten_append]
      exact List.mem_append_left _ hv
    have block := (ok.primary.slots.focus all).1.1
    exact (Finset.card_le_card (J.live_sub_hist block)).trans (J.hist_le_weight block)

end DCH.Unified.Bootstrap.Functor

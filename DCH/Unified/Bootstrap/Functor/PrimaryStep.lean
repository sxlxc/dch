module

public import DCH.Unified.Bootstrap.PrimaryCatalog
public import DCH.Unified.Bootstrap.FunctorEpoch
import Mathlib.Tactic

/-! The scan chain follows decreasing insertion addresses. This order matters
when a new book assigns tickets to the survivors of a doubling. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog PrimaryCatalog PrimaryTicket
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {b : TicketBook} {j : ℕ} {M : PhysMerger} {J : PhysJoinDelete M}

theorem scan_add (s : TaggedPhase hs hp b j) (p : Point) (big room fresh permit) :
    (s.install p big room fresh permit).ret.scan.ret = p :: s.scan.ret := by
  let z := s.frame.add p big room fresh
  have addr : z.data.primary.address = s.count :=
    (s.frame.add_read p big room fresh).1.trans s.numbered
  have obs := (s.frame.add_read p big room fresh).2.2
  change (LocalPhase.scan z.after.read z.after.epoch.count).ret = _
  rw [z.count, (LocalPhase.scan_ok ..).1, List.range_succ, List.reverse_append,
    List.filterMap_append]
  have tail : (List.range s.count).reverse.filterMap z.after.read = s.scan.ret := by
    rw [TaggedPhase.scan, (LocalPhase.scan_ok ..).1]
    apply List.filterMap_congr
    intro i hi
    exact (obs i).trans (ite_eq_right (addr.symm ▸ (List.mem_range.mp (List.mem_reverse.mp hi)).ne))
  change ([s.count].filterMap z.after.read ++ (List.range s.count).reverse.filterMap z.after.read) = _
  rw [tail, List.filterMap_cons, obs, ite_eq_left addr.symm]
  rfl

private theorem filter_scan {read read' : ℕ → Option Point} {p : Point} {i : ℕ}
    (step : ∀ k, read' k = if k = i then none else read k)
    (atPoint : ∀ k, read k = some p ↔ k = i) (xs : List ℕ) :
    xs.filterMap read' = (xs.filterMap read).filter (· != p) := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    by_cases eq : k = i
    · subst k; simp [step i, (atPoint i).mpr rfl, ih]
    · have miss := mt (atPoint k).mp eq
      cases h : read k with
      | none => simp [step k, eq, h, ih]
      | some q =>
        have ne : q ≠ p := fun e => miss (e ▸ h)
        simp [step k, eq, h, ne, ih]

theorem scan_erase (s : TaggedPhase hs hp b j) (p : Point) (big live) :
    (s.remove p big live).ret.scan.ret = s.scan.ret.filter (· != p) := by
  let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p live)
  let z := s.frame.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  have rd : s.frame.read k.ret.1.1 = some p := by
    simp only [Outer.Catalog.Frame.read, Directory.lineAt, k.ret.2.1, Option.bind_some,
      k.ret.2.2.1, ite_true, k.ret.2.2.2]
  change (LocalPhase.scan z.after.read z.after.epoch.count).ret = _
  rw [z.count, (LocalPhase.scan_ok ..).1, TaggedPhase.scan, (LocalPhase.scan_ok ..).1]
  apply filter_scan (s.frame.erase_read _ _ k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono).2
  intro t
  exact ⟨fun h => Option.some.inj ((s.names _ _ h).symm.trans (s.names _ _ rd)), fun e => e.symm ▸ rd⟩

theorem scan_exact {s : TaggedPhase hs hp b j} {tk tickets prim head l}
    (h : PrimaryRep12 J s.frame b tk tickets prim head l) (order : l.points = s.scan.ret)
    (u : Desk) {frame : Rows 12} (arg : u.reg 0 = head)
    (heap : u.heap = prim ∪ (tickets ∪ frame)) (sep : prim.Disjoint tickets) :
    ∃ t a, primaryScan12.Runs u t (21 * s.scan.ret.length + 8) (u.size + s.scan.ret.length) ∧
      t.heap = a ∪ u.heap ∧ a.Disjoint u.heap ∧ a.keys.card = s.scan.ret.length ∧
      ScanList12 a (t.reg 1) s.scan.ret ∧ 21 * s.scan.ret.length + 8 ≤ 21 * s.count + 8 := by
  rw [← order]
  obtain ⟨t, a, run, out, dis, size, list, _, time⟩ := h.scan_runs u arg heap sep
  exact ⟨t, a, run, out, dis, size, list, time⟩

def sweepRate (J : PhysJoinDelete M) := PrimaryCatalog.clearRate J + J.C + 65

theorem sweep_primary {s : TaggedPhase hs hp b j} {tickets prim head l rt count pow hd} {state : TicketState}
    (h : PrimaryRep12 J s.frame b state.tkAddr tickets prim head l)
    (book : TicketRep12 tickets b rt count pow hd state)
    (u : ClearStore J) {nav frame : Rows 12}
    (eq : u.heap = tickets ∪ (prim ∪ (nav ∪ frame)))
    (dis : tickets.Disjoint (prim ∪ (nav ∪ frame))) (sep : prim.Disjoint (nav ∪ frame))
    (nf : nav.Disjoint frame) (closed : Closed10 (l.clean ∪ nav).keys (l.clean ∪ nav))
    (ptr : u.reg (auxReg J 1) = head) :
    ∃ t work, (primaryClear12 J).Runs u t work (u.size + 1) ∧
      t.heap = (l.clean ∪ nav) ∪ frame ∧ (l.clean ∪ nav).Disjoint frame ∧
      TicketRep12 l.clean b rt count pow hd state ∧
      work ≤ sweepRate J * (1 + prim.keys.card) := by
  obtain ⟨t, work, run, out, apart, _, keys, proj, _, price⟩ :=
    primaryClear12_runs J h u eq dis sep closed ptr
  refine ⟨t, work, run, out.trans (rows_union_assoc ..).symm, ?_, book.updateExtra keys proj, ?_⟩
  · exact rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp apart).2, nf⟩
  · obtain ⟨_, _, _, _, path⟩ := h.path
    have len := path.info.2.2.1
    have size := congrArg Finset.card h.keys
    rw [List.toFinset_card_of_nodup h.unique] at size
    simp only [Layout.spine, List.length_cons, List.length_append, List.length_map,
      List.length_reverse] at size
    exact FunctorEpoch.primary_clear_bound price (by omega) (by omega)
      (by rw [h.heap, rows_union_card h.separate])

end DCH.Unified.Bootstrap.Functor

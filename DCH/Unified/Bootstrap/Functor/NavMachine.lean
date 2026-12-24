module

public import DCH.Unified.Bootstrap.Functor.NavChunk
public import DCH.Unified.Bootstrap.PolyNavRun
import all DCH.Unified.Bootstrap.PolyNavRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNav
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open CostShadow PolyFleet PolyPage PolyPageOps PolyPageEdit PolyPageRepair
open PolyNavSplit PolyNavAlloc PolyNavZipper PolyNavPutStep PrimaryCallList
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

variable {S : PhysSecondary hp X} {E : RunContext} {a b d : RunImage S} {s t u : RunStore S}
  {m : RecordKeys.Mutable V} {h : Cursors} {P Q : Program S} {k l x y : ℕ}
attribute [local simp] port_eq rr_eq port_rr rr_port

structure SafeRun (E : RunContext) (a : RunImage S) (m : RecordKeys.Mutable V)
    (s : RunStore S) (h : Cursors) : Prop where
  heap : s.heap = a.owned ∪ E.frame
  dis : a.owned.Disjoint E.frame
  nav : SafeNav S a.l.c a.l.e a.l.addr a.l.lo a.l.hi E.lo E.hi E.tk a.l.pg E.point E.tag E.tickets
    a.owned a.l.res E.lines a.slot a.l.root a.l.nodes E.lineHead a.l.order E.lineOrder m
  linked : rootPageLinked m.tree.root
  keys : match m.tree.root with | .empty => True | .live k t => treeValidKeys E.tag k t
  isolated : PagesIsolated a.l.addr a.l.pg a.owned a.l.res a.slot (rootNodes m.tree.root)
  extra : ∀ k ref i, a.l.e k ref i = .nil
  valid : BucketMemory.Valid hp.toVerticalHeap E.point m.db
  bounds : validBounds E.tag E.lines m.bounds
  call : s.reg (port S 0) = h.call
  gone : s.reg (port S 1) = h.gone
  reports : s.reg (port S 2) = h.reports
  cursor : s.reg (port S 3) = h.keys
  degree : s.reg (port S 4) = .scalar (E.degree : ℝ)
  fb : s.reg (port S 5) = .ptr E.fallback
  nodes : s.reg (port S 6) = a.l.nodes
  root : s.reg (port S 7) = a.l.root
  nil : s.reg (port S 8) = .nil
  pool : s.reg (port S 9) = E.poolHead

theorem SafeRun.card (I : SafeRun E a m s h) : a.l.res.card = (rootNodes m.tree.root).toFinset.card := by
  rw [I.nav.resEq]
  exact Finset.card_image_of_injOn (fun x hx y hy eq => I.nav.bkt.pageInj x y
    ((I.nav.liveHeads x).mpr (List.mem_toFinset.mp hx)) ((I.nav.liveHeads y).mpr (List.mem_toFinset.mp hy)) eq)

theorem SafeRun.capacity (I : SafeRun E a m s h) :
    a.cap = a.reserve + S.spaceC * a.l.res.card := by
  have he := fleetCap_eq_history I.nav.bkt.toBucketRep _ I.nav.resEq
    (fun x hx => (I.nav.liveHeads x).mpr (List.mem_toFinset.mp hx))
  unfold RunImage.reserve RunImage.cap
  rw [he, I.card]; omega

theorem SafeRun.size (I : SafeRun E a m s h) :
    s.size ≤ E.frame.keys.card + a.nf + a.cap := by
  change s.heap.keys.card ≤ _
  rw [I.heap, union_card_of_disjoint I.dis]
  have : a.owned.keys.card ≤ a.nf + a.cap := I.nav.bkt.owned_card_le
  omega

theorem SafeRun.lookup (I : SafeRun E a m s h) {j row} (rd : E.frame.lookup j = some row) :
    s.heap.lookup j = some row := by
  rw [I.heap, Finmap.lookup_union_right (fun hm => I.dis j hm (Finmap.mem_of_lookup_eq_some rd)), rd]

theorem SafeRun.ticket (I : SafeRun E a m s h) {i} (hi : i ∈ E.lines) :
    ∃ row, s.heap.lookup (E.tk i) = some row ∧ row 6 = .ptr (a.l.c.nodes.address (.line i)) := by
  obtain ⟨_, _, _, _, row, rd, h6⟩ := I.nav.lineBounds i hi
  exact ⟨row, by rw [I.heap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd], h6⟩

theorem SafeRun.count (I : SafeRun E a m s h) (i : ℕ) :
    (m.db.links.actual.owner i).elim 0 (fun v => m.db.links.actual.count v) ≤ E.lines.card := by
  cases m.db.links.actual.owner i with
  | none => exact Nat.zero_le _
  | some v => exact actual_count_le_lines I.nav.forget I.valid v

theorem SafeRun.extents (I : SafeRun E a m s h) :
    ∀ v ∈ rootNodes m.tree.root, (∀ q ∈ (m.tree.extents v).lo.origin, q.Valid E.tag) ∧
      (∀ q ∈ (m.tree.extents v).hi.origin, q.Valid E.tag) := by
  have ht := I.nav.tree
  have hv := I.keys
  cases hr : m.tree.root with
  | empty => simp [rootNodes]
  | live k tr =>
    rw [hr] at ht hv
    change treeValidKeys E.tag k tr at hv
    have hw := ht.2
    change ∀ v ∈ treeNodes k tr, _
    clear ht hr
    induction k with
    | zero =>
      intro v hmem
      obtain rfl := List.mem_singleton.mp hmem
      rw [hw.2.2]; exact ⟨hv, hv⟩
    | succ k ih =>
      intro v hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · rw [hw.2.2.1]
        have hvp := hv.1
        simp only [RecordKeys.self, RecordKeys.entry]
        cases hdir : tr.2.dir <;> rw [hdir] at hvp
        · exact hvp
        · exact ⟨hvp.1, hvp.2.1⟩
      · obtain ⟨ch, hc, hch⟩ := List.mem_flatMap.mp hm
        exact ih ch.data (hv.2 ch hc) (hw.2.2.2.2.2 ch hc).2.2 v hch

theorem safe_peak_le (I : SafeRun E a m s h) (hg : a.nf ≤ b.nf) (x : ℕ) :
    E.frame.keys.card + (S.spaceC + 9) * b.nf + a.cap + S.spaceC * x +
      E.lines.card + S.spaceC + 100 ≤ runPeak E a b x := by
  have hn : a.l.res.card ≤ a.nf := I.card.symm ▸ safe_liveNodes_card_le_nonFleet I.nav
  have hm := Nat.mul_le_mul_left S.spaceC (hn.trans hg)
  unfold runPeak
  rw [I.capacity, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  omega

theorem SafeRun.peak (I : SafeRun E a m s h) : s.size ≤ runPeak E a a 0 := by
  have h1 := safe_peak_le I le_rfl 0
  have h2 := I.size
  rw [Nat.add_mul] at h1
  omega

theorem SafeRun.done (I : SafeRun E a m s h) {test : Comparison (RunRegs S)}
    (stop : test.target s = some true) (hk : 1 ≤ k) :
    RunBound E (.repeatUntil test (port S 8) P) s a s a k 0 :=
  ⟨le_rfl, by simp, 1, (Routine.until_done stop).mono le_rfl I.peak, by omega⟩

theorem SafeRun.script (I : SafeRun E a m s h) {p : Script (RunRegs S) 12}
    (ev : p.exec s = some t) (cost : p.cost ≤ k) :
    RunBound E (p.code (port S 8)) s a t a k 0 :=
  ⟨le_rfl, by simp, _, ((p.sound _ ev).1).mono le_rfl I.peak, by omega⟩

theorem SafeRun.regs (I : SafeRun E a m s h) {h' : Cursors} (he : t.heap = s.heap)
    (c : t.reg (port S 0) = h'.call) (g : t.reg (port S 1) = h'.gone)
    (r : t.reg (port S 2) = h'.reports) (k : t.reg (port S 3) = h'.keys)
    (keep : ∀ i : Fin 10, 4 ≤ i.val → t.reg (port S i) = s.reg (port S i)) :
    SafeRun E a m t h' :=
  ⟨he.trans I.heap, I.dis, I.nav, I.linked, I.keys, I.isolated, I.extra, I.valid, I.bounds,
    c, g, r, k, (keep 4 (by decide)).trans I.degree, (keep 5 (by decide)).trans I.fb,
    (keep 6 (by decide)).trans I.nodes, (keep 7 (by decide)).trans I.root, (keep 8 (by decide)).trans I.nil,
    (keep 9 (by decide)).trans I.pool⟩

theorem SafeRun.low (I : SafeRun E a m s h) (he : t.heap = s.heap)
    (keep : ∀ i, t.reg (port S i) = s.reg (port S i)) : SafeRun E a m t h :=
  I.regs he ((keep 0).trans I.call) ((keep 1).trans I.gone) ((keep 2).trans I.reports)
    ((keep 3).trans I.cursor) (fun i _ => keep i)

end DCH.Unified.Bootstrap.PolyNav

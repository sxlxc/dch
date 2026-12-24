module

public import DCH.Unified.Bootstrap.Functor.NavMachine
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

theorem safe_keyStep_runs (I : SafeRun E a m s h) {p row j} {key : RecordKeys.Key}
    (f : Fin 12) (cur : h.keys = .ptr p) (rd : E.frame.lookup p = some row)
    (rf : row f = .ptr j) (own : KeyOwned12 E.tickets E.frame j key)
    (valid : ∀ q ∈ key.origin, q.Valid E.tag) :
    let z := RecordKeys.insertKey hp.toVerticalHeap E.point E.degree m key
    let zC := RecordKeys.insertKey (costHeap D) E.point E.degree (costState m) key
    ∃ t b, SafeRun E b z.ret.data t h ∧ zC.ret.data = costState z.ret.data ∧
      RunBound E (keyStep S f) s a t b (insertKeyRate S * zC.time + 20) 0 := by
  let s1 := (((((s.put (rr S 5) a.l.nodes).put (rr S 9) (.scalar E.degree)).put
    (rr S 10) (.ptr j)).put (rr S 15) a.l.root).put (rr S 18) (.ptr E.fallback)).put (rr S 19) .nil
  have ev : (loadKey S f).exec s = some s1 := by
    simp [loadKey, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, I.nodes, I.degree,
      I.cursor, cur, I.lookup rd, rf, I.root, I.fb, s1]
  have st := ((loadKey S f).sound (port S 8) ev).1
  obtain ⟨u, c, e, addr, lo, hi, pg, o, res, sl, root, nodes, ord, w, r, he, hd, hn, hl, hv, iso,
    en, ng, _, cap, credit, r5, r15, _⟩ :=
    safe_polyNavInsertKey_balance_runs S ⟨s1.reg ∘ insBank S, s1.heap⟩ I.heap I.dis I.nav I.valid I.linked
      I.keys I.isolated I.extra I.bounds E.positive own valid E.atFb E.valid
      (by change s1.reg (rr S 5) = _; simp [s1, Store.put])
      (by change s1.reg (rr S 9) = _; simp [s1, Store.put])
      (by change s1.reg (rr S 10) = _; simp [s1, Store.put])
      (by change s1.reg (rr S 15) = _; simp [s1, Store.put])
      (by change s1.reg (rr S 18) = _; simp [s1, Store.put]) (by change s1.reg (rr S 19) = _; simp [s1, Store.put])
  obtain ⟨s2, st2, h2, emb, outside⟩ := regMap_emb_runs _ (insBank S) s1 r
  have keep : ∀ i, s2.reg (port S i) = s.reg (port S i) := fun i =>
    (outside _ (fun ⟨j, hj⟩ => port_ne S i j hj.symm)).trans (by simp [s1, Store.put])
  have h5 : s2.reg (rr S 5) = nodes := (emb _).trans r5
  have h15 : s2.reg (rr S 15) = root := (emb _).trans r15
  let t := (s2.put (port S 6) nodes).put (port S 7) root
  have ev2 : (saveKey S).exec s2 = some t := by
    simp [saveKey, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, h5, h15, t]
  let b : RunImage S := ⟨⟨c, e, addr, lo, hi, pg, res, root, nodes, ord⟩, o, sl⟩
  let z := RecordKeys.insertKey hp.toVerticalHeap E.point E.degree m key
  have post := splits_post hp E.point m.db I.valid m.bounds (RecordKeys.put E.degree key m.tree).ret.events
  have J : SafeRun E b z.ret.data t h := by
    refine ⟨h2.trans he, hd, hn, hl, hv, iso, en, post.1, I.bounds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [t, Store.put, keep, I.call, I.gone, I.reports, I.cursor, I.degree, I.fb, I.nil, I.pool, b]
  refine ⟨t, b, J, congrArg (fun db => RecordKeys.Mutable.mk z.ret.data.tree db m.bounds) post.2,
    ng, ?_, _, (Routine.seq_runs (port S 8) st (Routine.seq_runs (port S 8) st2
      ((saveKey S).sound (port S 8) ev2).1)).mono le_rfl ?_, ?_⟩
  · have hc : b.cap + S.spaceC * a.l.res.card ≤ a.cap + S.spaceC * b.l.res.card := by
      rw [I.card, J.card]; exact cap
    rw [J.capacity, I.capacity] at hc
    omega
  · have pk := safe_peak_le I (b := b) ng 0
    change max s.size (max (E.frame.keys.card + (S.spaceC + 9) * b.nf + a.cap +
      E.lines.card + S.spaceC + 100) s2.size) ≤ _
    have sz : s2.size ≤ E.frame.keys.card + (S.spaceC + 9) * b.nf + a.cap +
      E.lines.card + S.spaceC + 100 := st2.output_size
    have sz0 := I.size
    have ng' : a.nf ≤ b.nf := ng
    rw [Nat.add_mul] at pk ⊢
    rw [Nat.add_mul] at sz
    omega
  · have h1 : (loadKey S f).cost ≤ 12 := by simp [loadKey, ops, Script.cost]
    have h2' : (saveKey S).cost ≤ 4 := by simp [saveKey, ops, Script.cost]
    change _ + fleetCredit res sl ≤ fleetCredit a.l.res a.slot + _
    unfold costState
    omega

theorem safe_advance_runs (I : SafeRun E a m s h) (i : Fin 10) (f : Fin 12)
    {p row} (cur : s.reg (port S i) = .ptr p) (rd : E.frame.lookup p = some row) :
    RunBound E (advance S i f) s a (s.put (port S i) (row f)) a 2 0 := by
  unfold advance
  apply I.script
  · simp [ops, Script.exec, Atom.exec, cur, I.lookup rd]
  · simp [ops, Script.cost]

theorem safe_polyNavKeys_runs (I : SafeRun E a m s h) {rs}
    (hr : ReportListOwned12 E.tk E.lines E.tag E.tickets E.frame h.keys rs) :
    let z := RecordKeys.keys hp.toVerticalHeap E.point E.degree m (RecordKeys.endpoints rs)
    let zC := RecordKeys.keys (costHeap D) E.point E.degree (costState m) (RecordKeys.endpoints rs)
    ∃ t b, SafeRun E b z.ret.data t { h with keys := .nil } ∧ zC.ret.data = costState z.ret.data ∧
      RunBound E (polyNavKeys S) s a t b (listRate S * zC.time) 0 := by
  induction rs generalizing a m s h with
  | nil =>
    have he : h.keys = .nil := hr
    refine ⟨s, a, by rw [← he]; exact I, rfl, I.done ?_ ?_⟩
    · simp [Comparison.target, I.cursor, he, I.nil]
    · change 1 ≤ listRate S * 1; have := rate_min S; omega
  | cons r rs ih =>
    obtain ⟨p, row, j, k, _, nxt, cur, rd, r0, r1, _, r3, _, lo, hi, vl, vh, _, rest⟩ := hr
    obtain ⟨s1, a1, J, sh1, b1⟩ := safe_keyStep_runs I 0 cur rd r0 lo vl
    obtain ⟨s2, a2, K, sh2, b2⟩ := safe_keyStep_runs J 1 cur rd r1 hi vh
    let s3 := s2.put (port S 3) (row 3)
    have b3 := safe_advance_runs K 3 3 (K.cursor.trans cur) rd
    have L : SafeRun E a2 (RecordKeys.insertKey hp.toVerticalHeap E.point E.degree (RecordKeys.insertKey hp.toVerticalHeap E.point E.degree m r.lo).ret.data r.hi).ret.data s3 { h with keys := nxt } := by
      refine K.regs rfl ?_ ?_ ?_ ?_ ?_
      · simp [s3, Store.put, K.call]
      · simp [s3, Store.put, K.gone]
      · simp [s3, Store.put, K.reports]
      · simp [s3, Store.put, r3]
      · intro i hi; exact Function.update_of_ne (fun eq => by simp only [port_eq] at eq; subst i; omega) ..
    obtain ⟨t, b, T, sh, bt⟩ := ih L rest
    refine ⟨t, b, T, ?_, ?_⟩
    · simp only [RecordKeys.keys, RecordKeys.endpoints, List.flatMap_cons, List.cons_append,
        List.nil_append, Sentinels.Symbolic.walk, sh1, sh2]
      exact sh
    · have body := b1.seq (b2.seq b3 le_rfl rfl) le_rfl rfl
      apply body.loop bt
      · simp [Comparison.target, I.cursor, cur, I.nil]
      · simp only [RecordKeys.keys, RecordKeys.endpoints, List.flatMap_cons, List.cons_append,
          List.nil_append, Sentinels.Symbolic.walk, sh1, sh2, listRate, Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      · rfl

theorem SafeRun.afterWrite (I : SafeRun E a m s h) {o sl} {n : RecordKeys.Mutable V}
    {z : RecordKeys.Mutable (Finset Point × ℕ)}
    (he : t.heap = o ∪ E.frame) (hd : o.Disjoint E.frame)
    (hn : SafeNav S a.l.c a.l.e a.l.addr a.l.lo a.l.hi E.lo E.hi E.tk a.l.pg E.point E.tag E.tickets
      o a.l.res E.lines sl a.l.root a.l.nodes E.lineHead a.l.order E.lineOrder n)
    (iso : PagesIsolated a.l.addr a.l.pg o a.l.res sl (rootNodes m.tree.root))
    (post : SafePost hp E.point E.tag E.lines m n z)
    (keep : ∀ i, t.reg (port S i) = s.reg (port S i)) :
    SafeRun E (a.replace o sl) n t h :=
  ⟨he, hd, hn, by rw [post.tree]; exact I.linked, by rw [post.tree]; exact I.keys,
    by rw [post.tree]; exact iso, I.extra, post.valid, post.bounds, (keep 0).trans I.call,
    (keep 1).trans I.gone, (keep 2).trans I.reports, (keep 3).trans I.cursor,
    (keep 4).trans I.degree, (keep 5).trans I.fb, (keep 6).trans I.nodes, (keep 7).trans I.root,
    (keep 8).trans I.nil, (keep 9).trans I.pool⟩

theorem SafeRun.fixed (I : SafeRun E a m s h) {o sl w p}
    (run : P.Runs s t w p) (nf : nonFleet o a.l.res sl = a.nf)
    (cap : fleetCap a.l.res sl ≤ a.cap + S.spaceC * x)
    (credit : w + fleetCredit a.l.res sl ≤ a.credit + k)
    (sz : p ≤ E.frame.keys.card + a.nf + a.cap + S.spaceC * x + E.lines.card + S.spaceC + 100) :
    RunBound E P s a t (a.replace o sl) k x := by
  refine ⟨nf.ge, ?_, w, run.mono le_rfl ?_, credit⟩
  · change fleetCap a.l.res sl - S.spaceC * a.l.res.card ≤ a.reserve + _
    rw [I.capacity] at cap; omega
  · have hn : a.nf ≤ (a.replace o sl).nf := nf.ge
    have pk := safe_peak_le I hn x
    rw [Nat.add_mul] at pk
    omega

theorem safe_retire_cap (I : SafeRun E a m s h) {o sl i}
    (hb : SafeBuckets S a.l.c a.l.e a.l.addr E.point o a.l.res sl
      (RecordKeys.write hp.toVerticalHeap E.point m i none).ret.data.db) :
    fleetCap a.l.res sl ≤ a.cap := by
  let U := (rootNodes m.tree.root).toFinset
  have live : ∀ v ∈ U, Incidence.Ref.head v ∈ a.l.c.nodes.live :=
    fun v hv => (I.nav.liveHeads v).mpr (List.mem_toFinset.mp hv)
  unfold RunImage.cap
  rw [fleetCap_eq_history hb.toBucketRep U I.nav.resEq live, fleetCap_eq_history I.nav.bkt.toBucketRep U I.nav.resEq live]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  let db := (BucketMemory.editHome m.db i none).ret
  change fleetHistory U (BucketMemory.tidy hp.toVerticalHeap E.point db (m.db.links.actual.owner i)).ret ≤ fleetHistory U db
  cases ho : m.db.links.actual.owner i with
  | none => exact le_rfl
  | some u =>
    simp only [BucketMemory.tidy, BucketMemory.repair]
    split
    · have hu : u ∈ U := List.mem_toFinset.mpr ((I.nav.liveHeads u).mp (I.nav.bkt.reg.room .actual i u ho))
      have v := (BucketMemory.editHome_ok hp.toVerticalHeap E.point m.db I.valid i none).1
      have hc := BucketMemory.clear_ok hp.toVerticalHeap E.point db v u
      have hl : (BucketMemory.clear hp.toVerticalHeap db u).ret.2.length ≤ (db.heaps u).epoch.history := by
        rw [hc.2.2.2.1]
        exact (I.nav.bkt.count_eq_live I.valid (u := u)).le.trans (m.db.heaps u).epoch.subset
      have he : fleetHistory U (BucketMemory.clear hp.toVerticalHeap db u).ret.1 +
          (db.heaps u).epoch.history = fleetHistory U db := by
        unfold fleetHistory
        rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hu]
        have rest : ∑ j ∈ U.erase u, ((BucketMemory.clear hp.toVerticalHeap db u).ret.1.heaps j).epoch.history =
            ∑ j ∈ U.erase u, (db.heaps j).epoch.history := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [BucketMemory.clear, (Finset.mem_erase.mp hj).1]
        rw [rest, Nat.add_comm _ (db.heaps u).epoch.history]
        simp [BucketMemory.clear, SecondaryStore.empty]
      have hr := history_replenish_le (hp := hp) E.point U
        (BucketMemory.clear hp.toVerticalHeap db u).ret.1 (BucketMemory.clear hp.toVerticalHeap db u).ret.2
      simp only [BucketMemory.clean]; omega
    · exact le_rfl

theorem safe_retireStep_runs (I : SafeRun E a m s h) {i p row}
    (cur : h.gone = .ptr p) (rd : E.frame.lookup p = some row)
    (r0 : row 0 = .ptr (E.tk i)) (hi : i ∈ E.lines) :
    let z := RecordKeys.write hp.toVerticalHeap E.point m i none
    let zC := RecordKeys.write (costHeap D) E.point (costState m) i none
    ∃ t o sl, SafeRun E (a.replace o sl) z.ret.data t h ∧ zC.ret.data = costState z.ret.data ∧
      WritesKept a.l.c E.lo E.hi E.lines a.l.res a.slot sl a.owned o ∧
      fleetCap a.l.res sl ≤ a.cap ∧
      RunBound E (retireStep S) s a t (a.replace o sl) (polyNavRate S * zC.time + 11) 0 := by
  obtain ⟨tk, tr, t6⟩ := I.ticket hi
  let v := ((((s.put (rr S 0) (.ptr (E.tk i))).put (rr S 0) (.ptr (a.l.c.nodes.address (.line i)))).put
    (rr S 1) .nil).put (rr S 18) (.ptr E.fallback)).put (rr S 19) .nil
  have ev : (retirePrep S).exec s = some v := by
    simp [retirePrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, I.fb, I.gone, cur, I.lookup rd, r0, tr, t6, v]
  have J : SafeRun E a m v h := I.low rfl (by intro j; simp [v, Store.put])
  have fb : PointAt12 s.heap E.fallback E.fb := by
    obtain ⟨r, hr, rest⟩ := E.atFb
    exact ⟨r, I.lookup hr, rest⟩
  obtain ⟨u, o, sl, w, r, he, hd, hn, nf, foot, iso, cr, _⟩ :=
    safe_writeOwned_runs S (i := i) (d := none) (uALo := 0) (uAHi := 0) (uCLo := 0) (uCHi := 0)
      ⟨v.reg ∘ navBank S, v.heap⟩ I.heap I.dis I.nav I.valid I.isolated I.extra hi E.valid fb I.extents trivial
      (by change v.reg (rr S 0) = _; simp [v, Store.put])
      (by change v.reg (rr S 1) = .nil; simp [v, Store.put])
      (by simp) (by simp) (by simp) (by simp)
      (by change v.reg (rr S 18) = _; simp [v, Store.put])
      (by change v.reg (rr S 19) = _; simp [v, Store.put])
  obtain ⟨t, run, ht, keep⟩ := liftNav _ v r
  have cap := safe_retire_cap I (i := i) hn.bkt
  have post : SafePost hp E.point E.tag E.lines m (RecordKeys.write hp.toVerticalHeap E.point m i none).ret.data
      (RecordKeys.write (costHeap D) E.point (costState m) i none).ret.data := by
    refine ⟨rfl, write_valid_db E.point m I.valid I.nav.bkt.distinct i none, ?_, ?_⟩
    · intro j hj
      by_cases h : j = i
      · simp [RecordKeys.write, h, RecordKeys.Key.origin]
      · simpa [RecordKeys.write, h] using I.bounds j hj
    · exact congrArg (fun db => RecordKeys.Mutable.mk m.tree db
        (RecordKeys.write hp.toVerticalHeap E.point m i none).ret.data.bounds)
        (shadowDB_write E.point m I.valid I.nav.bkt.distinct i none).symm
  have a1 := I.script ev (show (retirePrep S).cost ≤ 10 by simp [retirePrep, ops, Script.cost])
  have a2 := J.fixed (x := 0) run nf (by simpa using cap) cr (by
    have cnt := I.count i
    unfold RunImage.nf RunImage.cap at *
    omega)
  exact ⟨t, o, sl, J.afterWrite (ht.trans he) hd hn iso post keep, post.shadow, foot, cap,
    a1.seq a2 (by unfold costState; omega) rfl⟩

theorem safe_polyNavRetireList_runs (I : SafeRun E a m s h) {gone}
    (hr : TkList12 E.tk E.frame h.gone gone) (mem : ∀ i ∈ gone, i ∈ E.lines) :
    let z := RecordKeys.writeAll hp.toVerticalHeap E.point m (RecordKeys.retired gone)
    let zC := RecordKeys.writeAll (costHeap D) E.point (costState m) (RecordKeys.retired gone)
    ∃ t o sl, SafeRun E (a.replace o sl) z.ret.data t { h with gone := .nil } ∧
      zC.ret.data = costState z.ret.data ∧
      WritesKept a.l.c E.lo E.hi E.lines a.l.res a.slot sl a.owned o ∧
      nonFleet o a.l.res sl = a.nf ∧ fleetCap a.l.res sl ≤ a.cap ∧
      RunBound E (polyNavRetireList S) s a t (a.replace o sl) (listRate S * zC.time) 0 := by
  induction gone generalizing a m s h with
  | nil =>
    have he : h.gone = .nil := hr
    refine ⟨s, a.owned, a.slot, by rw [← he]; exact I, rfl, .refl, rfl, le_rfl, I.done ?_ ?_⟩
    · simp [Comparison.target, I.gone, he, I.nil]
    · change 1 ≤ listRate S * 1; have := rate_min S; omega
  | cons i xs ih =>
    obtain ⟨p, row, nxt, cur, rd, r0, r1, _, rest⟩ := hr
    obtain ⟨v, o, sl, J, sh, ft, cap, b1⟩ := safe_retireStep_runs I cur rd r0 (mem i (.head _))
    have b2 := safe_advance_runs J 1 1 (J.gone.trans cur) rd
    have K := J.regs (t := v.put (port S 1) (row 1)) (h' := {h with gone := nxt}) rfl
      (by simp [Store.put, J.call]) (by simp [Store.put, r1]) (by simp [Store.put, J.reports])
      (by simp [Store.put, J.cursor])
      (by intro j hj; exact Function.update_of_ne (fun eq => by simp only [port_eq] at eq; subst j; omega) ..)
    obtain ⟨t, o', sl', T, sh', ft', _, cap', bt⟩ := ih K rest (fun j hj => mem j (.tail _ hj))
    have foot := ft.trans ft'
    refine ⟨t, o', sl', T, ?_, foot, congrArg Finset.card foot.keys, cap'.trans cap, ?_⟩
    · simp only [RecordKeys.writeAll, RecordKeys.retired, List.map_cons, Sentinels.Symbolic.walk, sh]
      exact sh'
    · apply (b1.seq b2 le_rfl rfl).loop bt
      · simp [Comparison.target, I.gone, cur, I.nil]
      · simp only [RecordKeys.writeAll, RecordKeys.retired, List.map_cons, Sentinels.Symbolic.walk,
          sh, listRate, insertKeyRate, Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      · rfl

end DCH.Unified.Bootstrap.PolyNav

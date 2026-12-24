module

public import DCH.Unified.Bootstrap.Functor.NavKeys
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

theorem safe_chunkStep_runs (I : SafeRun E a m s h) {p r rs}
    (cur : h.reports = .ptr p)
    (hr : ReportListOwned12 E.tk E.lines E.tag E.tickets E.frame (.ptr p) (r :: rs)) :
    let z := RecordKeys.writeChunk hp.toVerticalHeap E.point m r
    let zC := RecordKeys.writeChunk (costHeap D) E.point (costState m) r
    ∃ t o sl, SafeRun E (a.replace o sl) z.ret.data t h ∧ zC.ret.data = costState z.ret.data ∧
      WritesKept a.l.c E.lo E.hi E.lines a.l.res a.slot sl a.owned o ∧
      fleetCap a.l.res sl ≤ a.cap + S.spaceC * r.arcs.length ∧
      RunBound E (chunkStep S) s a t (a.replace o sl) ((polyNavRate S + 30) * zC.time + 9) r.arcs.length := by
  let v := (((s.put (rr S 11) (.ptr p)).put (rr S 12) a.l.root).put
    (rr S 18) (.ptr E.fallback)).put (rr S 19) .nil
  have ev : (chunkPrep S).exec s = some v := by
    simp [chunkPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, I.reports, cur, I.root, I.fb, v]
  have J : SafeRun E a m v h := I.low rfl (by intro j; simp [v, Store.put])
  obtain ⟨u, o, sl, w, r0, he, hd, hn, nf, foot, iso, post, cap, cr, _⟩ :=
    safe_ownedChunk_runs S ⟨v.reg ∘ navBank S, v.heap⟩ I.heap I.dis I.nav I.valid I.isolated I.extra I.bounds
      I.keys I.extents E.valid E.atFb hr
      (by change v.reg (rr S 11) = _; simp [v, Store.put])
      (by change v.reg (rr S 12) = _; simp [v, Store.put])
      (by change v.reg (rr S 18) = _; simp [v, Store.put])
      (by change v.reg (rr S 19) = _; simp [v, Store.put])
  obtain ⟨t, run, ht, keep⟩ := liftNav _ v r0
  have a1 := I.script ev (show (chunkPrep S).cost ≤ 8 by simp [chunkPrep, ops, Script.cost])
  have a2 := J.fixed (x := r.arcs.length) run nf cap cr (by
    unfold RunImage.nf RunImage.cap; rw [Nat.mul_add, Nat.mul_one]; omega)
  exact ⟨t, o, sl, J.afterWrite (ht.trans he) hd hn iso post keep, post.shadow, foot, cap,
    a1.seq a2 (by unfold costState; omega) (Nat.zero_add _)⟩

theorem safe_polyNavWriteChunks_runs (I : SafeRun E a m s h) {rs}
    (hr : ReportListOwned12 E.tk E.lines E.tag E.tickets E.frame h.reports rs) :
    let z := Sentinels.Symbolic.walk (RecordKeys.writeChunk hp.toVerticalHeap E.point) m rs
    let zC := Sentinels.Symbolic.walk (RecordKeys.writeChunk (costHeap D) E.point) (costState m) rs
    ∃ t o sl, SafeRun E (a.replace o sl) z.ret.data t { h with reports := .nil } ∧
      zC.ret.data = costState z.ret.data ∧
      WritesKept a.l.c E.lo E.hi E.lines a.l.res a.slot sl a.owned o ∧
      nonFleet o a.l.res sl = a.nf ∧ fleetCap a.l.res sl ≤ a.cap + S.spaceC * totalArcs rs ∧
      RunBound E (polyNavWriteChunks S) s a t (a.replace o sl) (listRate S * zC.time) (totalArcs rs) := by
  induction rs generalizing a m s h with
  | nil =>
    have he : h.reports = .nil := hr
    refine ⟨s, a.owned, a.slot, by rw [← he]; exact I, rfl, .refl, rfl, Nat.le_add_right .., I.done ?_ ?_⟩
    · simp [Comparison.target, I.reports, he, I.nil]
    · change 1 ≤ listRate S * 1; have := rate_min S; omega
  | cons r rs ih =>
    have hr' := hr
    obtain ⟨p, row, _, _, _, nxt, cur, rd, _, _, _, r3, _, _, _, _, _, _, rest⟩ := hr
    rw [cur] at hr'
    obtain ⟨v, o, sl, J, sh, ft, cap, b1⟩ := safe_chunkStep_runs I cur hr'
    have b2 := safe_advance_runs J 2 3 (J.reports.trans cur) rd
    have K := J.regs (t := v.put (port S 2) (row 3)) (h' := {h with reports := nxt}) rfl
      (by simp [Store.put, J.call]) (by simp [Store.put, J.gone]) (by simp [Store.put, r3])
      (by simp [Store.put, J.cursor])
      (by intro j hj; exact Function.update_of_ne (fun eq => by simp only [port_eq] at eq; subst j; omega) ..)
    obtain ⟨t, o', sl', T, sh', ft', _, cap', bt⟩ := ih K rest
    have foot := ft.trans ft'
    refine ⟨t, o', sl', T, ?_, foot, congrArg Finset.card foot.keys, ?_, ?_⟩
    · simp only [Sentinels.Symbolic.walk, sh]; exact sh'
    · change fleetCap a.l.res sl' ≤ fleetCap a.l.res sl + _ at cap'
      rw [totalArcs, Nat.mul_add]; omega
    · apply (b1.seq b2 le_rfl rfl).loop bt
      · simp [Comparison.target, I.reports, cur, I.nil]
      · simp only [Sentinels.Symbolic.walk, sh, listRate, insertKeyRate, Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      · simp [totalArcs]

theorem safe_polyNavTransact_runs (I : SafeRun E a m s h) {gone rs}
    (hg : TkList12 E.tk E.frame h.gone gone) (mem : ∀ i ∈ gone, i ∈ E.lines)
    (hr : ReportListOwned12 E.tk E.lines E.tag E.tickets E.frame h.reports rs) :
    let z := RecordKeys.transact hp.toVerticalHeap E.point E.degree m gone rs
    let zC := RecordKeys.transact (costHeap D) E.point E.degree (costState m) gone rs
    ∃ t b, SafeRun E b z.ret.data t ⟨h.call, .nil, .nil, .nil⟩ ∧
      zC.ret.data = costState z.ret.data ∧
      RunBound E (polyNavTransact S) s a t b (listRate S * zC.time) (totalArcs rs) := by
  let v := s.put (port S 3) h.reports
  have ev : (assign (.copy (port S 2) (port S 3)) : Script (RunRegs S) 12).exec s = some v := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, I.reports, v]
  have b0 := I.script (k := 2) ev (by simp [assign, Script.cost])
  have J := I.regs (t := v) (h' := {h with keys := h.reports}) rfl
    (by simp [v, Store.put, I.call]) (by simp [v, Store.put, I.gone])
    (by simp [v, Store.put, I.reports]) (by simp [v, Store.put])
    (by intro j hj; exact Function.update_of_ne (fun eq => by simp only [port_eq] at eq; subst j; omega) ..)
  obtain ⟨s1, a1, K, sh1, b1⟩ := safe_polyNavKeys_runs J hr
  obtain ⟨s2, o2, sl2, L, sh2, _, _, _, b2⟩ := safe_polyNavRetireList_runs K hg mem
  obtain ⟨t, o, sl, T, sh3, _, _, _, b3⟩ := safe_polyNavWriteChunks_runs L hr
  refine ⟨t, _, T, ?_, b0.seq (b1.seq (b2.seq b3 le_rfl rfl) le_rfl rfl) ?_ (by simp)⟩
  · simp only [RecordKeys.transact, sh1, sh2]; exact sh3
  · simp only [RecordKeys.transact, sh1, sh2, Nat.mul_add]
    have := rate_min S
    omega

theorem safe_erase_shadow (I : SafeRun E a m s h) (i : ℕ) :
    (BucketMemory.erase (costHeap D) E.point (shadowDB m.db) i).ret =
      shadowDB (BucketMemory.erase hp.toVerticalHeap E.point m.db i).ret := by
  symm
  cases ho : m.db.links.actual.owner i with
  | none => simp only [BucketMemory.erase, shadowDB, ho]
  | some u =>
    simp only [BucketMemory.erase, shadowDB, ho]
    congr 1; funext v
    by_cases hv : v = u
    · subst hv
      have hm : E.point i ∈ Columns.Dictionary.contents (m.db.heaps v).members :=
        (I.valid.2.2 (E.point i) v).mpr ⟨i, ho, rfl⟩
      simpa using shadowStore_erase hp.toVerticalHeap (m.db.heaps v) (I.valid.2.1 v) (E.point i) hm
    · simp [hv]

theorem safe_polyNavEraseLine_runs (I : SafeRun E a m s h) (j : ℕ) {i}
    (cur : h.gone = .ptr (E.tk i)) (mem : i ∈ E.lines) :
    let z := RecordKeys.Call.exec hp.toVerticalHeap E.point j m (.erase i)
    let zC := RecordKeys.Call.exec (costHeap D) E.point j (costState m) (.erase i)
    ∃ t o sl, SafeRun E (a.replace o sl) z.ret.data t h ∧ zC.ret.data = costState z.ret.data ∧
      NonFleetKept a.l.c a.l.res a.slot sl a.owned o ∧ nonFleet o a.l.res sl = a.nf ∧
      fleetCap a.l.res sl ≤ a.cap ∧
      RunBound E (polyNavEraseLine S) s a t (a.replace o sl) (listRate S * zC.time) 0 := by
  obtain ⟨row, rd, r6⟩ := I.ticket mem
  let v := s.put (eraseBank S (hi S 0)) (.ptr (a.l.c.nodes.address (.line i)))
  have ev : (erasePrep S).exec s = some v := by
    simp [erasePrep, ops, Script.exec, Atom.exec, I.gone, cur, rd, r6, v]
  have outside : ∀ i j, port S i ≠ eraseBank S j := fun i j => port_ne S i (embNav S (embFl S j))
  have J : SafeRun E a m v h := I.low rfl (fun i => Function.update_of_ne (outside i _) ..)
  obtain ⟨u, o, sl, w, r, he, hd, hb, nf, kept, cap, cr, _⟩ :=
    safe_polyErase_runs S ⟨v.reg ∘ eraseBank S, v.heap⟩ I.heap I.dis I.nav.bkt I.valid
      ((I.nav.liveLines i).mpr mem) (Function.update_self ..)
  obtain ⟨t, run, ht, _, out⟩ := regMap_emb_runs _ (eraseBank S) v r
  have fresh : ∀ u, u ∉ rootNodes m.tree.root →
      (BucketMemory.erase hp.toVerticalHeap E.point m.db i).ret.heaps u = SecondaryStore.empty hp.toVerticalHeap := by
    intro u hu
    cases ho : m.db.links.actual.owner i with
    | none => simpa [BucketMemory.erase, ho] using I.nav.freshEmpty u hu
    | some q =>
      have ne : u ≠ q := fun eq => hu (eq.symm ▸ (I.nav.liveHeads q).mp (I.nav.bkt.reg.room .actual i q ho))
      simpa [BucketMemory.erase, ho, ne] using I.nav.freshEmpty u hu
  have hn := I.nav.after_fleet hb kept fresh
  have iso := PagesIsolated.safe_of_nonFleetKept (safe_navRep_toStructInv I.nav) hb kept I.extra I.isolated
  have post : SafePost hp E.point E.tag E.lines m
      (RecordKeys.Call.exec hp.toVerticalHeap E.point j m (.erase i)).ret.data
      (RecordKeys.Call.exec (costHeap D) E.point j (costState m) (.erase i)).ret.data :=
    ⟨rfl, (BucketMemory.erase_ok hp.toVerticalHeap E.point m.db I.valid I.nav.bkt.distinct i).1,
      I.bounds, congrArg (fun db => RecordKeys.Mutable.mk m.tree db m.bounds) (safe_erase_shadow I i)⟩
  have b0 := I.script (k := 2) ev (by simp [erasePrep, ops, Script.cost])
  have b1 := J.fixed (x := 0) run nf (by simpa [RunImage.cap] using cap) cr (by
    have cnt := I.count i
    unfold RunImage.nf RunImage.cap
    omega)
  refine ⟨t, o, sl, J.afterWrite (ht.trans he) hd hn iso post
    (fun i => out _ (fun ⟨j, eq⟩ => outside i j eq.symm)), post.shadow, kept, nf, cap,
    b0.seq b1 ?_ rfl⟩
  change 2 + 1 + polyRate S * _ ≤ listRate S * ((BucketMemory.erase (costHeap D) E.point (shadowDB m.db) i).time + 1)
  have hle : polyRate S ≤ listRate S := by unfold listRate insertKeyRate polyNavRate; omega
  have := Nat.mul_le_mul_right (BucketMemory.erase (costHeap D) E.point (shadowDB m.db) i).time hle
  rw [Nat.mul_add, Nat.mul_one]
  have := rate_min S
  omega

theorem safe_polyNavCall_runs (I : SafeRun E a m s h) {j p row c}
    (deg : E.degree = Kinetic.degree j)
    (cur : h.call = .ptr p) (rd : E.frame.lookup p = some row)
    (hc : CallCell12 E.tk E.lines E.tag E.tickets E.frame row c) :
    let z := RecordKeys.Call.exec hp.toVerticalHeap E.point j m c
    let zC := RecordKeys.Call.exec (costHeap D) E.point j (costState m) c
    ∃ t b h', SafeRun E b z.ret.data t h' ∧ h'.call = h.call ∧ zC.ret.data = costState z.ret.data ∧
      RunBound E (polyNavCall S) s a t b (listRate S * zC.time + 10) (callArcs c) := by
  let v := (((s.put (rr S 0) (row 0)).put (rr S 1) (.scalar 0)).put (port S 1) (row 1)).put
    (port S 2) (row 2)
  have ev : (callPrep S).exec s = some v := by
    simp [callPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, I.call, cur, I.lookup rd, v]
  have b0 := I.script (k := 8) ev (by simp [callPrep, ops, Script.cost])
  let h1 : Cursors := ⟨h.call, row 1, row 2, h.keys⟩
  have J : SafeRun E a m v h1 := by
    refine I.regs rfl ?_ ?_ ?_ ?_ ?_
    · simp [v, Store.put, h1, I.call]
    · simp [v, Store.put, h1]
    · simp [v, Store.put, h1]
    · simp [v, Store.put, h1, I.cursor]
    · intro i hi
      have n1 : i ≠ 1 := by rintro rfl; omega
      have n2 : i ≠ 2 := by rintro rfl; omega
      simp [v, Store.put, n1, n2]
  cases c with
  | erase i =>
    obtain ⟨r0, r1, mem, _⟩ := hc
    have br : (Comparison.equal (rr S 0) (rr S 1)).target v = some true := by
      simp [Comparison.target, v, Store.put, r0]
    obtain ⟨t, o, sl, T, sh, _, _, _, b1⟩ := safe_polyNavEraseLine_runs J j r1 mem
    exact ⟨t, _, h1, T, rfl, sh, b0.seq
      (chooseBranch (P := polyNavEraseLine S) (Q := polyNavTransact S) br b1) (by omega) rfl⟩
  | publish gone rs =>
    obtain ⟨g, w, r0, r1, r2, _, mem, hg, hr⟩ := hc
    have br : (Comparison.equal (rr S 0) (rr S 1)).target v = some false := by
      simp [Comparison.target, v, Store.put, r0]
    obtain ⟨t, b, T, sh, b1⟩ := safe_polyNavTransact_runs J (gone := gone) (rs := rs)
      (by change TkList12 _ _ (row 1) _; rw [r1]; exact hg) mem
      (by change ReportListOwned12 _ _ _ _ _ (row 2) _; rw [r2]; exact hr)
    rw [deg] at T sh b1
    exact ⟨t, b, _, T, rfl, sh, b0.seq
      (chooseBranch (P := polyNavEraseLine S) (Q := polyNavTransact S) br b1)
        (by simp only [RecordKeys.Call.exec]; omega) (Nat.zero_add _)⟩

theorem safe_polyNavRun_list (I : SafeRun E a m s h) {j cs} (deg : E.degree = Kinetic.degree j)
    (hc : CallList12 E.tk E.lines E.tag E.tickets E.frame h.call cs) :
    let z := RecordKeys.run hp.toVerticalHeap E.point j m cs
    let zC := RecordKeys.run (costHeap D) E.point j (costState m) cs
    ∃ t b h', SafeRun E b z.ret.data t h' ∧ h'.call = .nil ∧ zC.ret.data = costState z.ret.data ∧
      RunBound E (polyNavRun S) s a t b (runRate S * zC.time + runConst S) (runArcs cs) := by
  induction cs generalizing a m s h with
  | nil =>
    have he : h.call = .nil := hc
    refine ⟨s, a, h, I, he, rfl, I.done ?_ ?_⟩
    · simp [Comparison.target, I.call, he, I.nil]
    · simp [RecordKeys.run, runConst]
  | cons c cs ih =>
    obtain ⟨p, row, nxt, cur, rd, r3, cell, rest⟩ := hc
    obtain ⟨v, b, h1, J, hcall, sh, b1⟩ := safe_polyNavCall_runs I deg cur rd cell
    have b2 := safe_advance_runs J 0 3 (J.call.trans (hcall.trans cur)) rd
    have K := J.regs (t := v.put (port S 0) (row 3)) (h' := {h1 with call := nxt}) rfl
      (by simp [Store.put, r3]) (by simp [Store.put, J.gone]) (by simp [Store.put, J.reports])
      (by simp [Store.put, J.cursor])
      (by intro i hi; exact Function.update_of_ne (fun eq => by simp only [port_eq] at eq; subst i; omega) ..)
    obtain ⟨t, d, h', T, done, sh', bt⟩ := ih K rest
    refine ⟨t, d, h', T, done, ?_, ?_⟩
    · simp only [RecordKeys.run, sh]; exact sh'
    · apply (b1.seq b2 le_rfl rfl).loop bt
      · simp [Comparison.target, I.call, cur, I.nil]
      · have := call_time (D := D) E j m c
        simp only [RecordKeys.run, sh, runRate, Nat.mul_add, Nat.add_mul]
        omega
      · simp [runArcs]

theorem safe_polyNavRun_runs (I : SafeRun E a m s h) {j cs callRows addrs tail}
    (deg : E.degree = Kinetic.degree j)
    (hc : CallChain12 E.tk E.lines E.tag E.tickets callRows addrs h.call tail cs)
    (sub : ∀ i row, callRows.lookup i = some row → E.frame.lookup i = some row) :
    let z := RecordKeys.run hp.toVerticalHeap E.point j m cs
    let zC := RecordKeys.run (costHeap D) E.point j ⟨m.tree, shadowDB m.db, m.bounds⟩ cs
    ∃ (t : RunStore S) (b : RunImage S) (h' : Cursors) (work : ℕ),
      (polyNavRun S).Runs s t work (runPeak E a b (runArcs cs)) ∧
      t.heap = b.owned ∪ E.frame ∧ b.owned.Disjoint E.frame ∧
      SafeRun E b z.ret.data t h' ∧ h'.call = .nil ∧ zC.ret.data = costState z.ret.data ∧
      work + fleetCredit b.l.res b.slot ≤ fleetCredit a.l.res a.slot + runRate S * zC.time + runConst S ∧
      a.nf ≤ b.nf ∧
      b.cap + S.spaceC * a.l.res.card ≤ a.cap + S.spaceC * b.l.res.card + S.spaceC * runArcs cs := by
  obtain ⟨t, b, h', J, done, sh, r⟩ := safe_polyNavRun_list I deg (hc.mono sub).toList
  obtain ⟨work, run, cost⟩ := r.exec
  refine ⟨t, b, h', work, run, J.heap, J.dis, J, done, sh, ?_, r.growth, ?_⟩
  · rw [Nat.add_assoc]; exact cost
  · rw [J.capacity, I.capacity]
    have := r.history
    omega

theorem SafeRun.freePool (I : SafeRun E a m s h) {pool rest : Rows 12} {order}
    (frame : E.frame = pool ∪ rest) (dis : pool.Disjoint rest)
    (owned : CallPool12 E.tickets pool E.poolHead order) :
    ∃ t, (freeCallList12 (port S 9) (port S 0) (port S 8)).Runs s t (4 * pool.keys.card + 1) s.size ∧
      t.heap = a.owned ∪ rest ∧ t.reg (port S 9) = .nil ∧ t.reg (port S 8) = .nil ∧
      ∀ r, r ≠ port S 9 → r ≠ port S 0 → t.reg r = s.reg r := by
  have hd := I.dis
  rw [frame, Finmap.disjoint_union_right] at hd
  apply freeCallList12_runs (tickets := E.tickets) (order := order) (by simp) (by simp) (by simp)
  · rw [I.heap, frame, ← Finmap.union_assoc, Finmap.union_comm_of_disjoint hd.1, Finmap.union_assoc]
  · exact (Finmap.disjoint_union_right ..).mpr ⟨Finmap.Disjoint.symm _ _ hd.1, dis⟩
  · rw [I.pool]; exact owned
  · exact I.nil

end DCH.Unified.Bootstrap.PolyNav

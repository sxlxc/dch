module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedLaunch
public import DCH.Unified.Merger.TwoPhaseEngine.GuardPair
public import DCH.Unified.Merger.TwoPhaseEngine.RouteRecord
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut Set
open TieBookWrapper (Heap)
open scoped Classical

def swap1213 : Step R_tp 10 := .seq (.copy (high 16) (high 13)) (.copy (high 17) (high 12))

theorem swap1213_runs {s : State} {a b : ColumnRay.Shot} {l r : Word}
    (wa : Exact.Target s a true l) (eb : Exact.Target s b false r)
    (h16 : bankRegs s 16 = l) (h17 : bankRegs s 17 = r) :
    ∃ t, (swap1213.toRoutine (port 27)).Runs s t 3 s.size ∧ t.heap = s.heap ∧
      Exact.Target t a true r ∧ Exact.Target t b false l ∧ bankRegs t 16 = l ∧ bankRegs t 17 = r := by
  let t := (s.put (high 13) l).put (high 12) r
  have ev : swap1213.exec s = some t := by
    change s.reg (high 16) = l at h16; change s.reg (high 17) = r at h17
    simp (disch := apply Exact.high_ne; decide) [swap1213, Step.exec, Store.put, t, h16, h17]
  refine ⟨t, (Step.sound _ _ ev).1, rfl, ?_⟩
  simp (disch := apply Fusion.slots_ne; decide) only [Exact.Target, bankRegs, Fusion.reg_saved, high,
    sitePort, Exact.pivot, ite_true, Bool.false_eq_true, ite_false, t, Store.put, Function.update_of_ne,
    Function.update_self] at wa eb h16 h17 ⊢
  exact ⟨⟨wa.1, trivial⟩, ⟨eb.1, trivial⟩, h16, h17⟩

theorem clipped_written {S T : Finset Point} {H : Finset Shortcut} {c : PointCertificate S T H}
    {x : Data} {f h ext : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
    {a : Loc} {b : Option Loc} {rt : Option ℕ}
    (ct : Scan.Contact τ (if back then c.left else c.right) a b j.line)
    (ori : ∀ y ∈ b, ColumnRay.Oriented x sd a y) (setup : Setup x sd τ f c j back)
    (done : ColumnRay.Done x sd τ c j back h) (line : h.lookup j.line.addr = some (lineRow (Scan.record j.line a b rt)))
    (wall : RayHit x sd a b rt) (pin : PinnedLane x ext sd) :
    ∃ y, Refine.Written h j back y ∧ (boundary y back).matches τ back (.selected c) ∧
      siteReserve y = siteReserve j.site ∧ Refine.Inscribed x sd h (boundary y back) ∧
      Refine.Wall ext (boundary y back) ∧ RayData x sd (boundary y back) := by
  obtain ⟨_, _, _, p, q, hdr, bd, _⟩ := done
  have geom : Scan.Geometry τ j.site back j.line a b c := ⟨setup.edge, setup.vertex, setup.origin, ct⟩
  let y := Scan.finished j.site back j.line a b rt
  have e : boundary y back = Scan.installHit (j.bound back) j.line a b rt := by cases back <;> rfl
  refine ⟨y, ⟨⟨a, b, rt, rfl⟩, ⟨p, q, by cases back <;> exact hdr⟩, by cases back <;> exact bd⟩, geom.matches,
    by cases back <;> rfl, ?_, ?_, ?_⟩
  · rw [e]; intro d md; obtain rfl := Option.mem_some_iff.mp (show d ∈ some (Scan.record j.line a b rt) from md)
    exact ⟨line, by simpa [Scan.record] using ori⟩
  · rw [e]; intro d md; obtain rfl := Option.mem_some_iff.mp (show d ∈ some (Scan.record j.line a b rt) from md)
    exact fun nil u mu => pin.caches _ (wall.wall_mem j.line nil u mu)
  rw [e]
  intro d md
  obtain rfl := Option.mem_some_iff.mp (show d ∈ some (Scan.record j.line a b rt) from md)
  exact ⟨a,rfl,wall⟩

theorem vis_bound {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd : Bool} {f : Heap}
    {τ : Params} {c : PointCertificate S T H} {visL visR : List Loc}
    (surf : ClippedSurface x sd f τ T H)
    (subL : visL.Sublist (ColumnRay.order true (x.lane sd))) (subR : visR.Sublist (ColumnRay.order false (x.lane sd)))
    (hL : ∀ w ∈ visL, (w.eval τ).1 ∈ Ioo c.left.1 c.right.1 ∧ (w.eval τ).1 < c.origin.1)
    (hR : ∀ w ∈ visR, (w.eval τ).1 ∈ Ioo c.left.1 c.right.1 ∧ c.origin.1 < (w.eval τ).1) :
    visL.length + visR.length ≤ openColumns (UpperChain T) c.left.1 c.right.1 := by
  have ord := upperChain_increasing T; rw [← surf.lane.chain.order, List.pairwise_map] at ord
  have ndLane : (x.lane sd).Nodup := ord.imp fun {a b} (h : (a.eval τ).1 < (b.eval τ).1) (e : a = b) => lt_irrefl _ (e ▸ h)
  have subL' : visL.reverse.Sublist (x.lane sd) := by simpa [ColumnRay.order] using subL.reverse
  have nd : (visL.reverse ++ visR).Nodup := List.nodup_append.mpr ⟨ndLane.sublist subL', ndLane.sublist subR,
    fun a ma b mb e => by subst e; linarith [(hL a (List.mem_reverse.mp ma)).2, (hR a mb).2]⟩
  have subF : (visL.reverse ++ visR).toFinset ⊆ ((x.lane sd).filter (fun w => decide ((w.eval τ).1 ∈ Ioo c.left.1 c.right.1))).toFinset := by
    intro w mw; simp only [List.mem_toFinset, List.mem_append, List.mem_reverse, List.mem_filter, decide_eq_true_eq] at mw ⊢
    exact mw.elim (fun m => ⟨subL'.subset (List.mem_reverse.mpr m), (hL w m).1⟩) (fun m => ⟨subR.subset m, (hR w m).1⟩)
  calc visL.length + visR.length = (visL.reverse ++ visR).length := by simp
    _ = (visL.reverse ++ visR).toFinset.card := (List.toFinset_card_of_nodup nd).symm
    _ ≤ ((x.lane sd).filter (fun w => decide ((w.eval τ).1 ∈ Ioo c.left.1 c.right.1))).toFinset.card := Finset.card_le_card subF
    _ ≤ ((x.lane sd).filter (fun w => decide ((w.eval τ).1 ∈ Ioo c.left.1 c.right.1))).length := List.toFinset_card_le _
    _ = openColumns (UpperChain T) c.left.1 c.right.1 := by
        rw [← surf.lane.chain.order, openColumns, List.countP_map, List.countP_eq_length_filter]; rfl

end DCH.Unified.Merger.TwoPhaseEngine.Wing

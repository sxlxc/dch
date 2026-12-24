module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedWritten
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut Set
open TieBookWrapper (Heap)
open scoped Classical

theorem clipped_charge {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd : Bool} {f : Heap}
    {τ : Params} {c : PointCertificate S T H} {visL visR : List Loc}
    (surf : ClippedSurface x sd f τ T H)
    (subL : visL.Sublist (ColumnRay.order true (x.lane sd))) (subR : visR.Sublist (ColumnRay.order false (x.lane sd)))
    (hL : ∀ w ∈ visL, w.shortcut = none ∧ (w.eval τ).1 ∈ Ioo c.left.1 c.right.1 ∧ (w.eval τ).1 < c.origin.1)
    (hR : ∀ w ∈ visR, w.shortcut = none ∧ (w.eval τ).1 ∈ Ioo c.left.1 c.right.1 ∧ c.origin.1 < (w.eval τ).1) :
    visL.length + visR.length ≤ openColumns (UpperChain (discretize T H)) c.left.1 c.right.1 := by
  have ord := upperChain_increasing T; rw [← surf.lane.chain.order, List.pairwise_map] at ord
  have subL' : visL.reverse.Sublist (x.lane sd) := by simpa [ColumnRay.order] using subL.reverse
  have increasing : ((visL.reverse ++ visR).map (Loc.eval τ)).Pairwise
      (fun a b => a.1 < b.1) := by
    rw [List.pairwise_map,List.pairwise_append]
    exact ⟨ord.sublist subL',ord.sublist subR,
      fun a ma b mb => (hL _ (List.mem_reverse.mp ma)).2.2.trans (hR _ mb).2.2⟩
  have nd : ((visL.reverse ++ visR).map (Loc.eval τ)).Nodup := increasing.imp
    (fun lt eq => lt.ne (congrArg Prod.fst eq))
  rw [←List.length_reverse (as:=visL),←List.length_append,
    ←List.length_map (f:=Loc.eval τ),openColumns,List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset nd
  intro p hp
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp hp
  have inside : v ∈ x.lane sd ∧ v.shortcut = none ∧
      (v.eval τ).1 ∈ Ioo c.left.1 c.right.1 := by
    rcases List.mem_append.mp m with m|m
    · exact ⟨subL'.subset m,(hL _ (List.mem_reverse.mp m)).1,
        (hL _ (List.mem_reverse.mp m)).2.1⟩
    exact ⟨subR.subset m,(hR _ m).1,(hR _ m).2.1⟩
  refine List.mem_filter.mpr ⟨mem_upperChain.mpr ?_,decide_eq_true inside.2.2⟩
  simpa only [ClippedChain,upperVertices,discretize_exact] using
    (surf.clear_iff inside.1).mpr inside.2.1

def shootClipped (east : Bool) : Machine :=
  .seq (port 27) ((selectTips east).toRoutine (port 27))
    (.seq (port 27) (remember.toRoutine (port 27))
      (.seq (port 27) (swap1213.toRoutine (port 27))
        (.seq (port 27) (clippedRay true) (clippedRay false))))

def C_clip_step := max (stepFee true + 2) (stepFee false + 2)
def C_clip_base := 17 + rayBase true + rayBase false

structure ClippedPair {S T : Finset Point} {H : Finset Shortcut} (x : Data) (sd : Bool) (τ : Params)
    (f h : Heap) (c : PointCertificate S T H) (a b : ColumnRay.Shot) (v : ColumnRay.Window) : Prop where
  surf : ClippedSurface x sd f τ T H
  signs : ClippedSigns f x sd τ
  inc : CertRefine.Seed.Contains f h
  all : v.all = x.lane sd
  br : Exact.Bracket τ v c.origin
  left : Setup x sd τ f c a true
  right : Setup x sd τ f c b false
  endsL : Refine.Ends f a.line
  endsR : Refine.Ends f b.line
  fst : Present h a true
  snd : Present h b false
  sep : (a.cells true).Disjoint (b.cells false)
  leftExact : ∀ r, f.lookup v.l.addr = some r → r 7 = JoinDelete.optPtr v.l.shortcut

theorem shootClipped_runs {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd east : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {a b : ColumnRay.Shot} {v : ColumnRay.Window} {s : State}
    (o : ClippedPair x sd τ f s.heap c a b v)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr)
    (pa : bankRegs s (if east then 13 else 12) = .ptr v.l.cache)
    (pb : bankRegs s (if east then 12 else 13) = .ptr v.r.cache) :
    ∃ t k mid aL bL rtL aR bR rtR, (shootClipped east).Runs s t k s.size ∧ Hardware.Audited (shootClipped east) s t k s.size ∧
      Changes (a.cells true) s.heap mid ∧ Changes (b.cells false) mid t.heap ∧
      (∀ i, i ∈ t.heap ↔ i ∈ s.heap) ∧ CertRefine.Seed.Contains f t.heap ∧
      ColumnRay.Done x sd τ c a true t.heap ∧ ColumnRay.Done x sd τ c b false t.heap ∧ Guards t.heap a b v ∧
      t.heap.lookup a.line.addr = some (lineRow (Scan.record a.line aL bL rtL)) ∧
      t.heap.lookup b.line.addr = some (lineRow (Scan.record b.line aR bR rtR)) ∧
      Scan.Contact τ c.left aL bL a.line ∧ (∀ y ∈ bL, ColumnRay.Oriented x sd aL y) ∧ RayHit x sd aL bL rtL ∧
      Scan.Contact τ c.right aR bR b.line ∧ (∀ y ∈ bR, ColumnRay.Oriented x sd aR y) ∧ RayHit x sd aR bR rtR ∧
      k ≤ C_clip_base + C_clip_step * openColumns (UpperChain (discretize T H)) c.left.1 c.right.1 := by
  have ml : v.l ∈ x.lane sd := by rw [← o.all]; simp [ColumnRay.Window.all, ColumnRay.Window.left]
  have mr : v.r ∈ x.lane sd := by rw [← o.all]; simp [ColumnRay.Window.all, ColumnRay.Window.right]
  have bl : Backlink s.heap v.l := by obtain ⟨_, rd, _, _, _, ptr⟩ := o.surf.lane.cache v.l ml; exact ⟨_, o.inc _ _ rd, ptr⟩
  have br : Backlink s.heap v.r := by obtain ⟨_, rd, _, _, _, ptr⟩ := o.surf.lane.cache v.r mr; exact ⟨_, o.inc _ _ rd, ptr⟩
  obtain ⟨y, prep, hp, la, ra⟩ := selectCaches_runs bl br ha hb pa pb
  obtain ⟨d, save, hd, dl, dr, h16, h17⟩ := remember_runs la ra
  obtain ⟨z, swp, hz, pl, pr, z16, z17⟩ := swap1213_runs dl dr h16 h17
  have eq := hz.trans (hd.trans hp)
  obtain ⟨u, visL, aL, bL, rtL, subL, hvisL, one, ku, cu, dnL, lnL, f7L, f8L, ctL, oriL, wlL⟩ :=
    clippedRay_runs o.surf o.signs o.left o.endsL (eq.symm ▸ o.fst) (eq.symm ▸ o.inc) pl z16 z17 o.all o.br o.leftExact
  rw [eq] at cu
  have rb : Exact.Target u b false (.ptr v.l.addr) := by rw [Exact.Target, bank_keep ku]; exact pr
  obtain ⟨t, visR, aR, bR, rtR, subR, hvisR, two, _, ct, dnR, lnR, f7R, f8R, ctR, oriR, wlR⟩ :=
    clippedRay_runs o.surf o.signs o.right o.endsR (o.snd.keep cu o.sep.symm) (cu.contains o.inc o.left.off) rb
      ((congrFun (bank_keep ku) 16).trans z16) ((congrFun (bank_keep ku) 17).trans z17) o.all o.br o.leftExact
  have pair := (Routine.seq_runs (port 27) one two).mono le_rfl (max_le le_rfl one.output_size)
  have step := (Routine.seq_runs (port 27) swp pair).mono le_rfl (max_le le_rfl swp.output_size)
  have body := (Routine.seq_runs (port 27) save step).mono le_rfl (max_le le_rfl save.output_size)
  have call := (Routine.seq_runs (port 27) prep body).mono le_rfl (max_le le_rfl prep.output_size)
  have same := ct.read (o.sep (show a.site.addr ∈ a.cells true by simp [Shot.cells]))
  have hv := clipped_charge o.surf subL subR hvisL hvisR
  have h1 : (stepFee true + 2) * visL.length ≤ C_clip_step * visL.length := Nat.mul_le_mul_right _ (le_max_left _ _)
  have h2 : (stepFee false + 2) * visR.length ≤ C_clip_step * visR.length := Nat.mul_le_mul_right _ (le_max_right _ _)
  have h3 : C_clip_step * (visL.length + visR.length) ≤ C_clip_step * openColumns (UpperChain (discretize T H)) c.left.1 c.right.1 := Nat.mul_le_mul_left _ hv
  refine ⟨t, _, u.heap, aL, bL, rtL, aR, bR, rtR, call, Hardware.audited call, cu, ct,
    fun i => (ct.mem i).trans (cu.mem i), ct.contains (cu.contains o.inc o.left.off) o.right.off, dnL.keep ct o.sep, dnR,
    ⟨by rw [field, same]; exact f7L, by rw [field, same]; exact f8L, f7R, f8R⟩,
    (ct.read (o.sep (show a.line.addr ∈ a.cells true by simp [Shot.cells]))).trans lnL, lnR,
    ctL, oriL, wlL, ctR, oriR, wlR, by unfold C_clip_base; rw [Nat.mul_add] at h3; omega⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing

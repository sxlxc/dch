module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Ray
import Mathlib.Tactic

/-! Fire both rays without reading the interior of a covered run. Both walks together visit at most the open clipped columns, with a constant allowance at the endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open FingerTree24Mut

theorem budgets {S T : Finset Point} {H : Finset Shortcut} (c : PointCertificate S T H) :
    budget true c + budget false c ≤ openColumns (UpperChain (discretize T H)) c.left.1 c.right.1 := by
  let L := steps true c (axis true c.origin.1)
  let R := steps false c (axis false c.origin.1)
  have dis : Disjoint L R := by
    refine Finset.disjoint_left.mpr ?_
    intro p l r
    have lo := (Finset.mem_filter.mp l).2.2
    have hi := (Finset.mem_filter.mp r).2.2
    exact lt_asymm (show c.origin.1 < p.1 from hi) (neg_lt_neg_iff.mp lo)
  change L.card + R.card ≤ _
  rw [←Finset.card_union_of_disjoint dis,openColumns,List.countP_eq_length_filter]
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro p m
  rw [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  rcases Finset.mem_union.mp m with l|r
  · obtain ⟨mem,lt,_⟩ := Finset.mem_filter.mp l
    exact ⟨List.mem_toFinset.mp mem,lt⟩
  obtain ⟨mem,lt,_⟩ := Finset.mem_filter.mp r
  exact ⟨List.mem_toFinset.mp mem,lt⟩

def shoot (east : Bool) : Machine :=
  .seq (port 27) ((selectTips east).toRoutine (port 27))
    (.seq (port 27) (remember.toRoutine (port 27))
      (.seq (port 27) (swap1213.toRoutine (port 27))
        (.seq (port 27) (ray true) (ray false))))

structure Ready {S T : Finset Point} {H : Finset Shortcut} (x : Data) (sd : Bool) (τ : Params)
    (f h : Heap) (c : PointCertificate S T H) (a b : ColumnRay.Shot) (v : ColumnRay.Window) : Prop where
  surf : Surface x sd f τ T H
  signs : ClippedSigns f x sd τ
  inc : CertRefine.Seed.Contains f h
  gap : Gap x sd v.l v.r
  br : Exact.Bracket τ v c.origin
  left : Setup x sd τ f c a true
  right : Setup x sd τ f c b false
  endsL : Refine.Ends f a.line
  endsR : Refine.Ends f b.line
  fst : Present h a true
  snd : Present h b false
  sep : (a.cells true).Disjoint (b.cells false)

theorem shoot_runs {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd east : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {a b : ColumnRay.Shot} {v : ColumnRay.Window} {s : State}
    (o : Ready x sd τ f s.heap c a b v)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr)
    (pa : bankRegs s (if east then 13 else 12) = .ptr v.l.cache)
    (pb : bankRegs s (if east then 12 else 13) = .ptr v.r.cache) :
    ∃ t k mid aL bL rtL aR bR rtR, (shoot east).Runs s t k s.size ∧ Hardware.Audited (shoot east) s t k s.size ∧
      Changes (a.cells true) s.heap mid ∧ Changes (b.cells false) mid t.heap ∧
      (∀ i, i ∈ t.heap ↔ i ∈ s.heap) ∧ CertRefine.Seed.Contains f t.heap ∧
      ColumnRay.Done x sd τ c a true t.heap ∧ ColumnRay.Done x sd τ c b false t.heap ∧ Guards t.heap a b v ∧
      t.heap.lookup a.line.addr = some (lineRow (Scan.record a.line aL bL rtL)) ∧
      t.heap.lookup b.line.addr = some (lineRow (Scan.record b.line aR bR rtR)) ∧
      Scan.Contact τ c.left aL bL a.line ∧ (∀ y ∈ bL, ColumnRay.Oriented x sd aL y) ∧ RayHit x sd aL bL rtL ∧
      Scan.Contact τ c.right aR bR b.line ∧ (∀ y ∈ bR, ColumnRay.Oriented x sd aR y) ∧ RayHit x sd aR bR rtR ∧
      k ≤ C_clip_base + C_clip_step * openColumns (UpperChain (discretize T H)) c.left.1 c.right.1 := by
  have ml := o.gap.left
  have mr := o.gap.right
  have bl : Backlink s.heap v.l := by obtain ⟨_, rd, _, _, _, ptr⟩ := o.surf.lane.cache v.l ml; exact ⟨_, o.inc _ _ rd, ptr⟩
  have br : Backlink s.heap v.r := by obtain ⟨_, rd, _, _, _, ptr⟩ := o.surf.lane.cache v.r mr; exact ⟨_, o.inc _ _ rd, ptr⟩
  obtain ⟨y, prep, hp, la, ra⟩ := selectCaches_runs bl br ha hb pa pb
  obtain ⟨d, save, hd, dl, dr, h16, h17⟩ := remember_runs la ra
  obtain ⟨z, swp, hz, pl, pr, z16, z17⟩ := swap1213_runs dl dr h16 h17
  have eq := hz.trans (hd.trans hp)
  obtain ⟨u, aL, bL, rtL, one, ku, cu, dnL, lnL, f7L, f8L, ctL, oriL, wlL⟩ :=
    ray_runs o.surf o.signs o.left o.endsL (eq.symm ▸ o.fst) (eq.symm ▸ o.inc) pl z16 z17 o.gap o.br
  rw [eq] at cu
  have rb : Exact.Target u b false (.ptr v.l.addr) := by rw [Exact.Target, bank_keep ku]; exact pr
  obtain ⟨t, aR, bR, rtR, two, _, ct, dnR, lnR, f7R, f8R, ctR, oriR, wlR⟩ :=
    ray_runs o.surf o.signs o.right o.endsR (o.snd.keep cu o.sep.symm) (cu.contains o.inc o.left.off) rb
      ((congrFun (bank_keep ku) 16).trans z16) ((congrFun (bank_keep ku) 17).trans z17) o.gap o.br
  have pair := (Routine.seq_runs (port 27) one two).mono le_rfl (max_le le_rfl one.output_size)
  have step := (Routine.seq_runs (port 27) swp pair).mono le_rfl (max_le le_rfl swp.output_size)
  have body := (Routine.seq_runs (port 27) save step).mono le_rfl (max_le le_rfl save.output_size)
  have call := (Routine.seq_runs (port 27) prep body).mono le_rfl (max_le le_rfl prep.output_size)
  have same := ct.read (o.sep (show a.site.addr ∈ a.cells true by simp [Shot.cells]))
  have hv := budgets c
  have h1 : (Wing.stepFee true + 2) * (budget true c) ≤ C_clip_step * (budget true c) := Nat.mul_le_mul_right _ (le_max_left _ _)
  have h2 : (Wing.stepFee false + 2) * (budget false c) ≤ C_clip_step * (budget false c) := Nat.mul_le_mul_right _ (le_max_right _ _)
  have h3 : C_clip_step * ((budget true c) + (budget false c)) ≤ C_clip_step * openColumns (UpperChain (discretize T H)) c.left.1 c.right.1 := Nat.mul_le_mul_left _ hv
  refine ⟨t, _, u.heap, aL, bL, rtL, aR, bR, rtR, call, Hardware.audited call, cu, ct,
    fun i => (ct.mem i).trans (cu.mem i), ct.contains (cu.contains o.inc o.left.off) o.right.off, dnL.keep ct o.sep, dnR,
    ⟨by rw [field, same]; exact f7L, by rw [field, same]; exact f8L, f7R, f8R⟩,
    (ct.read (o.sep (show a.line.addr ∈ a.cells true by simp [Shot.cells]))).trans lnL, lnR,
    ctL, oriL, wlL, ctR, oriR, wlR, by unfold C_clip_base; rw [Nat.mul_add] at h3; omega⟩


end DCH.Unified.Merger.TwoPhaseEngine.Ribbon

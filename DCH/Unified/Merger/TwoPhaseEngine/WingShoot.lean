module
public import DCH.Unified.Merger.TwoPhaseEngine.Outward
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open ColumnRay CertRefine DisjointCoreTwoPhase.Scan
namespace Wing
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h : Heap} {sd east : Bool} {τ : Params} {a b : ColumnRay.Shot}
  {v : ColumnRay.Window} {s : State}

open FingerTree24Mut

def selectTips (east : Bool) : Step R_tp 10 := .seqList [
  .read (high (if east then 13 else 12)) 6 (port 1),
  .read (high (if east then 12 else 13)) 6 (port 2),
  .copy (port 1) (high 12),.copy (port 2) (high 13)]

def shoot (east : Bool) : Machine :=
  .seq (port 27) ((selectTips east).toRoutine (port 27)) Exact.bothAt

theorem selectTips_runs (o : Outward x sd τ f s.heap c a b v)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr)
    (pa : bankRegs s (if east then 13 else 12) = .ptr v.l.cache)
    (pb : bankRegs s (if east then 12 else 13) = .ptr v.r.cache) :
    ∃ t, ((selectTips east).toRoutine (port 27)).Runs s t 7 s.size ∧ t.heap = s.heap ∧
      Exact.Target t a true (.ptr v.l.addr) ∧ Exact.Target t b false (.ptr v.r.addr) := by
  obtain ⟨_,ml,_,mr⟩ := o.paths
  have l := o.sub _ _ (o.live.cache v.l ml)
  have r := o.sub _ _ (o.live.cache v.r mr)
  let t := (((s.put (port 1) (.ptr v.l.addr)).put (port 2) (.ptr v.r.addr)).put
    (high 12) (.ptr v.l.addr)).put (high 13) (.ptr v.r.addr)
  change s.reg (high _) = _ at pa pb
  have ev : (selectTips east).exec s = some t := by
    simp
      [selectTips,Step.exec,Step.seqList,pa,pb,l,r,Store.put,t,
        Function.update_of_ne (show high (if east then 12 else 13) ≠ port 1 from apart _ _),
        Function.update_of_ne (show port 2 ≠ high 12 from (apart _ _).symm),
        Function.update_of_ne (Fusion.ports (i:=1) (j:=2) (by decide)),
        show cached v.l 6 = .ptr v.l.addr from rfl,show cached v.r 6 = .ptr v.r.addr from rfl]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,?_⟩
  · change t.reg (high 10) = _ ∧ t.reg (high 12) = _
    simp (disch := first | exact apart _ _ | apply Exact.high_ne;decide)
      [t,Store.put];exact ha
  change t.reg (high 11) = _ ∧ t.reg (high 13) = _
  simp (disch := first | exact apart _ _ | apply Exact.high_ne;decide)
    [t,Store.put];exact hb

/-- Start both rays from the two cache pointers returned by the walk.
The scans need no tree nodes. Only the two descriptors may change. -/
theorem shoot_runs (o : Outward x sd τ f s.heap c a b v)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr)
    (pa : bankRegs s (if east then 13 else 12) = .ptr v.l.cache)
    (pb : bankRegs s (if east then 12 else 13) = .ptr v.r.cache) :
    ∃ t k mid, (shoot east).Runs s t k s.size ∧ Hardware.Audited (shoot east) s t k s.size ∧
      Changes (a.cells true) s.heap mid ∧ Changes (b.cells false) mid t.heap ∧
      (∀ i, i ∈ t.heap ↔ i ∈ s.heap) ∧ Seed.Contains f t.heap ∧
      ColumnRay.Done x sd τ c a true t.heap ∧ ColumnRay.Done x sd τ c b false t.heap ∧
      k ≤ 7 + rayCost x sd τ c a b v ∧
      (charged τ c x sd true a v.left).Disjoint (charged τ c x sd false b v.right) := by
  obtain ⟨y,prep,hp,la,ra⟩ := selectTips_runs o ha hb pa pb
  obtain ⟨lp,ml,rp,mr⟩ := o.paths
  have inc : Seed.Contains f y.heap := hp.symm ▸ o.sub
  obtain ⟨u,k,one,ku,cu,left,cl⟩ := Exact.fireAt_runs o.live o.inj o.left
    (hp.symm ▸ o.fst) inc la lp (.inr ⟨_,ml,rfl⟩)
  have rb : Exact.Target u b false (.ptr v.r.addr) := by
    rw [Exact.Target,bank_keep ku];exact ra
  rw [hp] at cu
  obtain ⟨t,j,two,_,ct,right,cr⟩ := Exact.fireAt_runs o.live o.inj o.right
    (o.snd.keep cu o.sep.symm) (cu.contains o.sub o.left.off) rb rp (.inr ⟨_,mr,rfl⟩)
  have pair := (Routine.seq_runs (port 27) one two).mono le_rfl (max_le le_rfl one.output_size)
  have call := (Routine.seq_runs (port 27) prep pair).mono le_rfl (max_le le_rfl prep.output_size)
  obtain ⟨price,dis⟩ := o.bill cl cr
  exact ⟨_,_,_,call,Hardware.audited call,cu,ct,fun i => (ct.mem i).trans (cu.mem i),
    ct.contains (cu.contains o.sub o.left.off) o.right.off,left.keep ct o.sep,right,by omega,dis⟩

end Wing

end DCH.Unified.Merger.TwoPhaseEngine

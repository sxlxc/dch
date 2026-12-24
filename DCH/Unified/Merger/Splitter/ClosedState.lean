module
public import DCH.Unified.Merger.Splitter.ClosedSpine
public import DCH.Unified.Merger.Splitter.ClosedScan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

/-- The scan saves just the active decision node. Its two candidate ranks
and fingers are already computed when a query suspends. The linear reserve
pays for computing future children lazily along the leaf links. -/
def potential (scale p n : ℕ) (cursor : Replay.Cursor) :=
  scale*p + scale*(n+1) + reserve cursor

def ClosedTreeRep (scale : ℕ) (handle : Word) (xs : List Item) (old : ProtectedColoring xs.length)
    (phi : ℕ) (owned : Rows) : Prop :=
  ∃ (st : OracleArray.State old) (v : Mem) (p : ℕ) (a : Rows),
    Replay.ValidHistory st ∧ OpenTreeRep v xs p a ∅ ∧ Ready v xs (Replay.atPos st) ∧
    Spine a v.reg slots handle owned ∧ phi = potential scale p xs.length (Replay.atPos st)

variable {scale p phi : ℕ} {s : Mem} {xs : List Item} {old : ProtectedColoring xs.length}
  {a f h : Rows} {handle : Word}

theorem ClosedTreeRep.space (r : ClosedTreeRep scale handle xs old phi h) :
    h.keys.card ≤ 12*(1+xs.length) := by
  obtain ⟨_,_,_,_,_,o,_,sp,_⟩ := r
  have := o.card_le
  rw [sp.card,show slots.length = 12 by rfl];omega

theorem ClosedTreeRep.sorted (r : ClosedTreeRep scale handle xs old phi h) :
    (xs.map Item.key).Pairwise (· < ·) := by
  obtain ⟨_,_,_,_,_,o,_⟩ := r
  exact o.sorted

def sealStep : Micro := .seq (.copy 31 0) (.clear 29)
def sealCode := Routine.seq 27 (save slots) (sealStep.toRoutine 27)

theorem seal_runs (scale : ℕ) (o : OpenTreeRep s xs p a f) {st : OracleArray.State old}
    (hist : Replay.ValidHistory st) (r : Ready s xs (Replay.atPos st)) :
    ∃ t h, sealCode.Runs s t 101 (s.size+12) ∧ t.heap = h ∪ f ∧ h.Disjoint f ∧
      t.reg 29 = .nil ∧ ClosedTreeRep scale (t.reg 0) xs old
        (potential scale p xs.length (Replay.atPos st)) h := by
  obtain ⟨u,g,run,eq,d,sp,_⟩ := save_runs (is:=slots) o.heap o.disj (by decide)
  let t := (u.put 0 (u.reg 31)).put 29 .nil
  have last : (sealStep.toRoutine 27).Runs u t 3 u.size := (Step.sound _ _ rfl).1
  let v : Mem := ⟨s.reg,a⟩
  have ov : OpenTreeRep v xs p a ∅ :=
    ⟨o.shape,by simp [v],fun _ _ m => Finmap.notMem_empty m,o.left,o.right,o.count,o.null,o.unit⟩
  have rv : Ready v xs (Replay.atPos st) := by
    generalize Replay.atPos st = c at r ⊢
    cases c <;> first
    | exact ⟨⟨r.1.low,r.1.high,r.1.modeEq,r.1.finger⟩,⟨r.2.rank,r.2.finger⟩⟩
    | exact ⟨⟨r.1.low,r.1.high,r.1.modeEq,r.1.finger⟩,⟨r.2.1.rank,r.2.1.finger⟩,r.2.2⟩
  have sz : u.size ≤ s.size+12 := run.output_size
  exact ⟨t,g,(Routine.seq_runs 27 run last).mono le_rfl (max_le le_rfl sz),eq,d,
    by simp [t,Store.put],st,v,p,a,hist,ov,rv,by simp +decide [t,Store.put];exact sp,rfl⟩

def unsealInit : Micro := .seqList [.copy 0 31,.clear 27,.const 1 28]
def unsealCode := Routine.seq 27 (unsealInit.toRoutine 27) (load slots)

theorem unseal_runs (r : ClosedTreeRep scale (s.reg 0) xs old phi h)
    (heap : s.heap = h ∪ f) (disj : h.Disjoint f) :
    ∃ t st p a, unsealCode.Runs s t 102 s.size ∧ OpenTreeRep t xs p a f ∧
      t.reg 4 = s.reg 4 ∧ t.reg 5 = s.reg 5 ∧ Replay.ValidHistory (c:=old) st ∧
      Ready t xs (Replay.atPos st) ∧ phi = potential scale p xs.length (Replay.atPos st) ∧
      h.keys.card = a.keys.card+12 := by
  obtain ⟨st,v,p,a,hist,o,b,sp,eq⟩ := r
  let u := ((s.put 31 (s.reg 0)).put 27 .nil).put 28 (.scalar 1)
  have init : (unsealInit.toRoutine 27).Runs s u 5 s.size :=
    (Step.sound _ _ (by simp [unsealInit,Step.seqList,Step.exec,u])).1
  obtain ⟨t,run,ht,d,k⟩ := load_runs (s:=u) sp heap disj (by simp +decide [u,Store.put]) (by decide)
  have same (i : Fin 32) (m : i ∈ slots) : t.reg i = v.reg i := by
    rw [k i ((show ∀ j ∈ slots, j.val < 30 by decide) i m),ite_eq_left m]
  have ot : OpenTreeRep t xs p a f :=
    ⟨by rw [same 0 (by decide)];exact o.shape,ht,d,(same 24 (by decide)).trans o.left,
      (same 25 (by decide)).trans o.right,(same 26 (by decide)).trans o.count,
      by rw [k 27 (by decide)];simp +decide [u,Store.put],
      by rw [k 28 (by decide)];simp +decide [u,Store.put]⟩
  refine ⟨t,st,p,a,(Routine.seq_runs 27 init run).mono le_rfl (max_le le_rfl le_rfl),ot,
    by rw [k 4 (by decide)];simp +decide [u,Store.put],
    by rw [k 5 (by decide)];simp +decide [u,Store.put],hist,?_,eq,sp.card⟩
  generalize Replay.atPos st = cur at b ⊢
  cases cur <;> rw [Ready] at b ⊢
  all_goals
    have br : Bracket t xs _ _ _ := ⟨(same 6 (by decide)).trans b.1.low,
      (same 7 (by decide)).trans b.1.high,(same 8 (by decide)).trans b.1.modeEq,
      (same 9 (by decide)).trans b.1.finger⟩
    first
    | exact ⟨br,(same 10 (by decide)).trans b.2.rank,(same 11 (by decide)).trans b.2.finger⟩
    | exact ⟨br,⟨(same 10 (by decide)).trans b.2.1.rank,(same 11 (by decide)).trans b.2.1.finger⟩,
        (same 12 (by decide)).trans b.2.2.1,(same 13 (by decide)).trans b.2.2.2⟩

def reclaimClosedTreeRoutine := Routine.seq 27 unsealCode reclaimOpenRoutine

theorem reclaimClosedTreeRoutine_runs (r : ClosedTreeRep scale (s.reg 0) xs old phi h)
    (heap : s.heap = h ∪ f) (disj : h.Disjoint f) :
    ∃ t, reclaimClosedTreeRoutine.Runs s t (22*(1+h.keys.card)) s.size ∧ t.heap = f := by
  obtain ⟨u,_,_,_,run,o,_,_,_,_,_,card⟩ := unseal_runs r heap disj
  obtain ⟨t,go,out⟩ := reclaimOpenRoutine_runs o
  have := run.output_size
  exact ⟨t,(Routine.seq_runs 27 run go).mono (by omega) (by omega),out⟩


def allBoth := OracleArray.Slice.all
def closeInit : Micro := .seqList [.const 0 6,.copy 26 7,.const 1 8,.clear 9]
def closeTreeRoutine := Routine.seq 27 (closeInit.toRoutine 27) (Routine.seq 27 prepareCode sealCode)
def C (scale : ℕ) := scale+600

theorem closeTreeRoutine_runs (scale : ℕ) (o : OpenTreeRep s xs p a f) :
    ∃ t q h k, closeTreeRoutine.Runs s t k (f.keys.card+C scale*(1+xs.length)) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧ ClosedTreeRep scale (t.reg 0) xs (allBoth xs.length) q h ∧
      k+q ≤ scale*p+C scale*(1+xs.length) := by
  let st := OracleArray.State.start (OracleArray.Slice.all xs.length)
  let u := (((s.put 6 (num 0)).put 7 (num xs.length)).put 8 (.scalar 1)).put 9 .nil
  have init : (closeInit.toRoutine 27).Runs s u 7 s.size :=
    (Step.sound _ _ (by simp +decide [closeInit,Step.seqList,Step.exec,num,u,Store.put,o.count])).1
  have k : Keep 6 s u := by
    refine ⟨rfl,fun i hi => ?_⟩
    simp [u,Store.put,Function.update_apply];split_ifs <;> first | rfl | omega
  have raw : Raw u xs (Replay.atPos st) := by
    change Bracket u xs 0 xs.length (.scalar 1)
    constructor <;> simp +decide [u,Store.put,ptr_zero]
  obtain ⟨v,prep,b,r⟩ := prepare_runs (k.openRep (by decide) o) raw (good st)
  obtain ⟨t,h,closeRun,heap,d,_,out⟩ := seal_runs scale (b.openRep (by decide)
    (k.openRep (by decide) o)) Replay.initial r
  have := o.size_le
  have work : effort (Replay.atPos st) = 40 := rfl
  have bank : reserve (Replay.atPos st) = 400*xs.length := by
    change 400*(xs.length-0) = _
    simp
  refine ⟨t,_,h,_,(Routine.seq_runs 27 init (Routine.seq_runs 27 prep closeRun)).mono le_rfl ?_,
    heap,d,out,?_⟩
  · rw [b.size,k.size,C,Nat.add_mul];omega
  · rw [work,potential,bank,C,Nat.add_mul,Nat.add_comm 1 xs.length]
    omega

end DCH.Unified.Merger.Splitter.ClosedTree

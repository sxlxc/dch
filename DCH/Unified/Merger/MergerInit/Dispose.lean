module

public import DCH.Unified.Merger.MergerInit.Pair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

/-- Releasing the returned packet is a separate operation because its cells
belong to the caller. After it, the directory is still in register 9. -/
def dispose : CertRefine.Program :=
  .seq 8 (freeSpine 1 0 1 8) reclaimBandsRoutine

theorem dispose_runs {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {owned out frame : Rows 10} {ads : List ℕ} (s : Mem)
    (rep : Layout d root I loc owned) (heap : s.heap = owned ∪ out ∪ frame)
    (df : owned.Disjoint frame) (ofr : out.Disjoint frame) (dis : owned.Disjoint out)
    (keys : out.keys = ads.toFinset) (nd : ads.Nodup)
    (pkt : Spine 1 out (s.reg 0) ads) (ptr : s.reg 9 = .ptr root) :
    ∃ t, dispose.Runs s t (64*(1+owned.keys.card)+7*out.keys.card+4) s.size ∧ t.heap = frame := by
  rw [rows_union_comm dis,rows_union_assoc] at heap
  obtain ⟨u,free,hu,_,_,save⟩ := freeSpine_runs 1 0 1 8 (by decide) (by decide) (by decide)
    heap (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm dis,ofr⟩) keys nd pkt
  obtain ⟨t,k,run,ht,bound⟩ := reclaimBandsRoutine_runs u rep hu df
    ((save 9 (by decide) (by decide) (by decide)).trans ptr)
  rw [keys,List.toFinset_card_of_nodup nd]
  exact ⟨_,(Routine.seq_runs 8 free run).mono (by omega) (max_le le_rfl free.output_size),ht⟩

def disposeAll : Routine Regs 10 :=
  .seq rootReg dropBothRoutine (((dispose.bank 32).bank width).bank width)

theorem disposeAll_runs {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {owned out frame : Rows 10} {ads : List ℕ} {s : Init.State} {l r : State}
    (rep : Sources d root I loc owned) (heap : s.heap = owned ∪ out ∪ frame)
    (df : owned.Disjoint frame) (ofr : out.Disjoint frame) (dis : owned.Disjoint out)
    (keys : out.keys = ads.toFinset) (nd : ads.Nodup)
    (a : BandRows l s.heap (events I false)) (b : BandRows r l.heap (events I true))
    (pkt : ReportPacket10 d (join s l r).heap loc ((join s l r).reg reportReg) I.visible ads)
    (ptr : s.reg 9 = .ptr root) :
    ∃ t, disposeAll.Runs (join s l r) t (85*(1+r.size-frame.keys.card)) r.size ∧ t.heap = frame := by
  obtain ⟨u,run,hu,hp,hr⟩ := dropBoth_runs a b
  let v := u.base (R:=48+width) (K:=width)
  let w := v.base (R:=48) (K:=width)
  let m := w.base (R:=16) (K:=32)
  have inc : Seed.Contains out r.heap := by
    intro i row lk
    apply b.inc;apply a.inc
    rw [heap,rows_union_comm dis,rows_union_assoc]
    exact (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk
  have path : Spine 1 out (m.reg 0) ads := by
    change Spine 1 out (u.reg reportReg) ads
    rw [hr,← show (join s l r).reg reportReg = s.reg 0 by simp [join,reportReg]]
    apply (reportPacket10_to_spine pkt).mono
    intro i mem
    have h : i ∈ out := Finmap.mem_keys.mp (by rw [keys];exact List.mem_toFinset.mpr mem)
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp h
    exact lk.trans (inc _ _ lk).symm
  obtain ⟨t,go,last⟩ := dispose_runs m rep.layout (hu.trans heap) df ofr dis keys nd path (hp.trans ptr)
  have x := dispose.bank_runs (w.extra (R:=16) (K:=32)) go
  unfold m at x;rw [Store.extend_base] at x
  have y := (dispose.bank 32).bank_runs (v.extra (R:=48) (K:=width)) x
  unfold w at y;rw [Store.extend_base] at y
  have z := ((dispose.bank 32).bank width).bank_runs (u.extra (R:=48+width) (K:=width)) y
  unfold v at z;rw [Store.extend_base] at z
  have le : m.size ≤ r.size := run.output_size
  refine ⟨_,(Routine.seq_runs rootReg run z).mono ?_ (max_le le_rfl le),last⟩
  obtain ⟨g,hl,dl,gl⟩ := a.partition
  obtain ⟨j,hj,dj,gj⟩ := b.partition
  rw [Store.size,hj,rows_union_card dj,gj,hl,rows_union_card dl,gl,heap,
    rows_union_card (rows_disjoint_union_left.mpr ⟨df,ofr⟩),rows_union_card dis]
  omega

end DCH.Unified.Merger.MergerInit

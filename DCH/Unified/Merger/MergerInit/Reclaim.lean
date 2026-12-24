module

public import DCH.Unified.Merger.MergerInit.Pipeline
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

def liftProgram (p : CertRefine.Program) : Routine FullRegs 10 :=
  (((p.bank 32).bank BuildRegs).bank 32).bank 16

def front (s : Store FullRegs 10) : Mem :=
  (((s.base (R:=Pipeline.Width) (K:=16)).base (R:=Pipeline.Count) (K:=32)).base (R:=48) (K:=BuildRegs)).base (R:=16) (K:=32)

theorem liftProgram_runs {p : CertRefine.Program} {s : Store FullRegs 10} {t : Mem} {k x : ℕ}
    (run : p.Runs (front s) t k x) : ∃ u, (liftProgram p).Runs s u k x ∧ u.heap = t.heap := by
  let m := s.base (R:=Pipeline.Width) (K:=16)
  let v := m.base (R:=Pipeline.Count) (K:=32)
  let w := v.base (R:=48) (K:=BuildRegs)
  have a := p.bank_runs (w.extra (R:=16) (K:=32)) run
  rw [show (front s).extend (w.extra (R:=16) (K:=32)) = w from Store.extend_base (R:=16) (K:=32) w] at a
  have b := (p.bank 32).bank_runs (v.extra (R:=48) (K:=BuildRegs)) a
  unfold w at b;rw [Store.extend_base] at b
  have c := ((p.bank 32).bank BuildRegs).bank_runs (m.extra (R:=Pipeline.Count) (K:=32)) b
  unfold v at c;rw [Store.extend_base] at c
  have z := (((p.bank 32).bank BuildRegs).bank 32).bank_runs (s.extra (R:=Pipeline.Width) (K:=16)) c
  unfold m at z;rw [Store.extend_base] at z
  exact ⟨_,z,rfl⟩

/-- The caller keeps the report packet as part of the frame. -/
def reclaimFullStateRoutine := liftProgram reclaimBandsRoutine

/-- Release the caller's report first, then the entire merger. -/
def disposeFullStateRoutine := liftProgram dispose

theorem initFullState_reclaim_runs {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {owned frame : Rows 10} (s : Store FullRegs 10) (a : FullMergerState d root I loc owned)
    (heap : s.heap = owned ∪ frame) (sep : owned.Disjoint frame)
    (ptr : s.reg ⟨9,by have := hregs;omega⟩ = .ptr root) :
    ∃ t work, reclaimFullStateRoutine.Runs s t work s.size ∧ t.heap = frame ∧
      work ≤ 64*(1+owned.keys.card) := by
  obtain ⟨v,k,go,hv,le⟩ := reclaimBandsRoutine_runs (front s) a.layout heap sep ptr
  obtain ⟨t,run,eq⟩ := liftProgram_runs (s:=s) go
  exact ⟨t,k,run,eq.trans hv,le⟩

private theorem packetSize {d : Directory} {I : Inputs} {loc : LocatorTable} {w : Word}
    {h : Rows 10} {ads : List ℕ} (p : ReportPacket10 d h loc w I.visible ads) :
    ads.length ≤ I.left.length+I.right.length := by
  have length {ps : List Point} {as : List ℕ} {x : Word} (a : ReportPacket10 d h loc x ps as) :
      as.length = ps.length := by
    induction ps generalizing as x with
    | nil => cases as with | nil => rfl | cons => contradiction
    | cons q qs ih =>
      cases as with
      | nil => contradiction
      | cons i ids =>
        obtain ⟨_,_,_,_,_,tl⟩ := a
        exact congrArg Nat.succ (ih tl)
  have sub : I.visible.toFinset ⊆ I.points := fun _ m => Tie.visible_point (List.mem_toFinset.mp m)
  have le := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (Tie.Book.nodup I)] at le
  rw [length p]
  exact le.trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))

theorem initFullState_dispose_runs {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {owned out frame : Rows 10} {ads : List ℕ} (s : Store FullRegs 10)
    (a : FullMergerState d root I loc owned) (heap : s.heap = owned ∪ out ∪ frame)
    (df : owned.Disjoint frame) (ofr : out.Disjoint frame) (dis : owned.Disjoint out)
    (keys : out.keys = ads.toFinset) (nd : ads.Nodup)
    (ptr : s.reg ⟨9,by have := hregs;omega⟩ = .ptr root)
    (pkt : ReportPacket10 d s.heap loc (s.reg ⟨0,by have := hregs;omega⟩) I.visible ads) :
    ∃ t work, disposeFullStateRoutine.Runs s t work s.size ∧ t.heap = frame ∧
      work ≤ 72*(1+owned.keys.card) := by
  have path : Spine 1 out ((front s).reg 0) ads := by
    apply (reportPacket10_to_spine pkt).mono
    intro i m
    have mem : i ∈ out := Finmap.mem_keys.mp (by rw [keys];exact List.mem_toFinset.mpr m)
    rw [heap,rows_union_comm dis,rows_union_assoc,Finmap.lookup_union_left mem]
  obtain ⟨v,go,hv⟩ := dispose_runs (front s) a.layout heap df ofr dis keys nd path ptr
  obtain ⟨t,run,eq⟩ := liftProgram_runs (s:=s) go
  refine ⟨t,_,run,eq.trans hv,?_⟩
  rw [keys,List.toFinset_card_of_nodup nd]
  have := packetSize (I:=I) pkt
  have := a.lower
  omega

end DCH.Unified.Merger.MergerInit

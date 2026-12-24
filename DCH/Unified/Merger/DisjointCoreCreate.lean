module
public import DCH.Unified.Merger.DisjointCoreCreate.Populate
public import DCH.Unified.Merger.DisjointCore.IncidentSpace
public import DCH.Unified.Merger.DisjointCoreCreate.LaneRoundtrip
public import DCH.Unified.Merger.DisjointCoreCreate.SliderExit
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentFinish
public import DCH.Unified.Merger.DisjointCoreCreate.CutReport
import Mathlib.Tactic

/-!
Creation runs on the register bank of `DisjointCore`. The construction is split
at the point where all permanent sites have been allocated. `buildOwners_runs`
constructs the source, search, hull, cut and site lists. `Log.complete` fills
the incident pointers and invokes `finishCore_runs` with the assembled graph.
The final scan populates owner, origin and segment slots. Effective shortcuts
have no initial hits by `Capacity.shortcut`.
-/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume Returned values)

/-- The owner pass ends with the archive heads in ports 4 and 5. The last
scan fills incidence links, then publishes the core and the independent tape. -/
def createCoreRoutine : Routine DisjointCore.R_core 10 :=
  .seq (Bands.pin 8) (.seq (Bands.pin 8) buildOwners Log.close) (inCore DisjointCore.Origins.populate)

/-- Creation includes the symbolic sweeps and bridge searches in addition
to the budget for the final report and the initial potential. -/
def C_create : ℕ := C_core + ownerRate + 42758

theorem C_core_le_create : C_core ≤ C_create := by unfold C_create;omega

theorem hC_create : 0 < C_create := hC.trans_le C_core_le_create

private theorem total (c p n f m w k : ℕ) (pos : 1 ≤ n) (sz : m ≤ p*n+f)
    (paid : w+k ≤ (c+3256)*n) :
    max (p*n+f) (max m (c*n+f)) ≤ (c+p+3257)*n+f ∧
    p*n+1+w+k ≤ (c+p+3257)*n := by
  simp only [Nat.add_mul] at paid ⊢
  omega

theorem createInitial_runs (d : Directory) (I : Inputs) (s : Store DisjointCore.R_core 10)
    (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0, by have := DisjointCore.hregs; omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1, by have := DisjointCore.hregs; omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t r u k h w, createCoreRoutine.Runs s t w (C_create * volume I + f.keys.card) ∧
      t.reg ⟨9, by have := DisjointCore.hregs; omega⟩ = .ptr r ∧
      InitialRep d r I u k h ∧
      Returned (values d I ∅ u) t.heap h f (t.reg ⟨0, by have := DisjointCore.hregs; omega⟩) I.visible ∧
      w + k ≤ C_create * volume I := by
  -- The interface supplies both proofs. The read-only packet scans need no uniqueness.
  have _nodup := And.intro na nb
  obtain ⟨y,x,u,g,L,build,filled⟩ := buildOwners_runs d I s f a b legal heap ds left right
  obtain ⟨t,r,k,h,w,finish,ptr,rep,out,price⟩ := Log.complete filled ds
  have sz := build.output_size
  have pos : 1 ≤ volume I := by unfold volume;omega
  have limit := total C_core ownerRate _ _ _ _ _ pos sz price
  have before := (Routine.seq_runs (Bands.pin 8) build finish).mono le_rfl limit.1
  obtain ⟨z,g,run,top,live,result⟩ := populate_runs (s:=t) rep ds ptr out
  have sz' := before.output_size
  have paid := limit.2
  refine ⟨z,r,u,k,g,_,(Routine.seq_runs (Bands.pin 8) before run).mono le_rfl ?_,
    top,live,result,?_⟩
  all_goals
    unfold C_create
    simp only [Nat.add_mul,Store.size] at sz' paid ⊢
    omega

theorem createCore_runs (d : Directory) (I : Inputs) (s : Store DisjointCore.R_core 10)
    (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0, by have := DisjointCore.hregs; omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1, by have := DisjointCore.hregs; omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t r u k h w, createCoreRoutine.Runs s t w (C_create * volume I + f.keys.card) ∧
      t.reg ⟨9, by have := DisjointCore.hregs; omega⟩ = .ptr r ∧
      DisjointCore.CoreRep d r I ∅ u k h ∧
      Returned (values d I ∅ u) t.heap h f (t.reg ⟨0, by have := DisjointCore.hregs; omega⟩) I.visible ∧
      w + k ≤ C_create * volume I := by
  obtain ⟨t,r,u,k,h,w,run,ptr,rep,out,paid⟩ :=
    createInitial_runs d I s f a b legal heap ds left right na nb
  exact ⟨t,r,u,k,h,w,run,ptr,rep.core,out,paid⟩

/-- Lift the creation proof to a shared constant for all merger routines. -/
theorem createCore_runs_of_le {C : ℕ} (hc : C_create ≤ C)
    (d : Directory) (I : Inputs) (s : Store R_core 10) (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t r u k h w, createCoreRoutine.Runs s t w (C * volume I + f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr r ∧ CoreRep d r I ∅ u k h ∧
      Returned (values d I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      w + k ≤ C * volume I := by
  obtain ⟨t,r,u,k,h,w,run,ptr,rep,out,paid⟩ :=
    createCore_runs d I s f a b legal heap ds left right na nb
  have cap := Nat.mul_le_mul_right (volume I) hc
  exact ⟨t,r,u,k,h,w,run.mono le_rfl (Nat.add_le_add_right cap _),ptr,rep,out,paid.trans cap⟩

end DCH.Unified.Merger.DisjointCoreCreate

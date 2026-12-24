module
public import DCH.Unified.Merger.DisjointCoreCreate.Publish
public import DCH.Unified.Merger.DisjointCoreCreate.OwnerRelease
public import DCH.Unified.Merger.DisjointCoreCreate.BridgeWalk
import Mathlib.Tactic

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
open TieBookWrapper (Name Tape Split values Returned volume visibleSize)
open Filter
variable {d : Directory} {root : ℕ} {I : Inputs} {x : Data} {u : Name} {h f : Heap} {s : Bank}

theorem publishMerged_runs (m : Merged d I f s x u h) (dir : DirStored10 d f I.points) :
    ∃ t r g, finishCoreRoutine.Runs s t (32*I.visible.length+43) (s.size+1+I.visible.length) ∧
      (small t).reg 9 = .ptr r ∧ Mounted d I x u r g ∧
      Returned (values d I ∅ u) t.heap g f ((small t).reg 0) I.visible := by
  obtain ⟨z,r,g,go,split,cur,rep⟩ := Mounted.mount_runs (s:=small s)
    m.part m.body m.heads m.names m.publicOrder m.bases dir
  obtain ⟨t,run,ptr,out⟩ := Mounted.publish_runs rep split.eq split.sep cur
  have sz := go.output_size
  have all : publishCore.Runs (small s) t (32*I.visible.length+43)
      (s.size+1+I.visible.length) :=
    (Routine.seq_runs 8 go run).mono (by omega) (by have eq : (small s).size = s.size := rfl;change z.size ≤ s.size+1 at sz;omega)
  obtain ⟨w,call,e⟩ := inCore_runs all
  subst t
  exact ⟨_,_,_,call,ptr,rep,out⟩

def discard : Routine R_core 10 := .seq (Bridge.slot 8)
  (inCore (freeSpine 1 0 2 8)) reclaimDraftRoutine

theorem discard_runs (graph : Graph x root h) (ptr : (small s).reg 9 = .ptr root)
    (out : Returned (values d I ∅ u) s.heap h f ((small s).reg 0) I.visible) :
    ∃ t, discard.Runs s t (7*I.visible.length+4+(core.rate+2)*(1+h.keys.card)) s.size ∧
      t.heap = f := by
  obtain ⟨a,eq,sep,away,tape⟩ := out.parts
  obtain ⟨ad,k,nd,sp,rel⟩ := tape.rows
  obtain ⟨t,run,hp,_,_,keep⟩ := freeSpine_runs 1 0 2 8 (s:=small s) (by decide) (by decide)
    (by decide) eq sep k nd sp
  obtain ⟨w,go,e⟩ := inCore_runs run
  subst t
  have top : (wide w).reg 9 = .ptr root := (keep 9 (by decide) (by decide) (by decide)).trans ptr
  obtain ⟨y,call,done_⟩ := dispose_runs (wide w) (by rw [top];exact graph.partition) hp away
  have back := dispose.bank_runs (w.extra (R:=35) (K:=spare)) call
  rw [show (wide w).extend (w.extra (R:=35) (K:=spare)) = w from Store.extend_base w] at back
  have sz : w.size ≤ s.size := go.output_size
  rw [← rel.length_eq] at go
  exact ⟨_,(Routine.seq_runs (Bridge.slot 8) go back).mono le_rfl (max_le le_rfl sz),done_⟩

theorem Mounted.size (m : Mounted d I x u root h) (bare : Bare x)
    (src : ∀ b, (x.lane b).map Loc.point = source I ∅ b) :
    h.keys.card = 3*(I.left.length+I.right.length)+25 := by
  have a := congrArg List.length (src false)
  have b := congrArg List.length (src true)
  simp [source,wrap] at a b
  rw [m.graph.cover,List.toFinset_card_of_nodup m.graph.unique,
    show x.ids root = root::x.bodyIds from rfl,bare.ids_eq]
  simp only [ids,List.length_cons,List.length_append,List.length_map,Data.all]
  omega

end DCH.Unified.Merger.DisjointCoreCreate

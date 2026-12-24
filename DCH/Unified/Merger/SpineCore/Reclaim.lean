module
public import DCH.Unified.Merger.SpineCore.Sweep
public import DCH.Unified.Merger.SpineCore.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate (inCore inCore_runs)

variable {d : Directory} {r k : ℕ} {I : Inputs} {H : Finset Point} {u : Name} {h : Heap}

private theorem site_count (zs : List SiteData) :
    zs.length ≤ (zs.flatMap SiteData.ids).length := by
  induction zs with
  | nil => exact le_rfl
  | cons z zs ih =>
    have pos : 1 ≤ z.ids.length := by simp [SiteData.ids]
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

theorem schedule_bound {x : Data} {base g : Heap} {tab : IncidentTable}
    (a : LiveGraph x r base g tab) : (schedule x).length ≤ g.keys.card := by
  rw [a.placed.size,a.graph.cover,List.toFinset_card_of_nodup a.graph.unique]
  have sites := site_count x.both
  simp only [schedule,jobs,List.length_map,List.length_append,List.length_nil,
    Data.ids,List.length_cons,Data.all,Data.both,Cut.count] at sites ⊢
  omega

def clearSpineRoutine := inCore Clear.sweep

def reclaimSpineCoreRoutine : Routine R_core 10 :=
  .seq ⟨8,by have := hregs;omega⟩ clearSpineRoutine reclaimCoreRoutine

theorem clearSpine_runs (s : Store R_core 10) (f : Heap)
    (rep : SpineCoreRep d r I H u k h) (part : Split s.heap h f)
    (top : s.reg ⟨9,by have := hregs;omega⟩ = .ptr r) :
    ∃ t g w, clearSpineRoutine.Runs s t w s.size ∧ Split t.heap g f ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr r ∧ CoreRep d r I H u k g ∧
      g.keys = h.keys ∧ w ≤ 16*h.keys.card + 37 := by
  obtain ⟨x,base,tab,g,live,logic,dir,cost,a,lk⟩ := rep.layout
  obtain ⟨y,run,sp,ptr⟩ := Clear.sweep_runs (s:=small s) live a.toMask lk part top
  obtain ⟨t,go,eq⟩ := inCore_runs run
  subst y
  exact ⟨t,g,_,go,sp,ptr,⟨x,base,tab,live,logic,dir,cost⟩,a.keys.symm,by
    rw [a.keys];exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (schedule_bound live)) _⟩

theorem reclaimSpineCore_runs (s : Store R_core 10) (f : Heap)
    (rep : SpineCoreRep d r I H u k h) (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (top : s.reg ⟨9,by have := hregs;omega⟩ = .ptr r) :
    ∃ t w, reclaimSpineCoreRoutine.Runs s t w s.size ∧ t.heap = f ∧
      w ≤ C_spine * (1+h.keys.card) := by
  obtain ⟨v,g,w,one,sp,ptr,core,eq,bill⟩ := clearSpine_runs s f rep ⟨heap,sep⟩ top
  obtain ⟨t,n,two,out,paid⟩ := reclaimCore_runs v f core sp.eq sp.sep ptr
  refine ⟨_,_,(Routine.seq_runs ⟨8,by have := hregs;omega⟩ one two).mono le_rfl
    (max_le le_rfl one.output_size),out,?_⟩
  rw [eq] at paid
  apply le_trans _ (Nat.mul_le_mul_right _ core_le)
  rw [Nat.add_mul]
  omega

end DCH.Unified.Merger.SpineCore

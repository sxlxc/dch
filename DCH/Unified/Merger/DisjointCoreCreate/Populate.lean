module
public import DCH.Unified.Merger.DisjointCore.Populate
public import DCH.Unified.Merger.DisjointCore
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentFinish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

open DisjointCore
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume Returned values)
variable {d : Directory} {r k : ℕ} {I : Inputs} {u : Point → ℕ} {h f : Heap} {s : Bank}

structure InitialRep (d : Directory) (r : ℕ) (I : Inputs) (u : Point → ℕ) (k : ℕ) (g : Heap) : Prop where
  layout : ∃ x h tab, LiveGraph x r h g tab ∧ Logical x I ∅ u ∧ Bases d I x g ∧
    k = charge I x ∧ x.presentation = none

theorem InitialRep.core {g : Heap} (rep : InitialRep d r I u k g) : CoreRep d r I ∅ u k g := by
  obtain ⟨x,h,tab,live,logic,base,cost,_⟩ := rep.layout
  exact ⟨x,h,tab,live,logic,base,cost⟩

theorem populate_runs (rep : ∃ x, Published d I u x r h ∧ Hits.Seed x ∧ k = charge I x) (dir : DirStored10 d f I.points)
    (ptr : (small s).reg 9 = .ptr r)
    (report : Returned (values d I ∅ u) s.heap h f ((small s).reg 0) I.visible) :
    ∃ t g, (inCore DisjointCore.Origins.populate).Runs s t (39500*volume I) (s.size+8*volume I) ∧
      (small t).reg 9 = .ptr r ∧ InitialRep d r I u k g ∧
      Returned (values d I ∅ u) t.heap g f ((small t).reg 0) I.visible := by
  obtain ⟨x,⟨graph,logic,base⟩,initial,cost⟩ := rep
  obtain ⟨a,eq,sep,off,tape⟩ := report.parts
  obtain ⟨sp,af⟩ := (Split.swap ⟨eq,sep⟩ off)
  obtain ⟨y,g,tab,run,part,live,root,cur⟩ := DisjointCore.Origins.populate_runs graph logic initial sp ptr
  obtain ⟨t,call,e⟩ := inCore_runs run
  subst y
  obtain ⟨final,gf⟩ := part.swap af
  have n := logic.size
  have cap := logic.capacity
  unfold slots at cap
  have pos : 1 ≤ volume I := by unfold volume;omega
  refine ⟨t,g,call.mono (by omega) (Nat.add_le_add_left n s.size),root,
    ⟨x,h,_,live,logic,⟨?_,base.inj,base.realBase⟩,cost,initial.initial⟩,⟨a,final.eq,final.sep,gf,by rw [cur];exact tape⟩⟩
  intro p m hit
  exact gf _ (Finmap.mem_keys.mp hit) (Finmap.mem_of_lookup_eq_some (dir.1 p m).choose_spec.1)

end DCH.Unified.Merger.DisjointCoreCreate

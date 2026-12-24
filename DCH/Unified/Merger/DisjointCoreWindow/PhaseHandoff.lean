module
public import DCH.Unified.Merger.DisjointCoreWindow.PhaseSetup
public import DCH.Unified.Merger.DisjointCoreWindow.CursorOne
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Handoff

open FingerTree24Mut (Step)
open Cursor (Published)

def loadFlags : Step R_win 10 := .ifEq (win 0) (cell 9) .skip
  (.seq (.read (win 0) 6 (win 5)) (decode codes))

def prepare : Routine R_win 10 := (Step.seq init loadFlags).toRoutine (win 8)

variable {s t : Store R_win 10} {h f : Heap} {zs : List SiteData} {table : Bool → Cursor.Ends}

def HeadFlags (t : Store R_win 10) (zs : List SiteData) :=
  ∀ z ∈ zs.head?, (t.reg (cell 1),t.reg (cell 4)) = flags z

theorem loadFlags_exec (part : Split s.heap h f) (pub : Published table h zs)
    (head : s.reg (win 0) = front (zs.map SiteData.addr)) (zero : s.reg (cell 9) = .nil) :
    ∃ t, loadFlags.exec s = some t ∧ t.heap = s.heap ∧ Kept s t ∧ HeadFlags t zs := by
  cases zs with
  | nil =>
    exact ⟨s,by simp [loadFlags,Step.exec,head,zero,front,optPtr],rfl,fun _ _ _ _ => rfl,
      by simp [HeadFlags]⟩
  | cons z zs =>
    obtain ⟨⟨_,_,rd⟩,_⟩ := pub
    let u := s.put (win 5) z.flags
    obtain ⟨t,ev,hp,keep,pair⟩ := decode_exec codes u
    have pos : s.reg (win 0) = .ptr z.addr := head
    have read : (Step.read (win 0) 6 (win 5)).exec s = some u := by
      simp [Step.exec,pos,part.read rd.site];rfl
    refine ⟨t,?_,hp,fun i a b c => (keep i a b c).trans (Function.update_of_ne c ..),?_⟩
    · rw [loadFlags,Step.exec,ite_eq_right (by simp [pos,zero]),Step.exec,read,Option.bind_some,ev]
    have eq : u.reg (win 5) = z.flags := by simp [u,Store.put]
    rw [eq,lookup_flags] at pair
    simpa [HeadFlags] using pair

theorem prepare_runs (part : Split s.heap h f) (pub : Published table h zs)
    (head : s.reg (win 1) = front (zs.map SiteData.addr)) :
    ∃ t, prepare.Runs s t 82 s.size ∧ t.heap = s.heap ∧ Initialized s t ∧ HeadFlags t zs := by
  obtain ⟨u,ev,hp,rd⟩ := init_exec s
  obtain ⟨t,go,heap,keep,flags⟩ := loadFlags_exec (s:=u) (hp.symm ▸ part) pub
    (rd.head.trans head) rd.zero
  have run := (Step.sound (Step.seq init loadFlags) (win 8)
    (s:=s) (t:=t) (by rw [Step.exec,ev,Option.bind_some,go])).1
  exact ⟨t,run,heap.trans hp,rd.move keep,flags⟩

theorem HeadFlags.all_iff (ready : HeadFlags t zs) :
    (∀ z ∈ zs, t.reg (cell 1) = {z with closed := true}.flags ∧
      t.reg (cell 4) = {z with closed := false}.flags) ↔
    ∀ y ∈ zs, ∀ z ∈ zs, flags y = flags z := by
  constructor
  · intro all y my z mz
    exact Prod.ext ((all _ my).1.symm.trans (all _ mz).1) ((all _ my).2.symm.trans (all _ mz).2)
  intro same z m
  cases zs with
  | nil => contradiction
  | cons y ys =>
    have eq := (ready y rfl).trans (same y List.mem_cons_self z m)
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

end Handoff

end DCH.Unified.Merger.DisjointCoreWindow

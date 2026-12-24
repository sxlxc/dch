module
public import DCH.Unified.Merger.SpineCore.PinLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}

def advanceHead : Micro := .seq (.read 1 5 2) (.ifEq 2 8 .skip (.read 1 1 1))
def find : Code := repeatWhileNeq 2 8 8 (advanceHead.toRoutine 8)
def setup : Micro := .seqList [.read 9 4 1,.copy 1 2,.clear 8]
def findHead : Code := .seq 8 (setup.toRoutine 8) find

variable {s : Mem}

theorem find_runs (mask : Mask g h (schedule x)) (sp : Split s.heap h f)
    (src : Feed g (schedule x) zs) (cur : s.reg 1 = ptr zs) (nil : s.reg 8 = .nil)
    (go : s.reg 2 ≠ s.reg 8) (some_ : plain zs ≠ []) :
    ∃ t, find.Runs s t (8*zs.length+1) s.size ∧ t.heap = s.heap ∧
      t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 ∧ t.reg 1 = ptr (plain zs) := by
  induction zs generalizing s with
  | nil => exact (some_ rfl).elim
  | cons z zs ih =>
    obtain ⟨a,tail⟩ := src
    obtain ⟨⟨_,lk,nxt,_,own⟩,_⟩ := a.read mask sp
    change s.reg 1 = .ptr z.addr at cur
    cases e : z.owner with
    | none =>
      let u := s.put 2 .nil
      have ev : advanceHead.exec s = some u := by
        simp [advanceHead,Step.exec,cur,lk,own,e,nil,Store.put,optPtr,u]
      have done_ : u.reg 2 = u.reg 8 := nil.symm
      have one := (Step.sound advanceHead 8 ev).1
      exact ⟨_,(whileNeq_step go one (whileNeq_done done_)).mono
        (by simp [advanceHead,Step.cost];omega) (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),
        rfl,rfl,rfl,by rw [show plain (z::zs) = z::plain zs by simp [plain,e]];exact cur⟩
    | some o =>
      let u := (s.put 2 (.ptr o.addr)).put 1 (ptr zs)
      have ev : advanceHead.exec s = some u := by
        simp [advanceHead,Step.exec,cur,lk,own,e,nil,Store.put,optPtr,u,nxt]
      have eq : plain (z::zs) = plain zs := by simp [plain,e]
      have ne : u.reg 2 ≠ u.reg 8 := by simp [u,Store.put,nil]
      obtain ⟨t,run,heap,p,q,first⟩ := ih (s:=u) sp tail rfl nil ne (eq ▸ some_)
      have one := (Step.sound advanceHead 8 ev).1
      exact ⟨_,(whileNeq_step go one run).mono (by simp [advanceHead,Step.cost];omega)
        (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),heap,p,q,by rw [eq];exact first⟩

theorem head_runs (live : LiveGraph x r base g tab) (m : Linked x r g h)
    (sp : Split s.heap h f) (root : s.reg 9 = .ptr r) (exists_ : spine x ≠ []) :
    ∃ t, findHead.Runs s t (8*x.both.length+10) s.size ∧ t.heap = s.heap ∧
      t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 ∧ t.reg 1 = ptr (spine x) := by
  obtain ⟨z,zs,eq⟩ := List.exists_cons_of_ne_nil exists_
  have front_ : ∃ ys, plain (x.archive false) = z::ys := by
    unfold spine at eq
    generalize x.both.length = n at eq
    unfold History.plain at eq
    rw [Data.serial_initial m.initial] at eq
    change interleave n (plain (x.archive false)) _ = _ at eq
    cases n <;> cases e : plain (x.archive false) <;> simp [interleave,e] at eq
    exact ⟨_,by rw [eq.1]⟩
  obtain ⟨ys,plain_⟩ := front_
  let u := ((s.put 1 (ptr (x.archive false))).put 2 (ptr (x.archive false))).put 8 .nil
  have ev : setup.exec s = some u := by
    simp +decide [setup,Step.seqList,Step.exec,Store.put,u,root,sp.read m.header];rfl
  have ne : u.reg 2 ≠ u.reg 8 := by
    change ptr (x.archive false) ≠ Word.nil
    cases e : x.archive false
    · rw [e] at plain_;contradiction
    simp [ptr,front,optPtr]
  obtain ⟨t,go,out,p,q,first⟩ := find_runs (s:=u) m.toMask sp (feed live false)
    rfl rfl ne (by simp [plain_])
  have one := (Step.sound setup 8 ev).1
  refine ⟨_,(Routine.seq_runs 8 one go).mono ?_ (max_le le_rfl le_rfl),out,p,q,?_⟩
  · simp [setup,Step.seqList,Step.cost,Data.both];omega
  rw [first,plain_,eq];rfl

end Pin

end DCH.Unified.Merger.SpineCore.Init

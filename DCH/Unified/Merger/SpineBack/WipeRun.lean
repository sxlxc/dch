module
public import DCH.Unified.Merger.SpineBack.Wipe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

namespace Wipe
open DisjointCoreBack.Hull
open FingerTree24Mut (Step)
variable {h k f : Heap} {s : Mem} {v : Loc} {vs : List Loc} {a b end_ : Word}

def step : Micro := .seq (.read 1 2 2) (.seq hop (.write 2 8 8))
def loop : Code := repeatWhileNeq 1 0 8 (step.toRoutine 8)

theorem run (p : Route h vs end_) (sp : Split s.heap h f)
    (cur : s.reg 1 = first end_ vs) (stop : s.reg 0 = end_) (nil : s.reg 8 = .nil) :
    ∃ t, loop.Runs s t (24*vs.length+1) s.size ∧ Split t.heap (wipe h vs) f := by
  induction vs generalizing h s with
  | nil => exact ⟨s,whileNeq_done (cur.trans stop.symm),sp⟩
  | cons v vs ih =>
    obtain ⟨ne,m,⟨row,lk,c⟩,next_⟩ := p [] v vs rfl
    obtain ⟨cache,load⟩ := Finmap.mem_iff.mp m
    change s.reg 1 = .ptr v.addr at cur
    let y := s.put 2 (.ptr v.cache)
    obtain ⟨z,act,now,keep,empty,dst,hp⟩ := hop_exec (s:=y) sp cur nil next_
    let t : Mem := {z with heap := updField s.heap (some v.cache) 8 .nil}
    change z.heap = s.heap at hp
    have a : z.reg 2 = .ptr v.cache := dst
    have ev : step.exec s = some t := by
      have first_ : (Step.read 1 2 2).exec s = some (s.put 2 (.ptr v.cache)) := by
        simp [Step.exec,cur,sp.read lk,c]
      rw [step,Step.exec,first_]
      change (Step.seq hop (.write 2 8 8)).exec y = _
      rw [Step.exec,act]
      change (Step.write 2 8 8).exec z = _
      simp [Step.exec,a,empty,hp,sp.read load,t,updField]
    have one := (Step.sound step 8 ev).1.mono (show step.cost ≤ 22 by decide)
      (show s.size + step.allocs ≤ s.size from le_rfl)
    have part : Split t.heap (updField h (some v.cache) 8 .nil) f :=
      sp.poke (fun i e => (Option.some.inj e) ▸ m) _ _
    have tail : Route h vs end_ := fun l a b eq => p (v::l) a b (congrArg (v::·) eq)
    obtain ⟨u,rest,out⟩ := ih (tail.wipe [v]) part now (keep.trans stop) empty
    exact ⟨_,(whileNeq_step (by rw [cur,stop];exact ne) one rest).mono
      (by simp only [List.length_cons];omega) (by have := one.output_size;omega),out⟩

def args (vs : List Loc) (stop : Word) : Fin 16 → Word :=
  ![stop,first stop vs,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def both := Banks.join loop loop 8
def inputs (ls : Bool → List Loc) (e : Bool → Word) :=
  (Banks.store (args (ls false) (e false)) (args (ls true) (e true)) ∅).reg
def cost (ls : Bool → List Loc) := 24*(ls false).length+1+1+(24*(ls true).length+1)

theorem both_runs {ls : Bool → List Loc} {e : Bool → Word}
    (paths : ∀ d, Route h (ls d) (e d)) (sp : Split k h f) :
    ∃ y, both.Runs ⟨inputs ls e,k⟩ y (cost ls) k.keys.card ∧
      Split y.heap (wipe h (ls false ++ ls true)) f := by
  obtain ⟨u,a,p⟩ := run (s:=⟨args (ls false) (e false),k⟩) (paths false) sp rfl rfl rfl
  obtain ⟨y,b,q⟩ := run (s:=⟨args (ls true) (e true),u.heap⟩)
    ((paths true).wipe (ls false)) p rfl rfl rfl
  rw [wipe,List.foldl_append]
  exact ⟨_,(Banks.runs 8 a b).mono le_rfl (max_le le_rfl a.output_size),q⟩

end Wipe

end DCH.Unified.Merger.SpineBack

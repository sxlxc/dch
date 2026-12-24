module
public import DCH.Unified.Merger.SpineCore.OwnerStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Cross
open Overlay Historical Seeding Axis DisjointCoreFront
open Set
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {A I : Inputs}
  {x : Data} {g base h f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Columns} {z : SiteData} {o : OwnerRec}

def tick : Micro := .seq (visit true) (.seq (visit false) (.read 1 8 1))
def loop : Code := repeatWhileNeq 1 2 8 (tick.toRoutine 8)

variable {s : Mem} {zs pre : List SiteData} {k : Heap}

theorem tick_runs (live : LiveGraph x r base g tab) (m : Model τ A I x c)
    (mask : Mask g h (schedule x)) (sp : Split s.heap h f) (links : SitesLinked x h)
    (chain : spine x = pre ++ z::zs) (cur : s.reg 1 = .ptr z.addr)
    (nil : s.reg 2 = .nil) (zero : s.reg 3 = .scalar 0) :
    ∃ t, (tick.toRoutine 8).Runs s t 64 s.size ∧ Split t.heap (put tab h z) f ∧
      Final x g h (put tab h z) ∧ SitesLinked x (put tab h z) ∧
      t.reg 1 = ptr zs ∧ t.reg 2 = .nil ∧ t.reg 3 = .scalar 0 ∧
      t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 := by
  have mz : z ∈ spine x := by simp [chain]
  obtain ⟨y,a,eq,at_,n,p,tape,root⟩ := visit_exec live mask sp m mz cur nil zero true
  obtain ⟨one,part,o⟩ := update live mask sp mz true
  rw [←eq] at part
  obtain ⟨u,b,heap,here,u2,u3,u0,u9⟩ := visit_exec live one part m mz at_ n p false
  obtain ⟨two,out,q⟩ := update live one part mz false
  rw [←heap] at out
  have off (i) (avoid : ¬ Owned x i) := (q i avoid).trans (o i avoid)
  have new : SitesLinked x (put tab h z) := by
    intro l w r e
    have mw : w ∈ spine x := by simp [e]
    have away : ¬ Owned x w.addr :=
      fun k => (outside live.graph k).2.2.2 (List.mem_map_of_mem mw)
    rw [show (put tab h z).lookup w.addr = _ from off _ away]
    exact links _ _ _ e
  obtain ⟨_,rd,_,nxt⟩ := new _ _ _ chain
  let t := u.put 1 (ptr zs)
  have ev : tick.exec s = some t := by
    rw [tick,Step.exec,a,Option.bind_some,Step.exec,b,Option.bind_some]
    simp [Step.exec,t,here,out.read rd,nxt,ptr,front]
  exact ⟨_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,out,⟨two,off⟩,new,
    rfl,u2,u3,u0.trans tape,u9.trans root⟩

theorem loop_runs (live : LiveGraph x r base g tab) (m : Model τ A I x c)
    (mask : Mask g h (schedule x)) (sp : Split s.heap h f) (links : SitesLinked x h)
    (chain : spine x = pre ++ zs) (cur : s.reg 1 = ptr zs)
    (nil : s.reg 2 = .nil) (zero : s.reg 3 = .scalar 0) :
    ∃ t, loop.Runs s t (66*zs.length+1) s.size ∧ Split t.heap (sweep tab h zs) f ∧
      Final x g h (sweep tab h zs) ∧ t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 := by
  induction zs generalizing s h pre with
  | nil => exact ⟨_,whileNeq_done (cur.trans nil.symm),sp,⟨mask,fun _ _ => rfl⟩,rfl,rfl⟩
  | cons z zs ih =>
    change s.reg 1 = .ptr z.addr at cur
    have ne : s.reg 1 ≠ s.reg 2 := by simp [cur,nil]
    obtain ⟨y,go,part,a,l,p,n,w,rep,rp⟩ := tick_runs live m mask sp links chain cur nil zero
    obtain ⟨t,run,out,b,eq,e⟩ := ih a.toMask part l (pre:=pre++[z]) (by simpa using chain) p n w
    exact ⟨_,(whileNeq_step ne go run).mono (by rw [List.length_cons];omega)
      (by have := go.output_size;omega),out,⟨b.toMask,fun i j => (b.off _ j).trans (a.off _ j)⟩,
        eq.trans rep,e.trans rp⟩

end Cross

end DCH.Unified.Merger.SpineCore.Init

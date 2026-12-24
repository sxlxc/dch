module
public import DCH.Unified.Merger.DisjointCoreWindow.OpenAndPublish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open PacketSite

def openPacketSiteRoutine (side high : Bool) : Routine R_win 10 :=
  ((PacketSite.start side high).bank 89).bank spare

variable {s : Store R_win 10} {z : SiteData} {h f : Heap} {high : Bool}
  {vs : List Loc} {r : ℝ} {cs : List ℕ}

/-- Open one empty window site from an ordered locator span, materialize its
outer ray list and prepend the site to the worklist in register 33. -/
theorem openPacketSiteRoutine_runs
    (input : PacketSite.Prepared (mainBank s) z h f high vs r cs) (side : Bool) :
    ∃ t w, (openPacketSiteRoutine side high).Runs s t w (s.size+2*vs.length+1+cs.length) ∧
      PacketSite.Published (mainBank s) (mainBank t) z h f side high vs r cs w ∧
      (detailBank t).reg = (detailBank s).reg := by
  obtain ⟨y,w,run,post⟩ := PacketSite.start_runs input side
  let extra := (detailBank s).reg
  have call := (PacketSite.start side high).bank_runs extra run
  rw [show (mainBank s).extend extra = windowBank s from Store.extend_base (R:=35) (K:=89) _] at call
  let ext := s.extra (R:=124) (K:=spare)
  have go := ((PacketSite.start side high).bank 89).bank_runs ext call
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at go
  refine ⟨_,w,go,?_,?_⟩
  · unfold mainBank leftStore windowBank
    rw [Store.base_extend,Store.base_extend];exact post
  unfold detailBank rightStore windowBank
  rw [Store.base_extend]
  funext i
  change (y.extend extra).reg (Fin.natAdd 35 i) = extra i
  simp only [Store.extend,Fin.addCases_right]

theorem openPacketSite_bound
    (input : PacketSite.Prepared (mainBank s) z h f high vs r cs)
    (short : cs.length ≤ vs.length + 1) (side : Bool) :
    ∃ t w, (openPacketSiteRoutine side high).Runs s t w (s.size+3*vs.length+2) ∧
      PacketSite.Published (mainBank s) (mainBank t) z h f side high vs r cs w ∧
      w ≤ (treeRate+138)*(1+vs.length) := by
  obtain ⟨t,w,run,pub,_⟩ := openPacketSiteRoutine_runs input side
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fee⟩ := pub.state
  refine ⟨t,w,run.mono le_rfl (by omega),pub,?_⟩
  rw [Nat.add_mul] at fee ⊢
  omega

end DCH.Unified.Merger.DisjointCoreWindow

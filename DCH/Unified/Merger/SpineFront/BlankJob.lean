module
public import DCH.Unified.Merger.SpineFront.BlankStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath TaggedLane
open FingerTree24Mut (Step)
variable {x : Data} {base g h k f : Heap} {root : ℕ} {tab : IncidentTable}
  {p : Loc} {flip : Bool} {s : State} {ws : Port → Word} {ds : List Job} {d : Job}
  {o : OwnerRec} {z : SiteData} {v : Loc} {ys : List ℕ}

def Routes (x : Data) (p : Loc) (flip : Bool) (tab : IncidentTable) (h : Heap) :=
  ∀ v ∈ x.all, (flip = true ∨ v.node ≠ p.node) → Via h v (tab v).addr

theorem safeRegs.trans {s t u : State} (a : safeRegs s t) (b : safeRegs t u) : safeRegs s u :=
  fun i l r => (b i l r).trans (a i l r)

theorem job_exec {lo hi : Loc} (graph : Graph x root base)
    (stock : ArchiveState x root h ys) (paths : Routes x p flip tab h)
    (snap : Snapshot x lo p hi root ws) (sp : Split s.heap h f) (nil : s.reg 0 = .nil)
    (regs : ∀ i : Port, 30 ≤ i.val → s.reg i = ws i) (md : d.slot ∈ slots) :
    ∃ t k, (d.step flip).exec s = some t ∧ safeRegs s t ∧ Split t.heap k f ∧
      Blanked h k (effect x p flip tab ws d) := by
  have slot := regs d.slot ((show ∀ j ∈ slots, 30 ≤ j.val by decide) _ md)
  have srcPtr := regs (src d.slot) ((show ∀ j ∈ slots, 30 ≤ (src j).val by decide) _ md)
  rcases snap.links d.slot md with ⟨_,none⟩|⟨z,mz,o,own,addr,head⟩
  · exact ⟨s,h,by simp [Job.step,Step.exec,slot,nil,none],fun _ _ _ => rfl,sp,
      Blanked.refl _ (by simp [effect,none])⟩
  obtain ⟨_,rd,_,fields⟩ := (stock.stock _ mz _ own).control
  have key := (fields (Fin.castAdd 6 d.col) (by simp;omega)).trans (d.ptr o z.addr)
  let u := s.put 1 (.ptr (d.vertex o).node)
  have read : (Step.read (src d.slot) (Fin.castAdd 6 d.col) 1).exec s = some u := by
    simp [Step.exec,srcPtr,addr,sp.read rd,key,u]
  have keep : safeRegs s u := fun _ ne _ => Function.update_of_ne ne ..
  have pivot : u.reg 46 = .ptr p.node := (keep 46 (by decide) (by decide)).trans
    ((regs _ (by decide)).trans snap.node)
  have atNode : u.reg 1 = .ptr (d.vertex o).node := rfl
  have eq := effect_one (p:=p) (flip:=flip) (tab:=tab) graph mz head own
  have ne : s.reg d.slot ≠ s.reg 0 := by simp [slot,nil,head]
  rw [Job.step,Step.exec,ite_eq_right ne,Step.exec,read,Option.bind_some]
  by_cases alive : flip = true ∨ (d.vertex o).node ≠ p.node
  · have path := paths _ (d.mem graph (List.mem_filterMap.mpr ⟨_,mz,own⟩)) alive
    obtain ⟨t,go,save,out⟩ := d.write_exec (s:=u) sp nil atNode path
    refine ⟨t,_,?_,keep.trans save,out,(Blanked.write ..).mono (fun i j => ?_)⟩
    · split
      · exact go
      next e =>
        have miss := alive.resolve_left e
        simp [Step.exec,atNode,pivot,miss,go]
    rw [eq];exact (and_iff_right alive).symm
  refine ⟨u,h,?_,keep,sp,Blanked.refl _ (fun i j => by rw [eq];exact fun hit => alive hit.1)⟩
  obtain ⟨no,same⟩ := not_or.mp alive
  simp [Step.exec,no,atNode,pivot,not_ne_iff.mp same]

end Crossing

end DCH.Unified.Merger.SpineFront

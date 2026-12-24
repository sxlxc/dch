module

public import DCH.Unified.Merger.DirectLinks.Detach
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Repair

def finish (side : Bool) : Code := .seq 8 ((Back.enter side).toRoutine 8)
  (.seq 8 Back.loop (.seq 8 close (.seq 8 (Neighbor.routine side) (.seq 8 detach (deliver.toRoutine 8)))))

def Repaired (s t : State) (domain : Finset ℕ) (cs : List Cell) (bs : List ℕ) (shared : Prop) :=
  Output s t bs shared ∧ Preserves s.heap t.heap domain ∧ ∃ v : State, Back.Effect s.heap v.heap (cs.map Cell.addr) ∧
    Back.Wired v.heap (s.reg 21) cs bs ∧ v.reg 10 = s.reg 22 ∧
    v.reg 11 = Back.last (s.reg 21) (cs.map Cell.addr) ∧ High s v ∧ ∃ h g,
      Closed v h shared ∧ Neighbor.Matched s h g cs shared ∧ t.heap = detached s g shared

variable {d : Directory} {I : Inputs} {loc : LocatorTable} {side : Bool}
    {p : Point} {L : List Point} {s : State} {h f live : Rows 10}
    {cs : List Cell} {ls bs rs : List ℕ}

theorem finish_runs (a : Facts d I loc side p L h f s live cs ls bs rs) :
    ∃ t g, (finish side).Runs s t (38*L.length+68) s.size ∧ t.heap = g ∪ f ∧
      g.Disjoint f ∧ g.keys.card + 3 = h.keys.card + 3*L.length ∧
      Stable d I (I.replace side p L) loc g ∧ Repaired s t live.keys cs bs (p ∈ I.side (!side)) := by
  obtain ⟨u,init,hu,head,prev,path,front,empty,nil,save⟩ :=
    Back.enter_runs a.incoming a.cross a.start a.stop
  obtain ⟨v,go,e,wired,stop,tail,last,stay⟩ := Back.loop_runs
    (s:=u) (hu.symm ▸ a.links) a.nd a.diff a.len path head (save 22 (by decide))
  rw [hu] at e
  rw [prev] at wired tail
  rw [empty] at last
  have high : High s v := by
    intro i m
    have ne : i ≠ 3 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 := by unfold regs at *;omega
    exact (stay _ ne.1 ne.2.1 ne.2.2.1 ne.2.2.2).trans (save _ (.inr m))
  have inc := a.heap
  have pr : Preserves s.heap v.heap live.keys := by
    refine ⟨e.keys,fun i n => e.keep _ (fun m => n (a.mem i m)),?_⟩
    intro i r l
    obtain ⟨b,k,y⟩ := e.same i r l
    exact ⟨b,k,fun j m => y j (by omega) (by omega)⟩
  have zero := (stay 8 (by decide) (by decide) (by decide) (by decide)).trans nil
  obtain ⟨x,fix,k,post,rest⟩ := close_runs a.other inc pr high stop a.next zero
  have hx : High s x := fun i m =>
    (rest _ (by unfold regs at *;omega)).trans (high i m)
  obtain ⟨y,localRun,ports',final',paired⟩ :=
    Neighbor.routine_runs a k hx ((rest _ (by decide)).trans zero)
  have flag : y.reg 20 = .nil ↔ p ∉ I.side (!side) := by
    rw [ports' _ (by decide),rest _ (by decide)]
    rcases post with ⟨m,_,n⟩|⟨m,n,_⟩ <;> simp [m,n]
  have top := (stay 9 (by decide) (by decide) (by decide) (by decide)).trans (save _ (.inl rfl))
  have hp := (stay 2 (by decide) (by decide) (by decide) (by decide)).trans front
  have hy : ∀ i : Fin regs, 16 ≤ i.val → i.val ≤ 32 → y.reg i = s.reg i :=
    fun i m n => (ports' _ n).trans (hx i m)
  have ny := (ports' 8 (by decide)).trans ((rest _ (by decide)).trans zero)
  obtain ⟨z,unhook,keep,hz,end'⟩ := detach_runs a final' hy ny flag
  have low (i : Fin regs) (m : i.val ≤ 11) : z.reg i = v.reg i := by
    rw [keep,ports' _ (by omega),rest _ (by unfold regs at *;omega)]
  obtain ⟨t,out,ht,ports⟩ := deliver_runs (s:=s) (u:=z)
    (by rw [keep];exact hy) ((low _ (by decide)).trans top) ((low _ (by decide)).trans hp)
    ((low _ (by decide)).trans last) ((low _ (by decide)).trans zero) (by rw [keep];exact flag)
  obtain ⟨track,spl,df,tf,count,_⟩ := a.track
  obtain ⟨g,hg,dis,keys,stable⟩ := end'.frame spl df a.stable
  obtain ⟨gt,gf⟩ := rows_disjoint_union_right.mp dis
  have size : (g ∪ track).keys.card + 3 = h.keys.card + 3*L.length := by
    rw [rows_union_card gt,keys,← rows_union_card (rows_disjoint_union_right.mp df).1]
    exact count
  have valid : Stable d I (I.replace side p L) loc (g ∪ track) := by
    intro q m n
    obtain ⟨r,l,b⟩ := stable q m n
    exact ⟨r,(Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l)).trans l,b⟩
  have len := congrArg List.length a.pts
  rw [List.length_map] at len
  have su := init.output_size
  have sv := go.output_size
  have sx := fix.output_size
  have sy := localRun.output_size
  have sz := unhook.output_size
  refine ⟨t,g ∪ track,?_,ht.trans (hg.trans (rows_union_assoc ..).symm),
    rows_disjoint_union_left.mpr ⟨gf,tf⟩,size,valid,ports,by rw [ht];exact end',v,e,wired,stop,tail,high,x.heap,y.heap,post,paired,ht.trans hz⟩
  exact (Routine.seq_runs 8 init (Routine.seq_runs 8 go
    (Routine.seq_runs 8 fix (Routine.seq_runs 8 localRun (Routine.seq_runs 8 unhook out))))).mono (by omega) (by omega)

end Repair

end DCH.Unified.Merger.DirectLinks

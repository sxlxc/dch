module

public import DCH.Unified.Merger.PhysMergerWindow.Transfer
public import DCH.Unified.Merger.MergerBands.Installed
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Tape
open SymbolicCreate Renew

/-- Detached shortcut and descriptor lists, both terminated at the end of
the affected window. No live row may be part of either sweep. -/
structure Spent (r : Fin CreateRegs → Word) (old : Rows 10) : Prop where
  lists : ∃ a b xs ys, old = a ∪ b ∧ a.Disjoint b ∧
    a.keys = xs.toFinset ∧ xs.Nodup ∧ Spine 2 a (r (cReg 5)) xs ∧
    b.keys = ys.toFinset ∧ ys.Nodup ∧ Spine 1 b (r (cReg 6)) ys

def retired : List Slot := [(5,2),(6,1)]

theorem Spent.blocks {r : Fin CreateRegs → Word} {old : Rows 10} (s : Spent r old) :
    Blocks (fun i => r (cReg i)) retired old := by
  obtain ⟨⟨a,b,xs,ys,rfl,d,k,n,p,k',n',p'⟩⟩ := s
  have last : Blocks (fun i => r (cReg i)) [(6,1)] (b ∪ ∅) :=
    .cons (fun _ _ z => Finmap.notMem_empty z) k' n' p' .nil
  exact .cons d k n p (by simpa using last)

def replace := Banks.join (release retired) boundedRoutine (Fin.castAdd _ 8)
def price (rows : ℕ) (w : Renew.Window) := 4*rows+15+(w.size+1)*localRate

theorem replace_runs {x y z : Port} {d r : Fin CreateRegs → Word} {old f g : Rows 10}
    {w : Renew.Window} (spent : Spent r old) (sep : old.Disjoint f)
    (tapes : Fenced x y z d f w g) :
    ∃ (post : Fin CreateRegs → Word) (a b c : Mem) (t : Machine) (l k : Rows 10),
      replace.Runs (Banks.store r (args x y z d f).reg (old ∪ f))
        (Banks.store post (args a.reg b.reg c.reg t.reg t.heap).reg t.heap)
        (price old.keys.card w) ((old ∪ f).keys.card+4*w.size) ∧
      Installed t w g l k := by
  obtain ⟨u,run,out,_⟩ := release_runs ⟨r,old ∪ f⟩ spent.blocks rfl sep (by intros; rfl)
  obtain ⟨a,b,c,t,l,k,go,done⟩ := boundedRoutine_runs tapes
  have next : boundedRoutine.Runs ⟨(args x y z d f).reg,u.heap⟩
      (args a.reg b.reg c.reg t.reg t.heap) ((w.size+1)*localRate) (f.keys.card+4*w.size) := by
    rw [out]; exact go
  have tr := Banks.runs (b:=(args x y z d f).reg)
    (Fin.castAdd (16+(16+CreateRegs)) (8 : Fin 16)) run next
  refine ⟨u.reg,a,b,c,t,l,k,tr.mono ?_ ?_,done⟩
  · change 4*old.keys.card+7*2+1+_ ≤ _
    unfold price; omega
  change max (old ∪ f).keys.card _ ≤ _
  rw [rows_union_card sep];omega

theorem replace_framed {x y z : Port} {d r : Fin CreateRegs → Word} {old f g h k : Rows 10}
    {w : Renew.Window} (spent : Spent r old) (sep : old.Disjoint f)
    (tapes : Fenced x y z d f w g) (kd : k.Disjoint (old ∪ f ∪ h)) (hf : h.Disjoint (old ∪ f)) :
    ∃ (post : Fin CreateRegs → Word) (a b c : Mem) (t : Machine) (l j : Rows 10),
      replace.Runs (Banks.store r (args x y z d f).reg (k ∪ (old ∪ f ∪ h)))
        (Banks.store post (args a.reg b.reg c.reg t.reg t.heap).reg t.heap)
        (price old.keys.card w) ((k ∪ (old ∪ f ∪ h)).keys.card+4*w.size) ∧
      Installed t w (g ∪ (h ∪ k)) l j := by
  have parts := rows_disjoint_union_right.mp kd
  obtain ⟨ko,kf⟩ := rows_disjoint_union_right.mp parts.1
  obtain ⟨ho,hf'⟩ := rows_disjoint_union_right.mp hf
  have dk := rows_disjoint_union_right.mpr ⟨kf,parts.2⟩
  have order : k ∪ (old ∪ f ∪ h) = old ∪ (k ∪ (f ∪ h)) := by
    rw [rows_union_assoc,← rows_union_assoc k,rows_union_comm ko,rows_union_assoc]
  rw [order]
  exact replace_runs spent (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm ko,
    rows_disjoint_union_right.mpr ⟨sep,rows_disjoint_comm ho⟩⟩) (transfer tapes dk hf')

end Tape

end DCH.Unified.Merger.PhysMergerWindow

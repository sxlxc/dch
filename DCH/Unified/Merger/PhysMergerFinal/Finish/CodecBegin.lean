module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecWindow
import Mathlib.Tactic

/-! Begin deep replacement with the original exposed locator, packet, and root registers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

structure Started (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b : Bool) (p : Point) (pkt : List Point) (h g f : Heap)
    (s t : Full) (x : Data) : Prop where
  window : ∃ win, Interval x root (u p) g win ∧
    t.reg (main 6) = .ptr win.pre ∧ t.reg (main 7) = .ptr win.post ∧ t.reg (main 8) = win.head
  ptr : s.reg (main 0) = .ptr (u p)
  rootIn : s.reg (main 9) = .ptr root
  rootOut : t.reg (main 9) = .ptr root
  input : s.reg (main 1) = t.reg (main 1)
  lane : ∃ v y a lo hi tab patch vs e, v.heap = s.heap ∧ v.reg (main 1) = s.reg (main 1) ∧
    Linked root I J K G u b p pkt h g f v t x y a lo hi tab patch vs e

def beginLane := Routine.seq (main 19) (capture.toRoutine (main 19)) replaceLane

theorem Inside.beginLane_runs (w : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g f) (ptr : s.reg (main 0) = .ptr (u p))
    (top : s.reg (main 9) = .ptr root) (input : Supplied D f (s.reg (main 1)) false pkt) :
    ∃ t, beginLane.Runs s t (104*pkt.length+151) (s.size+4*pkt.length+1) ∧
      Started root I J K G u b p pkt h g f s t x := by
  obtain ⟨win,shape⟩ := w.window
  obtain ⟨v,run,hp,pk,reg,l,r,head,root⟩ := capture_runs sp shape ptr top
  obtain ⟨t,_,_,_,_,_,go,done_⟩ := w.replaceLane_runs (s:=v) (hp.symm ▸ sp) reg (pk.symm ▸ input)
  have keep (i : Fin 124) (hi : i.val < 2 ∨ 4 < i.val) :
      t.reg (main (Fin.castAdd 16 i)) = v.reg (main (Fin.castAdd 16 i)) := done_.keep i hi
  exact ⟨_,(Routine.seq_runs (main 19) run go).mono (by omega)
    (max_le (by omega) (by rw [Store.size,hp];rfl)),⟨win,shape,
      (keep 6 (by decide)).trans l,(keep 7 (by decide)).trans r,(keep 8 (by decide)).trans head⟩,
    ptr,top,(keep 9 (by decide)).trans root,((keep 1 (by decide)).trans pk).symm,
    v,_,a,lo,hi,_,_,_,_,hp,pk,done_⟩

theorem Started.properties (w : Started root I J K G u b p pkt h g f s t x) :
    p ∉ J.points ∧ (damaged (SpineFront.bank (core t))).card ≤ 2 ∧
    t.size + 4 = s.size + 4*pkt.length := by
  obtain ⟨v,_,_,_,_,_,_,_,_,hp,_,out⟩ := w.lane
  have size := out.occupied
  rw [show v.size = s.size by simp [Store.size,hp]] at size
  exact ⟨out.inside.gone,(out.inside.damage out.picks).2,size⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

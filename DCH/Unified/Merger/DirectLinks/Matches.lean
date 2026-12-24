module

public import DCH.Unified.Merger.DirectLinks.Neighbor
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
open Splice

theorem Preserves.links {h g : Rows 10} {A : Finset ℕ} {w : Word} {cs : List Cell}
    (a : Preserves h g A) (path : Splice.Linked h w cs) : Splice.Linked g w cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,l,b,e⟩,tl⟩ := path
    obtain ⟨v,rd,y⟩ := a.low _ _ l
    exact ⟨⟨v,rd,(y _ (by decide)).trans b,(y _ (by decide)).trans e⟩,ih tl⟩
end Repair

namespace Neighbor
open Splice Repair

def step : Code := .seq 8 ((probe 30).toRoutine 8)
    (.seq 8 ((probe 36).toRoutine 8) ((Step.read 33 1 33).toRoutine 8))
def loop : Code := repeatWhileNeq 33 22 8 step

def pairLocal (prev next : Word) (h : Rows 10) : List Cell → Rows 10
  | [] => h
  | c::cs => pairLocal prev next (join (join h c.addr prev) c.addr next) cs

def Save (s t : State) :=
  ∀ i : Fin regs, i ≠ 33 → i ≠ 37 → i ≠ 38 → t.reg i = s.reg i

variable {s : State} {cs : List Cell} {w prev next : Word} {A : Finset ℕ}

theorem loop_runs (cur : s.reg 33 = first cs w) (stop : s.reg 22 = w)
    (nil : s.reg 8 = .nil) (p : s.reg 30 = prev) (n : s.reg 36 = next)
    (left : Target A prev) (right : Target A next) (sub : A ⊆ s.heap.keys)
    (src : Splice.Linked s.heap w cs) (diff : ∀ i ∈ cs.map Cell.addr, Word.ptr i ≠ w)
    (mem : ∀ i ∈ cs.map Cell.addr, i ∈ A) :
    ∃ t, loop.Runs s t (25*cs.length+1) s.size ∧ Save s t ∧
      t.heap = pairLocal prev next s.heap cs ∧ Preserves s.heap t.heap A := by
  induction cs generalizing s with
  | nil =>
    exact ⟨s,whileNeq_done (cur.trans stop.symm),fun _ _ _ _ => rfl,rfl,.refl ..⟩
  | cons c cs ih =>
    obtain ⟨⟨r,lk,_,nx⟩,tail⟩ := src
    have live := mem _ (.head _)
    have ne : s.reg 33 ≠ s.reg 22 := by rw [cur,stop];exact diff _ (.head _)
    obtain ⟨u,one,sa,hu,a⟩ := probe_runs (i:=c.addr) cur nil p (.inl rfl) live left sub
    obtain ⟨v,two,sb,hv,b⟩ := probe_runs (s:=u) (i:=c.addr) (port:=36)
      ((sa _ (by decide) (by decide)).trans cur) ((sa _ (by decide) (by decide)).trans nil)
      ((sa _ (by decide) (by decide)).trans n) (.inr rfl) live right (a.keys.symm ▸ sub)
    have ab := a.trans b
    obtain ⟨row,rd,y⟩ := ab.low _ _ lk
    let z := v.put 33 (first cs w)
    have keep (i : Fin regs) (j : i ≠ 37) (k : i ≠ 38) :=
      (sb i j k).trans (sa i j k)
    have ptr : v.reg 33 = .ptr c.addr := (keep _ (by decide) (by decide)).trans cur
    have go : ((Step.read 33 1 33 : Step regs 10).toRoutine 8).Runs v z 1 v.size :=
      (Step.sound _ _ (by simp [Step.exec,ptr,rd,y 1 (by decide),nx,z])).1
    have save : Save s z := fun i x j k => by simp [z,Store.put,x,keep i j k]
    obtain ⟨t,run,last,out,e⟩ := ih (s:=z) (by simp [z,Store.put])
      ((save 22 (by decide) (by decide) (by decide)).trans stop)
      ((save 8 (by decide) (by decide) (by decide)).trans nil)
      ((save 30 (by decide) (by decide) (by decide)).trans p)
      ((save 36 (by decide) (by decide) (by decide)).trans n)
      (show A ⊆ v.heap.keys by rw [ab.keys];exact sub) (ab.links tail)
      (fun _ m => diff _ (.tail _ m)) (fun _ m => mem _ (.tail _ m))
    have su := one.output_size
    have sv := two.output_size
    have sz := go.output_size
    have stepRun := Routine.seq_runs 8 one (Routine.seq_runs 8 two go)
    refine ⟨t,(whileNeq_step ne stepRun run).mono (by rw [List.length_cons];omega) (by omega),
      fun i x j k => (last i x j k).trans (save i x j k),?_,ab.trans e⟩
    change t.heap = pairLocal prev next v.heap cs at out
    rw [out,hv,hu,pairLocal]

end Neighbor

end DCH.Unified.Merger.DirectLinks

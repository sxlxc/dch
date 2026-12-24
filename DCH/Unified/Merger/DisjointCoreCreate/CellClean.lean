module
public import DCH.Unified.Merger.DisjointCoreCreate.CellStart
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bands Archive SymbolicCreate
open TieBookWrapper (Split)
namespace Cell

def cleanup (d : Bool) : Bands.Code := .seq (pin 8) (rCopy (port 0) (pin (sitePort d))) Origins.release

structure Attached (I : Inputs) (x : Data) (d : Bool) (f : Heap) (s : Bank)
    (ss : List SiteData) : Prop where
  chain : ChainAt f s.heap (slot s (sitePort d)) ss
  trace : ∃ r g k a, History I x d r g k (cells I d) ss ∧ Split k a g ∧ Split s.heap a f ∧
    Stack a .nil ss

variable {s base : Bank} {d : Bool} {I : Inputs} {x : Data} {ss : List SiteData} {f : Heap} {r : ℝ}

theorem siteSmall (d : Bool) : (sitePort d).val < 9 := by cases d <;> decide

theorem cleanup_runs (tmp : Origins.Staged x I d f base) (keep : ∀ i, slot s i = slot base i)
    (chain : ChainAt base.heap s.heap (s.reg (port 0)) ss)
    (tr : History I x d r base.heap s.heap (cells I d) ss) :
    ∃ t k, (cleanup d).Runs s t k s.size ∧ Attached I x d f t ss ∧
      k+7*f.keys.card ≤ 7*s.size+38 ∧ ∀ i, i ≠ sitePort d → slot t i = slot s i := by
  let u := s.put (pin (sitePort d)) (s.reg (port 0))
  have saved (i : Port) (ne : i ≠ sitePort d) : slot u i = slot s i := by
    have diff : pin i ≠ pin (sitePort d) := fun e => ne (Fin.ext (congrArg (@Fin.val R_core) e))
    exact Function.update_of_ne diff ..
  have port_ (i : Port) (h : 9 ≤ i.val) : slot u i = slot base i :=
    (saved i (fun eq => by rw [eq] at h;exact (siteSmall d).not_ge h)).trans (keep i)
  have heads : tempHeads u = tempHeads base := by
    simp only [tempHeads,MergerInit.heads,temps,List.map_cons,List.map_nil]
    rw [port_ 13 (by decide),port_ 14 (by decide),port_ 11 (by decide),port_ 12 (by decide),
      port_ 9 (by decide),port_ 10 (by decide)]
  obtain ⟨a,sp,stack⟩ := chain.parts
  have sep : a.Disjoint f := by
    intro i m n
    exact sp.sep i m (Finmap.mem_of_lookup_eq_some
      (tmp.piles.inc _ _ (Finmap.mem_iff.mp n).choose_spec))
  obtain ⟨t,k,go,hp,save,cost⟩ := Origins.release_framed (s:=u) (by rw [heads];exact tmp.piles)
    sp (show a ∪ f = a ∪ f from rfl)
  have sub : f.keys.card ≤ (a ∪ f).keys.card := by rw [rows_union_card sep];omega
  have part : Split t.heap a f := ⟨hp,sep⟩
  have run := rCopy_runs s (port 0) (pin (sitePort d))
  refine ⟨_,_,(Routine.seq_runs _ run go).mono le_rfl (max_le le_rfl le_rfl),
    ⟨⟨⟨a,part,stack⟩,?_⟩,r,_,_,a,tr,sp,part,stack⟩,?_,fun i ne => (save i).trans (saved i ne)⟩
  · rw [save,← chain.cur];exact Function.update_self ..
  change k+_ ≤ 7*s.size+36 at cost
  omega

end Cell
end DCH.Unified.Merger.DisjointCoreCreate

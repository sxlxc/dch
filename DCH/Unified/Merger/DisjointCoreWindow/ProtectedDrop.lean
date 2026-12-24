module
public import DCH.Unified.Merger.DisjointCoreWindow.ConditionalDrop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

def protectedDrop : Routine R_win 10 := .seq (win 8) detectCache conditionalDrop

theorem protectedDrop_runs {k : Heap}
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (marked : EarlyOwners x a lo hi xs s y) (part : Split y.heap w (k ∪ (saved ∪ f)))
    (dis : k.Disjoint (saved ∪ f)) (nil : y.reg (win 8) = .nil)
    (model : CleanSplice D r I K u cost b p xs J G false pkt h f x a lo hi t)
    (edit : PerturbedEdit I K b p xs J G false) :
    ∃ z, protectedDrop.Runs y z 52 y.size ∧
      Split z.heap (stripped a (scrubIncident v (tab a.pivot)) w)
        (k ∪ (retained x a ∪ (saved ∪ f))) ∧
      k.Disjoint (retained x a ∪ (saved ∪ f)) ∧ (retained x a).Disjoint (saved ∪ f) ∧
      Dropped a (mainBank y) (mainBank z) ∧ (detailBank z).reg = (detailBank y).reg ∧
      z.reg (markBank centerAliveReg) = y.reg (markBank centerAliveReg) := by
  obtain ⟨m,one,hp,keep,test,flag⟩ := detectCache_runs st marked part nil model edit
  have sp : Split m.heap w (k ∪ (saved ∪ f)) := hp.symm ▸ part
  obtain ⟨z,two,frame,sep,post,detail,eq⟩ := conditionalDrop_runs st.pivot.1 sp
    ((keep 16 (.inr (by decide))).trans ((marked.keep 16 (by decide) (by decide)).trans st.nodes.1))
    ((keep 8 (.inr (by decide))).trans nil) test
  obtain ⟨left,right⟩ := rows_disjoint_union_right.mp sep
  rw [← Finmap.union_assoc (s₁:=retained x a),rows_union_comm left,Finmap.union_assoc] at frame
  have same (i : Fin 35) (n : 7 ≤ i.val) : (mainBank m).reg i = (mainBank y).reg i :=
    keep (Fin.castAdd 89 i) (.inr n)
  refine ⟨z,(Routine.seq_runs (win 8) one two).mono le_rfl (max_le le_rfl one.output_size),
    frame,rows_disjoint_union_right.mpr ⟨rows_disjoint_comm left,dis⟩,right,
    ⟨⟨post.ports.pre,post.ports.post,post.ports.lo,post.ports.hi,fun i l r n =>
      (post.ports.other i l r n).trans (same i (by omega))⟩,
      post.tail.trans (keep 4 (.inl rfl)),post.nil.trans (same 8 (by decide)),
      post.head.trans (same 34 (by decide))⟩,?_,eq.trans flag⟩
  rw [detail]
  funext i
  exact keep (Fin.natAdd 35 i) (.inr (by simp;omega))

end CutList
end DCH.Unified.Merger.DisjointCoreWindow

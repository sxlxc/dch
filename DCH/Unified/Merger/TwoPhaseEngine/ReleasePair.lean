module
public import DCH.Unified.Merger.TwoPhaseEngine.Source
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open FingerTree FingerTree24 FingerTree24Mut FingerTree24SplitJoin ColumnRay DCH.Unified.JoinDelete

def loadArm (root first : Fin 32) : Step R_tp 10 :=
  .seq (.copy (high root) (port 1)) (.copy (high first) (port 6))

def releaseArm (root first : Fin 32) : Machine :=
  .seq (port 27) ((loadArm root first).toRoutine (port 27))
    (embed (Splitter.reclaimTreeRoutine.bank 22))

def releasePair : Machine := .seq (port 27) (releaseArm 0 29) (releaseArm 2 28)

variable {s : State} {l r h f : Heap} {v : ColumnRay.Window} {q z : ℕ}

theorem releaseArm_runs {root first : Fin 32} {last : Word} {vs : List Loc}
    (tree : ColumnTree (bankRegs s root) (bankRegs s first) last vs q h)
    (sp : Split s.heap h f) :
    ∃ t, (releaseArm root first).Runs s t (C_col_free*(1+vs.length)) s.size ∧
      t.heap = f ∧ saved t = saved s := by
  obtain ⟨items,model,eq,left,_⟩ := tree.unpack
  have shape : Splitter.OpenShape (bankRegs s root) items q h ∧ h.keys.card ≤ 2*items.length := by
    generalize bankRegs s root = p at model ⊢
    rcases model with ⟨rfl,rfl,rfl,rfl⟩|⟨_,rfl,m⟩
    · exact ⟨.empty,by simp⟩
    exact ⟨.live m,m.card_le⟩
  let u := (s.put (port 1) (bankRegs s root)).put (port 6) (bankRegs s first)
  have stage : ((loadArm root first).toRoutine (port 27)).Runs s u 3 s.size := by
    apply (Step.sound _ _ (show (loadArm root first).exec s = some u from ?_)).1
    simp [loadArm,Step.exec,Store.put,u,high,apart,bankRegs,Fusion.reg_saved]
  have keep : saved u = saved s := by funext i;simp [Fusion.reg_saved,u,Store.put,apart]
  let w := (low u).base (R:=10) (K:=22)
  have rootEq : w.reg 1 = bankRegs s root := by
    change u.reg (port 1) = _
    simp only [u,Store.put,Function.update_of_ne
      (Fusion.ports (i:=1) (j:=6) (by decide)),Function.update_self]
  have head : w.reg 6 = Splitter.firstPtr items := by
    change bankRegs s first = _
    simpa [endWord,Splitter.firstPtr] using left
  obtain ⟨t,run,hp⟩ := Splitter.reclaimTreeRoutine_runs (u:=w) (xs:=items) (p:=q)
    (by change Splitter.OpenShape (w.reg 1) items q h;rw [rootEq];exact shape.1) head sp.eq sp.sep
  have lifted := Splitter.reclaimTreeRoutine.bank_runs ((low u).extra (R:=10) (K:=22)) run
  unfold w at lifted
  rw [Store.extend_base] at lifted
  obtain ⟨a,free,out,bank⟩ := embed_runs (s:=u) lifted
  refine ⟨a,(Routine.seq_runs (port 27) stage free).mono ?_ (max_le le_rfl le_rfl),
    (congrArg Store.heap out).trans hp,bank.trans keep⟩
  have len := congrArg List.length eq
  simp only [columns,entries,List.length_map] at len
  unfold C_col_free
  have := shape.2
  omega

theorem releasePair_runs (pair : Pair (bankRegs s) v l r q z)
    (heap : s.heap = l ∪ r ∪ f) (dl : l.Disjoint r) (df : (l ∪ r).Disjoint f) :
    ∃ t k, releasePair.Runs s t k s.size ∧ Hardware.Audited releasePair s t k s.size ∧
      t.heap = f ∧ saved t = saved s ∧ k ≤ C_col_free*(2+v.all.length)+1 := by
  obtain ⟨a,b⟩ := rows_disjoint_union_left.mp df
  obtain ⟨u,go,hp,keep⟩ := releaseArm_runs pair.left
    ⟨heap.trans Finmap.union_assoc,rows_disjoint_union_right.mpr ⟨dl,a⟩⟩
  have same : bankRegs u = bankRegs s := funext fun _ => congrFun keep _
  rw [←same] at pair
  obtain ⟨t,free,out,bank⟩ := releaseArm_runs pair.right ⟨hp,b⟩
  have call := (Routine.seq_runs (port 27) go free).mono le_rfl (max_le le_rfl go.output_size)
  exact ⟨t,_,call,Hardware.audited call,out,bank.trans keep,by
    simp only [ColumnRay.Window.all,List.length_append,C_col_free];omega⟩

end DCH.Unified.Merger.TwoPhaseEngine

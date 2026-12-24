module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningModes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Opening
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

variable {s t u : ArchivePath.State} {z y : SiteData} {w : Word}
  {gone : Finset ℕ} {m : ℕ} {d : Bool}

def restore (d : Bool) (tree : Routine 124 10) : Routine 124 10 :=
  .seq 8 tree ((directFinish d).toRoutine 8)

def test : Step 124 10 := .seq (.read 0 9 29) (.const 1 28)

def dispatch (d : Bool) : Routine 124 10 :=
  ifEq 0 27 (restore d (vacant.toRoutine 8)) (retain.toRoutine 8)

theorem Done.before (done : Done u t z y w m gone) (hp : u.heap = s.heap)
    (keep : ∀ i : Fin 124, 32 ≤ i.val → u.reg i = s.reg i) : Done s t z y w m gone := by
  have eq : slots u = slots s := by
    rw [slots,slots,keep 33 (by decide),keep 34 (by decide),keep 35 (by decide),
      keep 36 (by decide)]
  exact ⟨fun i hi => (done.above _ hi).trans (keep _ (by omega)),done.next,done.change,
    eq ▸ done.placed,hp ▸ done.effect⟩

theorem tagged {j : Bool} (wrap : Suspended z j)
    (rd : Ready s.heap z w) (ptr : s.reg 0 = z.handle) :
    ∃ u, (test.toRoutine 8).Runs s u 3 s.size ∧ u.heap = s.heap ∧
      (∀ i : Fin 124, 32 ≤ i.val → u.reg i = s.reg i) ∧ u.reg 0 = z.handle ∧
      (u.reg 29 = u.reg 28 ↔ j = false) ∧ s.reg 0 ≠ .nil := by
  obtain ⟨_,v,_,⟨i,eq,_,store⟩,_⟩ := wrap
  have lk := rd.stored i _ (by rw [store];exact Finmap.lookup_insert _)
  let u := (s.put 29 (.scalar (Splitter.Full.number j))).put 28 (.scalar 1)
  have ev : test.exec s = some u := by
    simp [test,Step.exec,ptr,eq,lk];rfl
  refine ⟨u,(Step.sound _ _ ev).1,rfl,?_,ptr,?_,by simp [ptr,eq]⟩
  · intro i hi; simp [u,Store.put,show i ≠ 28 by omega,show i ≠ 29 by omega]
  change Word.scalar (Splitter.Full.number j) = .scalar 1 ↔ _
  cases j <;> norm_num [Splitter.Full.number]

theorem dispatch_runs (rd : Ready s.heap z w) (pos : s.reg 32 = .ptr z.addr)
    (ptr : s.reg 0 = z.handle) (zero : s.reg 27 = .nil) :
    ∃ t y m gone, (dispatch z.polarity).Runs s t 67 s.size ∧ Done s t z y w m gone := by
  obtain ⟨c,tree⟩ := rd.tree
  rcases (show SplitterFast.closed _ _ _ _ _ from tree) with ⟨nil,es,phi,st⟩|⟨_,j,susp⟩
  · obtain ⟨u,one,rest⟩ := empty_tree ptr nil es phi st
    obtain ⟨t,y,two,done⟩ := rest.install rd pos le_rfl
    exact ⟨t,y,_,_,(ifEq_true (ptr.trans (nil.trans zero.symm))
      (Routine.seq_runs 8 one two)).mono (by decide)
        (max_le le_rfl (max_le le_rfl one.output_size)),done⟩
  obtain ⟨t,run,done⟩ := retain_runs rd pos ⟨j,c,susp⟩
  obtain ⟨_,_,⟨i,eq,_⟩,_⟩ := susp
  have diff : s.reg 0 ≠ s.reg 27 := by rw [ptr,eq,zero];simp
  exact ⟨t,z,0,∅,(ifEq_false diff run).mono (by decide) (max_le le_rfl le_rfl),done⟩

end DCH.Unified.Merger.DisjointCoreWindow.Opening

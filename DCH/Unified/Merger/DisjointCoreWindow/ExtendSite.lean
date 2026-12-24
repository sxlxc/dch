module
public import DCH.Unified.Merger.DisjointCoreWindow.ExtendTree
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace PacketSite

open FingerTree24Mut (Step)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)
open Cursor (At keys)

variable {s t : ArchivePath.State} {z : SiteData} {h f : Heap}
  {vs : List Loc} {r : ℝ} {p q w : Word}

def grow (right side : Bool) : Routine 124 10 :=
  .seq 8 ((mutate right).bank 92) ((directFinish side).toRoutine 8)

structure GrowInput (s : ArchivePath.State) (z : SiteData) (h f : Heap) (w : Word)
    (opposite : List Loc) (right : Bool) (k : ℝ) (v : Loc) : Prop where
  split : Split s.heap z.storage (h ∪ f)
  dis : h.Disjoint f
  row : At h z (s.reg 24) (s.reg 25) w .nil .nil .nil .nil
  unique : (keys z).Nodup
  current : s.reg 32 = .ptr z.addr
  length : z.keys.length = z.inner.length
  tree : ∃ n, Rep (s.reg 0) (s.reg 24) (s.reg 25) z.entries n z.storage ∧
    z.splitterPhi = fastSplitter.openPhi z.entries n
  key : s.reg 2 = .scalar k
  pay : s.reg 3 = .ptr v.cache
  order : extendsOrder right k z.entries
  slice : Cursor.Slice opposite (s.reg 33) (s.reg 34) (s.reg 35) (s.reg 36)

theorem grow_runs {opposite : List Loc} {right : Bool} {k : ℝ} {v : Loc}
    (input : GrowInput s z h f w opposite right k v) (side : Bool) :
    ∃ t work, (grow right side).Runs s t work
      ((h ∪ f).keys.card+2*(z.entries.length+1)+1) ∧ t.reg 4 = w ∧
    ∃ root n a g l u,
      let y := opened z side (add right v z.inner) (add right k z.keys) root n a
      Rep y.handle l u y.entries n a ∧ y.splitterPhi = fastSplitter.openPhi y.entries n ∧
      Split t.heap g (a ∪ f) ∧ a.Disjoint f ∧ g.keys = h.keys ∧
      At g y l u w (s.reg 33) (s.reg 34) (s.reg 35) (s.reg 36) ∧
      (∀ i ∉ keys z, g.lookup i = h.lookup i) ∧
      work + siteReserve y ≤ siteReserve z + treeRate + 34 := by
  obtain ⟨n,tree,phi⟩ := input.tree
  obtain ⟨u,q,a,work,run,part,rep,fee,cur,l,b,west,east⟩ :=
    mutate_runs tree input.split input.key input.pay input.order
  obtain ⟨site,dis⟩ := part.swap input.dis
  obtain ⟨t,g,ev,split,sz,installed,away,next⟩ := directFinish_exec
    (cur.trans input.current) site input.row input.unique side (add right v z.inner)
      (add right k z.keys) q a
  have finish : ((directFinish side).toRoutine 8).Runs u t 33 u.size := (Step.sound _ _ ev).1
  rw [l,b,west,east] at installed
  refine ⟨t,_,(Routine.seq_runs 8 run finish).mono le_rfl (max_le le_rfl run.output_size),
    next,u.reg 0,q,a,g,u.reg 24,u.reg 25,?_,rfl,split,dis,sz,installed,away,?_⟩
  · simp only [opened,SiteData.entries,add_entries input.length]
    exact rep
  have len : (add right v z.inner).length = z.inner.length + 1 := by
    cases right <;> simp [add]
  have pay := paid fee
  simp only [siteReserve,opened,add_entries input.length,len,Nat.mul_add,Nat.mul_one,phi]
  omega

end PacketSite

end DCH.Unified.Merger.DisjointCoreWindow

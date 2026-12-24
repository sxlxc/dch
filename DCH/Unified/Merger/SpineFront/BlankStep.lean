module
public import DCH.Unified.Merger.SpineFront.BlankFrame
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

def Job.write (d : Job) : Step 124 10 :=
  if d.jump then .write 1 d.field 0
  else .seqList [.read 1 7 2,.read 2 6 2,.write 2 d.field 0]

def Job.step (d : Job) (flip : Bool) : Step 124 10 :=
  .ifEq d.slot 0 .skip (.seq (.read (src d.slot) (Fin.castAdd 6 d.col) 1)
    (if flip then d.write else .ifEq 1 46 .skip d.write))

def safeRegs (s t : State) := ∀ i, i ≠ 1 → i ≠ 2 → t.reg i = s.reg i

theorem Job.write_exec (d : Job) (sp : Split s.heap h f) (nil : s.reg 0 = .nil)
    (node : s.reg 1 = .ptr v.node) (path : Via h v (tab v).addr) :
    ∃ t, d.write.exec s = some t ∧ safeRegs s t ∧
      Split t.heap (updField h (some (d.dest tab v)) d.field .nil) f := by
  obtain ⟨⟨_,lk,bk⟩,⟨_,rd,key⟩,mem⟩ := path
  obtain ⟨_,idx⟩ := Finmap.mem_iff.mp mem
  unfold Job.write Job.dest
  split
  · refine ⟨{s with heap := updField s.heap (some v.node) d.field .nil},?_,fun _ _ _ => rfl,
      sp.poke (n:=some v.node) (by rintro _ ⟨⟩;exact Finmap.mem_of_lookup_eq_some lk) _ _⟩
    simp [Step.exec,node,nil,sp.read lk,updField]
  let t := (s.put 2 (.ptr v.addr)).put 2 (.ptr (tab v).addr)
  refine ⟨{t with heap := updField s.heap (some (tab v).addr) d.field .nil},?_,?_,
    sp.poke (n:=some (tab v).addr) (by rintro _ ⟨⟩;exact mem) _ _⟩
  · simp +decide [Step.exec,Step.seqList,node,nil,sp.read lk,sp.read rd,sp.read idx,
      bk,key,updField,Store.put,t]
  exact fun i _ ne => by simp [t,Store.put,ne]

theorem effect_one (graph : Graph x root base) (mz : z ∈ x.both)
    (ptr : ws d.slot = .ptr z.addr) (own : z.owner = some o) (i j) :
    effect x p flip tab ws d i j ↔
      (flip = true ∨ (d.vertex o).node ≠ p.node) ∧ d.dest tab (d.vertex o) = i ∧ j = d.field := by
  refine ⟨?_,fun m => ⟨z,mz,ptr,o,own,m⟩⟩
  rintro ⟨y,my,e,q,n,hit⟩
  have nd := ArchivePath.unique graph
  rw [both_eq] at nd
  obtain rfl := List.inj_on_of_nodup_map nd my mz (Word.ptr.inj (e.symm.trans ptr))
  obtain rfl := Option.some.inj (n.symm.trans own)
  exact hit

end Crossing

end DCH.Unified.Merger.SpineFront

module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteHistory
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

open Archive SymbolicCreate Bridge
open TieBookWrapper (Split rightRead)
namespace Log

structure Side (I : Inputs) (x : Data) (d : Bool) (g : Heap) (w : Word) (ss : List SiteData) : Prop where
  stack : Archive.Stack g .nil ss
  head : w = top ss
  items : Items I x d g ss
  written : ∀ {J t}, Projection x I J t → ∀ G,
    Anchors.Faithful I d t (J.side d).toFinset (J.side (!d)).toFinset G → List.Forall₂
    (Matches t (J.side d).toFinset (J.side (!d)).toFinset G)
    ((cells I d).map (project t)) (ordinary ss)

variable {x : Data} {I : Inputs} {d : Bool} {f h g k : Heap} {ss : List SiteData}
  {w : Word} {s : Bank} {z : SiteData} {gs : List SymGap} {r : ℝ}

theorem items_history (trace : Cell.History I x d r f h gs ss) :
    ChainAt f h (top ss) ss ∧ Items I x d h ss := by
  induction trace with
  | nil => exact ⟨ChainAt.start _,by simp [Items]⟩
  | @cons gs g ss h k z hist ins ih =>
    obtain ⟨a,b,_,_,_,rows⟩ := ins.install
    have push := rows.push ih.1.head
    exact ⟨ih.1.extend push,add ih.2 ih.1 push ⟨_,_,ih.1.head,ins.side,.inr ⟨g,r,ins⟩⟩⟩

theorem onStack (a : Items I x d h ss) (part : Split h g f) (q : Archive.Stack g .nil ss) :
    Items I x d g ss := by
  apply a.change
  intro i n
  have mem : i ∈ g := by rw [← Finmap.mem_keys,q.inv.keys];exact List.mem_toFinset.mpr n
  rw [part.eq,Finmap.lookup_union_left mem]

theorem unpack (at_ : Cell.Attached I x d f s ss) :
    ∃ g, Split s.heap g f ∧ Side I x d g (Bands.slot s (Cell.sitePort d)) ss := by
  obtain ⟨_,_,_,_,trace,from_,to_,stack⟩ := at_.trace
  refine ⟨_,to_,stack,at_.chain.cur,onStack (items_history trace).2 from_ stack,?_⟩
  intro J t pr G faith
  have eq : ordinary ss = ss := List.filter_eq_self.mpr fun z m => by simp [(trace.clean z m).2.1]
  rw [eq];exact trace.written pr G faith

theorem Side.extend (a : Side I x d g w ss) (part : Split h g f) : Items I x d h ss := by
  apply a.items.change
  intro i n
  have m : i ∈ g := by rw [← Finmap.mem_keys,a.stack.inv.keys];exact List.mem_toFinset.mpr n
  rw [part.eq,Finmap.lookup_union_left m]

theorem Side.chain (a : Side I x d g w ss) (part : Split h g f) : ChainAt f h w ss :=
  ⟨⟨_,part,a.stack⟩,a.head⟩

def pairs (ss : List SiteData) := (ss.filterMap SiteData.owner).map (fun o => (o.left,o.right))

theorem pushed {p q : Loc} (a : Side I x p.side g w ss) (part : Split h g f)
    (b : Find.Pushed x p q f h k (Find.head s p.side) ss) :
    ∃ g' ss', Split k g' f ∧ Side I x p.side g' (Find.head s p.side) ss' ∧
      pairs ss' = (p,q)::pairs ss := by
  obtain ⟨z,j,u,v,ch,ok,ins⟩ := b.rows
  obtain ⟨_,out,st⟩ := ch.parts
  have old := a.chain part
  have push := ins.push ok.owner old.head
  have entry : Entry I x p.side z k := ⟨_,_,old.head,ok.side,.inl ⟨_,_,_,ok,ins⟩⟩
  have rows := add (a.extend part) old push entry
  refine ⟨_,_,out,⟨st,ch.cur,onStack rows out st,?_⟩,?_⟩
  · intro J t pr G faith
    simp only [ordinary,List.filter_cons,ok.owner,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    exact a.written pr G faith
  simp [pairs,ok.owner]

end Log
end DCH.Unified.Merger.DisjointCoreCreate

module
public import DCH.Unified.Merger.TwoPhaseEngine.CursorStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

namespace Cursor

variable {x : Data} {h : Heap} {b east : Bool} {v q w : Loc}
  {τ : Params} {T : Finset Point} {H : Finset Shortcut} {n : ℕ}

def Marked (east : Bool) (T : Finset Point) (H : Finset Shortcut) (n : ℕ) (v w : Point) :=
  along east v ≤ along east w ∧
  ((∀ z ∈ UpperChain T, along east z ≤ along east w) ∨
    ∃ xs : List Point, xs.length = n ∧
      xs.Pairwise (fun a b => along east a < along east b) ∧
      ∀ z ∈ xs, z ∈ ClippedChain T H ∧ along east v < along east z ∧ along east z ≤ along east w)

theorem Marked.step {a d z : Point} (m : z ∈ ClippedChain T H)
    (low : along east a < along east z) (high : along east z ≤ along east d) :
    Marked east T H 1 a d := by
  refine ⟨low.le.trans high,.inr ⟨[z],rfl,by simp,?_⟩⟩
  intro y my
  obtain rfl := List.mem_singleton.mp my
  exact ⟨m,low,high⟩

theorem Marked.cons {a d f : Point} (one : Marked east T H 1 a d)
    (rest : Marked east T H n d f) : Marked east T H (n+1) a f := by
  refine ⟨one.1.trans rest.1,?_⟩
  rcases one.2 with last|⟨zs,len,_,all⟩
  · exact .inl (fun z m => (last _ m).trans rest.1)
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp len
  obtain ⟨mem,lo,hi⟩ := all z List.mem_cons_self
  rcases rest.2 with last|⟨xs,len,ord,more⟩
  · exact .inl last
  refine .inr ⟨z::xs,by simp [len],List.pairwise_cons.mpr ⟨?_,ord⟩,?_⟩
  · exact fun y my => hi.trans_lt (more _ my).2.1
  intro y my
  rcases List.mem_cons.mp my with rfl|my
  · exact ⟨mem,lo,hi.trans rest.1⟩
  obtain ⟨ok,first,last⟩ := more _ my
  exact ⟨ok,one.1.trans_lt first,last⟩

theorem Physical.step (p : Physical x h b) (east : Bool) (mem : v ∈ x.lane b)
    (safe : ¬scalarTag h v.addr) :
    ∃ w ∈ x.lane b, ¬scalarTag h w.addr ∧ Hop h east v w ∧
      ∀ᶠ τ in levels, ∀ {T H}, Model x b τ T H → Marked east T H 1 (v.eval τ) (w.eval τ) := by
  obtain ⟨row,rd,⟨stop,last⟩|⟨q,mq,move,adj,ord⟩⟩ := p.peek east mem
  · exact ⟨_,mem,safe,⟨_,rd,.inl ⟨stop,rfl⟩⟩,Eventually.of_forall fun _ {_ _} m =>
      ⟨le_rfl,.inl (last m)⟩⟩
  obtain ⟨_,_,split⟩ := List.append_of_mem mq
  obtain ⟨dest,lk,_,_,own⟩ := p.links split
  obtain ⟨_,_,atV⟩ := List.append_of_mem mem
  obtain ⟨_,read,_,_,here⟩ := p.links atV
  cases Option.some.inj (rd.symm.trans read)
  have here := here.resolve_right (fun m => safe ⟨_,rd,m.1⟩)
  cases cut : q.shortcut with
  | none =>
    have own := own.clear cut
    rw [cut] at own
    have regular := p.readable mq (fun ⟨_,_,_,_,_,_,ne,_⟩ => ne cut)
    exact ⟨q,mq,regular,⟨_,rd,.inr ⟨_,_,move,lk,.inl ⟨own,rfl⟩⟩⟩,
      Eventually.of_forall fun _ {_ _} m => Marked.step (m.clear mq cut) (ord m) le_rfl⟩
  | some i =>
    obtain ⟨c,mc,rfl⟩ := p.owner _ mq i cut
    obtain ⟨_,l,r,br,⟨_,_,la,ra,lb,rb⟩,_,pin,_,_,west,east_⟩ := p.pins _ _ mc
    have nd := (p.rows.unique.of_map : (x.lane b).Nodup)
    have own : Covered row dest c.addr := by
      have tag := adj.elim (fun a => own.left nd a) (fun a => own.right nd a)
      rw [cut] at tag
      rcases tag with clear|⟨masked,_,same⟩
      · exact .inl clear
      exact .inr ⟨masked,by rw [here,same];rfl⟩
    cases east
    · refine ⟨l,br.left,p.readable br.left (exposed br).1,⟨_,rd,.inr ⟨_,_,move,lk,.inr ⟨_,_,_,_,own,pin,west,la,lb⟩⟩⟩,?_⟩
      filter_upwards [br.run] with τ run
      intro T H m
      have lt := ((run.2 q mq).mp cut).1
      obtain ⟨z,mz,lo,hi⟩ := m.skip (east:=false) mc mq cut br.left br.neLeft (neg_lt_neg lt)
      exact Marked.step mz ((ord m).trans_le lo) hi
    refine ⟨r,br.right,p.readable br.right (exposed br).2,⟨_,rd,.inr ⟨_,_,move,lk,.inr ⟨_,_,_,_,own,pin,east_,ra,rb⟩⟩⟩,?_⟩
    filter_upwards [br.run] with τ run
    intro T H m
    have lt := ((run.2 q mq).mp cut).2
    obtain ⟨z,mz,lo,hi⟩ := m.skip (east:=true) mc mq cut br.right br.neRight lt
    exact Marked.step mz ((ord m).trans_le lo) hi

theorem Physical.walk (p : Physical x h b) (east : Bool) (n : ℕ) (mem : v ∈ x.lane b)
    (safe : ¬scalarTag h v.addr) :
    ∃ w ∈ x.lane b, Walk h east n v w ∧
      ∀ᶠ τ in levels, ∀ {T H}, Model x b τ T H → Marked east T H n (v.eval τ) (w.eval τ) := by
  induction n generalizing v with
  | zero =>
    exact ⟨_,mem,.nil,Eventually.of_forall fun _ {_ _} _ => ⟨le_rfl,.inr ⟨[],rfl,by simp⟩⟩⟩
  | succ n ih =>
    obtain ⟨q,mq,ok,head,first⟩ := p.step east mem safe
    obtain ⟨w,mw,tail,rest⟩ := ih mq ok
    refine ⟨_,mw,.cons head tail,?_⟩
    filter_upwards [first,rest] with τ left right
    exact fun {_ _} m => (left m).cons (right m)

end Cursor

end DCH.Unified.Merger.TwoPhaseEngine

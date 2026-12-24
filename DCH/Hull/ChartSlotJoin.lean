module

public import DCH.Hull.ChartSlotWirePaths
import Mathlib.Tactic

/-! A two-level physical join with charged permanent down-links, ready for the same packed compiler as the group queue. Its peak space is unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Kinetic
variable {σ : Type} {operations : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {a b : BlockState.Store rep} {w v : Word}

open Kinetic.ChainTree in
theorem nodes_cover {α} : ∀ {h} (s : Tree α h), (items s).length ≤ records s := by
  intro h
  induction h with
  | zero => intro s; exact le_rfl
  | succ h ih =>
    rintro ⟨c,_,_,rfl,rfl⟩
    cases c with
    | two a b =>
      change (contents ([a,b] : List (Tree α h))).length ≤ records a + (records b + 0) + 1
      simp only [contents,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
      change (items a).length+(items b).length ≤ _
      have := ih a;have := ih b;omega
    | three a b c =>
      change (contents ([a,b,c] : List (Tree α h))).length ≤ records a + (records b+(records c+0))+1
      simp only [contents,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
      change (items a).length+((items b).length+(items c).length) ≤ _
      have := ih a;have := ih b;have := ih c;omega

variable {S : Finset Point}

theorem two_threads {s : Threaded.Index} (ok : Threaded.Rep s S) :
    2*(UpperChain S).length ≤ Threaded.space s := by
  have sub : ((ChainTree.sequence s.tree).map Threaded.Tag.name).toFinset ⊆ Finset.range s.next := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr (ok.bound t ht)
  have size := Finset.card_le_card sub
  rw [Finset.card_range,List.toFinset_card_of_nodup ok.distinct,List.length_map,ok.length] at size
  have total := ok.length
  cases e : s.tree with
  | none =>
    rw [e] at total
    change 0=_ at total
    omega
  | some t =>
    rw [e] at total
    change (ChainTree.items t.tree).length = _ at total
    have count := nodes_cover t.tree
    unfold Threaded.space
    rw [e,Option.elim_some]
    omega

theorem full_charge (hs : Merger.Spec operations rep φ C) {a b : BlockState.Store rep}
    (left : Present a) (right : Present b) (dis : Disjoint a.lines b.lines) :
    let z := (BlockState.primary hs).join a b
    Present z.ret ∧ 2*((UpperChain a.lines).length+(UpperChain b.lines).length+
      (UpperChain (a.lines∪b.lines)).length)+3 ≤ z.time := by
  obtain ⟨c,hc⟩ := left
  obtain ⟨d,hd⟩ := right
  have l : a.lines = c.lines := by simp [BlockState.Store.lines,show a.block=some c from hc]
  have r : b.lines = d.lines := by simp [BlockState.Store.lines,show b.block=some d from hd]
  obtain ⟨f,hf,ran⟩ := (BlockState.joinCall hs a b).property.evaluated c hc d hd (l ▸ r ▸ dis)
  obtain ⟨t,e,_,_,built,_,ticks⟩ := ran.eval
  have output : f.lines = a.lines∪b.lines := by
    have set_ := (BlockState.joinCall hs a b).property.set_eq dis
    have eq : (BlockState.joinCall hs a b).val.ret.block=some f := hf
    exact (show (BlockState.joinCall hs a b).val.ret.lines=f.lines by
      simp [BlockState.Store.lines,eq]).symm.trans set_
  have idx := f.indexed
  rw [built] at idx
  have report : ChainTree.reported operations e=UpperChain (a.lines∪b.lines) := by
    rw [←output];exact BlockState.published_eq idx
  refine ⟨⟨f,hf⟩,?_⟩
  change _ ≤ (BlockState.joinCall hs a b).val.time
  rw [ticks,←report,l,r]
  have ca : 2*(UpperChain c.lines).length ≤ Threaded.space c.threads := two_threads c.threaded
  have cb : 2*(UpperChain d.lines).length ≤ Threaded.space d.threads := two_threads d.threaded
  simp only [Threaded.load]
  omega

theorem join_runs (hs : Merger.Spec operations rep φ C) (s : Machine)
    (left : Present a) (right : Present b) (dis : Disjoint a.lines b.lines)
    (q : Root d s.heap a.lines w) (u : Root d s.heap b.lines v)
    (lhs : s.reg 12=w) (rhs : s.reg 15=v) :
    let z := (BlockState.primary hs).join a b
    ∃t child leaf root,
      twoLevels.Runs s t (134*z.time) (s.size+3*z.time) ∧
      Nonempty (Wired s.heap t.heap d a.lines b.lines q.cells u.cells q.node u.node child leaf root) ∧
      Extends s.heap t.heap ∧ t.reg 13=.ptr root ∧ t.reg 12=.ptr child ∧ t.reg 15=.ptr leaf ∧
      Present z.ret ∧ Nonempty (Root d t.heap z.ret.lines (t.reg 13)) := by
  obtain ⟨h,child,leaf,root,join,⟨fork⟩,_,top,mid_,empty_⟩ :=
    JoinFork.two_levels_runs s d a.lines b.lines q.cells u.cells q.node u.node q.thread u.thread
      q.hull u.hull (lhs.trans q.handle) (rhs.trans u.handle)
  obtain ⟨t,scan,kept,⟨linked⟩⟩ := both_runs h fork dis q.thread u.thread q.hull u.hull mid_ top
  have run := Routine.seq_runs 0 join scan
  obtain ⟨old,bound⟩ := full_charge hs left right dis
  rw [←q.length,←u.length] at bound
  have price := join.output_size
  have header := (kept 13 (by decide)).trans top
  refine ⟨t,child,leaf,root,run.mono (by omega) (by omega),⟨linked⟩,
    linked.extends_,header,(kept 12 (by decide)).trans mid_,(kept 15 (by decide)).trans empty_,old,?_⟩
  rw [show ((BlockState.primary hs).join a b).ret.lines = a.lines∪b.lines from
    (BlockState.primary hs).join_set a b dis]
  exact ⟨root,linked.fork.upper,header,linked.parent.level,linked.edit.hull linked.fork.upperHull,
    by simp [FingerTree.Code.read,linked.parent.data,JoinLevel.header],
    linked.paths q.hull u.hull q.vertical u.vertical⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire

namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical Kinetic
open Merger.Physical (Extends)
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {d : JoinDelete.Physical.Directory} {a b : BlockState.Store rep} {w v : Word}

theorem Root.join_runs (hs : Merger.Spec ops rep φ C) (s : PointerMachine.Store 16 9)
    (left : Present a) (right : Present b) (dis : Disjoint a.lines b.lines)
    (q : Root d s.heap a.lines w) (u : Root d s.heap b.lines v)
    (lhs : s.reg 12=w) (rhs : s.reg 15=v) :
    let z := (BlockState.primary hs).join a b
    ∃t child leaf root,
      Wire.twoLevels.Runs s t (134*z.time) (s.size+3*z.time) ∧
      Nonempty (Wire.Wired s.heap t.heap d a.lines b.lines q.cells u.cells q.node u.node child leaf root) ∧
      Extends s.heap t.heap ∧ t.reg 13=.ptr root ∧ t.reg 12=.ptr child ∧ t.reg 15=.ptr leaf ∧
      Present z.ret ∧ Nonempty (Root d t.heap z.ret.lines (t.reg 13)) := by
  exact Wire.join_runs hs s left right dis q u lhs rhs

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary

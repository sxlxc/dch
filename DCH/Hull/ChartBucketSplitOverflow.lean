module

public import DCH.Hull.ChartBucketSplitCommit
import Mathlib.Tactic

/-! Full parent repair and log publication in one native execution.
A new logical sibling gets the allocator's returned address. The
preceding log survives by projection through the retained page core. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
open PointerMachine HeapFrame IntervalTree Parametric BTree
open Sentinels.Symbolic.RecordKeys hiding Event
open NavigationChildren (Cell Spine start)
open NavigationOverflow (sequence newCells)
open NavigationPublishSplit (available work footprint)
open NavigationSpliceRepack (externalHeap)
open PageEditMachine (Ref Kept)
open scoped Classical

def overflow := Routine.seq (high 13) (NavigationOverflow.program.bank 14) commit

def Ends {α : Type} (tag : Point→ℕ) (ev : Event)
    (result : Growth (Sentinels.Symbolic.RecordKeys.Store α)) :=
  ∀sl sr,result=.two sl sr →
    sl.dir.high=Key.named tag ev.leftHigh ∧ sr.dir.low=Key.named tag ev.rightLow

theorem Ends.repair {α β : Type} (tag : Point→ℕ) (name : α→β) (g : ℕ)
    (st : Sentinels.Symbolic.Store α) (f : Sentinels.Symbolic.Page.Focus α)
    (left right : Sentinels.Symbolic.Item α) {sl sr} (old sibling parent height : ℕ)
    (result : (st.repair g f (.two left right)).ret=.two sl sr) :
    Ends tag ⟨old,sibling,parent,sl.dir.high,sr.dir.low,height⟩
      ((Sentinels.Symbolic.RecordKeys.Store.named tag name st).repair g (Page.Focus.named tag name f)
        (.two (Item.named tag name left) (Item.named tag name right))).ret := by
  have eq := Sentinels.Symbolic.RecordKeys.Store.repair_named tag name g st f (.two left right)
  simp only [Growth.map,result] at eq
  rw [eq]
  intro a b same
  obtain ⟨rfl,rfl⟩ := Growth.two.inj same
  simp [Sentinels.Symbolic.RecordKeys.Store.named]

variable {α : Type} {fb : Row} {tag : Point→ℕ} {page : ℕ→ℕ} {xs : List Event}

structure Input (child slot : α→ℕ) (s : Mem) (r d a : ℕ)
    (st : Sentinels.Symbolic.RecordKeys.Store α) (f : Page.Focus α) (degree : ℕ) (left right : Item α)
    (ld rd : ℕ) (pre : List Cell) (c : Cell) (post : List Cell) (ord nav : List ℕ)
    (v : Incremental.ResidentBase.Image) (n : ℕ) (fb : Row) (tag : Point→ℕ) : Prop where
  resident : NavigationRepack.Resident (externalHeap s.heap (pre++c::post)) r d a v n ord nav
  spine : Spine s.heap (pre++c::post)
  before : ∀j∈pre,j.descriptor≠c.descriptor
  head : ∃ row,s.heap.lookup d=some row ∧ row 4=start (pre++c::post)
  dest : s.reg (pin 45)=.ptr r
  target : s.reg (pin 0)=.ptr c.descriptor
  one : s.reg (pin 1)=.ptr ld
  two : s.reg (pin 2)=.ptr rd
  count : s.reg (pin 26)=.scalar (degree:ℝ)
  rightCount : s.reg (pin 48)=.scalar ((st.arity+1-degree:ℕ):ℝ)
  positive : 0<degree
  full : 2*degree≤st.arity
  measured : (sequence f left right).length=st.arity+1
  ltip : Ref child (available (externalHeap s.heap (pre++c::post)) r d a ord nav) (.tip left) ld
  rtip : Ref child (available (externalHeap s.heap (pre++c::post)) r d a ord nav) (.tip right) rd
  refs : List.Forall₂ (fun z e => Ref child (available (externalHeap s.heap (pre++c::post)) r d a ord nav) (.tip e) z)
    (pre.map Cell.descriptor++ld::rd::post.map Cell.descriptor) (sequence f left right)
  bounds : ∀e∈sequence f left right,NavigationBuildMachine.Bounds child slot fb tag
    (available (externalHeap s.heap (pre++c::post)) r d a ord nav) e

theorem overflow_runs {child slot : α→ℕ} (s : Mem) {r d a st f degree left right ld rd pre c post ord nav v n}
    (ok : Input child slot s r d a st f degree left right ld rd pre c post ord nav v n fb tag)
    (ev : Event) (ends : Ends tag ev (st.repair degree f (.two left right)).ret)
    (old : page ev.old=r) (ne : ev.old≠ev.sibling)
    (new_ : ∀e∈xs,∀j∈[e.old,e.sibling,e.parent],j≠ev.sibling)
    {raw : Rows 6} (tail : Raw page tag raw fb (s.reg (high 8)) (.ptr r) xs)
    (keep : Kept (Arena.project raw) (available (externalHeap s.heap (pre++c::post)) r d a ord nav)) :
    let es := sequence f left right
    ∃ t g q e b ol nl or_ nr sl sr,(st.repair degree f (.two left right)).ret=.two sl sr ∧
      overflow.Runs s t (9*pre.length+6*degree+4*(ord.length+nav.length)+NavigationPublishSplit.work (es.take degree).length (NavigationTraversal.count sl.dir)+
          NavigationPublishSplit.work (es.drop degree).length (NavigationTraversal.count sr.dir)+277)
        (s.size+20+footprint (es.take degree).length (NavigationTraversal.count sl.dir)+footprint (es.drop degree).length (NavigationTraversal.count sr.dir)) ∧
      t.reg (pin 1)=.ptr d ∧ t.reg (pin 2)=.ptr e ∧ t.reg (pin 47)=.ptr r ∧ t.reg (pin 45)=.ptr q ∧
      NavigationOverflow.Split child slot fb tag t.heap r d a q e b v n ol nl or_ nr sl sr (newCells pre c post ld rd g) degree ∧
      ol.length≤1+12*(es.take degree).length ∧ or_.length≤1+12*(es.drop degree).length ∧
      nl.length≤4+6*NavigationTraversal.count sl.dir ∧ nr.length≤4+6*NavigationTraversal.count sr.dir ∧
      t.size+ord.length+nav.length=s.size+7+ol.length+nl.length+or_.length+nr.length ∧
      Kept (available (externalHeap s.heap (pre++c::post)) r d a ord nav) (Arena.project t.heap) ∧
      Raw (Function.update page ev.sibling q) tag t.heap fb (t.reg (high 8))
        (.ptr (Function.update page ev.sibling q ev.parent)) (ev::xs) := by
  let src := s.base (R:=49) (K:=14)
  obtain ⟨z,g,q,e,b,ol,nl,or_,nr,sl,sr,eq,run,one,two,l,rr,_,split_,ls,rs,lc,rc,sz,same⟩ :=
    NavigationOverflow.overflow_runs child slot src r d a st f degree left right ld rd pre c post ord nav
      ok.resident ok.spine ok.before ok.head ok.dest ok.target ok.one ok.two ok.count ok.rightCount
      ok.positive ok.full ok.measured ok.ltip ok.rtip ok.refs ok.bounds
  have lift := NavigationOverflow.program.bank_runs (s.extra (R:=49) (K:=14)) run
  unfold src at lift
  rw [Store.extend_base] at lift
  let u := z.extend (s.extra (R:=49) (K:=14))
  have reg (j) : u.reg (pin j)=z.reg j := by simp only [u,pin,Store.extend,Fin.addCases_left]
  have back : u.reg (high 8)=s.reg (high 8) := by simp only [u,high,Store.extend,Fin.addCases_right];rfl
  have returned := NavigationPublishSplit.available_kept z.heap q e b or_ nr
  have project : Kept (available (externalHeap s.heap (pre++c::post)) r d a ord nav)
      (Arena.project u.heap) := fun j row hit => returned j row (same _ _ hit)
  let next := Function.update page ev.sibling q
  have first : next ev.old=r := (Function.update_of_ne ne ..).trans old
  have second : next ev.sibling=q := Function.update_self ..
  have raw' : Raw next tag u.heap fb (u.reg (high 8)) (u.reg (pin 47)) xs := by
    rw [back,reg,l]
    exact (tail.project (fun j v hit => project _ _ (keep j v hit))).remap
      fun v hv j hj => Function.update_of_ne (new_ v hv j hj) ..
  obtain ⟨hi,lo⟩ := ends sl sr eq
  obtain ⟨t,call,done⟩ := commit_runs (page:=next) u ev
    (by rw [first,←hi];exact (paths split_.left).1)
    (by rw [second,←lo];exact (paths split_.right).2)
    (by rw [first,reg];exact l) (by rw [second,reg];exact rr) raw'
  have both := Routine.seq_runs (high 13) lift call
  have room := lift.output_size
  have held (j) := (done.same j).trans (reg j)
  have retain := NavigationSpliceRepack.projected done.previous
  refine ⟨t,g,q,e,b,ol,nl,or_,nr,sl,sr,eq,both.mono ?_ ?_,(held 1).trans one,(held 2).trans two,
    (held 47).trans l,(held 45).trans rr,split_mono split_ done.previous,ls,rs,lc,rc,?_,
    fun j v hit => retain _ _ (project j v hit),done.log⟩
  · omega
  · change u.size≤_ at room
    rw [show (s.base (R:=49) (K:=14)).size=s.size from rfl] at room ⊢
    omega
  · have added : t.size=z.size+2 := done.size
    rw [show src.size=s.size from rfl] at sz
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.Split.Log

module

public import DCH.Hull.ChartBucketCarryCall
import Mathlib.Tactic

/-! Each iteration returns either the singleton with the still-live
split chain, or the exact two operands for the next iteration. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

variable {c : Config} {fb : Row} {f h : Rows 6} {r d e : ℕ} {st : Block} {p : Focus} {a : Layout}
    {left right : List Cell} {at_ : Cell} {l b : Element} {s : State} {tail : Word}
    {page : ℕ→ℕ} {xs : List Sentinels.Symbolic.Event}

structure One (c : Config) (fb : Row) (h : Rows 6) (reg : Fin 65→Word) (d : ℕ)
    (x : Element) (page : ℕ→ℕ) (xs : List Sentinels.Symbolic.Event) : Prop where
  left : reg 1=.ptr d
  right : reg 2=.nil
  point : reg 45=.ptr x.data
  present : Tip fb c.tag (Arena.project h) d x
  log : Split.Log.Raw page c.tag h fb (reg 57) (reg 45) xs

structure Pair (c : Config) (fb : Row) (h : Rows 6) (reg : Fin 65→Word) (d : ℕ)
    (x y : Element) (page : ℕ→ℕ) (j : ℕ) (xs : List Sentinels.Symbolic.Event) : Prop where
  left : reg 1=.ptr d
  present : Tip fb c.tag (Arena.project h) d x
  second : ∃e,reg 2=.ptr e ∧ Tip fb c.tag (Arena.project h) e y
  log : Split.Log.Raw page c.tag h fb (reg 57) (.ptr (page j)) xs

structure Returns (c : Config) (s : State) (tail : Word) (again : Bool) : Prop where
  degree : s.reg 26=.scalar ((Kinetic.degree c.exponent:ℕ):ℝ)
  next : s.reg 28=tail
  guard_ : test.target s=some again

theorem body_one (old : Input c fb s h f r d e st p a left at_ right l b tail)
    (room : st.arity<2*degree c.exponent)
    (raw : Split.Log.Raw page c.tag h fb (s.reg 57) (.ptr r) xs) :
    ∃t out,body.Runs s t (fee st.arity) (s.size+space st.arity) ∧
      (st.repair (degree c.exponent) p (.two l b)).ret=.one out ∧
      Returns c t tail false ∧ One c fb t.heap t.reg a.descriptor (PageResidentMachine.item r out.dir) page xs ∧
      Kept (Arena.project h) (Arena.project t.heap) := by
  obtain ⟨x,first,path,log,v⟩ := old.prepare
  rw [←log] at raw
  obtain ⟨u,out,worker_,eq,point,tip,keep,raw',_,_,ord,_,_,_,pub⟩ := fit_runs v room raw
  obtain ⟨row,hit,edge⟩ := pub.resident.tip.field
  have link : HierarchySeekMachine.Held (Arena.project u.heap) r 3 (.ptr a.descriptor) :=
    ⟨_,LeafPage.data (NavigationSpliceRepack.localKept _ ord _ _ hit),edge⟩
  obtain ⟨t,last,done,one,two,stop⟩ := finish_runs u tail (degree c.exponent) point link
  have test_ := v.args.test
  rw [decide_eq_false (Nat.not_le.mpr room)] at test_
  have use := call (s:=s) (n:=st.arity) false first path v.args.degree test_ worker_ last
  refine ⟨t,out,use,eq,⟨done.degree,done.path,stop⟩,
    ⟨one,two,done.page.trans point,?_,?_⟩,?_⟩
  · rw [done.heap];exact tip
  · rw [done.log,done.page,done.heap];exact raw'
  · rw [done.heap];exact keep

theorem body_two (old : Input c fb s h f r d e st p a left at_ right l b tail)
    (full : 2*degree c.exponent≤st.arity) (pos : 0<degree c.exponent)
    (ev : Sentinels.Symbolic.Event) (ends : Split.Log.Ends c.tag ev (st.repair (degree c.exponent) p (.two l b)).ret)
    (addr : page ev.old=r) (ne : ev.old≠ev.sibling)
    (new_ : ∀e∈xs,∀j∈[e.old,e.sibling,e.parent],j≠ev.sibling)
    (raw : Split.Log.Raw page c.tag h fb (s.reg 57) (.ptr r) xs) :
    ∃t q lhs rhs,body.Runs s t (fee st.arity) (s.size+space st.arity) ∧
      (st.repair (degree c.exponent) p (.two l b)).ret=.two lhs rhs ∧
      Returns c t tail (decide (tail≠.nil)) ∧
      Pair c fb t.heap t.reg a.descriptor (PageResidentMachine.item r lhs.dir)
        (PageResidentMachine.item q rhs.dir) (Function.update page ev.sibling q) ev.parent (ev::xs) ∧
      Kept (Arena.project h) (Arena.project t.heap) := by
  obtain ⟨x,first,path,log,v⟩ := old.prepare
  rw [←log] at raw
  obtain ⟨u,q,fresh,lhs,rhs,worker_,eq,ld,rd,tip,other,keep,raw',_⟩ :=
    split_runs v full pos ev ends addr ne new_ raw
  obtain ⟨t,last,done,one,two,go⟩ := resume_runs u tail (degree c.exponent)
  have test_ := v.args.test
  rw [decide_eq_true full] at test_
  have use := call (s:=s) (n:=st.arity) true first path v.args.degree test_ worker_ last
  refine ⟨t,q,lhs,rhs,use,eq,⟨done.degree,done.path,go⟩,
    ⟨one.trans ld,?_,⟨fresh,two.trans rd,?_⟩,?_⟩,?_⟩
  · rw [done.heap];exact tip
  · rw [done.heap];exact other
  · rw [done.log,done.heap];exact raw'
  · rw [done.heap];exact keep

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry

module

public import DCH.Hull.ChartBucketCarryTerms
import Mathlib.Tactic

/-! At every positive height, one native loop iteration refines the
parent part of growWrites, including the address of the next parent,
both keys of the new event and the next unused logical address. -/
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

structure Level (c : Config) (fb : Row) (x : Leaf) (base : ℕ) (f : Rows 6)
    (journal : Rows 6) (w tail : Word) (d result k : ℕ) (z : Tier (k+1)) : Prop where
  earlier : z.1<base
  header : Header journal w (c.page z.1) z.2.arity tail
  data : ∀page,Agree c base page → ∃a left at_ right,a.descriptor=result ∧
      Shelf c fb f (c.page z.1) d z.2.arity (namedFocus c page x k z) a left at_ right

def Yields (c : Config) (fb : Row) (base : ℕ) (s : State) (tail : Word) (d j k : ℕ) (v : Results k) :=
  (Returns c s tail false ∧ Settled c fb base s.heap s.reg d k v) ∨
    (Returns c s tail (decide (tail≠.nil)) ∧ Supply c fb base s.heap s.reg d j k v)

variable {c : Config} {fb : Row} {base k j : ℕ} {v : Results k} {x : Leaf} {z : Tier (k+1)}
    {f h journal : Rows 6} {d result : ℕ} {s : State} {tail : Word}

theorem level_runs (old : Level c fb x base f journal (s.reg 28) tail d result k z)
    (sep : Anchor.Together h f s.heap) (journal_ : Kept (Arena.project journal) (Arena.project h))
    (lower : Supply c fb base h s.reg d z.1 k v) (pos : 0<degree c.exponent)
    (parent : j≤base) (arg : s.reg 26=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t,body.Runs s t (fee z.2.arity) (s.size+space z.2.arity) ∧
      Yields c fb base t tail result j (k+1) (next c x j k z v) ∧
      Kept (Arena.project h) (Arena.project t.heap) := by
  obtain ⟨fresh,page,l,b,agree,tagged,addr,tip,⟨e,edge,second⟩,raw⟩ := lower
  obtain ⟨a,left,at_,right,rfl,table⟩ := old.data page agree
  have root := agree z.1 old.earlier
  have preserve : Preserves h s.heap := by
    intro i row rd
    have same := sep.localRow i row rd
    rw [Anchor.row_refl] at same
    exact same
  have hdr := (old.header.project journal_).mono preserve
  have inp : Input c fb s h f (c.page z.1) d e (namedStore c page k z) (namedFocus c page x k z)
      a left at_ right (key c page k l) (key c page k b) tail :=
    ⟨sep,hdr,table,arg,addr,edge,tip,second⟩
  rw [root] at raw
  have name := page_named tagged c x z page
  by_cases room : z.2.arity<2*degree c.exponent
  · obtain ⟨out,fixed⟩ := fits tagged room x
    obtain ⟨t,out',run,eq,done,receipt,keep⟩ := body_one inp room raw
    rw [name,fixed] at eq
    obtain rfl := BTree.Growth.one.inj eq
    refine ⟨t,run,Or.inl ⟨done,?_⟩,keep⟩
    unfold next
    rw [fixed]
    refine ⟨⟨fresh.later,fresh.below⟩,page,(z.1,out),agree,rfl,?_⟩
    rw [key_node,root,←datum_eq c _ _ _ (location page k)]
    exact receipt
  · have filled := Nat.le_of_not_gt room
    obtain ⟨lhs,rhs,fixed⟩ := full tagged filled x
    let ev := splitEvent k z.1 v.fresh j lhs rhs
    have ends : Split.Log.Ends c.tag ev ((namedStore c page k z).repair (degree c.exponent)
        (namedFocus c page x k z) (.two (key c page k l) (key c page k b))).ret := by
      rw [name,fixed]
      intro a b eq
      obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj eq
      simp [Sentinels.Symbolic.RecordKeys.Store.named,ev,splitEvent]
    obtain ⟨t,q,l',r',run,eq,done,receipt,keep⟩ :=
      body_two inp filled pos ev ends root (old.earlier.trans fresh.later).ne
        (fun event mem i hit => (fresh.below _ mem _ hit).ne) raw
    rw [name,fixed] at eq
    obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj eq
    refine ⟨t,run,Or.inr ⟨done,?_⟩,keep⟩
    unfold next
    rw [fixed]
    let page' := Function.update page v.fresh q
    have new_ : Agree c base page' := agree.update fresh q
    refine ⟨fresh.split old.earlier parent lhs rhs,page',(z.1,lhs),(v.fresh,rhs),new_,rfl,?_⟩
    rw [key_node,key_node,new_ _ old.earlier,show page' v.fresh=q from Function.update_self ..,
      ←datum_eq c _ _ _ (location page k),←datum_eq c q _ _ (location page k)]
    exact receipt

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry

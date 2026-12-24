module

public import DCH.Hull.ChartBucketFirstKeys
import Mathlib.Tactic

/-! The first report of a legal batch has strictly separated bounds even
when the rest of the list is nonempty. This identifies the two pages
created by the initial pair of insertions. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.First
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic (Report Leaf powers)
open Sentinels.Symbolic.RecordKeys (Row)
open BucketMemory.Native.Historical (Preserves)
open PairPage (Seat Bare Child)
open Maintenance
open scoped Classical

variable {c post : Config} {epoch : Epoch} {r : Report} {q q' h : Rows 6} {fb : Row} {m b : Fleet}
variable {ids : List ℕ} {ticket : Point→ℕ} {x : Leaf} {s t : Registry.Native.Mem}

theorem head_ordered {rs} (ok : Stream.Legal c epoch ids ticket (r::rs)) :
    (Sentinels.Symbolic.compare (powers c.tag) (.key r.hi.atom) (.key r.lo.atom)).ret=.gt := by
  have cmp := (Sentinels.Symbolic.compare_spec (a:=.key r.hi.atom) (b:=.key r.lo.atom) (d:=3)
    r.hi.bound r.lo.bound c.tag).2
  obtain ⟨η,⟨p,_⟩,sign⟩ := (ok.and cmp).exists
  have member := p.now (r.real p.transform c.tag η) (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨_,_,good,_⟩ := (catalogs_spec p.blocks p.parts).1 _ member
  have strict : r.lo.raw c.tag η<r.hi.raw c.tag η := good.shape.1
  have order := Sentinels.strict strict
  rw [Leaf.encode_raw,Leaf.encode_raw] at order
  have lt_ := Sentinels.Symbolic.Page.is_lt sign
  have eq_ := Sentinels.Symbolic.Page.is_eq sign
  let cmp := (Sentinels.Symbolic.compare (powers c.tag) (.key r.hi.atom) (.key r.lo.atom)).ret
  change cmp=.lt ↔ r.hi.value c.tag η<r.lo.value c.tag η at lt_
  change cmp=.eq ↔ r.hi.value c.tag η=r.lo.value c.tag η at eq_
  change cmp=.gt
  cases h : cmp with
  | lt => exact (order.not_ge ((lt_.mp h).le)).elim
  | eq => exact (order.ne (eq_.mp h).symm).elim
  | gt => rfl

theorem head_eq {rs} (empty : epoch.tree.root=.empty) (ok : Stream.Legal c epoch ids ticket (r::rs)) :
    Stream.inserted c epoch [r]={epoch with tree := target epoch r} := by
  have gt := head_ordered ok
  let x := low epoch r
  let y := high epoch r
  let u := parent epoch
  let z := Sentinels.Symbolic.pair u x y
  have write : Function.update (staged epoch r).tree.extents x.1 (Sentinels.Symbolic.self 0 x)=
      (staged epoch r).tree.extents := by
    funext j
    by_cases hit : j=x.1
    · subst j
      change Function.update (staged epoch r).tree.extents x.1 (Sentinels.Symbolic.self 0 x) x.1=
        Function.update (Function.update epoch.tree.extents x.1 (Sentinels.Symbolic.self 0 x))
          y.1 (Sentinels.Symbolic.self 0 y) x.1
      rw [Function.update_self,Function.update_of_ne (show x.1≠y.1 by simp [x,y,low,high]),Function.update_self]
    · rw [Function.update_of_ne hit]
  change Split.inserted c (Split.inserted c epoch r.lo) r.hi=_
  rw [LeafPage.leaf_eq c r.lo empty]
  simp only [Split.inserted,Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,
    LeafPage.leaf,LeafPage.tree,Sentinels.Symbolic.growWrites,gt,Sentinels.Symbolic.initial,
    Sentinels.Symbolic.writeRoots,Sentinels.Symbolic.publish,Sentinels.Symbolic.splits]
  change ({epoch with tree := ⟨.live 1 z,epoch.tree.fresh+3,
    Function.update (Function.update (staged epoch r).tree.extents x.1 (Sentinels.Symbolic.self 0 x))
      u (Sentinels.Symbolic.self 1 z)⟩} : Epoch)=_
  rw [write];rfl

end DCH.Primal.Physical.ChartIndex.Buckets.First

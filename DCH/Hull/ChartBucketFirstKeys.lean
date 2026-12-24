module

public import DCH.Hull.ChartBucketPairInstall
import Mathlib.Tactic

/-! Specialization of the first two endpoint insertions. Every real
catalog report has a strictly positive range. Hence its second key is
larger than the first, including when their ordinary base values agree.
This determines the symbolic two-leaf root without a run-time test. -/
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

theorem ordered (ok : Stream.Legal c epoch ids ticket [r]) :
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

def low (epoch : Epoch) (r : Report) : Child := (epoch.tree.fresh,r.lo)
def high (epoch : Epoch) (r : Report) : Child := (epoch.tree.fresh+2,r.hi)
def parent (epoch : Epoch) := epoch.tree.fresh+1

def reserve (epoch : Epoch) : Epoch := {epoch with tree := {epoch.tree with fresh := epoch.tree.fresh+1}}
def start (epoch : Epoch) (r : Report) := reserve (LeafPage.leaf epoch r.lo)
def staged (epoch : Epoch) (r : Report) := LeafPage.leaf (start epoch r) r.hi
def target (epoch : Epoch) (r : Report) : Sentinels.Symbolic.State :=
  let z := Sentinels.Symbolic.pair (parent epoch) (low epoch r) (high epoch r)
  ⟨.live 1 z,epoch.tree.fresh+3,Function.update (staged epoch r).tree.extents (parent epoch) (Sentinels.Symbolic.self 1 z)⟩

theorem reserve_ok (old : Archive c h m epoch q fb) : Archive c h m (reserve epoch) q fb :=
  ⟨⟨⟨old.index.routing.rows,old.index.routing.active⟩,old.index.joint,old.index.aligned,
    old.index.valid,old.index.distinct,old.index.bound⟩,old.dense,old.fallback,old.reads,
    old.apart,old.endpoints,old.limits⟩

theorem inserted_eq (empty : epoch.tree.root=.empty) (ok : Stream.Legal c epoch ids ticket [r]) :
    Stream.inserted c epoch [r]={epoch with tree := target epoch r} := by
  have gt := ordered ok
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

abbrev LeafDone (c : Config) (epoch : Epoch) (x : Leaf) (q : Rows 6) (fb : Row)
    (s t : Registry.Native.Mem) (m : Fleet) (post : Config) (b : Fleet) (q' : Rows 6) :=
  LeafPage.Prepared c epoch x q fb s t m post b q' (LeafPage.leaf epoch x)

theorem continuation (v : LeafDone c epoch x q fb s t m post b q') : Continuation c post q q' fb :=
  ⟨v.reads,v.point,v.tag,v.exponent,v.line,v.labels,v.gone,v.born,v.logical⟩

theorem bare (v : LeafDone c epoch x q fb s t m post b q')
    (old : Archive c s.heap m epoch q fb) (before : Bare c s.heap m) : Bare post t.heap b := by
  intro j hj
  rcases v.inventory j hj with ⟨mem,eq⟩|⟨nil_,w,read,tag⟩
  · rw [eq];exact before.mono old.index.joint v.before _ mem
  · refine ⟨nil_,?_⟩
    intro row rd z
    obtain rfl := Option.some.inj (rd.symm.trans read)
    simp [tag]

theorem seat (v : LeafDone c epoch x q fb s t m post b q') :
    ∃l,Seat post t.heap fb (epoch.tree.fresh,x) l := by
  obtain ⟨l,_,yes⟩ := v.nonempty
  have live := (v.active epoch.tree.fresh).mpr (Or.inl rfl)
  obtain ⟨p,dir,kept,_⟩ := v.archive.index.routing.rows
  obtain ⟨hdr,read,leaf⟩ := dir.2
  obtain ⟨w,rd,back⟩ := v.stable.index.links epoch.tree.fresh List.mem_cons_self
  have eq := Option.some.inj ((kept _ _ read).symm.trans (LeafPage.data rd))
  obtain rfl := eq
  rw [←v.tag] at yes
  exact ⟨l,live,⟨w,rd,leaf,back⟩,yes⟩

theorem keep_seat (v : LeafDone c epoch x q fb s t m post b q') {y : Child} {l}
    (old : Seat c s.heap fb y l) : Seat post t.heap fb y l := by
  obtain ⟨live,⟨row,rd,tip,back⟩,ready⟩ := old.mono v.before
  refine ⟨(v.active _).mpr (Or.inr live),?_,?_⟩
  · rw [v.address _ live,v.heads _ live];exact ⟨row,rd,tip,back⟩
  · rw [v.tag,v.address _ live];exact ready

end DCH.Primal.Physical.ChartIndex.Buckets.First

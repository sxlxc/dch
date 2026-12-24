module

public import DCH.Hull.ChartBucketCarryLoop
import Mathlib.Tactic

/-! Connect the bottom-level page edit to higher structural carries.
The first two registers point at actual descriptors produced by the
first parent worker, and the first event uses the physical cut made
from the two just-published sidecars. -/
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

variable {c post : Config} {epoch : Epoch} {fb : Row} {j : ℕ} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u : Split.Log.Mem}

theorem bottom_tip {l : Side} {v : Split.Log.Mem} (rep : Repacked c post epoch fb z a r l u v)
    (tag : post.tag=c.tag) :
    Tip fb c.tag (Arena.project v.heap) a.descriptor (datum c (c.page z.1) 0 l) ∧
    HierarchySeekMachine.Held (Arena.project v.heap) (c.page z.1) 3 (.ptr a.descriptor) := by
  obtain ⟨i,image,n,ord,nav,_,_,_,_,_,_,_,res,_,_,bound,_⟩ := rep.result
  have full_ := NavigationSpliceRepack.lift res
    (NavigationSpliceRepack.localKept v.heap (NavigationChildren.cells (joined r i)))
  obtain ⟨row,hit,eq⟩ := full_.tip.field
  rw [tag] at bound
  rw [←datum_eq c _ _ _ (treeNamed c.tag 0)]
  exact ⟨fromResident (s:=namedSide c l) full_ bound,
    ⟨_,LeafPage.data (NavigationSpliceRepack.localKept _ ord _ _ hit),eq⟩⟩

theorem bottom_kept {l : Side} {v : Split.Log.Mem} (rep : Repacked c post epoch fb z a r l u v)
    (first : Prepared c post epoch fb x z o a r u) :
    Kept (Arena.project (a.kept (c.page z.1) u.heap)) (Arena.project v.heap) := by
  obtain ⟨i,image,n,ord,nav,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := rep.result
  rw [kept_eq first,←eq]
  have old := NavigationPublishSplit.available_kept (externalHeap v.heap (joined r i))
    (c.page z.1) a.descriptor a.header ord nav
  have more := NavigationSpliceRepack.localKept v.heap (NavigationChildren.cells (joined r i))
  exact fun j row hit => NavigationSpliceRepack.projected more _ _ (old _ _ hit)

theorem bottom_price {w : Bool} {v : Split.Log.Mem} {time peak}
    (first : Prepared c post epoch fb x z o a r u)
    (cached : Cached epoch.tree.extents 1 z)
    (proof : Repaired c post epoch fb x z o a r j u v (time+1) (max u.size peak))
    (run : (worker w).Runs u v time peak) :
    (worker w).Runs u v (work z.2.arity) (u.size+space z.2.arity) := by
  obtain ⟨bill,room⟩ := repair_price cached first proof
  exact run.mono (by unfold work;omega) (by unfold space;omega)

theorem bottom_call (first : Prepared c post epoch fb x z o a r u)
    (top : Registers c u z)
    (positive : 0<degree c.exponent) (tag : post.tag=c.tag) (cached : Cached epoch.tree.extents 1 z)
    (earlier : z.1<epoch.tree.fresh) (zero : u.reg 57=.nil)
    (dec : order c x 1 z=o) (miss : o≠.eq) (parent : j≤epoch.tree.fresh)
    (tail : Word) :
    let start := pack u tail (.scalar ((degree c.exponent:ℕ):ℝ))
    ∃t,branch.Runs start t (fee z.2.arity) (u.size+space z.2.arity) ∧
      Yields c fb epoch.tree.fresh t tail a.descriptor j 1 (growth c x epoch.tree.fresh j 1 z) ∧
      Kept (Arena.project (a.kept (c.page z.1) u.heap)) (Arena.project t.heap) := by
  have actual : batch c epoch x z j=_ := local_batch (epoch:=epoch) j dec miss
  have test_ := top.full
  by_cases ge : 2*degree c.exponent≤z.2.arity
  · rw [decide_eq_true ge] at test_
    obtain ⟨v,l,h,eq,run,split_⟩ := overflow_runs_local first top ge positive j tag cached earlier zero
    rw [eq] at actual
    have shape : growth c x epoch.tree.fresh j 1 z=
        ⟨.two (z.1,l) (epoch.tree.fresh+2,h),[event epoch z j l h],epoch.tree.fresh+3⟩ := actual
    have receipt : Repaired c post epoch fb x z o a r j u v
        (splitTime a r (degree c.exponent) (entries c epoch x z o) (namedSide c l) (namedSide c h)+1)
        (max u.size (splitSpace u.size (degree c.exponent) (entries c epoch x z o) (namedSide c l) (namedSide c h))) :=
      Or.inr ⟨l,h,eq,actual,split_,rfl,rfl⟩
    have paid := bottom_price (w:=true) first cached receipt run
    obtain ⟨_,q,e,_,_,_,_,_,_,_,ld,rd,_,_,pages,_,raw⟩ := split_.registers
    obtain ⟨t,last,done,one,two,go⟩ := resume_runs v tail (degree c.exponent)
    have work_ := branch_runs (n:=z.2.arity) true test_ paid last
    have limit := paid.output_size
    let page := Function.update c.page (epoch.tree.fresh+2) q
    have same : Agree c epoch.tree.fresh page := fun i hi => Function.update_of_ne (by omega : i≠epoch.tree.fresh+2) ..
    have left_ := ofPublished pages.left
    have right_ := ofPublished pages.right
    unfold namedSide at left_ right_
    rw [datum_eq,tag] at left_ right_
    rw [tag] at raw
    refine ⟨t,work_.mono (by unfold fee;omega) (by omega),Or.inr ⟨⟨done.degree,done.path,go⟩,?_⟩,by rw [done.heap,kept_eq first];exact split_.preserved⟩
    rw [shape]
    refine ⟨⟨by dsimp;omega,?_⟩,page,(z.1,l),(epoch.tree.fresh+2,h),same,rfl,
      one.trans ld,?_,⟨e,two.trans rd,?_⟩,?_⟩
    · intro ev ev_ i hi
      obtain rfl := List.mem_singleton.mp ev_
      simp only [event,List.mem_cons,List.not_mem_nil,or_false] at hi
      dsimp;omega
    · rw [key_node,same _ earlier,done.heap];exact left_
    · rw [key_node,show page (epoch.tree.fresh+2)=q from Function.update_self ..,done.heap];exact right_
    · rw [done.log,done.heap];exact raw
  · rw [decide_eq_false ge] at test_
    obtain ⟨v,l,eq,run,rep⟩ := fit_runs_local first top (Nat.lt_of_not_ge ge) cached
    rw [eq] at actual
    have shape : growth c x epoch.tree.fresh j 1 z=
        ⟨.one (z.1,l),[],epoch.tree.fresh+2⟩ := actual
    have receipt : Repaired c post epoch fb x z o a r j u v
        (fitTime a r (entries c epoch x z o) (namedSide c l)+1)
        (max u.size (fitSpace u.size a (entries c epoch x z o) (namedSide c l))) :=
      Or.inl ⟨l,eq,actual,rep,rfl,rfl⟩
    have paid := bottom_price (w:=false) first cached receipt run
    obtain ⟨tip,link⟩ := bottom_tip rep tag
    obtain ⟨t,last,done,one,two,stop⟩ := finish_runs v tail (degree c.exponent) rep.addr link
    have work_ := branch_runs (n:=z.2.arity) false test_ paid last
    have limit := paid.output_size
    refine ⟨t,work_.mono (by unfold fee;omega) (by omega),Or.inl ⟨⟨done.degree,done.path,stop⟩,?_⟩,by rw [done.heap];exact bottom_kept rep first⟩
    rw [shape]
    refine ⟨⟨by dsimp;omega,by simp⟩,c.page,(z.1,l),fun _ _ => rfl,rfl,
      one,two,done.page.trans rep.addr,?_,?_⟩
    · rw [done.heap];exact tip
    · exact done.log.trans (rep.log.trans zero)

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
